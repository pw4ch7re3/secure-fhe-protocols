(*  Title:      CKKS_Receiver_Privacy.thy
    Receiver privacy of the protocol Pi_CKKS of Hwang--Min--Seo--Song (Def. 11, receiver
    privacy) against the sender: the receiver sends the statement
      x_CKKS = (ek, ((rtk, cjk), rlk), ct_1, ..., ct_k)
    and a zero-knowledge proof transcript.  For two receiver inputs of the same length, the
    sender's views are close up to, for each input,
      ZK term + Galois-key circular term + rlk circular term + RLWE term.
    The ZK term is the distinguishing advantage between the real proof and the ZK simulator
    on honestly generated statements; the proof system is a parameter.
*)

theory CKKS_Receiver_Privacy
  imports CKKS_Receiver
begin

type_synonym 'r stmt =
  "('r \<times> 'r) \<times> ((('r \<times> 'r) list \<times> ('r \<times> 'r) list) \<times> ('r \<times> 'r) list) \<times> ('r \<times> 'r) list"

locale ckks_receiver = ckks_keys chi_s chi_e valid_plain phi psi gad
  for chi_s :: "'r :: {comm_ring_1, finite} spmf" and chi_e valid_plain phi psi gad +
  fixes zk_prove :: "'r stmt \<Rightarrow> 'r \<Rightarrow> 'r list \<Rightarrow> 'tr spmf"  \<comment> \<open>prover: statement, s, plaintexts\<close>
    and zk_sim :: "'r stmt \<Rightarrow> 'tr spmf"                      \<comment> \<open>zero-knowledge simulator\<close>
begin

definition evk_real :: "'r \<Rightarrow> ((('r \<times> 'r) list \<times> ('r \<times> 'r) list) \<times> ('r \<times> 'r) list) spmf" where
  "evk_real s = pair_spmf (pair_spmf (rtk s) (cjk s)) (rlk s)"

definition evk_sim0 :: "((('r \<times> 'r) list \<times> ('r \<times> 'r) list) \<times> ('r \<times> 'r) list) spmf" where
  "evk_sim0 = pair_spmf (pair_spmf (usim gad) (usim gad)) (usim gad)"

primrec encs :: "'r \<Rightarrow> 'r list \<Rightarrow> ('r \<times> 'r) list spmf" where
  "encs s [] = return_spmf []"
| "encs s (m # ms) = do { c \<leftarrow> enc s m; cs \<leftarrow> encs s ms; return_spmf (c # cs) }"

subsection \<open>The sender's view\<close>

definition stmt_gen :: "'r list \<Rightarrow> ('r stmt \<times> 'r) spmf" where
  "stmt_gen x = do {
     (ek, s) \<leftarrow> key_gen;
     evk \<leftarrow> evk_real s;
     cts \<leftarrow> encs s x;
     return_spmf (((ek, evk, cts) :: 'r stmt), s) }"

definition view :: "'r list \<Rightarrow> ('r stmt \<times> 'tr) spmf" where
  "view x = do { (st, s) \<leftarrow> stmt_gen x; tr \<leftarrow> zk_prove st s x; return_spmf (st, tr) }"

definition view_sim :: "'r list \<Rightarrow> ('r stmt \<times> 'tr) spmf" where
  "view_sim x = do { (st, s) \<leftarrow> stmt_gen x; tr \<leftarrow> zk_sim st; return_spmf (st, tr) }"

definition zk_adv :: "('r stmt \<times> 'tr \<Rightarrow> bool spmf) \<Rightarrow> 'r list \<Rightarrow> real" where
  "zk_adv D x = \<bar>spmf (view x \<bind> D) True - spmf (view_sim x \<bind> D) True\<bar>"

subsection \<open>Reductions\<close>

definition Dz :: "('r stmt \<times> 'tr \<Rightarrow> bool spmf) \<Rightarrow> 'r stmt \<Rightarrow> bool spmf" where
  "Dz D st = do { tr \<leftarrow> zk_sim st; D (st, tr) }"

primrec qenc :: "'r list \<Rightarrow> (('r \<times> 'r) list, 'r, 'r \<times> 'r) gpv" where
  "qenc [] = Done []"
| "qenc (m # ms) = do { c \<leftarrow> Pause m Done; cs \<leftarrow> qenc ms; Done (c # cs) }"

primrec qsmp :: "'r list \<Rightarrow> (('r \<times> 'r) list, unit, 'r \<times> 'r) gpv" where
  "qsmp [] = Done []"
| "qsmp (m # ms) = do { c \<leftarrow> Pause () Done; cs \<leftarrow> qsmp ms; Done ((fst c + m, snd c) # cs) }"

text \<open>Evaluation-key distinguisher: asks the encryption oracle for the ciphertexts.\<close>

definition Devk :: "('r stmt \<times> 'tr \<Rightarrow> bool spmf) \<Rightarrow> 'r list \<Rightarrow> 'r \<times> 'r \<Rightarrow>
    ((('r \<times> 'r) list \<times> ('r \<times> 'r) list) \<times> ('r \<times> 'r) list) \<Rightarrow> (bool, 'r, 'r \<times> 'r) gpv" where
  "Devk D x ek evk = do { cts \<leftarrow> qenc x; lift_spmf (Dz D (ek, evk, cts)) }"

text \<open>RLWE distinguisher: one sample for ek, one per plaintext.\<close>

definition Drlwe :: "('r stmt \<times> 'tr \<Rightarrow> bool spmf) \<Rightarrow> 'r list \<Rightarrow> (bool, unit, 'r \<times> 'r) gpv" where
  "Drlwe D x = do {
     ek \<leftarrow> Pause () Done;
     evk \<leftarrow> lift_spmf evk_sim0;
     cts \<leftarrow> qsmp x;
     lift_spmf (Dz D (ek, evk, cts)) }"

lemma exec_qenc:
  "exec_gpv (ev.both.enc_oracle s) (qenc ms) () = map_spmf (\<lambda>cs. (cs, ())) (encs s ms)"
  by (induction ms)
    (simp_all add: exec_gpv_bind ev.both.enc_oracle_def map_spmf_conv_bind_spmf split_def)

lemma exec_qsmp_real:
  "exec_gpv (rlwe_oracle s True) (qsmp ms) () = map_spmf (\<lambda>cs. (cs, ())) (encs s ms)"
  by (induction ms)
    (simp_all add: exec_gpv_bind rlwe_oracle_def enc_def map_spmf_conv_bind_spmf split_def)

lemma exec_qsmp_ideal:
  "exec_gpv (rlwe_oracle s False) (qsmp ms) () = map_spmf (\<lambda>cs. (cs, ())) (usim ms)"
proof (induction ms)
  case Nil then show ?case by simp
next
  case (Cons m ms)
  have "exec_gpv (rlwe_oracle s False) (qsmp (m # ms)) () =
        do { c \<leftarrow> map_spmf (\<lambda>c. (fst c + m, snd c)) (pair_spmf U U);
             cs \<leftarrow> usim ms; return_spmf (c # cs, ()) }"
    by (simp add: exec_gpv_bind rlwe_oracle_def map_spmf_conv_bind_spmf split_def Cons.IH)
  also have "\<dots> = map_spmf (\<lambda>cs. (cs, ())) (usim (m # ms))"
    by (simp only: shift_pair_uniform) (simp add: map_spmf_conv_bind_spmf)
  finally show ?case .
qed

lemma usim_length: "length xs = length ys \<Longrightarrow> usim xs = usim ys"
proof (induction xs arbitrary: ys)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  then obtain y ys' where ys: "ys = y # ys'" and l: "length xs = length ys'"
    by (cases ys) auto
  have "usim xs = usim ys'" by (rule Cons.IH[OF l])
  then show ?case by (simp only: ys usim.simps)
qed

subsection \<open>Hybrids\<close>

lemma hyb_zk: "view_sim x \<bind> D = ev.both.evk_game_sk (Devk D x) True"
  by (unfold ev.both.evk_game_sk_def)
    (simp add: view_sim_def stmt_gen_def evk_real_def Devk_def Dz_def exec_gpv_bind exec_qenc
      split_def map_spmf_conv_bind_spmf)

lemma hyb_evk: "ev.both.evk_game_sk (Devk D x) False = rlwe_game (Drlwe D x) True"
  by (unfold ev.both.evk_game_sk_def)
    (simp add: rlwe_game_def key_gen_def Drlwe_def Devk_def evk_sim0_def exec_gpv_bind exec_qenc
      exec_qsmp_real rlwe_oracle_def split_def map_spmf_conv_bind_spmf)

definition hyb_final :: "('r stmt \<times> 'tr \<Rightarrow> bool spmf) \<Rightarrow> 'r list \<Rightarrow> bool spmf" where
  "hyb_final D x = bind_spmf chi_s (\<lambda>_. do {
     ek \<leftarrow> pair_spmf U U; evk \<leftarrow> evk_sim0; cts \<leftarrow> usim x;
     Dz D (ek, evk, cts) })"

lemma hyb_rlwe: "rlwe_game (Drlwe D x) False = hyb_final D x"
  by (simp add: rlwe_game_def hyb_final_def Drlwe_def exec_gpv_bind exec_qsmp_ideal
      rlwe_oracle_def split_def map_spmf_conv_bind_spmf)

lemma hyb_final_length:
  assumes "length x0 = length x1" shows "hyb_final D x0 = hyb_final D x1"
  unfolding hyb_final_def usim_length[OF assms] ..

definition rp_bound :: "('r stmt \<times> 'tr \<Rightarrow> bool spmf) \<Rightarrow> 'r list \<Rightarrow> real" where
  "rp_bound D x = zk_adv D x
     + ev.c1.evk_adv_sk (ev.D1 (Devk D x))    \<comment> \<open>Galois keys rtk, cjk\<close>
     + ev.c2.evk_adv_sk (ev.D2 (Devk D x))    \<comment> \<open>rlk, given rtk and cjk\<close>
     + rlwe_adv (Drlwe D x)"

lemma view_to_final:
  "\<bar>spmf (view x \<bind> D) True - spmf (hyb_final D x) True\<bar> \<le> rp_bound D x"
proof -
  define a where "a = spmf (view x \<bind> D) True"
  define b where "b = spmf (view_sim x \<bind> D) True"
  define c where "c = spmf (ev.both.evk_game_sk (Devk D x) False) True"
  define d where "d = spmf (rlwe_game (Drlwe D x) False) True"
  have zk: "\<bar>a - b\<bar> = zk_adv D x"
    by (simp only: a_def b_def zk_adv_def)
  have ev: "\<bar>b - c\<bar> = ev.both.evk_adv_sk (Devk D x)"
    by (simp only: b_def c_def ev.both.evk_adv_sk_def hyb_zk)
  have rl: "\<bar>c - d\<bar> = rlwe_adv (Drlwe D x)"
    by (simp only: c_def d_def rlwe_adv_def hyb_evk)
  have fin: "d = spmf (hyb_final D x) True"
    by (simp only: d_def hyb_rlwe)
  have sp: "ev.both.evk_adv_sk (Devk D x) \<le>
      ev.c1.evk_adv_sk (ev.D1 (Devk D x)) + ev.c2.evk_adv_sk (ev.D2 (Devk D x))"
    by (rule ev.evk_adv_sk_split)
  have "\<bar>a - d\<bar> \<le> \<bar>a - b\<bar> + \<bar>b - c\<bar> + \<bar>c - d\<bar>"
    by linarith
  then show ?thesis
    unfolding rp_bound_def fin[symmetric] a_def[symmetric] using zk ev rl sp by linarith
qed

theorem receiver_privacy:
  assumes "length x0 = length x1"
  shows "\<bar>spmf (view x0 \<bind> D) True - spmf (view x1 \<bind> D) True\<bar> \<le> rp_bound D x0 + rp_bound D x1"
proof -
  have e: "spmf (hyb_final D x0) True = spmf (hyb_final D x1) True"
    using hyb_final_length[OF assms] by simp
  show ?thesis
    using view_to_final[of x0 D] view_to_final[of x1 D] e unfolding abs_le_iff by linarith
qed

end

end
