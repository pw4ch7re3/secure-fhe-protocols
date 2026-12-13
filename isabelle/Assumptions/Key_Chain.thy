(*  Title:      Key_Chain.thy
    Assumption-free baseline: evaluation keys along an acyclic key chain (the leveled
    construction of Brakerski--Gentry--Vaikuntanathan, a fresh secret per level).

    Secrets s_0, s_1, ..., s_L are independent; the k-th evaluation key is a key-switching key
    that encrypts f(s_{k-1}) under s_k (f = squaring for relinearisation, or an automorphism
    for rotations).  Since no secret is ever encrypted under itself or under a later key that
    depends on it, a hybrid from the top of the chain down replaces the keys by uniform ones
    with one RLWE game per level:
      evk_adv_sk D <= sum_{k<L} rlwe_adv (chain_red D k).
    Together with RLWE_Receiver, IND-CPA of Enc_{s_0} with the whole chain public is bounded by
    L + 1 RLWE advantages and nothing else (theorem chain_ind_cpa).
*)

theory Key_Chain
  imports CKKS_Receiver
begin

locale key_chain = ckks_keys chi_s chi_e valid_plain phi psi gad
  for chi_s :: "'r :: {comm_ring_1, finite} spmf" and chi_e valid_plain phi psi gad +
  fixes f :: "'r \<Rightarrow> 'r"    \<comment> \<open>what each level's key encrypts of the previous secret\<close>
    and L :: nat           \<comment> \<open>number of levels\<close>
begin

text \<open>The first \<open>k\<close> keys of the chain started at \<open>s\<close>, with the last secret.\<close>

primrec pre :: "nat \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) list list \<times> 'r) spmf" where
  "pre 0 s = return_spmf ([], s)"
| "pre (Suc k) s = do {
     (p, t) \<leftarrow> pre k s;
     s' \<leftarrow> chi_s;
     c \<leftarrow> ksk gad (f t) s';
     return_spmf (p @ [c], s') }"

primrec usims :: "nat \<Rightarrow> ('r \<times> 'r) list list spmf" where
  "usims 0 = return_spmf []"
| "usims (Suc n) = do { c \<leftarrow> usim gad; r \<leftarrow> usims n; return_spmf (c # r) }"

definition chain_gen :: "'r \<Rightarrow> ('r \<times> 'r) list list spmf" where
  "chain_gen s = map_spmf fst (pre L s)"

sublocale ch: evk_sk_scheme key_gen "\<lambda>_ s. chain_gen s" "\<lambda>_. usims L" enc valid_plain .

subsection \<open>Hybrids\<close>

definition run :: "('r \<times> 'r \<Rightarrow> ('r \<times> 'r) list list \<Rightarrow> (bool, 'r, 'r \<times> 'r) gpv) \<Rightarrow>
    'r \<times> 'r \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r) list list \<Rightarrow> bool spmf" where
  "run D ek s0 evk = map_spmf fst (exec_gpv (ch.enc_oracle s0) (D ek evk) ())"

text \<open>Hybrid \<open>k\<close>: the first \<open>k\<close> keys are real, the other \<open>L - k\<close> uniform.\<close>

definition G :: "('r \<times> 'r \<Rightarrow> ('r \<times> 'r) list list \<Rightarrow> (bool, 'r, 'r \<times> 'r) gpv) \<Rightarrow> nat \<Rightarrow> bool spmf" where
  "G D k = do {
     (ek, s0) \<leftarrow> key_gen;
     (p, _) \<leftarrow> pre k s0;
     post \<leftarrow> usims (L - k);
     run D ek s0 (p @ post) }"

lemma G_real: "G D L = ch.evk_game_sk D True"
  by (unfold ch.evk_game_sk_def) (simp add: G_def chain_gen_def run_def split_def map_spmf_conv_bind_spmf)

lemma G_sim: "G D 0 = ch.evk_game_sk D False"
  by (unfold ch.evk_game_sk_def) (simp add: G_def run_def split_def map_spmf_conv_bind_spmf)

text \<open>Hybrids \<open>k + 1\<close> and \<open>k\<close> differ only in key \<open>k + 1\<close>, whose secret is used nowhere else.\<close>

definition R :: "('r \<times> 'r \<Rightarrow> ('r \<times> 'r) list list \<Rightarrow> (bool, 'r, 'r \<times> 'r) gpv) \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "R D k b = do {
     (ek, s0) \<leftarrow> key_gen;
     (p, t) \<leftarrow> pre k s0;
     mid \<leftarrow> (if b then bind_spmf chi_s (\<lambda>s'. ksk gad (f t) s') else usim gad);
     post \<leftarrow> usims (L - Suc k);
     run D ek s0 (p @ mid # post) }"

lemma R_True: "R D k True = G D (Suc k)"
  by (simp add: R_def G_def split_def)

lemma R_False: assumes "k < L" shows "R D k False = G D k"
proof -
  have "L - k = Suc (L - Suc k)" using assms by simp
  then show ?thesis by (simp add: R_def G_def split_def)
qed

subsection \<open>The reduction to RLWE at level \<open>k + 1\<close>\<close>

primrec qk :: "'r \<Rightarrow> 'r list \<Rightarrow> (('r \<times> 'r) list, unit, 'r \<times> 'r) gpv" where
  "qk w [] = Done []"
| "qk w (g # gs) = do { c \<leftarrow> Pause () Done; cs \<leftarrow> qk w gs; Done ((fst c + w * g, snd c) # cs) }"

definition chain_red :: "('r \<times> 'r \<Rightarrow> ('r \<times> 'r) list list \<Rightarrow> (bool, 'r, 'r \<times> 'r) gpv) \<Rightarrow> nat \<Rightarrow>
    (bool, unit, 'r \<times> 'r) gpv" where
  "chain_red D k = do {
     (ek, s0) \<leftarrow> lift_spmf key_gen;
     (p, t) \<leftarrow> lift_spmf (pre k s0);
     mid \<leftarrow> qk (f t) gad;
     post \<leftarrow> lift_spmf (usims (L - Suc k));
     lift_spmf (run D ek s0 (p @ mid # post)) }"

lemma exec_qk_real:
  "exec_gpv (rlwe_oracle s True) (qk w gs) () = map_spmf (\<lambda>cs. (cs, ())) (ksk gs w s)"
  by (induction gs)
    (simp_all add: exec_gpv_bind rlwe_oracle_def sample_def map_spmf_conv_bind_spmf split_def
      algebra_simps)

lemma exec_qk_ideal:
  "exec_gpv (rlwe_oracle s False) (qk w gs) () = map_spmf (\<lambda>cs. (cs, ())) (usim gs)"
proof (induction gs)
  case Nil then show ?case by simp
next
  case (Cons g gs)
  have "exec_gpv (rlwe_oracle s False) (qk w (g # gs)) () =
        do { c \<leftarrow> map_spmf (\<lambda>c. (fst c + w * g, snd c)) (pair_spmf U U);
             cs \<leftarrow> usim gs; return_spmf (c # cs, ()) }"
    by (simp add: exec_gpv_bind rlwe_oracle_def map_spmf_conv_bind_spmf split_def Cons.IH)
  also have "\<dots> = map_spmf (\<lambda>cs. (cs, ())) (usim (g # gs))"
    by (simp only: shift_pair_uniform) (simp add: map_spmf_conv_bind_spmf)
  finally show ?case .
qed

lemma red_real: "rlwe_game (chain_red D k) True = R D k True"
proof -
  have "rlwe_game (chain_red D k) True = do {
      s \<leftarrow> chi_s;
      (ek, s0) \<leftarrow> key_gen;
      (p, t) \<leftarrow> pre k s0;
      mid \<leftarrow> ksk gad (f t) s;
      post \<leftarrow> usims (L - Suc k);
      run D ek s0 (p @ mid # post) }"
    by (simp add: rlwe_game_def chain_red_def exec_gpv_bind exec_gpv_lift_spmf exec_qk_real
        map_spmf_conv_bind_spmf split_def)
  also have "\<dots> = do {
      (ek, s0) \<leftarrow> key_gen;
      s \<leftarrow> chi_s;
      (p, t) \<leftarrow> pre k s0;
      mid \<leftarrow> ksk gad (f t) s;
      post \<leftarrow> usims (L - Suc k);
      run D ek s0 (p @ mid # post) }"
    by (subst bind_commute_spmf) (simp add: split_def)
  also have "\<dots> = do {
      (ek, s0) \<leftarrow> key_gen;
      (p, t) \<leftarrow> pre k s0;
      s \<leftarrow> chi_s;
      mid \<leftarrow> ksk gad (f t) s;
      post \<leftarrow> usims (L - Suc k);
      run D ek s0 (p @ mid # post) }"
    by (rule bind_spmf_cong[OF refl], clarsimp, subst bind_commute_spmf, simp add: split_def)
  also have "\<dots> = R D k True"
    by (simp add: R_def split_def)
  finally show ?thesis .
qed

lemma red_ideal: "rlwe_game (chain_red D k) False = R D k False"
proof -
  have "rlwe_game (chain_red D k) False = bind_spmf chi_s (\<lambda>_. R D k False)"
    by (simp add: rlwe_game_def chain_red_def R_def exec_gpv_bind exec_gpv_lift_spmf exec_qk_ideal
        map_spmf_conv_bind_spmf split_def)
  also have "\<dots> = R D k False"
    by (simp add: bind_spmf_const lossless_weight_spmfD)
  finally show ?thesis .
qed

lemma hybrid_step:
  assumes "k < L"
  shows "\<bar>spmf (G D (Suc k)) True - spmf (G D k) True\<bar> = rlwe_adv (chain_red D k)"
  by (simp add: rlwe_adv_def red_real red_ideal R_True R_False[OF assms])

lemma telescope:
  "\<bar>spmf (G D n) True - spmf (G D 0) True\<bar> \<le>
     (\<Sum>k<n. \<bar>spmf (G D (Suc k)) True - spmf (G D k) True\<bar>)"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n)
  have "\<bar>spmf (G D (Suc n)) True - spmf (G D 0) True\<bar> \<le>
        \<bar>spmf (G D (Suc n)) True - spmf (G D n) True\<bar> + \<bar>spmf (G D n) True - spmf (G D 0) True\<bar>"
    by (rule abs_diff_triangle_ineq2)
  with Suc.IH show ?case by simp
qed

subsection \<open>Results\<close>

theorem chain_evk_bound: "ch.evk_adv_sk D \<le> (\<Sum>k<L. rlwe_adv (chain_red D k))"
proof -
  have "ch.evk_adv_sk D = \<bar>spmf (G D L) True - spmf (G D 0) True\<bar>"
    by (simp only: ch.evk_adv_sk_def G_real G_sim)
  also have "\<dots> \<le> (\<Sum>k<L. \<bar>spmf (G D (Suc k)) True - spmf (G D k) True\<bar>)"
    by (rule telescope)
  also have "\<dots> = (\<Sum>k<L. rlwe_adv (chain_red D k))"
    by (rule sum.cong[OF refl]) (simp add: hybrid_step)
  finally show ?thesis .
qed

lemma sk_lossless_strip:
  assumes "sk_lossless \<A>"
  shows "sk_lossless (ch.strip_sk \<A>)"
proof -
  have "lossless_spmf (usims n)" for n by (induction n) simp_all
  then show ?thesis using assms by (unfold ch.strip_sk_def sk_lossless_def) auto
qed

theorem chain_ind_cpa:
  assumes "sk_lossless \<A>"
  shows "ch.sk_adv ch.key_gen_evk \<A> \<le>
           (\<Sum>k<L. rlwe_adv (chain_red (ch.red_sk \<A>) k))     \<comment> \<open>one RLWE game per level\<close>
         + rlwe_adv (rlwe_red (ch.strip_sk \<A>))"              \<comment> \<open>ek and Enc_sk\<close>
proof -
  have "ch.sk_adv key_gen (ch.strip_sk \<A>) = rlwe_adv (rlwe_red (ch.strip_sk \<A>))"
    using sk_cpa_from_rlwe[OF sk_lossless_strip[OF assms]]
    by (simp add: ch.sk_adv_def sk.sk_adv_def ch.sk_cpa_def sk.sk_cpa_def
        ch.body_def sk.body_def ch.enc_oracle_def sk.enc_oracle_def)
  with ch.sk_ind_cpa_with_evk[of \<A>] chain_evk_bound[of "ch.red_sk \<A>"] show ?thesis by linarith
qed

end

end
