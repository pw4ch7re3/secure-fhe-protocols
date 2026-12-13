(*  Title:      CKKS_Circuit.thy
    Theorem 2 of the reference paper (error bound estimation), proved: for every admissible
    circuit built from addition, plaintext multiplication, multiplication with
    relinearisation, automorphisms and rescaling, the evaluated ciphertext carries the ideal
    result with noise at most Estim(C), computed recursively from the input bounds, the key
    error bounds, the gadget parameters and the secret's 1-norm.  Decryption then returns the
    ideal result up to Estim(C) whenever no wrap-around occurs at the output level.
    Rescaling rounds the ideal plaintext (so integral inputs give integral outputs, as the
    DPHE mechanism needs); Estim charges the extra 1/2 at each rescaling.
*)

theory CKKS_Circuit
  imports CKKS_Aut
begin

datatype circ =
    CIn nat
  | CAdd circ circ
  | CPMul "real poly" circ
  | CMul circ circ
  | CAut nat circ
  | CRes circ

locale ckks_eval = negacyclic +
  fixes top :: nat
    and qs :: "nat \<Rightarrow> real"
    and P :: real
    and s :: "real poly" and h :: real
    and gs :: "nat \<Rightarrow> real list" and \<beta>s :: "nat \<Rightarrow> real"
    and decomp :: "nat \<Rightarrow> real poly \<Rightarrow> real poly list"
    and rlk :: "nat \<Rightarrow> ct list" and Brlk :: real
    and T :: "nat set" and autk :: "nat \<Rightarrow> nat \<Rightarrow> ct list" and Baut :: "nat \<Rightarrow> real"
  assumes q_int: "\<And>i. qs i \<in> \<int>" and q_pos: "\<And>i. 0 < qs i" and P_pos: "0 < P"
    and s_ok: "reduced s" "norm1 s \<le> h"
    and T_ok: "\<And>t. t \<in> T \<Longrightarrow> odd t \<and> coprime t N"
begin

definition Qs :: "nat \<Rightarrow> real" where
  "Qs l = (\<Prod>i\<le>l. qs i)"

lemma Qs_int: "Qs l \<in> \<int>"
  by (simp add: Qs_def q_int Ints_prod)

lemma Qs_pos: "0 < Qs l"
  by (simp add: Qs_def q_pos prod_pos)

lemma Qs_Suc: "Qs (Suc l) = Qs l * qs (Suc l)"
  by (simp add: Qs_def)

text \<open>Hypotheses of Theorem 2 on the evaluation keys and the gadget decomposition (the
  paper's bounds \<open>B\<^sub>r\<^sub>l\<^sub>k\<close>, \<open>B\<^sub>r\<^sub>t\<^sub>k\<close>, \<open>B\<^sub>c\<^sub>j\<^sub>k\<close> and the decomposition used by the external product).\<close>

definition keys_ok :: bool where
  "keys_ok \<longleftrightarrow>
     (\<forall>l \<le> top. ksk_ok (Qs l) P s (gs l) (rd (s * s)) Brlk (rlk l)) \<and>
     (\<forall>l \<le> top. \<forall>t \<in> T. ksk_ok (Qs l) P s (gs l) (aut t s) (Baut t) (autk t l)) \<and>
     (\<forall>l \<le> top. \<forall>a. reduced a \<longrightarrow> gadget_ok (Qs l) P (gs l) (\<beta>s l) a (decomp l a))"

fun lvl :: "circ \<Rightarrow> nat" where
  "lvl (CIn i) = top"
| "lvl (CAdd a b) = lvl a"
| "lvl (CPMul p a) = lvl a"
| "lvl (CMul a b) = lvl a"
| "lvl (CAut t a) = lvl a"
| "lvl (CRes a) = lvl a - 1"

fun wf :: "nat \<Rightarrow> circ \<Rightarrow> bool" where
  "wf k (CIn i) \<longleftrightarrow> i < k"
| "wf k (CAdd a b) \<longleftrightarrow> wf k a \<and> wf k b \<and> lvl a = lvl b"
| "wf k (CPMul p a) \<longleftrightarrow> reduced p \<and> wf k a"
| "wf k (CMul a b) \<longleftrightarrow> wf k a \<and> wf k b \<and> lvl a = lvl b"
| "wf k (CAut t a) \<longleftrightarrow> t \<in> T \<and> wf k a"
| "wf k (CRes a) \<longleftrightarrow> wf k a \<and> 0 < lvl a"

text \<open>Ideal semantics on plaintexts.  Rescaling rounds the plaintext, so integral inputs give
  integral results (\<open>ints_ev\<close>); the DPHE mechanism adds integer noise to this integral value.
  The rounding residue (at most 1/2) is charged to the noise.\<close>

fun ev :: "real poly list \<Rightarrow> circ \<Rightarrow> real poly" where
  "ev ms (CIn i) = ms ! i"
| "ev ms (CAdd a b) = ev ms a + ev ms b"
| "ev ms (CPMul p a) = rd (p * ev ms a)"
| "ev ms (CMul a b) = rd (ev ms a * ev ms b)"
| "ev ms (CAut t a) = aut t (ev ms a)"
| "ev ms (CRes a) = pround (smult (1 / qs (lvl a)) (ev ms a))"

text \<open>Homomorphic evaluation.\<close>

fun eval :: "ct list \<Rightarrow> circ \<Rightarrow> ct" where
  "eval cts (CIn i) = cts ! i"
| "eval cts (CAdd a b) = ct_add (eval cts a) (eval cts b)"
| "eval cts (CPMul p a) = ct_pmul p (eval cts a)"
| "eval cts (CMul a b) = ct_mul P (decomp (lvl a)) (rlk (lvl a)) (eval cts a) (eval cts b)"
| "eval cts (CAut t a) = ct_aut t P (decomp (lvl a)) (autk t (lvl a)) (eval cts a)"
| "eval cts (CRes a) = ct_rescale (qs (lvl a)) (eval cts a)"

definition ks_err :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "ks_err l B = real (length (gs l)) * \<beta>s l * B / P + (1 + h) / 2"

text \<open>\<open>Estim\<close>: a bound on the plaintext (first component) and on the noise (second).\<close>

fun estim :: "real \<Rightarrow> real \<Rightarrow> circ \<Rightarrow> real \<times> real" where
  "estim Bm Be (CIn i) = (Bm, Be)"
| "estim Bm Be (CAdd a b) =
     (let (m1, e1) = estim Bm Be a; (m2, e2) = estim Bm Be b in (m1 + m2, e1 + e2))"
| "estim Bm Be (CPMul p a) =
     (let (m1, e1) = estim Bm Be a in (norm1 p * m1, norm1 p * e1))"
| "estim Bm Be (CMul a b) =
     (let (m1, e1) = estim Bm Be a; (m2, e2) = estim Bm Be b
      in (real N * m1 * m2, real N * m1 * e2 + real N * m2 * e1 + real N * e1 * e2 + ks_err (lvl a) Brlk))"
| "estim Bm Be (CAut t a) =
     (let (m1, e1) = estim Bm Be a in (m1, e1 + ks_err (lvl a) (Baut t)))"
| "estim Bm Be (CRes a) =
     (let (m1, e1) = estim Bm Be a in (m1 / qs (lvl a) + 1 / 2, e1 / qs (lvl a) + (1 + h) / 2 + 1 / 2))"

lemma lvl_le_top: "lvl c \<le> top"
  by (induction c) auto

lemma ints_ev: "(\<And>i. i < k \<Longrightarrow> ints (ms ! i)) \<Longrightarrow> wf k c \<Longrightarrow> ints (ev ms c)"
  by (induction c) (auto simp: reduced_def intro!: ints_rd ints_aut)

lemma noisy_round_msg:
  assumes n: "noisy Q s' ct m E" and d: "degree m < N"
  shows "noisy Q s' ct (pround m) (E + 1 / 2)"
proof -
  obtain e where e: "degree e < N" "ninf e \<le> E" "pcong Q (phase s' ct) (m + e)"
    using n by (auto simp: noisy_def)
  let ?e = "e + (m - pround m)"
  have "degree ?e < N" by (intro degree_lt_add e(1) residue_degree d)
  moreover have "ninf ?e \<le> E + 1 / 2"
    using ninf_add[of e "m - pround m"] residue_ninf[of m] e(2) by linarith
  moreover have "pcong Q (phase s' ct) (pround m + ?e)"
  proof -
    have "m + e = pround m + ?e" by simp
    then show ?thesis using e(3) by metis
  qed
  ultimately show ?thesis unfolding noisy_def by blast
qed

lemma ninf_rd_mult_comm:
  assumes "degree a < N" "degree b < N"
  shows "ninf (rd (b * a)) \<le> ninf a * norm1 b"
  using ninf_rd_mult[OF assms] by (simp add: mult.commute)

theorem estim_correct:
  assumes keys: keys_ok
    and inputs: "length cts = k" "length ms = k"
      "\<And>i. i < k \<Longrightarrow> ct_ok (cts ! i) \<and> noisy (Qs top) s (cts ! i) (ms ! i) Be
                       \<and> degree (ms ! i) < N \<and> ninf (ms ! i) \<le> Bm"
  shows "wf k c \<Longrightarrow> ct_ok (eval cts c) \<and> noisy (Qs (lvl c)) s (eval cts c) (ev ms c) (snd (estim Bm Be c))
           \<and> degree (ev ms c) < N \<and> ninf (ev ms c) \<le> fst (estim Bm Be c)"
proof (induction c)
  case (CIn i)
  then show ?case using inputs(3)[of i] by simp
next
  case (CAdd a b)
  then have IH: "ct_ok (eval cts a)" "noisy (Qs (lvl a)) s (eval cts a) (ev ms a) (snd (estim Bm Be a))"
      "degree (ev ms a) < N" "ninf (ev ms a) \<le> fst (estim Bm Be a)"
      "ct_ok (eval cts b)" "noisy (Qs (lvl a)) s (eval cts b) (ev ms b) (snd (estim Bm Be b))"
      "degree (ev ms b) < N" "ninf (ev ms b) \<le> fst (estim Bm Be b)"
    by auto
  show ?case
    using ct_ok_add[OF IH(1,5)] noisy_add[OF IH(2,6)] degree_lt_add[OF IH(3,7)]
      order_trans[OF ninf_add add_mono[OF IH(4,8)]]
    by (simp add: split_def Let_def)
next
  case (CPMul p a)
  then have p: "reduced p" and IH: "ct_ok (eval cts a)" "noisy (Qs (lvl a)) s (eval cts a) (ev ms a) (snd (estim Bm Be a))"
      "degree (ev ms a) < N" "ninf (ev ms a) \<le> fst (estim Bm Be a)"
    by auto
  have pd: "degree p < N" "ints p" using p by (simp_all add: reduced_def)
  have "ninf (rd (p * ev ms a)) \<le> ninf (ev ms a) * norm1 p" by (rule ninf_rd_mult_comm[OF IH(3) pd(1)])
  also have "\<dots> \<le> norm1 p * fst (estim Bm Be a)"
    using IH(4) norm1_nonneg[of p] by (simp add: mult.commute mult_left_mono)
  finally have m: "ninf (rd (p * ev ms a)) \<le> norm1 p * fst (estim Bm Be a)" .
  show ?case
    using ct_ok_pmul[OF pd(2) IH(1)] noisy_pmul[OF p IH(2)] m
    by (simp add: split_def Let_def degree_rd)
next
  case (CMul a b)
  then have IH: "ct_ok (eval cts a)" "noisy (Qs (lvl a)) s (eval cts a) (ev ms a) (snd (estim Bm Be a))"
      "degree (ev ms a) < N" "ninf (ev ms a) \<le> fst (estim Bm Be a)"
      "ct_ok (eval cts b)" "noisy (Qs (lvl a)) s (eval cts b) (ev ms b) (snd (estim Bm Be b))"
      "degree (ev ms b) < N" "ninf (ev ms b) \<le> fst (estim Bm Be b)"
    by auto
  define l where "l = lvl a"
  have l: "l \<le> top" by (simp add: l_def lvl_le_top)
  have rl: "ksk_ok (Qs l) P s (gs l) (rd (s * s)) Brlk (rlk l)"
    and dc: "\<And>x. reduced x \<Longrightarrow> gadget_ok (Qs l) P (gs l) (\<beta>s l) x (decomp l x)"
    using keys l by (auto simp add: keys_ok_def)
  let ?m1 = "fst (estim Bm Be a)" and ?e1 = "snd (estim Bm Be a)"
  let ?m2 = "fst (estim Bm Be b)" and ?e2 = "snd (estim Bm Be b)"
  have n: "noisy (Qs l) s (eval cts (CMul a b)) (rd (ev ms a * ev ms b))
            (real N * ninf (ev ms a) * ?e2 + real N * ninf (ev ms b) * ?e1 + real N * ?e1 * ?e2 + ks_err l Brlk)"
    using noisy_mul[OF Qs_int Qs_pos P_pos s_ok IH(1,5) IH(2,6)[folded l_def] IH(3,7) rl dc]
    by (simp add: l_def ks_err_def)
  have e0: "0 \<le> ?e1" "0 \<le> ?e2" using IH(2,6) by (simp_all add: noisy_nonneg)
  have N0: "0 \<le> real N" by simp
  have le: "real N * ninf (ev ms a) * ?e2 + real N * ninf (ev ms b) * ?e1
            \<le> real N * ?m1 * ?e2 + real N * ?m2 * ?e1"
    using IH(4,8) e0 N0 by (intro add_mono mult_right_mono mult_left_mono) auto
  have nm: "ninf (rd (ev ms a * ev ms b)) \<le> real N * ?m1 * ?m2"
  proof -
    have "ninf (rd (ev ms a * ev ms b)) \<le> real N * ninf (ev ms a) * ninf (ev ms b)"
      by (rule ninf_rd_mult_N[OF IH(3,7)])
    also have "\<dots> \<le> real N * ?m1 * ?m2"
      using IH(4,8) ninf_nonneg[of "ev ms a"] ninf_nonneg[of "ev ms b"] N0
      by (intro mult_mono mult_left_mono) (auto intro: order_trans)
    finally show ?thesis .
  qed
  show ?case
    using ct_ok_mul[OF IH(1,5)] noisy_mono[OF n] le nm
    by (simp add: split_def Let_def degree_rd l_def)
next
  case (CAut t a)
  then have t: "t \<in> T" and IH: "ct_ok (eval cts a)" "noisy (Qs (lvl a)) s (eval cts a) (ev ms a) (snd (estim Bm Be a))"
      "degree (ev ms a) < N" "ninf (ev ms a) \<le> fst (estim Bm Be a)"
    by auto
  define l where "l = lvl a"
  have l: "l \<le> top" by (simp add: l_def lvl_le_top)
  have ak: "ksk_ok (Qs l) P s (gs l) (aut t s) (Baut t) (autk t l)"
    and dc: "\<And>x. reduced x \<Longrightarrow> gadget_ok (Qs l) P (gs l) (\<beta>s l) x (decomp l x)"
    using keys l t by (auto simp add: keys_ok_def)
  have to: "odd t" "coprime t N" using T_ok[OF t] by auto
  have n: "noisy (Qs l) s (eval cts (CAut t a)) (aut t (ev ms a)) (snd (estim Bm Be a) + ks_err l (Baut t))"
    using noisy_aut[OF to Qs_int Qs_pos P_pos s_ok IH(1) IH(2)[folded l_def] IH(3) ak dc]
    by (simp add: l_def ks_err_def)
  show ?case
    using ct_ok_aut[OF IH(1)] n order_trans[OF ninf_aut[OF to(2) IH(3)] IH(4)]
    by (simp add: split_def Let_def degree_aut l_def)
next
  case (CRes a)
  then have IH: "ct_ok (eval cts a)" "noisy (Qs (lvl a)) s (eval cts a) (ev ms a) (snd (estim Bm Be a))"
      "degree (ev ms a) < N" "ninf (ev ms a) \<le> fst (estim Bm Be a)" and l0: "0 < lvl a"
    by auto
  obtain l where l: "lvl a = Suc l" using l0 by (cases "lvl a") auto
  have n: "noisy (Qs l * qs (Suc l)) s (eval cts a) (ev ms a) (snd (estim Bm Be a))"
    using IH(2) by (simp add: l Qs_Suc)
  have nr: "noisy (Qs l) s (ct_rescale (qs (Suc l)) (eval cts a)) (smult (1 / qs (Suc l)) (ev ms a))
              (snd (estim Bm Be a) / qs (Suc l) + (1 + h) / 2)"
    by (rule noisy_rescale[OF q_pos s_ok IH(1) n])
  have dm: "degree (smult (1 / qs (Suc l)) (ev ms a)) < N" by (rule degree_lt_smult[OF IH(3)])
  have nr': "noisy (Qs l) s (ct_rescale (qs (Suc l)) (eval cts a)) (pround (smult (1 / qs (Suc l)) (ev ms a)))
              (snd (estim Bm Be a) / qs (Suc l) + (1 + h) / 2 + 1 / 2)"
    by (rule noisy_round_msg[OF nr dm])
  have m: "ninf (smult (1 / qs (Suc l)) (ev ms a)) \<le> fst (estim Bm Be a) / qs (Suc l)"
    using IH(4) q_pos[of "Suc l"] by (simp add: ninf_smult divide_right_mono)
  have m': "ninf (pround (smult (1 / qs (Suc l)) (ev ms a))) \<le> fst (estim Bm Be a) / qs (Suc l) + 1 / 2"
  proof -
    let ?x = "smult (1 / qs (Suc l)) (ev ms a)"
    have "pround ?x = ?x - (?x - pround ?x)" by simp
    then have "ninf (pround ?x) \<le> ninf ?x + ninf (?x - pround ?x)" by (metis ninf_diff)
    then show ?thesis using m residue_ninf[of ?x] by linarith
  qed
  show ?case
    using ct_ok_rescale[OF IH(1)] nr' m' degree_pround[OF dm]
    by (simp add: split_def Let_def l)
qed

text \<open>Decryption of the evaluated ciphertext: the ideal result up to \<open>Estim(C)\<close>, provided
  the bound does not wrap around the output modulus.\<close>

corollary estim_dec:
  assumes keys: keys_ok
    and inputs: "length cts = k" "length ms = k"
      "\<And>i. i < k \<Longrightarrow> ct_ok (cts ! i) \<and> noisy (Qs top) s (cts ! i) (ms ! i) Be
                       \<and> degree (ms ! i) < N \<and> ninf (ms ! i) \<le> Bm"
    and c: "wf k c"
    and small: "fst (estim Bm Be c) + snd (estim Bm Be c) < Qs (lvl c) / 2"
  shows "ninf (dec (Qs (lvl c)) s (eval cts c) - ev ms c) \<le> snd (estim Bm Be c)"
proof -
  have r: "noisy (Qs (lvl c)) s (eval cts c) (ev ms c) (snd (estim Bm Be c))"
    "degree (ev ms c) < N" "ninf (ev ms c) \<le> fst (estim Bm Be c)"
    using estim_correct[OF keys inputs c] by auto
  show ?thesis
    by (rule dec_correct(2)[OF Qs_pos r(1,2)]) (use r(3) small in linarith)
qed

end

end
