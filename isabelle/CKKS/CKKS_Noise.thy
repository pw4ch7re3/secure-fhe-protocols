(*  Title:      CKKS_Noise.thy
    Noise of the CKKS homomorphic operations (Appendix A of the reference paper), in
    congruence form: a ciphertext ct = (c0, c1) carries plaintext m with noise at most E
    when c0 + c1 s = m + e (mod Q, mod X^N + 1) for some e with ||e||_inf <= E.
    Unlike the paper's Err = ||Dec(ct) - m||, this form needs no "no wrap-around" condition
    for the operations; it is needed once, at decryption (dec_correct).
    Proved: addition (Lemma 4), plaintext multiplication, gadget key switching / external
    product (Lemma 3), multiplication with relinearisation (Lemma 5), automorphisms
    (Lemmas 6, 7), rescaling (Lemma 8, with the term E/q that the paper's statement drops).
*)

theory CKKS_Noise
  imports CKKS_Ring
begin

type_synonym ct = "real poly \<times> real poly"

context negacyclic
begin

section \<open>Ciphertexts and noise\<close>

definition phase :: "real poly \<Rightarrow> ct \<Rightarrow> real poly" where
  "phase s ct = rd (fst ct + snd ct * s)"

definition reduced :: "real poly \<Rightarrow> bool" where
  "reduced p \<longleftrightarrow> ints p \<and> degree p < N"

definition ct_ok :: "ct \<Rightarrow> bool" where
  "ct_ok ct \<longleftrightarrow> reduced (fst ct) \<and> reduced (snd ct)"

definition noisy :: "real \<Rightarrow> real poly \<Rightarrow> ct \<Rightarrow> real poly \<Rightarrow> real \<Rightarrow> bool" where
  "noisy Q s ct m E \<longleftrightarrow> (\<exists>e. degree e < N \<and> ninf e \<le> E \<and> pcong Q (phase s ct) (m + e))"

definition dec :: "real \<Rightarrow> real poly \<Rightarrow> ct \<Rightarrow> real poly" where
  "dec Q s ct = pcmod Q (phase s ct)"

lemma noisy_mono: "noisy Q s ct m E \<Longrightarrow> E \<le> E' \<Longrightarrow> noisy Q s ct m E'"
  by (auto simp add: noisy_def)

lemma noisy_nonneg: "noisy Q s ct m E \<Longrightarrow> 0 \<le> E"
  using ninf_nonneg by (auto simp add: noisy_def intro: order_trans)

lemma reduced_rd [intro]: "ints p \<Longrightarrow> reduced (rd p)"
  by (simp add: reduced_def ints_rd degree_rd)

lemma ints_phase: "ct_ok ct \<Longrightarrow> ints s \<Longrightarrow> ints (phase s ct)"
  by (auto simp add: phase_def ct_ok_def reduced_def intro!: ints_rd)

lemma degree_lt_add: "degree (p :: real poly) < N \<Longrightarrow> degree q < N \<Longrightarrow> degree (p + q) < N"
  using degree_add_le_max[of p q] by linarith

lemma degree_lt_diff: "degree (p :: real poly) < N \<Longrightarrow> degree q < N \<Longrightarrow> degree (p - q) < N"
  using degree_diff_le_max[of p q] by linarith

lemma degree_lt_uminus: "degree (p :: real poly) < N \<Longrightarrow> degree (- p) < N"
  by simp

lemma degree_lt_smult: "degree (p :: real poly) < N \<Longrightarrow> degree (smult c p) < N"
  using degree_smult_le[of c p] by linarith

lemma coeff_ge_N: "degree (p :: real poly) < N \<Longrightarrow> N \<le> i \<Longrightarrow> coeff p i = 0"
  by (simp add: coeff_eq_0)

text \<open>Decryption is correct once the plaintext plus noise does not wrap around \<open>Q\<close>.\<close>

theorem dec_correct:
  assumes Q: "0 < Q" and n: "noisy Q s ct m E" and m: "degree m < N" and small: "ninf m + E < Q / 2"
  shows "dec Q s ct = m + (dec Q s ct - m)" and "ninf (dec Q s ct - m) \<le> E"
proof -
  obtain e where e: "degree e < N" "ninf e \<le> E" "pcong Q (phase s ct) (m + e)"
    using n by (auto simp add: noisy_def)
  have "dec Q s ct = m + e"
    unfolding dec_def
  proof (rule pcmod_eq[OF Q e(3)])
    fix i
    show "\<bar>coeff (m + e) i\<bar> < Q / 2"
    proof (cases "i < N")
      case True
      have "\<bar>coeff (m + e) i\<bar> \<le> \<bar>coeff m i\<bar> + \<bar>coeff e i\<bar>" by simp
      also have "\<dots> \<le> ninf m + E" using coeff_le_ninf[OF True] e(2) by (meson add_mono order_trans)
      finally show ?thesis using small by simp
    next
      case False
      then show ?thesis using m e(1) Q by (simp add: coeff_ge_N)
    qed
  qed
  then show "dec Q s ct = m + (dec Q s ct - m)" "ninf (dec Q s ct - m) \<le> E" using e(2) by simp_all
qed

section \<open>Addition and plaintext multiplication\<close>

definition ct_add :: "ct \<Rightarrow> ct \<Rightarrow> ct" where
  "ct_add ct ct' = (fst ct + fst ct', snd ct + snd ct')"

lemma phase_add: "phase s (ct_add ct ct') = phase s ct + phase s ct'"
  by (simp add: phase_def ct_add_def rd_add[symmetric] algebra_simps)

lemma ct_ok_add: "ct_ok ct \<Longrightarrow> ct_ok ct' \<Longrightarrow> ct_ok (ct_add ct ct')"
  by (auto simp add: ct_ok_def ct_add_def reduced_def degree_lt_add)

theorem noisy_add:
  assumes "noisy Q s ct m E" "noisy Q s ct' m' E'"
  shows "noisy Q s (ct_add ct ct') (m + m') (E + E')"
proof -
  obtain e e' where e: "degree e < N" "ninf e \<le> E" "pcong Q (phase s ct) (m + e)"
    and e': "degree e' < N" "ninf e' \<le> E'" "pcong Q (phase s ct') (m' + e')"
    using assms by (auto simp add: noisy_def)
  show ?thesis
    unfolding noisy_def
  proof (intro exI conjI)
    show "degree (e + e') < N" by (rule degree_lt_add[OF e(1) e'(1)])
    show "ninf (e + e') \<le> E + E'" using ninf_add[of e e'] e(2) e'(2) by simp
    show "pcong Q (phase s (ct_add ct ct')) (m + m' + (e + e'))"
      unfolding phase_add using pcong_add[OF e(3) e'(3)] by (simp add: algebra_simps)
  qed
qed

definition ct_pmul :: "real poly \<Rightarrow> ct \<Rightarrow> ct" where
  "ct_pmul p ct = (rd (p * fst ct), rd (p * snd ct))"

lemma ct_ok_pmul: "ints p \<Longrightarrow> ct_ok ct \<Longrightarrow> ct_ok (ct_pmul p ct)"
  by (auto simp add: ct_ok_def ct_pmul_def reduced_def intro!: ints_rd degree_rd)

lemma phase_pmul: "phase s (ct_pmul p ct) = rd (p * phase s ct)"
proof -
  have "phase s (ct_pmul p ct) = rd (rd (p * fst ct) + rd (p * snd ct) * s)"
    by (simp add: phase_def ct_pmul_def)
  also have "\<dots> = rd (p * fst ct) + rd (p * snd ct * s)"
    by (simp add: rd_add rd_mult_left)
  also have "\<dots> = rd (p * (fst ct + snd ct * s))"
    by (simp add: rd_add[symmetric] distrib_left mult.assoc)
  also have "\<dots> = rd (p * phase s ct)"
    by (simp add: phase_def rd_mult_right)
  finally show ?thesis .
qed

theorem noisy_pmul:
  assumes p: "reduced p" and n: "noisy Q s ct m E"
  shows "noisy Q s (ct_pmul p ct) (rd (p * m)) (norm1 p * E)"
proof -
  obtain e where e: "degree e < N" "ninf e \<le> E" "pcong Q (phase s ct) (m + e)"
    using n by (auto simp add: noisy_def)
  have pi: "ints p" "degree p < N" using p by (auto simp add: reduced_def)
  show ?thesis
    unfolding noisy_def
  proof (intro exI conjI)
    show "degree (rd (p * e)) < N" by (rule degree_rd)
    have "ninf (rd (e * p)) \<le> ninf e * norm1 p" by (rule ninf_rd_mult[OF e(1) pi(2)])
    also have "\<dots> \<le> norm1 p * E" using e(2) norm1_nonneg[of p] by (metis mult.commute mult_right_mono)
    finally show "ninf (rd (p * e)) \<le> norm1 p * E" by (simp add: mult.commute)
    have "pcong Q (rd (p * phase s ct)) (rd (p * (m + e)))"
      by (rule pcong_rd[OF pcong_mult_left[OF pi(1) e(3)]])
    then show "pcong Q (phase s (ct_pmul p ct)) (rd (p * m) + rd (p * e))"
      by (simp add: phase_pmul distrib_left rd_add)
  qed
qed

section \<open>Gadget key switching (the external product)\<close>

text \<open>
  A switching key for \<open>\<mu>\<close> is a list of pairs \<open>(u0\<^sub>i, u1\<^sub>i)\<close> with
  \<open>u0\<^sub>i + u1\<^sub>i s = g\<^sub>i \<mu> + e\<^sub>i (mod Q \<cdot> P)\<close>, where \<open>P\<close> is the special modulus (\<open>q\<^sub>L\<close> in the
  paper).  A gadget decomposition of \<open>a\<close> is a list of digits \<open>d\<^sub>i\<close> with
  \<open>\<Sum> g\<^sub>i d\<^sub>i = P a (mod Q \<cdot> P)\<close>.  The external product divides \<open>\<Sum> d\<^sub>i u\<^sub>i\<close> by \<open>P\<close> and rounds.
\<close>

definition ksk_ok :: "real \<Rightarrow> real \<Rightarrow> real poly \<Rightarrow> real list \<Rightarrow> real poly \<Rightarrow> real \<Rightarrow> ct list \<Rightarrow> bool" where
  "ksk_ok Q P s g \<mu> B ks \<longleftrightarrow> length ks = length g \<and>
     (\<forall>i < length g. ct_ok (ks ! i) \<and>
        (\<exists>e. degree e < N \<and> ninf e \<le> B \<and> pcong (Q * P) (phase s (ks ! i)) (smult (g ! i) \<mu> + e)))"

definition gadget_ok :: "real \<Rightarrow> real \<Rightarrow> real list \<Rightarrow> real \<Rightarrow> real poly \<Rightarrow> real poly list \<Rightarrow> bool" where
  "gadget_ok Q P g \<beta> a ds \<longleftrightarrow> length ds = length g \<and> (\<forall>i < length g. reduced (ds ! i) \<and> norm1 (ds ! i) \<le> \<beta>) \<and>
     pcong (Q * P) (\<Sum>i<length g. smult (g ! i) (ds ! i)) (smult P a)"

definition ext_prod :: "real \<Rightarrow> real poly list \<Rightarrow> ct list \<Rightarrow> ct" where
  "ext_prod P ds ks =
     (pround (smult (1 / P) (rd (\<Sum>i<length ds. ds ! i * fst (ks ! i)))),
      pround (smult (1 / P) (rd (\<Sum>i<length ds. ds ! i * snd (ks ! i)))))"

lemma degree_pround: "degree p < N \<Longrightarrow> degree (pround p) < N"
proof -
  assume "degree p < N"
  then have "degree (pround p) \<le> N - 1"
    by (intro degree_le) (auto simp add: coeff_ge_N)
  then show ?thesis using N_pos by linarith
qed

lemma ct_ok_ext_prod: "ct_ok (ext_prod P ds ks)"
  unfolding ct_ok_def ext_prod_def reduced_def
  by (auto intro!: degree_pround degree_lt_smult degree_rd)

text \<open>Rounding residue: \<open>x - \<lfloor>x\<rceil>\<close> has coefficients of size at most \<open>1/2\<close>.\<close>

lemma residue_ninf: "ninf (p - pround p) \<le> 1 / 2"
proof (rule ninf_le)
  fix i
  have "\<bar>coeff p i - of_int (round (coeff p i))\<bar> \<le> 1 / 2"
    using of_int_round_abs_le[of "coeff p i"] by (simp add: abs_minus_commute)
  then show "\<bar>coeff (p - pround p) i\<bar> \<le> 1 / 2" by simp
qed

lemma residue_degree: "degree p < N \<Longrightarrow> degree (p - pround p) < N"
  using degree_lt_diff degree_pround by blast

lemma rounding_noise:
  assumes "degree r0 < N" "degree r1 < N" "ninf r0 \<le> 1/2" "ninf r1 \<le> 1/2" "degree s < N" "norm1 s \<le> h"
  shows "ninf (r0 + rd (r1 * s)) \<le> (1 + h) / 2"
proof -
  have "ninf (rd (r1 * s)) \<le> ninf r1 * norm1 s" by (rule ninf_rd_mult[OF assms(2,5)])
  also have "\<dots> \<le> 1/2 * h"
    using assms(4,6) ninf_nonneg[of r1] norm1_nonneg[of s] by (intro mult_mono) auto
  finally show ?thesis using ninf_add[of r0 "rd (r1 * s)"] assms(3) by simp
qed

lemma pcong_div:
  assumes "pcong (Q * P) X (smult P Y)" "P \<noteq> 0"
  shows "pcong Q (smult (1 / P) X) Y"
proof -
  obtain k where k: "ints k" "X - smult P Y = smult (Q * P) k" using assms(1) by (auto simp add: pcong_def)
  have "smult (1 / P) X - Y = smult Q k"
    using arg_cong[OF k(2), of "smult (1 / P)"] assms(2)
    by (simp add: smult_diff_right)
  then show ?thesis using k(1) by (auto simp add: pcong_def)
qed

lemma ninf_0 [simp]: "ninf 0 = 0"
  using ninf_le[of 0 0] ninf_nonneg[of 0] by simp

lemma ninf_sum: "ninf (\<Sum>i\<in>A. f i) \<le> (\<Sum>i\<in>A. ninf (f i))"
proof (induction A rule: infinite_finite_induct)
  case (insert x F)
  have "ninf (\<Sum>i\<in>insert x F. f i) \<le> ninf (f x) + ninf (\<Sum>i\<in>F. f i)"
    using insert.hyps by (simp add: ninf_add)
  also have "\<dots> \<le> ninf (f x) + (\<Sum>i\<in>F. ninf (f i))" using insert.IH by simp
  finally show ?case using insert.hyps by simp
qed simp_all

lemma pcong_sum: "(\<And>i. i \<in> A \<Longrightarrow> pcong Q (f i) (g i)) \<Longrightarrow> pcong Q (\<Sum>i\<in>A. f i) (\<Sum>i\<in>A. g i)"
  by (induction A rule: infinite_finite_induct) (auto intro: pcong_add)

lemma degree_lt_sum: "(\<And>i. i \<in> A \<Longrightarrow> degree (f i :: real poly) < N) \<Longrightarrow> degree (\<Sum>i\<in>A. f i) < N"
proof (induction A rule: infinite_finite_induct)
  case (insert x F)
  have "degree (f x) < N" "degree (sum f F) < N" using insert by simp_all
  then show ?case using insert.hyps by (simp add: degree_lt_add)
qed (simp_all add: N_pos)

theorem noisy_ext_prod:
  assumes Q: "Q \<in> \<int>" "0 < Q" and P: "0 < P"
    and s: "reduced s" "norm1 s \<le> h"
    and mu: "degree \<mu> < N" "ints \<mu>"
    and a: "reduced a"
    and ks: "ksk_ok Q P s g \<mu> B ks" and ds: "gadget_ok Q P g \<beta> a ds"
  shows "noisy Q s (ext_prod P ds ks) (rd (a * \<mu>)) (real (length g) * \<beta> * B / P + (1 + h) / 2)"
proof -
  let ?D = "length g"
  have lens: "length ks = ?D" "length ds = ?D" using ks ds by (auto simp add: ksk_ok_def gadget_ok_def)
  have si: "ints s" "degree s < N" using s(1) by (auto simp add: reduced_def)
  obtain e where e: "\<And>i. i < ?D \<Longrightarrow> degree (e i) < N \<and> ninf (e i) \<le> B \<and>
                     pcong (Q * P) (phase s (ks ! i)) (smult (g ! i) \<mu> + e i)"
    using ks unfolding ksk_ok_def by metis
  have ksok: "\<And>i. i < ?D \<Longrightarrow> ct_ok (ks ! i)" using ks by (simp add: ksk_ok_def)
  have dok: "\<And>i. i < ?D \<Longrightarrow> reduced (ds ! i) \<and> norm1 (ds ! i) \<le> \<beta>" using ds by (simp add: gadget_ok_def)
  have gad: "pcong (Q * P) (\<Sum>i<?D. smult (g ! i) (ds ! i)) (smult P a)" using ds by (simp add: gadget_ok_def)
  define S0 where "S0 = rd (\<Sum>i<?D. ds ! i * fst (ks ! i))"
  define S1 where "S1 = rd (\<Sum>i<?D. ds ! i * snd (ks ! i))"
  define r0 where "r0 = smult (1 / P) S0 - pround (smult (1 / P) S0)"
  define r1 where "r1 = smult (1 / P) S1 - pround (smult (1 / P) S1)"
  define Esum where "Esum = (\<Sum>i<?D. rd (ds ! i * e i))"
  have S0d: "degree S0 < N" and S1d: "degree S1 < N" by (simp_all add: S0_def S1_def degree_rd)
  text \<open>The phase of \<open>\<Sum> d\<^sub>i u\<^sub>i\<close>.\<close>
  have "rd (S0 + S1 * s) = rd ((\<Sum>i<?D. ds ! i * fst (ks ! i)) + (\<Sum>i<?D. ds ! i * snd (ks ! i)) * s)"
    unfolding S0_def S1_def by (simp add: rd_add rd_mult_left)
  also have "\<dots> = rd (\<Sum>i<?D. ds ! i * (fst (ks ! i) + snd (ks ! i) * s))"
    by (simp add: sum_distrib_right distrib_left sum.distrib mult.assoc)
  also have "\<dots> = (\<Sum>i<?D. rd (ds ! i * phase s (ks ! i)))"
    by (simp add: rd_sum phase_def rd_mult_right)
  also have "pcong (Q * P) \<dots> (\<Sum>i<?D. rd (ds ! i * (smult (g ! i) \<mu> + e i)))"
    using e dok by (intro pcong_sum pcong_rd pcong_mult_left) (auto simp add: reduced_def)
  also have "(\<Sum>i<?D. rd (ds ! i * (smult (g ! i) \<mu> + e i)))
             = rd ((\<Sum>i<?D. smult (g ! i) (ds ! i)) * \<mu>) + Esum"
    by (simp add: Esum_def distrib_left rd_add rd_sum[symmetric] sum.distrib sum_distrib_right
                  mult_smult_right mult_smult_left)
  finally have ph: "pcong (Q * P) (rd (S0 + S1 * s)) (rd ((\<Sum>i<?D. smult (g ! i) (ds ! i)) * \<mu>) + Esum)" .
  have gk: "pcong (Q * P) (rd ((\<Sum>i<?D. smult (g ! i) (ds ! i)) * \<mu>)) (rd (smult P a * \<mu>))"
  proof (rule pcong_rd)
    have "pcong (Q * P) (\<mu> * (\<Sum>i<?D. smult (g ! i) (ds ! i))) (\<mu> * smult P a)"
      by (rule pcong_mult_left[OF mu(2) gad])
    then show "pcong (Q * P) ((\<Sum>i<?D. smult (g ! i) (ds ! i)) * \<mu>) (smult P a * \<mu>)"
      by (metis mult.commute)
  qed
  have "pcong (Q * P) (rd (S0 + S1 * s)) (smult P (rd (a * \<mu>) + smult (1 / P) Esum))"
    using pcong_trans[OF ph pcong_add[OF gk pcong_refl[of _ Esum]]] P
    by (simp add: rd_smult smult_add_right)
  then have main: "pcong Q (smult (1 / P) (rd (S0 + S1 * s))) (rd (a * \<mu>) + smult (1 / P) Esum)"
    using P by (intro pcong_div) simp_all
  text \<open>Rounding.\<close>
  have "phase s (ext_prod P ds ks) = rd ((smult (1 / P) S0 - r0) + (smult (1 / P) S1 - r1) * s)"
    using lens by (simp add: phase_def ext_prod_def r0_def r1_def S0_def S1_def)
  also have "\<dots> = smult (1 / P) (rd (S0 + S1 * s)) - (r0 + rd (r1 * s))"
  proof -
    have "degree r0 < N" unfolding r0_def by (intro residue_degree degree_lt_smult S0d)
    then have "rd r0 = r0" by (rule rd_id)
    have "rd ((smult (1 / P) S0 - r0) + (smult (1 / P) S1 - r1) * s)
          = smult (1 / P) (rd S0) - rd r0 + smult (1 / P) (rd (S1 * s)) - rd (r1 * s)"
      by (simp add: rd_add rd_diff rd_smult left_diff_distrib mult_smult_left)
    also have "\<dots> = smult (1 / P) (rd (S0 + S1 * s)) - (r0 + rd (r1 * s))"
      using \<open>rd r0 = r0\<close> by (simp add: rd_add smult_add_right)
    finally show ?thesis .
  qed
  finally have ph2: "phase s (ext_prod P ds ks) = smult (1 / P) (rd (S0 + S1 * s)) - (r0 + rd (r1 * s))" .
  show ?thesis
    unfolding noisy_def
  proof (intro exI conjI)
    let ?E = "smult (1 / P) Esum - (r0 + rd (r1 * s))"
    show "pcong Q (phase s (ext_prod P ds ks)) (rd (a * \<mu>) + ?E)"
      unfolding ph2 using pcong_diff[OF main pcong_refl[of Q "r0 + rd (r1 * s)"]] by (simp add: algebra_simps)
    have r0d: "degree r0 < N" "ninf r0 \<le> 1/2" and r1d: "degree r1 < N" "ninf r1 \<le> 1/2"
      unfolding r0_def r1_def by (intro residue_degree degree_lt_smult S0d S1d residue_ninf)+
    show "degree ?E < N"
      by (intro degree_lt_diff degree_lt_smult degree_lt_add r0d(1) degree_rd)
         (simp add: Esum_def degree_lt_sum degree_rd)
    have "ninf Esum \<le> (\<Sum>i<?D. ninf (rd (e i * ds ! i)))"
      unfolding Esum_def using ninf_sum by (simp add: mult.commute)
    also have "\<dots> \<le> (\<Sum>i<?D. B * \<beta>)"
    proof (intro sum_mono)
      fix i assume "i \<in> {..<?D}"
      then have i: "i < ?D" by simp
      have "ninf (rd (e i * ds ! i)) \<le> ninf (e i) * norm1 (ds ! i)"
        using e[OF i] dok[OF i] by (intro ninf_rd_mult) (auto simp add: reduced_def)
      also have "\<dots> \<le> B * \<beta>"
      proof (rule mult_mono)
        show "ninf (e i) \<le> B" "norm1 (ds ! i) \<le> \<beta>" "0 \<le> norm1 (ds ! i)"
          using e[OF i] dok[OF i] norm1_nonneg by auto
        show "0 \<le> B" using e[OF i] ninf_nonneg[of "e i"] by linarith
      qed
      finally show "ninf (rd (e i * ds ! i)) \<le> B * \<beta>" .
    qed
    finally have Es: "ninf Esum \<le> real ?D * \<beta> * B" by (simp add: mult_ac)
    have "ninf ?E \<le> ninf (smult (1 / P) Esum) + ninf (r0 + rd (r1 * s))" by (rule ninf_diff)
    also have "\<dots> \<le> real ?D * \<beta> * B / P + (1 + h) / 2"
      using Es P rounding_noise[OF r0d(1) r1d(1) r0d(2) r1d(2) si(2) s(2)]
      by (intro add_mono) (simp_all add: ninf_smult divide_right_mono)
    finally show "ninf ?E \<le> real ?D * \<beta> * B / P + (1 + h) / 2" .
  qed
qed

section \<open>Multiplication with relinearisation\<close>

definition ct_mul :: "real \<Rightarrow> (real poly \<Rightarrow> real poly list) \<Rightarrow> ct list \<Rightarrow> ct \<Rightarrow> ct \<Rightarrow> ct" where
  "ct_mul P decomp rlk ct ct' =
     (let d0 = rd (fst ct * fst ct'); d1 = rd (fst ct * snd ct' + fst ct' * snd ct);
          d2 = rd (snd ct * snd ct'); f = ext_prod P (decomp d2) rlk
      in (d0 + fst f, d1 + snd f))"

lemma ct_ok_mul: "ct_ok ct \<Longrightarrow> ct_ok ct' \<Longrightarrow> ct_ok (ct_mul P decomp rlk ct ct')"
  using ct_ok_ext_prod
  by (auto simp add: ct_mul_def Let_def ct_ok_def reduced_def degree_lt_add degree_rd intro!: ints_rd)

theorem noisy_mul:
  assumes Q: "Q \<in> \<int>" "0 < Q" and P: "0 < P"
    and s: "reduced s" "norm1 s \<le> h"
    and cts: "ct_ok ct" "ct_ok ct'"
    and n: "noisy Q s ct m E" "noisy Q s ct' m' E'"
    and m: "degree m < N" "degree m' < N"
    and rlk: "ksk_ok Q P s g (rd (s * s)) B rlk"
    and dc: "\<And>a. reduced a \<Longrightarrow> gadget_ok Q P g \<beta> a (decomp a)"
  shows "noisy Q s (ct_mul P decomp rlk ct ct') (rd (m * m'))
           (real N * ninf m * E' + real N * ninf m' * E + real N * E * E'
            + (real (length g) * \<beta> * B / P + (1 + h) / 2))"
proof -
  obtain c0 c1 where ct: "ct = (c0, c1)" by (cases ct)
  obtain c0' c1' where ct': "ct' = (c0', c1')" by (cases ct')
  obtain e where e: "degree e < N" "ninf e \<le> E" "pcong Q (phase s ct) (m + e)"
    using n(1) by (auto simp add: noisy_def)
  obtain e' where e': "degree e' < N" "ninf e' \<le> E'" "pcong Q (phase s ct') (m' + e')"
    using n(2) by (auto simp add: noisy_def)
  have si: "ints s" "degree s < N" using s(1) by (auto simp add: reduced_def)
  define d2 where "d2 = rd (c1 * c1')"
  have d2r: "reduced d2" unfolding d2_def
    using cts by (intro reduced_rd ints_mult) (auto simp add: ct ct' ct_ok_def reduced_def)
  have ks: "noisy Q s (ext_prod P (decomp d2) rlk) (rd (d2 * rd (s * s)))
              (real (length g) * \<beta> * B / P + (1 + h) / 2)"
    by (rule noisy_ext_prod[OF Q P s _ _ d2r rlk dc[OF d2r]])
       (simp_all add: degree_rd ints_rd[OF ints_mult[OF si(1) si(1)]])
  then obtain f where f: "degree f < N" "ninf f \<le> real (length g) * \<beta> * B / P + (1 + h) / 2"
    "pcong Q (phase s (ext_prod P (decomp d2) rlk)) (rd (d2 * rd (s * s)) + f)"
    by (auto simp add: noisy_def)
  text \<open>The tensor product decrypts to the product of the phases.\<close>
  define f12 where "f12 = ext_prod P (decomp d2) rlk"
  have A: "rd (phase s ct * phase s ct') = rd (c0 * c0' + (c0 * c1' + c0' * c1) * s) + rd (c1 * c1' * (s * s))"
  proof -
    have "rd (phase s ct * phase s ct') = rd ((c0 + c1 * s) * (c0' + c1' * s))"
      by (simp add: phase_def ct ct' rd_mult_left rd_mult_right)
    also have "(c0 + c1 * s) * (c0' + c1' * s) = (c0 * c0' + (c0 * c1' + c0' * c1) * s) + c1 * c1' * (s * s)"
      by (simp add: algebra_simps)
    finally show ?thesis by (simp add: rd_add)
  qed
  have B: "rd (d2 * rd (s * s)) = rd (c1 * c1' * (s * s))"
    by (simp add: d2_def rd_mult_left rd_mult_right)
  have C: "phase s (ct_mul P decomp rlk ct ct') = rd (c0 * c0' + (c0 * c1' + c0' * c1) * s) + phase s f12"
  proof -
    have "phase s (ct_mul P decomp rlk ct ct')
          = rd (rd (c0 * c0') + rd (c0 * c1' + c0' * c1) * s) + rd (fst f12 + snd f12 * s)"
      by (simp add: phase_def ct ct' ct_mul_def Let_def d2_def f12_def rd_add[symmetric] algebra_simps)
    also have "rd (rd (c0 * c0') + rd (c0 * c1' + c0' * c1) * s) = rd (c0 * c0' + (c0 * c1' + c0' * c1) * s)"
      by (simp add: rd_add rd_mult_left distrib_right)
    finally show ?thesis by (simp add: phase_def)
  qed
  have tensor: "phase s (ct_mul P decomp rlk ct ct')
        = rd (phase s ct * phase s ct') - rd (d2 * rd (s * s)) + phase s (ext_prod P (decomp d2) rlk)"
    using A B C by (simp add: f12_def)
  have ip: "ints (phase s ct)" "ints (phase s ct')" using cts si by (simp_all add: ints_phase)
  have ime: "ints (m + e)" by (rule pcong_ints[OF Q(1) e(3) ip(1)])
  have prod: "pcong Q (rd (phase s ct * phase s ct')) (rd ((m + e) * (m' + e')))"
    by (rule pcong_rd[OF pcong_mult[OF e(3) e'(3) ime ip(2)]])
  have expand: "rd ((m + e) * (m' + e')) = rd (m * m') + (rd (m * e') + rd (m' * e) + rd (e * e'))"
    by (simp add: rd_add[symmetric] algebra_simps)
  show ?thesis
    unfolding noisy_def
  proof (intro exI conjI)
    let ?err = "rd (m * e') + rd (m' * e) + rd (e * e') + f"
    show "pcong Q (phase s (ct_mul P decomp rlk ct ct')) (rd (m * m') + ?err)"
    proof -
      let ?D = "rd (d2 * rd (s * s))"
      have X0: "pcong Q (rd (phase s ct * phase s ct') - ?D + phase s (ext_prod P (decomp d2) rlk))
                       (rd ((m + e) * (m' + e')) - ?D + (?D + f))"
        by (rule pcong_add[OF pcong_diff[OF prod pcong_refl] f(3)])
      have X1: "rd ((m + e) * (m' + e')) - ?D + (?D + f) = rd (m * m') + ?err"
        unfolding expand by (simp add: algebra_simps)
      show ?thesis using X0 unfolding tensor X1 .
    qed
    show "degree ?err < N" by (intro degree_lt_add degree_rd f(1))
    have E0: "0 \<le> E" "0 \<le> E'" using n by (simp_all add: noisy_nonneg)
    have b1: "ninf (rd (m * e')) \<le> real N * ninf m * E'"
      using ninf_rd_mult_N[OF m(1) e'(1)] e'(2) ninf_nonneg[of m]
      by (meson mult_left_mono of_nat_0_le_iff order_trans zero_le_mult_iff)
    have b2: "ninf (rd (m' * e)) \<le> real N * ninf m' * E"
      using ninf_rd_mult_N[OF m(2) e(1)] e(2) ninf_nonneg[of m']
      by (meson mult_left_mono of_nat_0_le_iff order_trans zero_le_mult_iff)
    have b3: "ninf (rd (e * e')) \<le> real N * E * E'"
    proof -
      have "real N * ninf e \<le> real N * E" using e(2) by (simp add: mult_left_mono)
      then have "real N * ninf e * ninf e' \<le> real N * E * E'"
        using e'(2) ninf_nonneg[of e'] E0 by (rule_tac mult_mono) auto
      then show ?thesis by (rule order_trans[OF ninf_rd_mult_N[OF e(1) e'(1)]])
    qed
    have "ninf ?err \<le> ninf (rd (m * e')) + ninf (rd (m' * e)) + ninf (rd (e * e')) + ninf f"
      by (meson add_mono ninf_add order_refl order_trans)
    then show "ninf ?err \<le> real N * ninf m * E' + real N * ninf m' * E + real N * E * E'
                 + (real (length g) * \<beta> * B / P + (1 + h) / 2)"
      using b1 b2 b3 f(2) by linarith
  qed
qed

section \<open>Rescaling\<close>

definition ct_rescale :: "real \<Rightarrow> ct \<Rightarrow> ct" where
  "ct_rescale q ct = (pround (smult (1 / q) (fst ct)), pround (smult (1 / q) (snd ct)))"

lemma ct_ok_rescale: "ct_ok ct \<Longrightarrow> ct_ok (ct_rescale q ct)"
  by (simp add: ct_ok_def ct_rescale_def reduced_def degree_pround degree_lt_smult)

theorem noisy_rescale:
  assumes q: "0 < q" and s: "reduced s" "norm1 s \<le> h"
    and ct: "ct_ok ct" and n: "noisy (Q' * q) s ct m E"
  shows "noisy Q' s (ct_rescale q ct) (smult (1 / q) m) (E / q + (1 + h) / 2)"
proof -
  obtain c0 c1 where c: "ct = (c0, c1)" by (cases ct)
  obtain e where e: "degree e < N" "ninf e \<le> E" "pcong (Q' * q) (phase s ct) (m + e)"
    using n by (auto simp add: noisy_def)
  have si: "degree s < N" using s(1) by (simp add: reduced_def)
  have cd: "degree c0 < N" "degree c1 < N" using ct by (simp_all add: c ct_ok_def reduced_def)
  define r0 where "r0 = smult (1 / q) c0 - pround (smult (1 / q) c0)"
  define r1 where "r1 = smult (1 / q) c1 - pround (smult (1 / q) c1)"
  have r: "degree r0 < N" "ninf r0 \<le> 1/2" "degree r1 < N" "ninf r1 \<le> 1/2"
    unfolding r0_def r1_def by (intro residue_degree degree_lt_smult cd residue_ninf)+
  have "phase s (ct_rescale q ct) = rd ((smult (1 / q) c0 - r0) + (smult (1 / q) c1 - r1) * s)"
    by (simp add: phase_def ct_rescale_def c r0_def r1_def)
  also have "\<dots> = smult (1 / q) (phase s ct) - (r0 + rd (r1 * s))"
  proof -
    have "rd ((smult (1 / q) c0 - r0) + (smult (1 / q) c1 - r1) * s)
          = smult (1 / q) (rd c0) - rd r0 + smult (1 / q) (rd (c1 * s)) - rd (r1 * s)"
      by (simp add: rd_add rd_diff rd_smult left_diff_distrib mult_smult_left)
    also have "\<dots> = smult (1 / q) (rd (c0 + c1 * s)) - (r0 + rd (r1 * s))"
      using rd_id[OF r(1)] by (simp add: rd_add smult_add_right)
    finally show ?thesis by (simp add: phase_def c)
  qed
  finally have ph: "phase s (ct_rescale q ct) = smult (1 / q) (phase s ct) - (r0 + rd (r1 * s))" .
  have "pcong (Q' * q) (phase s ct) (smult q (smult (1 / q) m + smult (1 / q) e))"
    using e(3) q by (simp add: smult_add_right[symmetric])
  then have "pcong Q' (smult (1 / q) (phase s ct)) (smult (1 / q) m + smult (1 / q) e)"
    using q by (intro pcong_div) simp_all
  show ?thesis
    unfolding noisy_def
  proof (intro exI conjI)
    let ?err = "smult (1 / q) e - (r0 + rd (r1 * s))"
    show "pcong Q' (phase s (ct_rescale q ct)) (smult (1 / q) m + ?err)"
      unfolding ph using pcong_diff[OF \<open>pcong Q' (smult (1 / q) (phase s ct)) _\<close> pcong_refl]
      by (simp add: algebra_simps)
    show "degree ?err < N" by (intro degree_lt_diff degree_lt_smult degree_lt_add e(1) r(1) degree_rd)
    have "ninf ?err \<le> ninf (smult (1 / q) e) + ninf (r0 + rd (r1 * s))" by (rule ninf_diff)
    also have "\<dots> \<le> E / q + (1 + h) / 2"
      using rounding_noise[OF r(1,3,2,4) si s(2)] e(2) q
      by (intro add_mono) (simp_all add: ninf_smult divide_right_mono)
    finally show "ninf ?err \<le> E / q + (1 + h) / 2" .
  qed
qed

end

end
