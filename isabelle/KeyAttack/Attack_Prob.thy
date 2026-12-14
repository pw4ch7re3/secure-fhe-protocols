(*
  Probability lemmas used by the key attack: support-wise monotonicity, lists of
  independent samples, and a tail bound for the discrete Gaussian.

  This theory depends only on FHE_Base, so the attack theorems do not rest on the
  Laplace development of the DPHE session.
*)
theory Attack_Prob
  imports FHE_Base.Prob_Distance FHE_Base.Discrete_Gaussian
begin

section \<open>Events and lists of samples\<close>

lemma prob_mono_support:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> x \<in> A \<Longrightarrow> x \<in> B"
  shows "prob p A \<le> prob p B"
  by (rule measure_spmf.finite_measure_mono_AE) (simp_all add: AE_measure_spmf_iff assms)

lemma prob_zero_support:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> x \<notin> A"
  shows "prob p A = 0"
proof -
  have "set_spmf p \<inter> A = {}" using assms by auto
  then show ?thesis by (simp only: measure_spmf_zero_iff)
qed

lemma prob_pair_union_le:
  "prob (pair_spmf p q) ((A \<times> UNIV) \<union> (UNIV \<times> B)) \<le> prob p A + prob q B"
proof -
  have "prob (pair_spmf p q) ((A \<times> UNIV) \<union> (UNIV \<times> B))
        \<le> prob (pair_spmf p q) (A \<times> UNIV) + prob (pair_spmf p q) (UNIV \<times> B)"
    by (rule measure_Un_le) simp_all
  also have "\<dots> = prob p A * weight_spmf q + weight_spmf p * prob q B"
    by (simp only: measure_pair_spmf_times weight_spmf_def)
  finally have 1: "prob (pair_spmf p q) ((A \<times> UNIV) \<union> (UNIV \<times> B))
                   \<le> prob p A * weight_spmf q + weight_spmf p * prob q B" .
  have 2: "prob p A * weight_spmf q \<le> prob p A * 1"
    by (rule mult_left_mono) (simp_all add: weight_spmf_le_1)
  have 3: "weight_spmf p * prob q B \<le> 1 * prob q B"
    by (rule mult_right_mono) (simp_all add: weight_spmf_le_1)
  from 1 2 3 show ?thesis by simp
qed

lemma lossless_pair_spmfI:
  "lossless_spmf p \<Longrightarrow> lossless_spmf q \<Longrightarrow> lossless_spmf (pair_spmf p q)"
  by (simp add: pair_spmf_alt_def)

lemma length_set_sequence_spmf: "ys \<in> set_spmf (sequence_spmf ps) \<Longrightarrow> length ys = length ps"
  by (induction ps arbitrary: ys) auto

lemma lossless_sequence_spmf [simp]:
  "(\<And>p. p \<in> set ps \<Longrightarrow> lossless_spmf p) \<Longrightarrow> lossless_spmf (sequence_spmf ps)"
  by (induction ps) simp_all

lemma sequence_spmf_Cons_pair:
  "sequence_spmf (p # ps) = map_spmf (\<lambda>(x, xs). x # xs) (pair_spmf p (sequence_spmf ps))"
  by (simp add: pair_spmf_alt_def map_bind_spmf o_def)

lemma prob_sequence_spmf_exists_le:
  "prob (sequence_spmf ps) {ys. \<exists>y\<in>set ys. P y} \<le> (\<Sum>p\<leftarrow>ps. prob p {y. P y})"
proof (induction ps)
  case Nil
  have "prob (return_spmf ([] :: 'a list)) {ys. \<exists>y\<in>set ys. P y} = 0"
    by (rule prob_zero_support) simp
  then show ?case by simp
next
  case (Cons p ps)
  let ?E = "{ys. \<exists>y\<in>set ys. P y}"
  have pre: "(\<lambda>(x, xs). x # xs) -` ?E = ({y. P y} \<times> UNIV) \<union> (UNIV \<times> ?E)" by auto
  have "prob (sequence_spmf (p # ps)) ?E
        = prob (pair_spmf p (sequence_spmf ps)) ((\<lambda>(x, xs). x # xs) -` ?E)"
    by (simp only: sequence_spmf_Cons_pair measure_map_spmf)
  also have "\<dots> = prob (pair_spmf p (sequence_spmf ps)) (({y. P y} \<times> UNIV) \<union> (UNIV \<times> ?E))"
    by (simp only: pre)
  also have "\<dots> \<le> prob p {y. P y} + prob (sequence_spmf ps) ?E"
    by (rule prob_pair_union_le)
  finally show ?case using Cons.IH by simp
qed

section \<open>A tail bound for the discrete Gaussian\<close>

lemma spmf_discrete_gaussian_le_rho:
  assumes s: "0 < s"
  shows "spmf (discrete_gaussian s) k \<le> rho s k"
proof -
  have "rho s k / gauss_norm s \<le> rho s k / 1"
    by (rule divide_left_mono)
       (use gauss_norm_ge_1[OF s] gauss_norm_pos[OF s] rho_nonneg[of s k] in simp_all)
  then show ?thesis by (simp add: spmf_discrete_gaussian[OF s])
qed

lemma rho_le_geometric:
  assumes s: "0 < s" and T: "0 \<le> T" and k: "T \<le> \<bar>k\<bar>"
  shows "rho s k \<le> exp (- pi * real_of_int T / s\<^sup>2) ^ nat \<bar>k\<bar>"
proof -
  define a where "a = real_of_int \<bar>k\<bar>"
  define t where "t = real_of_int T"
  have t0: "0 \<le> t" unfolding t_def using T by simp
  have a0: "0 \<le> a" unfolding a_def by simp
  have ta: "t \<le> a" unfolding t_def a_def using k by (simp only: of_int_le_iff)
  have sq: "(real_of_int k)\<^sup>2 = a * a"
    unfolding a_def by (simp add: power2_eq_square)
  have na: "real (nat \<bar>k\<bar>) = a" unfolding a_def by simp
  have m: "t * a \<le> a * a" by (rule mult_right_mono[OF ta a0])
  have "pi * (t * a) / s\<^sup>2 \<le> pi * (a * a) / s\<^sup>2"
    by (intro divide_right_mono mult_left_mono m) simp_all
  then have le: "- (pi * (a * a) / s\<^sup>2) \<le> - (pi * (t * a) / s\<^sup>2)" by simp
  have ex: "real (nat \<bar>k\<bar>) * (- pi * t / s\<^sup>2) = - (pi * (t * a) / s\<^sup>2)"
    unfolding na by (simp add: algebra_simps)
  have "rho s k = exp (- (pi * (a * a) / s\<^sup>2))"
    by (simp add: rho_def sq)
  also have "\<dots> \<le> exp (- (pi * (t * a) / s\<^sup>2))"
    using le by simp
  also have "\<dots> = exp (real (nat \<bar>k\<bar>) * (- pi * t / s\<^sup>2))"
    by (simp only: ex)
  also have "\<dots> = exp (- pi * t / s\<^sup>2) ^ nat \<bar>k\<bar>"
    by (rule exp_of_nat_mult)
  finally show ?thesis unfolding t_def .
qed

lemma gaussian_tail_one_side:
  assumes s: "0 < s" and T: "1 \<le> T"
  defines "r \<equiv> exp (- pi * real_of_int T / s\<^sup>2)"
  shows "prob (discrete_gaussian s) {T..} \<le> r ^ nat T / (1 - r)"
proof -
  let ?p = "discrete_gaussian s"
  have r0: "0 \<le> r" by (simp add: r_def)
  have "0 < pi * real_of_int T / s\<^sup>2"
    using s T by (intro divide_pos_pos mult_pos_pos) simp_all
  then have "- pi * real_of_int T / s\<^sup>2 < 0" by simp
  then have r1: "r < 1" unfolding r_def by (simp only: exp_less_one_iff)
  have nr: "norm r < 1" using r0 r1 by simp
  have bij: "bij_betw (\<lambda>n. T + int n) UNIV {T..}"
    by (rule bij_betwI[where g = "\<lambda>k. nat (k - T)"]) auto
  have bijeq: "(\<integral>\<^sup>+ n. ennreal (spmf ?p (T + int n)) \<partial>count_space UNIV)
               = (\<integral>\<^sup>+ k. ennreal (spmf ?p k) \<partial>count_space {T..})"
    by (rule nn_integral_bij_count_space[OF bij])
  have sm: "summable (\<lambda>n. r ^ nat T * r ^ n)"
    by (rule summable_mult) (rule summable_geometric[OF nr])
  have nn: "0 \<le> r ^ nat T / (1 - r)" using r0 r1 by simp
  have "ennreal (prob ?p {T..}) = emeasure (measure_spmf ?p) {T..}"
    by (simp only: measure_spmf.emeasure_eq_measure)
  also have "\<dots> = (\<integral>\<^sup>+ k. ennreal (spmf ?p k) \<partial>count_space {T..})"
    by (simp only: nn_integral_spmf)
  also have "\<dots> = (\<integral>\<^sup>+ n. ennreal (spmf ?p (T + int n)) \<partial>count_space UNIV)"
    by (simp only: bijeq)
  also have "\<dots> \<le> (\<integral>\<^sup>+ n. ennreal (r ^ nat T * r ^ n) \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix n :: nat
    have e: "nat \<bar>T + int n\<bar> = nat T + n" using T by arith
    have "spmf ?p (T + int n) \<le> rho s (T + int n)"
      by (rule spmf_discrete_gaussian_le_rho[OF s])
    also have "\<dots> \<le> exp (- pi * real_of_int T / s\<^sup>2) ^ nat \<bar>T + int n\<bar>"
      by (rule rho_le_geometric[OF s]) (use T in auto)
    finally have le: "spmf ?p (T + int n) \<le> r ^ nat T * r ^ n"
      by (simp only: e power_add r_def)
    have "0 \<le> r ^ nat T * r ^ n" using r0 by simp
    then show "ennreal (spmf ?p (T + int n)) \<le> ennreal (r ^ nat T * r ^ n)"
      using le by (simp add: ennreal_le_iff)
  qed
  also have "\<dots> = (\<Sum>n. ennreal (r ^ nat T * r ^ n))"
    by (rule nn_integral_count_space_nat)
  also have "\<dots> = ennreal (\<Sum>n. r ^ nat T * r ^ n)"
    by (rule suminf_ennreal2[OF _ sm]) (use r0 in simp)
  also have "(\<Sum>n. r ^ nat T * r ^ n) = r ^ nat T / (1 - r)"
    by (simp add: suminf_mult[OF summable_geometric[OF nr]] suminf_geometric[OF nr])
  finally have "ennreal (prob ?p {T..}) \<le> ennreal (r ^ nat T / (1 - r))" .
  then show ?thesis using nn by (simp only: ennreal_le_iff)
qed

lemma gaussian_tail:
  assumes s: "0 < s" and T: "1 \<le> T"
  defines "r \<equiv> exp (- pi * real_of_int T / s\<^sup>2)"
  shows "prob (discrete_gaussian s) {k. T \<le> \<bar>k\<bar>} \<le> 2 * (r ^ nat T / (1 - r))"
proof -
  let ?p = "discrete_gaussian s"
  have eq: "{k. T \<le> \<bar>k\<bar>} = {T..} \<union> {..- T}" by auto
  have vi: "uminus -` {..- T} = {T..}" by auto
  have "prob ?p {..- T} = prob (map_spmf uminus ?p) {..- T}"
    by (simp only: map_uminus_discrete_gaussian[OF s])
  also have "\<dots> = prob ?p {T..}"
    by (simp only: measure_map_spmf vi)
  finally have neg: "prob ?p {..- T} = prob ?p {T..}" .
  have "prob ?p ({T..} \<union> {..- T}) \<le> prob ?p {T..} + prob ?p {..- T}"
    by (rule measure_Un_le) simp_all
  then have "prob ?p {k. T \<le> \<bar>k\<bar>} \<le> prob ?p {T..} + prob ?p {T..}"
    by (simp only: eq neg)
  then show ?thesis
    using gaussian_tail_one_side[OF s T] unfolding r_def by linarith
qed

end
