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

lemma length_set_sequence_spmf: "ys \<in> set_spmf (sequence_spmf ps) \<Longrightarrow> length ys = length ps"
  by (induction ps arbitrary: ys) auto

lemma lossless_sequence_spmf [simp]:
  "(\<And>p. p \<in> set ps \<Longrightarrow> lossless_spmf p) \<Longrightarrow> lossless_spmf (sequence_spmf ps)"
  by (induction ps) simp_all

lemma prob_sequence_spmf_exists_le:
  "prob (sequence_spmf ps) {ys. \<exists>y\<in>set ys. P y} \<le> (\<Sum>p\<leftarrow>ps. prob p {y. P y})"
proof (induction ps)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  let ?E = "{ys. \<exists>y\<in>set ys. P y}"
  have pre: "(\<lambda>(x, xs). x # xs) -` ?E = ({y. P y} \<times> UNIV) \<union> (UNIV \<times> ?E)" by auto
  have "prob (sequence_spmf (p # ps)) ?E = prob (pair_spmf p (sequence_spmf ps)) (({y. P y} \<times> UNIV) \<union> (UNIV \<times> ?E))"
    by (simp add: sequence_spmf_Cons measure_map_spmf pre)
  also have "\<dots> \<le> prob (pair_spmf p (sequence_spmf ps)) ({y. P y} \<times> UNIV)
                  + prob (pair_spmf p (sequence_spmf ps)) (UNIV \<times> ?E)"
    by (rule measure_spmf.finite_measure_subadditive) simp_all
  also have "\<dots> = prob p {y. P y} * weight_spmf (sequence_spmf ps) + weight_spmf p * prob (sequence_spmf ps) ?E"
    by (simp add: measure_pair_spmf_times weight_spmf_def)
  also have "\<dots> \<le> prob p {y. P y} + prob (sequence_spmf ps) ?E"
    by (intro add_mono mult_left_le mult_left_le_one_le weight_spmf_le_1 weight_spmf_nonneg) simp_all
  finally show ?case using Cons.IH by simp
qed

section \<open>A tail bound for the discrete Gaussian\<close>

lemma rho_le_geometric:
  assumes s: "0 < s" and T: "0 \<le> T" and k: "T \<le> \<bar>k\<bar>"
  shows "rho s k \<le> exp (- pi * real_of_int T / s\<^sup>2) ^ nat \<bar>k\<bar>"
proof -
  have "real_of_int T * \<bar>real_of_int k\<bar> \<le> (real_of_int k)\<^sup>2"
    using k T by (simp add: power2_eq_square abs_mult_self_eq[symmetric] mult_right_mono flip: of_int_abs)
  then have "pi * (real_of_int T * \<bar>real_of_int k\<bar>) / s\<^sup>2 \<le> pi * (real_of_int k)\<^sup>2 / s\<^sup>2"
    using s by (intro divide_right_mono mult_left_mono) simp_all
  then have "rho s k \<le> exp (- (pi * (real_of_int T * \<bar>real_of_int k\<bar>) / s\<^sup>2))"
    by (simp add: rho_def)
  also have "\<dots> = exp (- pi * real_of_int T / s\<^sup>2) ^ nat \<bar>k\<bar>"
    by (simp add: exp_of_nat_mult[symmetric] field_simps)
  finally show ?thesis .
qed

lemma gaussian_tail_one_side:
  assumes s: "0 < s" and T: "1 \<le> T"
  defines "r \<equiv> exp (- pi * real_of_int T / s\<^sup>2)"
  shows "prob (discrete_gaussian s) {T..} \<le> r ^ nat T / (1 - r)"
proof -
  have r: "0 \<le> r" "r < 1" using s T by (simp_all add: r_def)
  have bij: "bij_betw (\<lambda>n. T + int n) UNIV {T..}"
    by (rule bij_betwI[where g = "\<lambda>k. nat (k - T)"]) auto
  have "ennreal (prob (discrete_gaussian s) {T..}) = (\<integral>\<^sup>+ k. ennreal (spmf (discrete_gaussian s) k) * indicator {T..} k \<partial>count_space UNIV)"
    by (simp add: measure_spmf.emeasure_eq_measure[symmetric] nn_integral_measure_spmf[symmetric])
  also have "\<dots> = (\<integral>\<^sup>+ k. ennreal (spmf (discrete_gaussian s) k) \<partial>count_space {T..})"
    by (simp add: nn_integral_count_space_indicator)
  also have "\<dots> = (\<integral>\<^sup>+ n. ennreal (spmf (discrete_gaussian s) (T + int n)) \<partial>count_space UNIV)"
    by (rule nn_integral_bij_count_space[OF bij, symmetric])
  also have "\<dots> \<le> (\<integral>\<^sup>+ n. ennreal (r ^ nat T * r ^ n) \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix n :: nat
    have "spmf (discrete_gaussian s) (T + int n) \<le> rho s (T + int n)"
      using gauss_norm_ge_1[OF s] rho_nonneg[of s "T + int n"]
      by (simp add: spmf_discrete_gaussian[OF s] divide_le_eq_1 div_by_1 divide_le_cancel le_divide_eq_1
          divide_right_mono[of _ _ 1, simplified] order_trans[OF divide_left_mono[of 1 "gauss_norm s"]])
    also have "\<dots> \<le> r ^ nat \<bar>T + int n\<bar>"
      unfolding r_def using T by (intro rho_le_geometric s) simp_all
    also have "nat \<bar>T + int n\<bar> = nat T + n" using T by simp
    finally show "ennreal (spmf (discrete_gaussian s) (T + int n)) \<le> ennreal (r ^ nat T * r ^ n)"
      by (simp add: power_add)
  qed
  also have "\<dots> = ennreal (\<Sum>n. r ^ nat T * r ^ n)"
    using r by (subst nn_integral_count_space_nat) (intro suminf_ennreal2 summable_mult summable_geometric, simp_all)
  also have "(\<Sum>n. r ^ nat T * r ^ n) = r ^ nat T / (1 - r)"
    using r by (simp add: suminf_mult suminf_geometric divide_simps)
  finally show ?thesis using r by simp
qed

lemma gaussian_tail:
  assumes s: "0 < s" and T: "1 \<le> T"
  defines "r \<equiv> exp (- pi * real_of_int T / s\<^sup>2)"
  shows "prob (discrete_gaussian s) {k. T \<le> \<bar>k\<bar>} \<le> 2 * (r ^ nat T / (1 - r))"
proof -
  have "{k. T \<le> \<bar>k\<bar>} = {T..} \<union> uminus ` {T..}" by (auto simp: image_iff intro: exI[where x = "- _"])
  then have "prob (discrete_gaussian s) {k. T \<le> \<bar>k\<bar>}
             \<le> prob (discrete_gaussian s) {T..} + prob (discrete_gaussian s) (uminus ` {T..})"
    by (simp add: measure_spmf.finite_measure_subadditive)
  also have "prob (discrete_gaussian s) (uminus ` {T..}) = prob (discrete_gaussian s) {T..}"
  proof -
    have "prob (discrete_gaussian s) (uminus ` {T..}) = prob (map_spmf uminus (discrete_gaussian s)) {T..}"
      by (simp add: measure_map_spmf vimage_def image_iff) (metis minus_minus)
    then show ?thesis by (simp add: map_uminus_discrete_gaussian[OF s])
  qed

end
