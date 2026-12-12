(*  Title:      Discrete_Gaussian.thy
    The discrete Gaussian distribution on the integers, D_{Z,s}, with
    Pr[x] proportional to exp(-pi x^2 / s^2).
*)

theory Discrete_Gaussian
  imports Prob_Distance "HOL-Library.Nat_Bijection"
begin

section \<open>The discrete Gaussian on \<open>\<int>\<close>\<close>

definition rho :: "real \<Rightarrow> int \<Rightarrow> real" where
  "rho s x = exp (- pi * (real_of_int x)\<^sup>2 / s\<^sup>2)"

lemma rho_pos: "0 < rho s x"
  by (simp add: rho_def)

lemma rho_nonneg: "0 \<le> rho s x"
  by (simp add: rho_def)

lemma rho_zero [simp]: "rho s 0 = 1"
  by (simp add: rho_def)

lemma rho_uminus [simp]: "rho s (- x) = rho s x"
  by (simp add: rho_def)

subsection \<open>The normalising constant is finite and positive\<close>

lemma abs_le_square_int: "\<bar>x\<bar> \<le> x * (x :: int)"
proof (cases "x = 0")
  case False
  then have "1 \<le> \<bar>x\<bar>" by simp
  then have "\<bar>x\<bar> * 1 \<le> \<bar>x\<bar> * \<bar>x\<bar>" by (intro mult_left_mono) simp_all
  then show ?thesis by (simp add: abs_mult_self_eq)
qed simp

lemma int_decode_abs: "real n \<le> 2 * \<bar>real_of_int (int_decode n)\<bar> + 1"
  unfolding int_decode_def sum_decode_def
  by (cases "even n") (auto elim!: evenE oddE)

lemma rho_int_decode_le:
  assumes s: "0 < s"
  shows "rho s (int_decode n) \<le> exp (pi / (2 * s\<^sup>2)) * exp (- pi / (2 * s\<^sup>2)) ^ n"
proof -
  let ?x = "real_of_int (int_decode n)"
  have s2: "0 < s\<^sup>2" using s by simp
  have sq: "\<bar>?x\<bar> \<le> ?x\<^sup>2"
    using abs_le_square_int[of "int_decode n"] by (simp add: power2_eq_square flip: of_int_abs of_int_mult of_int_le_iff)
  have "(real n - 1) / 2 \<le> \<bar>?x\<bar>"
    using int_decode_abs[of n] by (simp add: field_simps)
  then have "(real n - 1) / 2 \<le> ?x\<^sup>2"
    using sq by (rule order_trans)
  then have "pi * ((real n - 1) / 2) \<le> pi * ?x\<^sup>2"
    by (intro mult_left_mono) simp_all
  then have "pi * ((real n - 1) / 2) / s\<^sup>2 \<le> pi * ?x\<^sup>2 / s\<^sup>2"
    using s2 by (intro divide_right_mono) simp_all
  moreover have "pi / (2 * s\<^sup>2) + real n * (- pi / (2 * s\<^sup>2)) = - (pi * ((real n - 1) / 2) / s\<^sup>2)"
    using s2 by (simp add: field_simps)
  moreover have "- pi * ?x\<^sup>2 / s\<^sup>2 = - (pi * ?x\<^sup>2 / s\<^sup>2)" by simp
  ultimately have "- pi * ?x\<^sup>2 / s\<^sup>2 \<le> pi / (2 * s\<^sup>2) + real n * (- pi / (2 * s\<^sup>2))"
    by linarith
  then have "rho s (int_decode n) \<le> exp (pi / (2 * s\<^sup>2) + real n * (- pi / (2 * s\<^sup>2)))"
    by (simp add: rho_def)
  also have "\<dots> = exp (pi / (2 * s\<^sup>2)) * exp (- pi / (2 * s\<^sup>2)) ^ n"
    by (simp only: exp_add exp_of_nat_mult)
  finally show ?thesis .
qed

definition gauss_mass :: "real \<Rightarrow> ennreal" where
  "gauss_mass s = (\<integral>\<^sup>+ x. ennreal (rho s x) \<partial>count_space UNIV)"

lemma gauss_mass_finite:
  assumes s: "0 < s"
  shows "gauss_mass s < \<top>"
proof -
  define r where "r = exp (- pi / (2 * s\<^sup>2))"
  define C where "C = exp (pi / (2 * s\<^sup>2))"
  have r: "0 \<le> r" "r < 1" using s by (simp_all add: r_def field_simps)
  have "gauss_mass s = (\<integral>\<^sup>+ n. ennreal (rho s (int_decode n)) \<partial>count_space UNIV)"
    unfolding gauss_mass_def
    by (rule nn_integral_bij_count_space[symmetric]) (simp add: bij_int_decode)
  also have "\<dots> \<le> (\<integral>\<^sup>+ n. ennreal (C * r ^ n) \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix n :: nat
    have "rho s (int_decode n) \<le> C * r ^ n"
      unfolding C_def r_def by (rule rho_int_decode_le[OF s])
    then show "ennreal (rho s (int_decode n)) \<le> ennreal (C * r ^ n)"
      by (rule Extended_Nonnegative_Real.ennreal_leI)
  qed
  also have "\<dots> = (\<Sum>n. ennreal (C * r ^ n))"
    by (rule nn_integral_count_space_nat)
  also have "\<dots> = ennreal (\<Sum>n. C * r ^ n)"
    using r by (intro suminf_ennreal2 summable_mult summable_geometric) (simp_all add: C_def)
  also have "\<dots> < \<top>" by simp
  finally show ?thesis .
qed

lemma gauss_mass_ge_1: "1 \<le> gauss_mass s"
proof -
  have "(\<integral>\<^sup>+ x. ennreal (rho s 0) * indicator {0 :: int} x \<partial>count_space UNIV) \<le> gauss_mass s"
    unfolding gauss_mass_def
    by (rule Nonnegative_Lebesgue_Integration.nn_integral_mono) (simp split: split_indicator)
  then show ?thesis by simp
qed

definition gauss_norm :: "real \<Rightarrow> real" where
  "gauss_norm s = enn2real (gauss_mass s)"

lemma gauss_mass_eq: "0 < s \<Longrightarrow> gauss_mass s = ennreal (gauss_norm s)"
  using gauss_mass_finite[of s] by (simp add: gauss_norm_def less_top)

lemma gauss_norm_ge_1: "0 < s \<Longrightarrow> 1 \<le> gauss_norm s"
  using gauss_mass_ge_1[of s] gauss_mass_eq[of s] by simp

lemma gauss_norm_pos: "0 < s \<Longrightarrow> 0 < gauss_norm s"
  using gauss_norm_ge_1[of s] by simp

subsection \<open>The distribution\<close>

definition gauss_pmf :: "real \<Rightarrow> int \<Rightarrow> real" where
  "gauss_pmf s x = rho s x / gauss_norm s"

lemma gauss_pmf_nonneg: "0 < s \<Longrightarrow> 0 \<le> gauss_pmf s x"
  by (simp add: gauss_pmf_def rho_nonneg gauss_norm_pos less_imp_le)

lemma gauss_pmf_sum:
  assumes s: "0 < s"
  shows "(\<integral>\<^sup>+ x. ennreal (gauss_pmf s x) \<partial>count_space UNIV) = 1"
proof -
  have n: "0 < gauss_norm s" by (rule gauss_norm_pos[OF s])
  have "(\<integral>\<^sup>+ x. ennreal (gauss_pmf s x) \<partial>count_space UNIV)
        = (\<integral>\<^sup>+ x. ennreal (rho s x) * ennreal (1 / gauss_norm s) \<partial>count_space UNIV)"
    using n by (intro nn_integral_cong) (simp add: gauss_pmf_def rho_nonneg ennreal_mult'[symmetric])
  also have "\<dots> = gauss_mass s * ennreal (1 / gauss_norm s)"
    unfolding gauss_mass_def by (rule nn_integral_multc) simp
  also have "\<dots> = 1"
    using n by (simp add: gauss_mass_eq[OF s] ennreal_mult'[symmetric])
  finally show ?thesis .
qed

definition discrete_gaussian :: "real \<Rightarrow> int spmf" where
  "discrete_gaussian s = spmf_of_pmf (embed_pmf (gauss_pmf s))"

lemma spmf_discrete_gaussian:
  assumes "0 < s"
  shows "spmf (discrete_gaussian s) x = rho s x / gauss_norm s"
  unfolding discrete_gaussian_def
  by (simp add: pmf_embed_pmf[OF gauss_pmf_nonneg[OF assms] gauss_pmf_sum[OF assms]] gauss_pmf_def)

lemma lossless_discrete_gaussian [simp]: "lossless_spmf (discrete_gaussian s)"
  by (simp add: discrete_gaussian_def)

lemma discrete_gaussian_symmetric:
  assumes "0 < s"
  shows "spmf (discrete_gaussian s) (- x) = spmf (discrete_gaussian s) x"
  by (simp add: spmf_discrete_gaussian[OF assms])

lemma set_discrete_gaussian:
  assumes "0 < s"
  shows "set_spmf (discrete_gaussian s) = UNIV"
  using gauss_norm_pos[OF assms]
  by (auto simp add: in_set_spmf_iff_spmf spmf_discrete_gaussian[OF assms] rho_def)

lemma map_uminus_discrete_gaussian:
  assumes "0 < s"
  shows "map_spmf uminus (discrete_gaussian s) = discrete_gaussian s"
proof (rule spmf_eqI)
  fix x
  have "spmf (map_spmf uminus (discrete_gaussian s)) x = spmf (discrete_gaussian s) (- x)"
    using spmf_map_inj'[of uminus "discrete_gaussian s" "- x"] by (simp add: inj_def)
  then show "spmf (map_spmf uminus (discrete_gaussian s)) x = spmf (discrete_gaussian s) x"
    by (simp add: discrete_gaussian_symmetric[OF assms])
qed

end
