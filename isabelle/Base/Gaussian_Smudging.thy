(*  Title:      Gaussian_Smudging.thy
    Smudging with the discrete Gaussian: shifting D_{Z,s} by an integer e moves it by
    statistical distance at most sqrt(exp(2 pi e^2 / s^2) - 1). The proof bounds the
    L1 distance by the chi-square divergence (Cauchy-Schwarz) and computes the latter
    exactly by completing the square.
*)

theory Gaussian_Smudging
  imports Discrete_Gaussian
begin

section \<open>Statistical distance from an \<open>L1\<close> bound\<close>

lemma emeasure_spmf_nn_integral:
  "emeasure (measure_spmf p) A = (\<integral>\<^sup>+ x. ennreal (spmf p x) * indicator A x \<partial>count_space UNIV)"
proof -
  have "emeasure (measure_spmf p) A = (\<integral>\<^sup>+ x. indicator A x \<partial>measure_spmf p)"
    by (rule nn_integral_indicator[symmetric]) simp
  also have "\<dots> = (\<integral>\<^sup>+ x. ennreal (spmf p x) * indicator A x \<partial>count_space UNIV)"
    by (rule nn_integral_measure_spmf)
  finally show ?thesis .
qed

lemma prob_le_l1:
  "ennreal (prob p A)
   \<le> ennreal (prob q A) + (\<integral>\<^sup>+ x. ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV)"
proof -
  have "ennreal (prob p A) = (\<integral>\<^sup>+ x. ennreal (spmf p x) * indicator A x \<partial>count_space UNIV)"
    by (simp add: measure_spmf.emeasure_eq_measure[symmetric] emeasure_spmf_nn_integral)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal (spmf q x) * indicator A x + ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix x
    have "spmf p x * indicator A x \<le> spmf q x * indicator A x + \<bar>spmf p x - spmf q x\<bar>"
      by (auto split: split_indicator)
    then have "ennreal (spmf p x * indicator A x) \<le> ennreal (spmf q x * indicator A x + \<bar>spmf p x - spmf q x\<bar>)"
      by (rule Extended_Nonnegative_Real.ennreal_leI)
    then show "ennreal (spmf p x) * indicator A x \<le> ennreal (spmf q x) * indicator A x + ennreal \<bar>spmf p x - spmf q x\<bar>"
      by (auto split: split_indicator)
  qed
  also have "\<dots> = (\<integral>\<^sup>+ x. ennreal (spmf q x) * indicator A x \<partial>count_space UNIV)
                  + (\<integral>\<^sup>+ x. ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV)"
    by (rule nn_integral_add) simp_all
  also have "(\<integral>\<^sup>+ x. ennreal (spmf q x) * indicator A x \<partial>count_space UNIV) = ennreal (prob q A)"
    by (simp add: measure_spmf.emeasure_eq_measure[symmetric] emeasure_spmf_nn_integral)
  finally show ?thesis .
qed

lemma sd_close_l1:
  assumes L: "(\<integral>\<^sup>+ x. ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV) \<le> ennreal \<epsilon>"
    and eps: "0 \<le> \<epsilon>"
  shows "sd_close \<epsilon> p q"
  unfolding sd_close_def
proof
  fix A
  have L': "(\<integral>\<^sup>+ x. ennreal \<bar>spmf q x - spmf p x\<bar> \<partial>count_space UNIV) \<le> ennreal \<epsilon>"
    using L by (simp add: abs_minus_commute)
  have "ennreal (prob p A) \<le> ennreal (prob q A) + ennreal \<epsilon>"
    using prob_le_l1[of p A q] L by (meson add_left_mono order_trans)
  then have 1: "prob p A \<le> prob q A + \<epsilon>"
    using eps by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
  have "ennreal (prob q A) \<le> ennreal (prob p A) + ennreal \<epsilon>"
    using prob_le_l1[of q A p] L' by (meson add_left_mono order_trans)
  then have 2: "prob q A \<le> prob p A + \<epsilon>"
    using eps by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
  show "\<bar>prob p A - prob q A\<bar> \<le> \<epsilon>" using 1 2 by linarith
qed

section \<open>The chi-square divergence of a shifted discrete Gaussian\<close>

lemma bij_minus_const: "bij (\<lambda>x :: int. x - c)"
  by (rule bij_betw_byWitness[where f' = "\<lambda>x. x + c"]) auto

lemma gauss_mass_shift: "(\<integral>\<^sup>+ x. ennreal (rho s (x - c)) \<partial>count_space UNIV) = gauss_mass s"
  unfolding gauss_mass_def
  by (rule nn_integral_bij_count_space[OF bij_minus_const, of "\<lambda>x. ennreal (rho s x)"])

lemma rho_square_ratio:
  assumes s: "0 < s"
  shows "(rho s (x - e))\<^sup>2 / rho s x = exp (2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2) * rho s (x - 2 * e)"
proof -
  define a where "a = - pi * (real_of_int (x - e))\<^sup>2 / s\<^sup>2"
  define b where "b = - pi * (real_of_int x)\<^sup>2 / s\<^sup>2"
  define c where "c = - pi * (real_of_int (x - 2 * e))\<^sup>2 / s\<^sup>2"
  have ra: "rho s (x - e) = exp a" by (simp add: rho_def a_def)
  have rb: "rho s x = exp b" by (simp add: rho_def b_def)
  have "(rho s (x - e))\<^sup>2 / rho s x = exp (a + a - b)"
    by (simp only: ra rb power2_eq_square mult_exp_exp exp_diff)
  also have "a + a - b = 2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2 + c"
    using s unfolding a_def b_def c_def
    by (simp add: power2_eq_square field_simps)
  also have "exp (2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2 + c) = exp (2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2) * rho s (x - 2 * e)"
    by (simp add: rho_def c_def mult_exp_exp)
  finally show ?thesis .
qed

context
  fixes s :: real and e :: int
  assumes s: "0 < s"
begin

private abbreviation (input) "D \<equiv> discrete_gaussian s"
private abbreviation (input) "N \<equiv> gauss_norm s"
private abbreviation (input) "C \<equiv> exp (2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2)"

lemma spmf_shift: "spmf (map_spmf (\<lambda>u. e + u) D) x = spmf D (x - e)"
proof -
  have "spmf (map_spmf (\<lambda>u. e + u) D) ((\<lambda>u. e + u) (x - e)) = spmf D (x - e)"
    by (rule spmf_map_inj') (simp add: inj_def)
  then show ?thesis by simp
qed

lemma spmf_pos: "0 < spmf D x"
  using s gauss_norm_pos[OF s] by (simp add: spmf_discrete_gaussian rho_pos)

lemma nn_integral_spmf_D: "(\<integral>\<^sup>+ x. ennreal (spmf D x) \<partial>count_space UNIV) = 1"
  using weight_spmf_eq_nn_integral_spmf[of D] lossless_discrete_gaussian[of s]
  by (simp add: lossless_spmf_def)

lemma nn_integral_spmf_shift: "(\<integral>\<^sup>+ x. ennreal (spmf D (x - e)) \<partial>count_space UNIV) = 1"
  using weight_spmf_eq_nn_integral_spmf[of "map_spmf (\<lambda>u. e + u) D"] lossless_discrete_gaussian[of s]
  by (simp add: lossless_spmf_def spmf_shift)

lemma chi2_moment: "(\<integral>\<^sup>+ x. ennreal ((spmf D (x - e))\<^sup>2 / spmf D x) \<partial>count_space UNIV) = ennreal C"
proof -
  have n: "0 < N" by (rule gauss_norm_pos[OF s])
  have pt: "(spmf D (x - e))\<^sup>2 / spmf D x = (C / N) * rho s (x - 2 * e)" for x
  proof -
    have "(spmf D (x - e))\<^sup>2 / spmf D x = ((rho s (x - e))\<^sup>2 / rho s x) / N"
      using n rho_pos[of s x] by (simp add: spmf_discrete_gaussian[OF s] power2_eq_square field_simps)
    also have "\<dots> = (C / N) * rho s (x - 2 * e)" by (simp add: rho_square_ratio[OF s])
    finally show ?thesis .
  qed
  have "(\<integral>\<^sup>+ x. ennreal ((spmf D (x - e))\<^sup>2 / spmf D x) \<partial>count_space UNIV)
        = (\<integral>\<^sup>+ x. ennreal (C / N) * ennreal (rho s (x - 2 * e)) \<partial>count_space UNIV)"
    using n by (intro nn_integral_cong) (subst pt, rule ennreal_mult, simp_all add: rho_nonneg)
  also have "\<dots> = ennreal (C / N) * gauss_mass s"
    by (simp add: nn_integral_cmult gauss_mass_shift)
  also have "\<dots> = ennreal C"
    using n by (simp add: gauss_mass_eq[OF s] ennreal_mult[symmetric])
  finally show ?thesis .
qed

lemma chi2_eq: "(\<integral>\<^sup>+ x. ennreal ((spmf D (x - e) - spmf D x)\<^sup>2 / spmf D x) \<partial>count_space UNIV) = ennreal (C - 1)"
proof -
  define X where "X = (\<integral>\<^sup>+ x. ennreal ((spmf D (x - e) - spmf D x)\<^sup>2 / spmf D x) \<partial>count_space UNIV)"
  have pt: "(a - b)\<^sup>2 / b + 2 * a = a\<^sup>2 / b + b" if "0 < b" for a b :: real
    using that by (simp add: power2_eq_square field_simps)
  have "X + 2 = (\<integral>\<^sup>+ x. ennreal ((spmf D (x - e) - spmf D x)\<^sup>2 / spmf D x) + 2 * ennreal (spmf D (x - e)) \<partial>count_space UNIV)"
    unfolding X_def by (subst nn_integral_add) (simp_all add: nn_integral_cmult nn_integral_spmf_shift)
  also have "\<dots> = (\<integral>\<^sup>+ x. ennreal ((spmf D (x - e))\<^sup>2 / spmf D x) + ennreal (spmf D x) \<partial>count_space UNIV)"
  proof (rule nn_integral_cong)
    fix x
    have "ennreal ((spmf D (x - e) - spmf D x)\<^sup>2 / spmf D x) + 2 * ennreal (spmf D (x - e))
          = ennreal ((spmf D (x - e) - spmf D x)\<^sup>2 / spmf D x + 2 * spmf D (x - e))"
      using spmf_pos[of x] by (simp add: ennreal_plus ennreal_mult)
    also have "\<dots> = ennreal ((spmf D (x - e))\<^sup>2 / spmf D x + spmf D x)"
      by (simp add: pt[OF spmf_pos])
    also have "\<dots> = ennreal ((spmf D (x - e))\<^sup>2 / spmf D x) + ennreal (spmf D x)"
      using spmf_pos[of x] by (simp add: ennreal_plus)
    finally show "ennreal ((spmf D (x - e) - spmf D x)\<^sup>2 / spmf D x) + 2 * ennreal (spmf D (x - e))
                  = ennreal ((spmf D (x - e))\<^sup>2 / spmf D x) + ennreal (spmf D x)" .
  qed
  also have "\<dots> = ennreal C + 1"
    by (subst nn_integral_add) (simp_all add: chi2_moment nn_integral_spmf_D)
  finally have eq: "X + 2 = ennreal C + 1" .
  have "X \<noteq> \<top>"
  proof
    assume "X = \<top>"
    then have "X + 2 = \<top>" by simp
    with eq have "ennreal C + 1 = \<top>" by simp
    then show False by simp
  qed
  then obtain r where r: "X = ennreal r" "0 \<le> r" by (cases X) auto
  have C1: "1 \<le> C" by simp
  have "ennreal (r + 2) = ennreal r + 2" using r(2) by simp
  also have "\<dots> = ennreal C + 1" using eq r(1) by simp
  also have "\<dots> = ennreal (C + 1)" by simp
  finally have "ennreal (r + 2) = ennreal (C + 1)" .
  then have "r + 2 = C + 1" using r(2) by (subst (asm) ennreal_inj) simp_all
  then have "r = C - 1" by simp
  then show ?thesis using r unfolding X_def by simp
qed

theorem gaussian_smudging:
  "sd_close (sqrt (C - 1)) (map_spmf (\<lambda>u. e + u) D) D"
proof (rule sd_close_l1)
  define F where "F x = ennreal (\<bar>spmf D (x - e) - spmf D x\<bar> / sqrt (spmf D x))" for x
  define G where "G x = ennreal (sqrt (spmf D x))" for x
  have FG: "F x * G x = ennreal \<bar>spmf D (x - e) - spmf D x\<bar>" for x
    using spmf_pos[of x] by (simp add: F_def G_def ennreal_mult[symmetric])
  have F2: "F x ^ 2 = ennreal ((spmf D (x - e) - spmf D x)\<^sup>2 / spmf D x)" for x
    unfolding F_def using spmf_pos[of x]
    by (subst ennreal_power) (simp_all add: power_divide)
  have G2: "G x ^ 2 = ennreal (spmf D x)" for x
    unfolding G_def using spmf_pos[of x] by (subst ennreal_power) simp_all
  define L where "L = (\<integral>\<^sup>+ x. ennreal \<bar>spmf D (x - e) - spmf D x\<bar> \<partial>count_space UNIV)"
  have "L ^ 2 \<le> (\<integral>\<^sup>+ x. F x ^ 2 \<partial>count_space UNIV) * (\<integral>\<^sup>+ x. G x ^ 2 \<partial>count_space UNIV)"
    unfolding L_def FG[symmetric] by (rule Cauchy_Schwarz_nn_integral) simp_all
  also have "\<dots> = ennreal (C - 1)"
    by (simp add: F2 G2 chi2_eq nn_integral_spmf_D)
  finally have L2: "L ^ 2 \<le> ennreal (C - 1)" .
  then have "L ^ 2 < \<top>" using ennreal_less_top le_less_trans by blast
  then have "L < \<top>" by (simp add: power_less_top_ennreal)
  then obtain l where l: "L = ennreal l" "0 \<le> l" by (cases L) auto
  have "l ^ 2 \<le> C - 1"
  proof -
    have "ennreal (l ^ 2) = L ^ 2" using l by (simp add: ennreal_power)
    then have "ennreal (l ^ 2) \<le> ennreal (C - 1)" using L2 by simp
    then show ?thesis by (subst (asm) ennreal_le_iff) simp_all
  qed
  then have "l \<le> sqrt (C - 1)" using l(2) by (simp add: real_le_rsqrt)
  then show "(\<integral>\<^sup>+ x. ennreal \<bar>spmf (map_spmf (\<lambda>u. e + u) D) x - spmf D x\<bar> \<partial>count_space UNIV)
             \<le> ennreal (sqrt (C - 1))"
    using l by (simp add: spmf_shift L_def[symmetric])
  show "0 \<le> sqrt (C - 1)" by simp
qed

end

corollary gaussian_smudging_bounded:
  assumes s: "0 < s" and e: "\<bar>e\<bar> \<le> B"
  shows "sd_close (sqrt (exp (2 * pi * (real_of_int B)\<^sup>2 / s\<^sup>2) - 1))
           (map_spmf (\<lambda>u. e + u) (discrete_gaussian s)) (discrete_gaussian s)"
proof (rule sd_close_mono[OF gaussian_smudging[OF s]])
  have "(real_of_int e)\<^sup>2 \<le> (real_of_int B)\<^sup>2"
    using e by (simp add: abs_le_square_iff[symmetric] del: of_int_abs)
  then have "2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2 \<le> 2 * pi * (real_of_int B)\<^sup>2 / s\<^sup>2"
    using s by (intro divide_right_mono mult_left_mono) simp_all
  then show "sqrt (exp (2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2) - 1) \<le> sqrt (exp (2 * pi * (real_of_int B)\<^sup>2 / s\<^sup>2) - 1)"
    by simp
qed

end
