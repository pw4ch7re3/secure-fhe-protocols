(*  Title:      Poisson_Gauss_Bound.thy
    Poisson summation for the Gaussian (as an inequality), and the smoothing bound for
    the integer lattice:
      | sum_{k in Z} exp(-pi (v+k)^2/t^2) - t | <= t * eps1 t,
      eps1 t = 2 * sum_{m>=1} exp(-pi t^2 m^2).
*)

theory Poisson_Gauss_Bound
  imports Gauss_Fourier
begin

definition cm :: "real \<Rightarrow> nat \<Rightarrow> real" where
  "cm b m = sqrt (pi / b) * exp (- (2 * pi * real m)\<^sup>2 / (4 * b))"

lemma cm_nonneg: "0 \<le> b \<Longrightarrow> 0 \<le> cm b m"
  by (simp add: cm_def)

lemma summable_cm_Suc:
  assumes b: "0 < b"
  shows "summable (\<lambda>m. 2 * cm b (Suc m))"
proof -
  have le: "2 * cm b (Suc m) \<le> 2 * sqrt (pi / b) * exp (- (pi\<^sup>2 / b)) ^ Suc m" for m
  proof -
    have "real (Suc m) \<le> (real (Suc m))\<^sup>2" by (simp add: power2_eq_square)
    then have "pi\<^sup>2 / b * real (Suc m) \<le> pi\<^sup>2 / b * (real (Suc m))\<^sup>2"
      using b by (intro mult_left_mono) auto
    moreover have "- (2 * pi * real (Suc m))\<^sup>2 / (4 * b) = - (pi\<^sup>2 / b * (real (Suc m))\<^sup>2)"
      using b by (simp add: power_mult_distrib field_simps power2_eq_square)
    ultimately have "- (2 * pi * real (Suc m))\<^sup>2 / (4 * b) \<le> - (pi\<^sup>2 / b) * real (Suc m)"
      by linarith
    then have "exp (- (2 * pi * real (Suc m))\<^sup>2 / (4 * b)) \<le> exp (- (pi\<^sup>2 / b) * real (Suc m))"
      by (simp only: exp_le_cancel_iff)
    also have "exp (- (pi\<^sup>2 / b) * real (Suc m)) = exp (- (pi\<^sup>2 / b)) ^ Suc m"
      by (simp only: mult.commute[of _ "real (Suc m)"] exp_of_nat_mult)
    finally have "exp (- (2 * pi * real (Suc m))\<^sup>2 / (4 * b)) \<le> exp (- (pi\<^sup>2 / b)) ^ Suc m" .
    then show ?thesis unfolding cm_def mult.assoc using b by (intro mult_left_mono) auto
  qed
  have "summable (\<lambda>m. (2 * sqrt (pi / b) * exp (- (pi\<^sup>2 / b))) * exp (- (pi\<^sup>2 / b)) ^ m)"
    using b by (intro summable_mult summable_geometric) simp
  then have g: "summable (\<lambda>m. 2 * sqrt (pi / b) * exp (- (pi\<^sup>2 / b)) ^ Suc m)"
    by (simp only: power_Suc mult.assoc)
  show ?thesis
    by (rule summable_comparison_test'[OF g]) (use le b cm_nonneg[of b] in simp)
qed

context
  fixes b :: real
  assumes b: "0 < b"
begin

lemma cmb_nonneg: "0 \<le> cm b m"
  using b by (simp add: cm_nonneg)

definition H :: "real \<Rightarrow> real" where
  "H x = theta b (x / (2 * pi))"

lemma H_periodic: "H (x + 2 * pi) = H x"
proof -
  have "(x + 2 * pi) / (2 * pi) = x / (2 * pi) + 1" by (simp add: field_simps)
  then show ?thesis by (simp add: H_def theta_periodic)
qed

lemma H_even: "H (- x) = H x"
  using theta_even[of b "x / (2 * pi)"] by (simp add: H_def)

lemma continuous_on_H: "continuous_on S H"
  unfolding H_def
  by (rule continuous_on_compose2[OF continuous_on_theta[OF b, of UNIV]]) (auto intro: continuous_intros)

lemma H_abs_int: "H absolutely_integrable_on {-pi..pi}"
  by (rule absolutely_integrable_continuous_real[OF continuous_on_H])

lemma H_differentiable: "H differentiable (at x)"
proof -
  have "(theta b \<circ> (\<lambda>x. x / (2 * pi))) differentiable (at x)"
    by (intro differentiable_chain_at theta_differentiable[OF b] derivative_intros) simp
  moreover have "H = (\<lambda>x. theta b (x / (2 * pi)))" by (rule ext) (simp add: H_def)
  ultimately show ?thesis by (simp add: o_def)
qed

lemma Fourier_coefficient_H:
  "Fourier_coefficient H k = integral {-pi..pi} (\<lambda>x. trigonometric_set k x * H x)"
  unfolding Fourier_coefficient_def orthonormal_coeff_def l2product_def
  by (rule lebesgue_integral_eq_integral[OF trigonometric_set_mul_integrable[OF H_abs_int]]) auto

lemma image_scale_interval: "(\<lambda>x. x * (2 * pi)) ` {- (1/2)..1/2} = {-pi..pi}"
proof (intro set_eqI iffI)
  fix y assume "y \<in> {-pi..pi}"
  then show "y \<in> (\<lambda>x. x * (2 * pi)) ` {- (1/2)..1/2}"
    using pi_gt_zero by (intro image_eqI[where x = "y / (2 * pi)"]) (auto simp: field_simps)
next
  fix y assume "y \<in> (\<lambda>x. x * (2 * pi)) ` {- (1/2)..1/2}"
  then obtain x where x: "-1/2 \<le> x" "x \<le> 1/2" and y: "y = x * (2 * pi)" by auto
  have "pi * (-1/2) \<le> pi * x" "pi * x \<le> pi * (1/2)"
    using x pi_gt_zero by (intro mult_left_mono; simp)+
  then show "y \<in> {-pi..pi}" using y by (simp add: algebra_simps)
qed

lemma integral_cos_H: "integral {-pi..pi} (\<lambda>x. cos (real m * x) * H x) = 2 * pi * cm b m"
proof -
  have int: "(\<lambda>v. cos (2 * pi * real m * v) * theta b v) integrable_on {-1/2..1/2}"
    by (intro integrable_continuous_interval continuous_intros continuous_on_theta[OF b])
  have "((\<lambda>v. cos (2 * pi * real m * v) * theta b v) has_integral cm b m) {-1/2..1/2}"
    using integrable_integral[OF int] unfolding integral_cos_theta[OF b, of m] cm_def .
  from has_integral_stretch_real[OF this, of "1 / (2 * pi)"]
  have "((\<lambda>x. cos (2 * pi * real m * (1 / (2 * pi) * x)) * theta b (1 / (2 * pi) * x))
           has_integral (2 * pi * cm b m)) {-pi..pi}"
    by (simp add: image_scale_interval)
  moreover have "(\<lambda>x. cos (2 * pi * real m * (1 / (2 * pi) * x)) * theta b (1 / (2 * pi) * x))
                = (\<lambda>x. cos (real m * x) * H x)"
    by (simp add: fun_eq_iff H_def)
  ultimately show ?thesis by (simp add: integral_unique)
qed

lemma integral_sin_H: "integral {-pi..pi} (\<lambda>x. sin (real m * x) * H x) = 0"
proof -
  let ?f = "\<lambda>x. sin (real m * x) * H x"
  have int: "?f integrable_on {-pi..pi}"
    by (intro integrable_continuous_interval continuous_intros continuous_on_H)
  have "integral {-pi..0} ?f + integral {0..pi} ?f = integral {-pi..pi} ?f"
    by (rule Henstock_Kurzweil_Integration.integral_combine[OF _ _ int]) auto
  moreover have "integral {-pi..0} (\<lambda>x. - ?f x) = integral {0..pi} ?f"
  proof -
    have "(\<lambda>x. ?f (- x)) = (\<lambda>x. - ?f x)" by (rule ext) (simp add: H_even)
    then show ?thesis
      using Henstock_Kurzweil_Integration.integral_reflect_real[of pi 0 ?f] by simp
  qed
  moreover have "integral {-pi..0} (\<lambda>x. - ?f x) = - integral {-pi..0} ?f"
    by (rule integral_neg)
  ultimately show ?thesis by simp
qed

lemma coeff_0: "Fourier_coefficient H 0 = sqrt (2 * pi) * cm b 0"
proof -
  have "Fourier_coefficient H 0 = 1 / sqrt (2 * pi) * integral {-pi..pi} (\<lambda>x. cos (real 0 * x) * H x)"
    by (simp add: Fourier_coefficient_H trigonometric_set integral_mult_right[symmetric])
  also have "\<dots> = sqrt (2 * pi) * cm b 0"
    by (simp only: integral_cos_H) (simp add: field_simps real_sqrt_mult)
  finally show ?thesis .
qed

lemma coeff_odd: "Fourier_coefficient H (Suc (2 * n)) = 0"
  by (simp add: Fourier_coefficient_H trigonometric_set integral_divide_zero integral_sin_H
           flip: of_nat_Suc)

lemma coeff_even: "Fourier_coefficient H (2 * n + 2) = 2 * sqrt pi * cm b (Suc n)"
proof -
  have "Fourier_coefficient H (2 * n + 2)
          = integral {-pi..pi} (\<lambda>x. cos (real (Suc n) * x) * H x) / sqrt pi"
    by (simp add: Fourier_coefficient_H trigonometric_set integral_divide_zero
             flip: of_nat_Suc)
  also have "\<dots> = 2 * sqrt pi * cm b (Suc n)"
    by (simp only: integral_cos_H) (simp add: field_simps)
  finally show ?thesis .
qed

lemma coeff_even': "Fourier_coefficient H (Suc (Suc (2 * n))) = 2 * sqrt pi * cm b (Suc n)"
  using coeff_even[of n] by (simp add: numeral_2_eq_2)

definition S :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "S n x = (\<Sum>k\<le>n. Fourier_coefficient H k * trigonometric_set k x)"

lemma S_even: "S (2 * M) x = cm b 0 + (\<Sum>m<M. 2 * cm b (Suc m) * cos (real (Suc m) * x))"
proof (induction M)
  case 0
  have "sqrt (2 * pi) * cm b 0 * (1 / sqrt (2 * pi)) = cm b 0" by simp
  then show ?case by (simp add: S_def coeff_0 trigonometric_set)
next
  case (Suc M)
  have "2 * Suc M = Suc (Suc (2 * M))" by simp
  then have "S (2 * Suc M) x = S (2 * M) x
              + Fourier_coefficient H (Suc (2 * M)) * trigonometric_set (Suc (2 * M)) x
              + Fourier_coefficient H (2 * M + 2) * trigonometric_set (2 * M + 2) x"
    by (simp add: S_def)
  also have "\<dots> = S (2 * M) x + 2 * cm b (Suc M) * cos (real (Suc M) * x)"
    by (simp add: coeff_odd coeff_even' trigonometric_set)
  finally show ?case using Suc by simp
qed

lemma H_bound: "\<bar>H x - cm b 0\<bar> \<le> (\<Sum>m. 2 * cm b (Suc m))"
proof -
  have "(\<lambda>n. S n x) \<longlonglongrightarrow> H x"
    unfolding S_def
    by (rule differentiable_Fourier_convergence_periodic[OF H_abs_int H_differentiable H_periodic])
  then have "((\<lambda>n. S n x) \<circ> (\<lambda>M. 2 * M)) \<longlonglongrightarrow> H x"
    by (rule LIMSEQ_subseq_LIMSEQ) (simp add: strict_mono_def)
  then have lim: "(\<lambda>M. \<bar>S (2 * M) x - cm b 0\<bar>) \<longlonglongrightarrow> \<bar>H x - cm b 0\<bar>"
    by (intro tendsto_intros) (simp add: o_def)
  show ?thesis
  proof (rule LIMSEQ_le_const2[OF lim], intro exI allI impI)
    fix M :: nat
    have "\<bar>S (2 * M) x - cm b 0\<bar> = \<bar>\<Sum>m<M. 2 * cm b (Suc m) * cos (real (Suc m) * x)\<bar>"
      by (simp add: S_even)
    also have "\<dots> \<le> (\<Sum>m<M. \<bar>2 * cm b (Suc m) * cos (real (Suc m) * x)\<bar>)"
      by (rule sum_abs)
    also have "\<dots> \<le> (\<Sum>m<M. 2 * cm b (Suc m))"
      by (intro sum_mono) (simp add: abs_mult cmb_nonneg mult_left_le)
    also have "\<dots> \<le> (\<Sum>m. 2 * cm b (Suc m))"
      by (rule sum_le_suminf[OF summable_cm_Suc[OF b]]) (auto simp: cmb_nonneg)
    finally show "\<bar>S (2 * M) x - cm b 0\<bar> \<le> (\<Sum>m. 2 * cm b (Suc m))" .
  qed
qed

lemma theta_bound: "\<bar>theta b v - cm b 0\<bar> \<le> (\<Sum>m. 2 * cm b (Suc m))"
  using H_bound[of "2 * pi * v"] by (simp add: H_def)

end

section \<open>The smoothing bound for \<open>\<int>\<close> in the width parametrisation\<close>

definition rho :: "real \<Rightarrow> real \<Rightarrow> real" where
  "rho t u = exp (- pi * u\<^sup>2 / t\<^sup>2)"

definition eps1 :: "real \<Rightarrow> real" where
  "eps1 t = 2 * (\<Sum>m. exp (- pi * t\<^sup>2 * (real m + 1)\<^sup>2))"

lemma summable_eps1:
  assumes t: "0 < t"
  shows "summable (\<lambda>m. exp (- pi * t\<^sup>2 * (real m + 1)\<^sup>2))"
proof (rule summable_comparison_test'[OF summable_geometric[of "exp (- pi * t\<^sup>2)"]])
  show "norm (exp (- pi * t\<^sup>2)) < 1" using t by simp
  show "norm (exp (- pi * t\<^sup>2 * (real m + 1)\<^sup>2)) \<le> exp (- pi * t\<^sup>2) ^ m" for m
  proof -
    have "real m \<le> (real m + 1)\<^sup>2"
      using mult_nonneg_nonneg[of "real m" "real m"] by (simp add: power2_eq_square algebra_simps)
    then have "pi * t\<^sup>2 * real m \<le> pi * t\<^sup>2 * (real m + 1)\<^sup>2"
      by (intro mult_left_mono) auto
    then show ?thesis by (simp add: exp_of_nat_mult[symmetric] mult.commute)
  qed
qed

lemma eps1_nonneg: "0 < t \<Longrightarrow> 0 \<le> eps1 t"
  unfolding eps1_def by (intro mult_nonneg_nonneg suminf_nonneg summable_eps1) auto

lemma rho_eq_gf: "t \<noteq> 0 \<Longrightarrow> rho t u = gf (pi / t\<^sup>2) u"
  by (simp add: rho_def gf_def)

theorem rho_int_has_sum:
  assumes t: "0 < t"
  shows "(\<lambda>k::int. rho t (v + of_int k)) summable_on UNIV"
  using summable_on_theta[of "pi / t\<^sup>2" v] t by (simp add: rho_eq_gf)

theorem rho_int_bound:
  assumes t: "0 < t"
  shows "\<bar>(\<Sum>\<^sub>\<infinity>k::int. rho t (v + of_int k)) - t\<bar> \<le> t * eps1 t"
proof -
  define b where "b = pi / t\<^sup>2"
  have b: "0 < b" using t by (simp add: b_def)
  have cm0: "cm b 0 = t" using t by (simp add: cm_def b_def real_sqrt_divide)
  have cmS: "2 * cm b (Suc m) = t * (2 * exp (- pi * t\<^sup>2 * (real m + 1)\<^sup>2))" for m
    using t by (simp add: cm_def b_def real_sqrt_divide power_mult_distrib field_simps power2_eq_square)
  have "(\<Sum>m. 2 * cm b (Suc m)) = (\<Sum>m. t * (2 * exp (- pi * t\<^sup>2 * (real m + 1)\<^sup>2)))"
    by (simp only: cmS)
  also have "\<dots> = t * eps1 t"
    unfolding eps1_def using summable_eps1[OF t] by (simp add: suminf_mult)
  finally have "(\<Sum>m. 2 * cm b (Suc m)) = t * eps1 t" .
  moreover have "theta b v = (\<Sum>\<^sub>\<infinity>k::int. rho t (v + of_int k))"
    using t by (simp add: theta_def rho_eq_gf b_def)
  ultimately show ?thesis using theta_bound[OF b, of v] cm0 by simp
qed


end
