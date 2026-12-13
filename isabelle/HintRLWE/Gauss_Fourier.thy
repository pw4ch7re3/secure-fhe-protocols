(*  Title:      Gauss_Fourier.thy
    Fourier coefficients of the periodised Gaussian: for every natural m,
      integral_{-1/2}^{1/2} cos(2 pi m v) theta_b(v) dv = sqrt(pi/b) exp(-(2 pi m)^2/(4b)).
*)

theory Gauss_Fourier
  imports Gauss_Poisson
begin

section \<open>The Fourier transform of the Gaussian\<close>

lemma integrable_std_normal_cos:
  "integrable lborel (\<lambda>x. std_normal_density x * cos (w * x))"
proof (rule Bochner_Integration.integrable_bound[OF integrable_normal_density[where \<mu> = 0 and \<sigma> = 1]])
  show "(\<lambda>x. std_normal_density x * cos (w * x)) \<in> borel_measurable lborel"
    unfolding normal_density_def by measurable
  show "AE x in lborel. norm (std_normal_density x * cos (w * x)) \<le> norm (normal_density 0 1 x)"
    by (auto simp: abs_mult normal_density_nonneg intro!: mult_left_le)
qed simp

lemma integral_std_normal_cos:
  "(\<integral>x. std_normal_density x * cos (w * x) \<partial>lborel) = exp (- w\<^sup>2 / 2)"
proof -
  have int_c: "integrable lborel (\<lambda>x. std_normal_density x *\<^sub>R iexp (w * x))"
  proof (rule Bochner_Integration.integrable_bound[OF integrable_normal_density[where \<mu> = 0 and \<sigma> = 1]])
    show "(\<lambda>x. std_normal_density x *\<^sub>R iexp (w * x)) \<in> borel_measurable lborel"
      unfolding normal_density_def by measurable
    show "AE x in lborel. norm (std_normal_density x *\<^sub>R iexp (w * x)) \<le> norm (normal_density 0 1 x)"
      by (auto simp: normal_density_nonneg)
  qed simp
  have "complex_of_real (exp (- w\<^sup>2 / 2)) = char std_normal_distribution w"
    by (simp add: char_std_normal_distribution)
  also have "\<dots> = (CLINT x|lborel. std_normal_density x *\<^sub>R iexp (w * x))"
    unfolding char_def by (rule integral_density) (auto simp: normal_density_nonneg)
  finally have "exp (- w\<^sup>2 / 2) = Re (CLINT x|lborel. std_normal_density x *\<^sub>R iexp (w * x))"
    by (metis Re_complex_of_real)
  also have "\<dots> = (\<integral>x. Re (std_normal_density x *\<^sub>R iexp (w * x)) \<partial>lborel)"
    by (rule integral_bounded_linear[OF bounded_linear_Re int_c, symmetric])
  also have "\<dots> = (\<integral>x. std_normal_density x * cos (w * x) \<partial>lborel)"
    by (simp add: Re_exp)
  finally show ?thesis ..
qed

lemma gauss_cos:
  assumes b: "0 < b"
  shows "integrable lborel (\<lambda>u. gf b u * cos (w * u))"
    and "(\<integral>u. gf b u * cos (w * u) \<partial>lborel) = sqrt (pi / b) * exp (- w\<^sup>2 / (4 * b))"
proof -
  define c where "c = sqrt (2 * b)"
  have c: "0 < c" "c\<^sup>2 = 2 * b" using b by (simp_all add: c_def)
  have dens: "std_normal_density (c * u) = gf b u / sqrt (2 * pi)" for u
    using c by (simp add: std_normal_density_def gf_def power_mult_distrib field_simps)
  have fun_eq: "(\<lambda>u. std_normal_density (0 + c * u) * cos ((w / c) * (0 + c * u)))
              = (\<lambda>u. (1 / sqrt (2 * pi)) * (gf b u * cos (w * u)))"
    using c by (simp add: dens fun_eq_iff)
  have "integrable lborel (\<lambda>u. std_normal_density (0 + c * u) * cos ((w / c) * (0 + c * u)))"
    using c integrable_std_normal_cos[of "w / c"] by (subst lborel_integrable_real_affine_iff) simp_all
  then have i1: "integrable lborel (\<lambda>u. (1 / sqrt (2 * pi)) * (gf b u * cos (w * u)))"
    by (simp only: fun_eq)
  show int: "integrable lborel (\<lambda>u. gf b u * cos (w * u))"
    using integrable_mult_left[OF i1, of "sqrt (2 * pi)"] by simp
  have "exp (- (w / c)\<^sup>2 / 2) = (\<integral>x. std_normal_density x * cos ((w / c) * x) \<partial>lborel)"
    by (rule integral_std_normal_cos[symmetric])
  also have "\<dots> = c * (\<integral>u. std_normal_density (0 + c * u) * cos ((w / c) * (0 + c * u)) \<partial>lborel)"
    using c by (subst lborel_integral_real_affine[where c = c and t = 0]) auto
  also have "\<dots> = c / sqrt (2 * pi) * (\<integral>u. gf b u * cos (w * u) \<partial>lborel)"
    by (simp only: fun_eq integral_mult_right_zero) simp
  finally have "(\<integral>u. gf b u * cos (w * u) \<partial>lborel) = sqrt (2 * pi) / c * exp (- (w / c)\<^sup>2 / 2)"
    using c by (simp add: field_simps)
  also have "sqrt (2 * pi) / c = sqrt (pi / b)"
    using b by (simp add: c_def real_sqrt_divide[symmetric])
  also have "- (w / c)\<^sup>2 / 2 = - w\<^sup>2 / (4 * b)"
    using c by (simp add: power_divide field_simps)
  finally show "(\<integral>u. gf b u * cos (w * u) \<partial>lborel) = sqrt (pi / b) * exp (- w\<^sup>2 / (4 * b))" .
qed

section \<open>Fourier coefficients of the periodisation\<close>

lemma continuous_on_gser [continuous_intros]: "continuous_on S (gser b n)"
  unfolding gser_def by (intro continuous_intros continuous_on_compose2[OF continuous_on_gf]) auto

lemma cos_shift_nat: "cos (2 * pi * real m * (real i + v)) = cos (2 * pi * real m * v)"
proof -
  have "2 * pi * real m * (real i + v) = 2 * pi * real m * v + 2 * real (m * i) * pi"
    by (simp add: algebra_simps)
  moreover have "cos (2 * real (m * i) * pi) = 1" "sin (2 * real (m * i) * pi) = 0"
    by (rule cos_2npi, rule sin_2npi)
  ultimately show ?thesis by (simp only: cos_add mult_1_right mult_zero_right diff_zero)
qed

lemma cos_shift_nat': "cos (2 * pi * real m * (- real i - 1 + v)) = cos (2 * pi * real m * v)"
proof -
  have "2 * pi * real m * (- real i - 1 + v) = 2 * pi * real m * v - 2 * real (m * (i + 1)) * pi"
    by (simp add: algebra_simps)
  moreover have "cos (2 * real (m * (i + 1)) * pi) = 1" "sin (2 * real (m * (i + 1)) * pi) = 0"
    by (rule cos_2npi, rule sin_2npi)
  ultimately show ?thesis by (simp only: cos_diff mult_1_right mult_zero_right add_0_right)
qed

context
  fixes b :: real and m :: nat
  assumes b: "0 < b"
begin

definition phi :: "real \<Rightarrow> real" where
  "phi u = cos (2 * pi * real m * u) * gf b u"

lemma continuous_on_phi: "continuous_on S phi"
  unfolding phi_def by (intro continuous_intros)

lemma phi_integrable_on: "phi integrable_on {x..y}"
  by (rule integrable_continuous_interval[OF continuous_on_phi])

lemma integral_term:
  "integral {-1/2..1/2} (\<lambda>v. cos (2 * pi * real m * v) * gser b i v)
     = integral {real i - 1/2 .. real i + 1/2} phi + integral {- real i - 3/2 .. - real i - 1/2} phi"
proof -
  have "integral {-1/2..1/2} (\<lambda>v. cos (2 * pi * real m * v) * gser b i v)
      = integral {-1/2..1/2} (phi \<circ> (+) (real i)) + integral {-1/2..1/2} (phi \<circ> (+) (- real i - 1))"
  proof -
    have eq: "(\<lambda>v. cos (2 * pi * real m * v) * gser b i v)
          = (\<lambda>v. (phi \<circ> (+) (real i)) v + (phi \<circ> (+) (- real i - 1)) v)"
    proof (rule ext)
      fix v
      show "cos (2 * pi * real m * v) * gser b i v
            = (phi \<circ> (+) (real i)) v + (phi \<circ> (+) (- real i - 1)) v"
        unfolding o_def phi_def cos_shift_nat cos_shift_nat' gser_def
        by (simp add: algebra_simps)
    qed
    have int: "(phi \<circ> (+) c) integrable_on {-1/2..1/2}" for c
      by (rule integrable_continuous_interval)
         (auto simp: o_def intro!: continuous_on_compose2[OF continuous_on_phi[of UNIV]] continuous_intros)
    show ?thesis unfolding eq by (rule integral_add[OF int int])
  qed
  also have "\<dots> = integral {real i - 1/2 .. real i + 1/2} phi + integral {- real i - 3/2 .. - real i - 1/2} phi"
    by (simp add: integral_shift_Icc_real algebra_simps)
  finally show ?thesis .
qed

lemma integral_partial:
  "(\<Sum>i<N. integral {-1/2..1/2} (\<lambda>v. cos (2 * pi * real m * v) * gser b i v))
     = integral {- real N - 1/2 .. real N - 1/2} phi"
proof (induction N)
  case 0 then show ?case by simp
next
  case (Suc N)
  have c1: "integral {- real N - 3/2 .. - real N - 1/2} phi + integral {- real N - 1/2 .. real N - 1/2} phi
          = integral {- real N - 3/2 .. real N - 1/2} phi"
    by (rule Henstock_Kurzweil_Integration.integral_combine) (auto intro: phi_integrable_on)
  have c2: "integral {- real N - 3/2 .. real N - 1/2} phi + integral {real N - 1/2 .. real N + 1/2} phi
          = integral {- real N - 3/2 .. real N + 1/2} phi"
    by (rule Henstock_Kurzweil_Integration.integral_combine) (auto intro: phi_integrable_on)
  have e1: "- real (Suc N) - 1/2 = - real N - 3/2" "real (Suc N) - 1/2 = real N + 1/2" by simp_all
  show ?case
    unfolding sum.lessThan_Suc Suc.IH by (simp only: integral_term e1) (use c1 c2 in linarith)
qed

lemma uniform_limit_cos_theta:
  "uniform_limit {-1/2..1/2} (\<lambda>N v. \<Sum>i<N. cos (2 * pi * real m * v) * gser b i v)
       (\<lambda>v. cos (2 * pi * real m * v) * theta b v) sequentially"
proof -
  have "uniform_limit {-1/2..1/2} (\<lambda>N v. \<Sum>i<N. cos (2 * pi * real m * v) * gser b i v)
       (\<lambda>v. \<Sum>i. cos (2 * pi * real m * v) * gser b i v) sequentially"
  proof (rule Weierstrass_m_test)
    show "norm (cos (2 * pi * real m * v) * gser b i v) \<le> 2 * exp (b * (2 * (1/2) + 1)) * exp (- 2 * b) ^ i"
      if "v \<in> {-1/2..1/2}" for i v
    proof -
      have "norm (cos (2 * pi * real m * v) * gser b i v) \<le> gser b i v"
        by (simp add: abs_mult gser_nonneg mult_left_le_one_le)
      also have "\<dots> \<le> 2 * exp (b * (2 * (1/2) + 1)) * exp (- 2 * b) ^ i"
        using that b by (intro gser_bound) auto
      finally show ?thesis .
    qed
    show "summable (\<lambda>i. 2 * exp (b * (2 * (1/2) + 1)) * exp (- 2 * b) ^ i)"
      by (rule summable_geom_exp[OF b])
  qed
  moreover have "(\<lambda>v. \<Sum>i. cos (2 * pi * real m * v) * gser b i v) = (\<lambda>v. cos (2 * pi * real m * v) * theta b v)"
    using b by (simp add: fun_eq_iff theta_eq_suminf suminf_mult summable_gser)
  ultimately show ?thesis by simp
qed

lemma gf_integrable_on_UNIV: "gf b integrable_on UNIV"
proof -
  have "integrable lborel (\<lambda>u. gf b u * cos (0 * u))" by (rule gauss_cos(1)[OF b])
  then show ?thesis by (simp add: integrable_on_lborel)
qed

lemma phi_integral_UNIV: "integral UNIV phi = sqrt (pi / b) * exp (- (2 * pi * real m)\<^sup>2 / (4 * b))"
proof -
  have "phi = (\<lambda>u. gf b u * cos ((2 * pi * real m) * u))"
    by (simp add: fun_eq_iff phi_def mult.commute)
  then show ?thesis
    using gauss_cos[OF b, of "2 * pi * real m"] by (simp add: integral_lborel)
qed

lemma tendsto_integral_phi:
  "(\<lambda>N. integral {- real N - 1/2 .. real N - 1/2} phi) \<longlonglongrightarrow> integral UNIV phi"
proof -
  define f where "f N x = (if x \<in> {- real N - 1/2 .. real N - 1/2} then phi x else 0)" for N x
  have "(\<lambda>N. integral UNIV (f N)) \<longlonglongrightarrow> integral UNIV phi"
  proof (rule dominated_convergence(2))
    show "f N integrable_on UNIV" for N
      unfolding f_def by (subst Henstock_Kurzweil_Integration.integrable_restrict_UNIV) (rule phi_integrable_on)
    show "gf b integrable_on UNIV" by (rule gf_integrable_on_UNIV)
    show "norm (f N x) \<le> gf b x" for N x
      by (auto simp: f_def phi_def abs_mult gf_nonneg mult_left_le_one_le)
    show "(\<lambda>N. f N x) \<longlonglongrightarrow> phi x" for x
    proof (rule tendsto_eventually)
      obtain N0 :: nat where "\<bar>x\<bar> + 1 \<le> real N0" using real_arch_simple by blast
      then have "\<forall>N\<ge>N0. f N x = phi x"
        by (auto simp: f_def)
      then show "\<forall>\<^sub>F N in sequentially. f N x = phi x"
        by (auto simp: eventually_sequentially)
    qed
  qed
  moreover have "integral UNIV (f N) = integral {- real N - 1/2 .. real N - 1/2} phi" for N
    unfolding f_def by (rule Henstock_Kurzweil_Integration.integral_restrict_UNIV)
  ultimately show ?thesis by simp
qed

theorem integral_cos_theta:
  "integral {-1/2..1/2} (\<lambda>v. cos (2 * pi * real m * v) * theta b v)
     = sqrt (pi / b) * exp (- (2 * pi * real m)\<^sup>2 / (4 * b))"
proof -
  obtain I J where I: "\<And>N. ((\<lambda>v. \<Sum>i<N. cos (2 * pi * real m * v) * gser b i v) has_integral I N) {-1/2..1/2}"
    and J: "((\<lambda>v. cos (2 * pi * real m * v) * theta b v) has_integral J) {-1/2..1/2}"
    and lim: "I \<longlonglongrightarrow> J"
    by (rule uniform_limit_integral[OF uniform_limit_cos_theta]) (auto intro!: continuous_intros)
  have "I N = integral {- real N - 1/2 .. real N - 1/2} phi" for N
  proof -
    have "I N = integral {-1/2..1/2} (\<lambda>v. \<Sum>i<N. cos (2 * pi * real m * v) * gser b i v)"
      using I[of N] by (rule integral_unique[symmetric])
    also have "\<dots> = (\<Sum>i<N. integral {-1/2..1/2} (\<lambda>v. cos (2 * pi * real m * v) * gser b i v))"
      by (rule integral_sum) (auto intro!: integrable_continuous_interval continuous_intros)
    finally show ?thesis using integral_partial[of N] by simp
  qed
  then have "I = (\<lambda>N. integral {- real N - 1/2 .. real N - 1/2} phi)" by (rule ext)
  then have "I \<longlonglongrightarrow> integral UNIV phi"
    using tendsto_integral_phi by simp
  then have "J = integral UNIV phi" using lim by (rule LIMSEQ_unique[rotated])
  then show ?thesis using J phi_integral_UNIV by (simp add: integral_unique)
qed

end

end
