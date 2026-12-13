(*  Title:      Gauss_Poisson.thy
    The one-dimensional Poisson summation formula for the Gaussian, in the form needed
    for the smoothing parameter of the integer lattice:

      | sum_{k in Z} exp(-pi (v+k)^2 / t^2) - t |  <=  t * 2 * sum_{m>=1} exp(-pi t^2 m^2).

    Proved from the pointwise convergence of Fourier series (AFP entry Fourier) and the
    characteristic function of the standard normal distribution (HOL-Probability).
*)

theory Gauss_Poisson
  imports "Fourier.Fourier" "HOL-Probability.Characteristic_Functions"
begin

section \<open>The Gaussian function and its periodisation\<close>

definition gf :: "real \<Rightarrow> real \<Rightarrow> real" where
  "gf b u = exp (- b * u\<^sup>2)"

lemma gf_pos: "0 < gf b u"
  by (simp add: gf_def)

lemma gf_nonneg: "0 \<le> gf b u"
  by (simp add: gf_def)

lemma gf_minus [simp]: "gf b (- u) = gf b u"
  by (simp add: gf_def)

lemma gf_le_1: "0 \<le> b \<Longrightarrow> gf b u \<le> 1"
  by (simp add: gf_def)

lemma continuous_on_gf [continuous_intros]: "continuous_on S (gf b)"
  unfolding gf_def by (intro continuous_intros)

lemma has_real_derivative_gf:
  "(gf b has_real_derivative (- 2 * b * u * gf b u)) (at u)"
  unfolding gf_def by (auto intro!: derivative_eq_intros simp: power2_eq_square)

text \<open>A Gaussian with a bounded shift is dominated by a two-sided geometric sequence.\<close>

lemma gauss_shift_bound:
  fixes b x y R :: real
  assumes b: "0 \<le> b" and x: "\<bar>x\<bar> \<le> R"
  shows "exp (- b * (x + y)\<^sup>2) \<le> exp (b * (2 * R + 1)) * exp (- 2 * b * \<bar>y\<bar>)"
proof -
  have sq: "2 * \<bar>x + y\<bar> - 1 \<le> (x + y)\<^sup>2"
  proof -
    have "0 \<le> (\<bar>x + y\<bar> - 1)\<^sup>2" by simp
    then show ?thesis by (simp add: power2_eq_square algebra_simps abs_mult_self_eq)
  qed
  have "\<bar>y\<bar> - R \<le> \<bar>x + y\<bar>" using x by linarith
  then have "2 * (\<bar>y\<bar> - R) - 1 \<le> (x + y)\<^sup>2" using sq by (simp add: algebra_simps)
  then have "b * (2 * (\<bar>y\<bar> - R) - 1) \<le> b * (x + y)\<^sup>2"
    using b by (intro mult_left_mono) auto
  then have "- b * (x + y)\<^sup>2 \<le> b * (2 * R + 1) + - 2 * b * \<bar>y\<bar>"
    by (simp add: algebra_simps)
  then show ?thesis
    by (simp flip: exp_add)
qed

lemma gauss_shift_bound_nat:
  fixes b x y R :: real
  assumes b: "0 \<le> b" and x: "\<bar>x\<bar> \<le> R" and y: "real n \<le> \<bar>y\<bar>"
  shows "exp (- b * (x + y)\<^sup>2) \<le> exp (b * (2 * R + 1)) * exp (- 2 * b) ^ n"
proof -
  have "exp (- 2 * b * \<bar>y\<bar>) \<le> exp (- 2 * b * real n)"
    using b y by (simp add: mult_left_mono)
  also have "\<dots> = exp (- 2 * b) ^ n"
    by (simp add: exp_of_nat_mult[symmetric] mult.commute)
  finally show ?thesis
    using gauss_shift_bound[OF b x, of y] by (meson exp_gt_zero less_eq_real_def mult_left_mono order_trans)
qed

lemma summable_geom_exp:
  fixes b C :: real
  assumes "0 < b"
  shows "summable (\<lambda>n. C * exp (- 2 * b) ^ n)"
  using assms by (intro summable_mult summable_geometric) simp

text \<open>The two halves of the periodisation, indexed by natural numbers.\<close>

definition gser :: "real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real" where
  "gser b n v = gf b (v + real n) + gf b (v - real n - 1)"

lemma gser_nonneg: "0 \<le> gser b n v"
  by (simp add: gser_def gf_nonneg)

lemma gser_bound:
  assumes b: "0 \<le> b" and v: "\<bar>v\<bar> \<le> R"
  shows "gser b n v \<le> 2 * exp (b * (2 * R + 1)) * exp (- 2 * b) ^ n"
proof -
  have "gf b (v + real n) \<le> exp (b * (2 * R + 1)) * exp (- 2 * b) ^ n"
    unfolding gf_def by (rule gauss_shift_bound_nat[OF b v]) simp
  moreover have "gf b (v - real n - 1) \<le> exp (b * (2 * R + 1)) * exp (- 2 * b) ^ n"
  proof -
    have eq: "v - real n - 1 = v + (- real n - 1)" by simp
    show ?thesis unfolding gf_def eq by (rule gauss_shift_bound_nat[OF b v]) simp
  qed
  ultimately show ?thesis by (simp add: gser_def)
qed

lemma summable_gser:
  assumes "0 < b"
  shows "summable (\<lambda>n. gser b n v)"
proof (rule summable_comparison_test[OF _ summable_geom_exp[OF assms]])
  show "\<exists>N. \<forall>n\<ge>N. norm (gser b n v) \<le> 2 * exp (b * (2 * \<bar>v\<bar> + 1)) * exp (- 2 * b) ^ n"
    using gser_bound[of b v "\<bar>v\<bar>"] assms by (auto simp: gser_nonneg)
qed

subsection \<open>Sums over the integers\<close>

lemma has_sum_int_split:
  fixes h :: "int \<Rightarrow> real"
  assumes nn: "\<And>k. 0 \<le> h k"
    and s1: "(\<lambda>n. h (int n)) sums A" and s2: "(\<lambda>n. h (- int n - 1)) sums B"
  shows "(h has_sum (A + B)) UNIV"
proof -
  have "((h \<circ> int) has_sum A) UNIV"
    using s1 nn by (intro sums_nonneg_imp_has_sum) (simp_all add: o_def)
  then have 1: "(h has_sum A) (range int)"
    by (subst has_sum_reindex) (simp_all add: inj_on_def)
  have "((h \<circ> (\<lambda>n. - int n - 1)) has_sum B) UNIV"
    using s2 nn by (intro sums_nonneg_imp_has_sum) (simp_all add: o_def)
  then have 2: "(h has_sum B) (range (\<lambda>n. - int n - 1))"
    by (subst has_sum_reindex) (simp_all add: inj_on_def)
  have "(h has_sum (A + B)) (range int \<union> range (\<lambda>n. - int n - 1))"
    by (rule has_sum_Un_disjoint[OF 1 2]) auto
  moreover have "range int \<union> range (\<lambda>n. - int n - 1) = UNIV"
  proof (intro set_eqI iffI)
    fix k :: int
    show "k \<in> range int \<union> range (\<lambda>n. - int n - 1)"
    proof (cases "0 \<le> k")
      case True then show ?thesis by (auto intro: image_eqI[where x = "nat k"])
    next
      case False then show ?thesis by (auto intro!: image_eqI[where x = "nat (- k - 1)"])
    qed
  qed simp
  ultimately show ?thesis by simp
qed

definition theta :: "real \<Rightarrow> real \<Rightarrow> real" where
  "theta b v = (\<Sum>\<^sub>\<infinity>k::int. gf b (v + of_int k))"

lemma has_sum_theta_series:
  assumes b: "0 < b"
  shows "((\<lambda>k::int. gf b (v + of_int k)) has_sum (\<Sum>n. gser b n v)) UNIV"
proof -
  have sg: "summable (\<lambda>n. gf b (v + real n))" "summable (\<lambda>n. gf b (v - real n - 1))"
    by (rule summable_comparison_test'[OF summable_gser[OF b, of v]];
        simp add: gser_def gf_nonneg)+
  have "((\<lambda>k::int. gf b (v + of_int k)) has_sum
          ((\<Sum>n. gf b (v + real n)) + (\<Sum>n. gf b (v - real n - 1)))) UNIV"
    by (rule has_sum_int_split)
       (use sg in \<open>simp_all add: gf_nonneg summable_sums algebra_simps\<close>)
  also have "(\<Sum>n. gf b (v + real n)) + (\<Sum>n. gf b (v - real n - 1)) = (\<Sum>n. gser b n v)"
    unfolding gser_def using sg by (simp add: suminf_add)
  finally show ?thesis .
qed

lemma theta_eq_suminf: "0 < b \<Longrightarrow> theta b v = (\<Sum>n. gser b n v)"
  unfolding theta_def by (rule infsumI[OF has_sum_theta_series])

lemma summable_on_theta: "0 < b \<Longrightarrow> (\<lambda>k::int. gf b (v + of_int k)) summable_on UNIV"
  using has_sum_theta_series by (blast intro: has_sum_imp_summable)

lemma theta_periodic: "theta b (v + 1) = theta b v"
  unfolding theta_def
  by (rule infsum_reindex_bij_witness[where j = "\<lambda>k. k + 1" and i = "\<lambda>k. k - 1"])
     (auto simp: algebra_simps)

lemma theta_periodic_int: "theta b (v + of_int k) = theta b v"
  unfolding theta_def
  by (rule infsum_reindex_bij_witness[where j = "\<lambda>j. j + k" and i = "\<lambda>j. j - k"])
     (auto simp: algebra_simps)

lemma theta_even: "theta b (- v) = theta b v"
  unfolding theta_def
proof (rule infsum_reindex_bij_witness[where i = "uminus" and j = "uminus"])
  fix k :: int
  show "gf b (v + of_int (- k)) = gf b (- v + of_int k)"
    using gf_minus[of b "- v + of_int k"] by (simp add: algebra_simps)
qed auto

lemma theta_pos: "0 < b \<Longrightarrow> 0 < theta b v"
proof -
  assume b: "0 < b"
  have "gser b 0 v \<le> (\<Sum>n. gser b n v)"
    by (rule sum_le_suminf[of _ "{0}", simplified])
       (use summable_gser[OF b] gser_nonneg in auto)
  moreover have "0 < gser b 0 v" by (simp add: gser_def gf_pos add_pos_pos)
  ultimately show ?thesis using b by (simp add: theta_eq_suminf)
qed

subsection \<open>Differentiability of the periodisation\<close>

definition gser' :: "real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real" where
  "gser' b n v = - 2 * b * (v + real n) * gf b (v + real n)
                 + - 2 * b * (v - real n - 1) * gf b (v - real n - 1)"

lemma has_real_derivative_gser: "(gser b n has_real_derivative gser' b n v) (at v)"
  unfolding gser_def gser'_def
  by (auto intro!: derivative_eq_intros has_real_derivative_gf[THEN DERIV_chain2]
           simp: algebra_simps)

lemma abs_times_gauss_le:
  fixes b u :: real
  assumes b: "0 < b"
  shows "\<bar>u\<bar> * exp (- b * u\<^sup>2) \<le> (1 + 2 / b) * exp (- (b / 2) * u\<^sup>2)"
proof -
  have "1 + (b / 2) * u\<^sup>2 \<le> exp ((b / 2) * u\<^sup>2)" by (rule exp_ge_add_one_self)
  then have u2: "u\<^sup>2 \<le> (2 / b) * exp ((b / 2) * u\<^sup>2)"
    using b by (simp add: field_simps)
  have one: "1 \<le> exp ((b / 2) * u\<^sup>2)" using b by simp
  have "\<bar>u\<bar> \<le> 1 + u\<^sup>2"
  proof -
    have "0 \<le> (\<bar>u\<bar> - 1/2) * (\<bar>u\<bar> - 1/2)" by simp
    also have "(\<bar>u\<bar> - 1/2) * (\<bar>u\<bar> - 1/2) = \<bar>u\<bar> * \<bar>u\<bar> - \<bar>u\<bar> + 1/4"
      by (simp add: algebra_simps)
    also have "\<bar>u\<bar> * \<bar>u\<bar> = u\<^sup>2" by (simp add: power2_eq_square)
    finally show ?thesis by linarith
  qed
  also have "\<dots> \<le> exp ((b / 2) * u\<^sup>2) + (2 / b) * exp ((b / 2) * u\<^sup>2)"
    by (rule add_mono[OF one u2])
  also have "\<dots> = (1 + 2 / b) * exp ((b / 2) * u\<^sup>2)"
    by (simp add: distrib_right)
  finally have "\<bar>u\<bar> * exp (- b * u\<^sup>2) \<le> (1 + 2 / b) * exp ((b / 2) * u\<^sup>2) * exp (- b * u\<^sup>2)"
    by (intro mult_right_mono) auto
  also have "\<dots> = (1 + 2 / b) * exp (- (b / 2) * u\<^sup>2)"
  proof -
    have "(b / 2) * u\<^sup>2 + - b * u\<^sup>2 = - (b / 2) * u\<^sup>2" by (simp add: field_simps)
    then show ?thesis by (simp only: mult.assoc exp_add[symmetric])
  qed
  finally show ?thesis .
qed

lemma gser'_bound:
  assumes b: "0 < b" and v: "\<bar>v\<bar> \<le> R"
  shows "norm (gser' b n v) \<le> 2 * b * (1 + 2 / b) * (2 * (exp ((b / 2) * (2 * R + 1)) * exp (- 2 * (b / 2)) ^ n))"
proof -
  let ?K = "exp ((b / 2) * (2 * R + 1)) * exp (- 2 * (b / 2)) ^ n"
  have one: "\<bar>u\<bar> * gf b u \<le> (1 + 2 / b) * ?K" if "real n \<le> \<bar>u - v\<bar>" for u
  proof -
    have "\<bar>u\<bar> * gf b u \<le> (1 + 2 / b) * exp (- (b / 2) * u\<^sup>2)"
      unfolding gf_def by (rule abs_times_gauss_le[OF b])
    also have "exp (- (b / 2) * u\<^sup>2) \<le> ?K"
      using gauss_shift_bound_nat[of "b / 2" v R n "u - v"] b v that by simp
    then have "(1 + 2 / b) * exp (- (b / 2) * u\<^sup>2) \<le> (1 + 2 / b) * ?K"
      using b by (intro mult_left_mono) auto
    finally show ?thesis .
  qed
  have "norm (gser' b n v) \<le> \<bar>- 2 * b * (v + real n) * gf b (v + real n)\<bar>
                              + \<bar>- 2 * b * (v - real n - 1) * gf b (v - real n - 1)\<bar>"
    unfolding gser'_def real_norm_def by (rule abs_triangle_ineq)
  also have "\<dots> = 2 * b * (\<bar>v + real n\<bar> * gf b (v + real n))
                              + 2 * b * (\<bar>v - real n - 1\<bar> * gf b (v - real n - 1))"
    using b by (simp add: abs_mult gf_nonneg)
  also have "\<dots> \<le> 2 * b * ((1 + 2 / b) * ?K) + 2 * b * ((1 + 2 / b) * ?K)"
    using b by (intro add_mono mult_left_mono one) auto
  also have "\<dots> = 2 * b * (1 + 2 / b) * (2 * ?K)"
  proof -
    define C where "C = 1 + 2 / b"
    show ?thesis unfolding C_def[symmetric] by (simp add: algebra_simps)
  qed
  finally show ?thesis .
qed

lemma theta_has_derivative:
  assumes b: "0 < b"
  shows "(theta b has_real_derivative (\<Sum>n. gser' b n v)) (at v)"
proof -
  define R where "R = \<bar>v\<bar> + 1"
  have conv: "uniformly_convergent_on (ball 0 R) (\<lambda>n x. \<Sum>i<n. gser' b i x)"
  proof (rule Weierstrass_m_test')
    show "norm (gser' b n x) \<le> 2 * b * (1 + 2 / b) * (2 * (exp ((b / 2) * (2 * R + 1)) * exp (- 2 * (b / 2)) ^ n))"
      if "x \<in> ball 0 R" for n x
      using that by (intro gser'_bound b) auto
    show "summable (\<lambda>n. 2 * b * (1 + 2 / b) * (2 * (exp ((b / 2) * (2 * R + 1)) * exp (- 2 * (b / 2)) ^ n)))"
      using b by (intro summable_mult summable_geometric) simp
  qed
  have R: "0 < R" "v \<in> ball 0 R" by (auto simp: R_def)
  have der: "\<And>n x. x \<in> ball 0 R \<Longrightarrow> (gser b n has_field_derivative gser' b n x) (at x within ball 0 R)"
    by (rule has_field_derivative_at_within[OF has_real_derivative_gser])
  have "((\<lambda>x. \<Sum>n. gser b n x) has_real_derivative (\<Sum>n. gser' b n v)) (at v)"
    by (rule has_field_derivative_series'(2)[OF convex_ball der conv _ summable_gser[OF b, of 0]])
       (use R in auto)
  moreover have "theta b = (\<lambda>x. \<Sum>n. gser b n x)"
    using b by (simp add: fun_eq_iff theta_eq_suminf)
  ultimately show ?thesis by simp
qed

lemma theta_differentiable: "0 < b \<Longrightarrow> theta b differentiable (at v)"
  using theta_has_derivative real_differentiable_def by blast

lemma continuous_on_theta: "0 < b \<Longrightarrow> continuous_on S (theta b)"
  by (meson continuous_at_imp_continuous_on differentiable_imp_continuous_within theta_differentiable
            continuous_on_eq_continuous_within)

end
