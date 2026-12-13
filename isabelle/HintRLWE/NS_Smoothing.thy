(*  Title:      NS_Smoothing.thy
    Smoothing for non-spherical Gaussians on Z^n: if the precision matrix Q satisfies
    t^2 Q < I (so the Gaussian is wider than t in every direction) and t is above the
    smoothing parameter of Z^n, then the lattice sum of rho_Q(. + v) hardly depends on v.

    Method: write rho_Q as a continuous mixture of spherical Gaussians of width t,
      rho_t(x - y) * g(y) = rho_Q(x) * exp(-pi (y - M x)^T G (y - M x)),
    with W = t^2 (I - t^2 Q), G = W^-1, M = I - t^2 Q and g(y) = exp(-pi (y^T G y - |y|^2/t^2));
    integrate over y, swap lattice sum and integral, and apply the spherical bound.
*)

theory NS_Smoothing
  imports Quad_Form
begin

section \<open>Auxiliary facts\<close>

lemma pd_scaleR: "pd A \<Longrightarrow> 0 < c \<Longrightarrow> pd (c *\<^sub>R A)"
  by (auto simp: pd_def symm_scaleR qf_scaleR_mat)

lemma pd_symm: "pd A \<Longrightarrow> symm A"
  by (simp add: pd_def)

definition rhoQ :: "real^'n::finite^'n \<Rightarrow> real^'n \<Rightarrow> real" where
  "rhoQ Q x = exp (- pi * qf Q x)"

lemma rhoQ_pos: "0 < rhoQ Q x"
  by (simp add: rhoQ_def)

lemma continuous_on_rhoQ [continuous_intros]: "continuous_on T (rhoQ Q)"
  unfolding rhoQ_def[abs_def] by (intro continuous_intros)

lemma continuous_on_rhov [continuous_intros]: "continuous_on T (rhov t)"
  unfolding rhov_def[abs_def] divide_inverse by (intro continuous_intros)

lemma nn_integral_exp_sq_finite:
  fixes l :: real
  assumes l: "0 < l"
  shows "(\<integral>\<^sup>+u. ennreal (exp (- pi * l * u\<^sup>2)) \<partial>lborel) < \<infinity>"
proof -
  define s where "s = sqrt (1 / (2 * pi * l))"
  have s2: "s\<^sup>2 = 1 / (2 * pi * l)" using l by (simp add: s_def)
  define c where "c = sqrt (1 / l)"
  have c: "0 < c" using l by (simp add: c_def)
  have v: "2 * pi * s\<^sup>2 = 1 / l" using l by (simp add: s2)
  have e: "- (u - 0)\<^sup>2 / (2 * s\<^sup>2) = - pi * l * u\<^sup>2" for u
    using l by (simp add: s2 field_simps)
  have eq: "exp (- pi * l * u\<^sup>2) = c * normal_density 0 s u" for u
  proof -
    have "c * normal_density 0 s u = c * (1 / c * exp (- pi * l * u\<^sup>2))"
      unfolding normal_density_def v e c_def ..
    then show ?thesis using c by simp
  qed
  have "0 < s" using l by (simp add: s_def)
  then have "integrable lborel (\<lambda>u. c * normal_density 0 s u)"
    by (intro integrable_mult_right integrable_normal_density)
  then have "(\<integral>\<^sup>+u. ennreal (c * normal_density 0 s u) \<partial>lborel) \<noteq> \<infinity>"
    by (rule integrableD(2))
  then show ?thesis unfolding eq by (simp add: less_top)
qed

text \<open>Gaussian integrals on @{typ "real^'n"} are finite.\<close>

lemma nn_integral_rhov_scaled_finite:
  fixes l :: real
  assumes l: "0 < l"
  shows "(\<integral>\<^sup>+y. ennreal (exp (- pi * l * (y \<bullet> y))) \<partial>(lborel :: (real^'n::finite) measure)) < \<infinity>"
proof -
  define f where "f = (\<lambda>(b::real^'n) (u::real). exp (- pi * l * u\<^sup>2))"
  have prod: "exp (- pi * l * (y \<bullet> y)) = (\<Prod>b\<in>Basis. f b (y \<bullet> b))" for y :: "real^'n"
  proof -
    have "- pi * l * (y \<bullet> y) = (\<Sum>b\<in>(Basis::(real^'n) set). - pi * l * (y \<bullet> b)\<^sup>2)"
      by (subst euclidean_inner) (simp add: sum_distrib_left power2_eq_square)
    then show ?thesis by (simp add: f_def exp_sum)
  qed
  have "(\<integral>\<^sup>+y. ennreal (exp (- pi * l * (y \<bullet> y))) \<partial>(lborel :: (real^'n) measure))
      = (\<integral>\<^sup>+y. (\<Prod>b\<in>Basis. ennreal (f b (y \<bullet> b))) \<partial>lborel)"
    unfolding prod by (intro nn_integral_cong) (simp add: prod_ennreal f_def)
  also have "\<dots> = (\<Prod>b\<in>(Basis :: (real^'n) set). \<integral>\<^sup>+u. ennreal (f b u) \<partial>lborel)"
    by (rule nn_integral_lborel_prod) (auto simp: f_def)
  also have "\<dots> < \<infinity>"
    using nn_integral_exp_sq_finite[OF l]
    by (simp add: f_def power_less_top_ennreal)
  finally show ?thesis .
qed

lemma nn_integral_lborel_translate:
  fixes c :: "'a::euclidean_space"
  assumes [measurable]: "h \<in> borel_measurable borel"
  shows "(\<integral>\<^sup>+y. h (c + y) \<partial>lborel) = (\<integral>\<^sup>+y. h y \<partial>lborel)"
proof -
  have "(\<integral>\<^sup>+y. h y \<partial>lborel) = (\<integral>\<^sup>+y. h y \<partial>distr lborel borel ((+) c))"
    by (simp add: lborel_distr_plus)
  also have "\<dots> = (\<integral>\<^sup>+y. h (c + y) \<partial>lborel)"
    by (rule nn_integral_distr) auto
  finally show ?thesis ..
qed

section \<open>The mixture identity\<close>

locale ns_setup =
  fixes t :: real and Q :: "real^'n::finite^'n"
  assumes t: "0 < t"
    and wide: "pd (mat 1 - t\<^sup>2 *\<^sub>R Q)"
begin

definition W :: "real^'n^'n" where "W = t\<^sup>2 *\<^sub>R (mat 1 - t\<^sup>2 *\<^sub>R Q)"
definition G :: "real^'n^'n" where "G = minv W"
definition Mv :: "real^'n \<Rightarrow> real^'n" where "Mv x = x - t\<^sup>2 *\<^sub>R (Q *v x)"
definition g :: "real^'n \<Rightarrow> real" where "g y = exp (- pi * (qf G y - (y \<bullet> y) / t\<^sup>2))"
definition K :: ennreal where "K = (\<integral>\<^sup>+y. ennreal (exp (- pi * qf G y)) \<partial>lborel)"

lemma t2: "0 < t\<^sup>2" using t by simp

lemma pdW: "pd W"
  unfolding W_def by (rule pd_scaleR[OF wide t2])

lemma pdG: "pd G"
  unfolding G_def by (rule pd_minv_pd[OF pdW])

lemma symmG: "symm G"
  by (rule pd_symm[OF pdG])

lemma W_vec: "W *v x = t\<^sup>2 *\<^sub>R Mv x"
  by (simp add: W_def Mv_def scaleR_matrix_vector_assoc[symmetric] matrix_vector_mult_diff_rdistrib)

lemma G_Mv: "G *v Mv x = (1 / t\<^sup>2) *\<^sub>R x"
proof -
  have "x = G *v (W *v x)" by (simp add: G_def pd_minv_vec[OF pdW])
  also have "\<dots> = t\<^sup>2 *\<^sub>R (G *v Mv x)" by (simp add: W_vec matrix_vector_mult_scaleR)
  finally have "x = t\<^sup>2 *\<^sub>R (G *v Mv x)" .
  then have "(1 / t\<^sup>2) *\<^sub>R x = (1 / t\<^sup>2) *\<^sub>R (t\<^sup>2 *\<^sub>R (G *v Mv x))" by simp
  also have "\<dots> = G *v Mv x" using t2 by simp
  finally show ?thesis ..
qed

lemma qf_G_shift:
  "qf G (y - Mv x) = qf G y - 2 * (y \<bullet> x) / t\<^sup>2 + (x \<bullet> x) / t\<^sup>2 - qf Q x"
proof -
  have a: "y \<bullet> (G *v Mv x) = (y \<bullet> x) / t\<^sup>2" by (simp add: G_Mv)
  have b: "qf G (Mv x) = (x \<bullet> x) / t\<^sup>2 - qf Q x"
  proof -
    have "qf G (Mv x) = Mv x \<bullet> ((1 / t\<^sup>2) *\<^sub>R x)" by (simp add: qf_def G_Mv)
    also have "\<dots> = (x \<bullet> x - t\<^sup>2 * (x \<bullet> (Q *v x))) / t\<^sup>2"
      by (simp add: Mv_def inner_diff_left inner_commute[of "Q *v x" x] divide_simps)
    also have "\<dots> = (x \<bullet> x) / t\<^sup>2 - qf Q x"
      using t2 by (simp add: qf_def diff_divide_distrib)
    finally show ?thesis .
  qed
  show ?thesis
    by (simp add: qf_diff[OF symmG] a b)
qed

lemma mixture_pointwise:
  "rhov t (x - y) * g y = rhoQ Q x * exp (- pi * qf G (y - Mv x))"
proof -
  have dd: "(x - y) \<bullet> (x - y) = x \<bullet> x - 2 * (y \<bullet> x) + y \<bullet> y"
    by (simp add: inner_diff_left inner_diff_right inner_commute[of x y])
  have h: "- pi * ((x - y) \<bullet> (x - y)) / t\<^sup>2 + - pi * (qf G y - (y \<bullet> y) / t\<^sup>2)
      = - pi * qf Q x + - pi * qf G (y - Mv x)"
    using t2 unfolding dd qf_G_shift by (simp add: field_simps)
  show ?thesis
    unfolding rhov_def g_def rhoQ_def mult_exp_exp h ..
qed

lemma continuous_on_g: "continuous_on T g"
  unfolding g_def[abs_def] divide_inverse by (intro continuous_intros)

lemma g_measurable [measurable]: "g \<in> borel_measurable borel"
  by (rule borel_measurable_continuous_onI[OF continuous_on_g])

lemma expqf_measurable [measurable]: "(\<lambda>y. exp (- pi * qf G y)) \<in> borel_measurable borel"
  by (intro borel_measurable_continuous_onI continuous_intros)

lemma K_finite: "K < \<infinity>"
proof -
  obtain l where l: "0 < l" "\<And>x. l * (x \<bullet> x) \<le> qf G x" using pd_lower[OF pdG] by blast
  have "K \<le> (\<integral>\<^sup>+y. ennreal (exp (- pi * l * (y \<bullet> y))) \<partial>(lborel :: (real^'n) measure))"
    unfolding K_def
  proof (rule nn_integral_mono)
    fix y :: "real^'n"
    have "pi * (l * (y \<bullet> y)) \<le> pi * qf G y" using l(2)[of y] by (simp add: mult_left_mono)
    then show "ennreal (exp (- pi * qf G y)) \<le> ennreal (exp (- pi * l * (y \<bullet> y)))"
      by (intro ennreal_leI) (simp add: mult.assoc)
  qed
  also have "\<dots> < \<infinity>" by (rule nn_integral_rhov_scaled_finite[OF l(1)])
  finally show ?thesis .
qed

lemma K_pos: "K \<noteq> 0"
proof
  assume "K = 0"
  have m: "(\<lambda>y. ennreal (exp (- pi * qf G y))) \<in> borel_measurable lborel"
    by measurable
  have "AE y in lborel. ennreal (exp (- pi * qf G y)) = 0"
    using \<open>K = 0\<close> nn_integral_0_iff_AE[OF m] by (simp add: K_def)
  then have "AE y in (lborel :: (real^'n) measure). False" by simp
  then have "(UNIV :: (real^'n) set) \<in> null_sets lborel"
    using AE_iff_null_sets[of "UNIV :: (real^'n) set" lborel] by simp
  then have "emeasure lborel (UNIV :: (real^'n) set) = 0" by (rule null_setsD1)
  then show False by simp
qed

lemma mixture_integral:
  "(\<integral>\<^sup>+y. ennreal (rhov t (x - y) * g y) \<partial>lborel) = ennreal (rhoQ Q x) * K"
proof -
  have m: "(\<lambda>y. ennreal (exp (- pi * qf G y))) \<in> borel_measurable borel"
    by measurable
  have "(\<integral>\<^sup>+y. ennreal (rhov t (x - y) * g y) \<partial>lborel)
      = (\<integral>\<^sup>+y. ennreal (rhoQ Q x) * ennreal (exp (- pi * qf G (- Mv x + y))) \<partial>lborel)"
    by (intro nn_integral_cong) (simp add: mixture_pointwise ennreal_mult rhoQ_pos less_imp_le)
  also have "\<dots> = ennreal (rhoQ Q x) * (\<integral>\<^sup>+y. ennreal (exp (- pi * qf G (- Mv x + y))) \<partial>lborel)"
    by (rule nn_integral_cmult) measurable
  also have "(\<integral>\<^sup>+y. ennreal (exp (- pi * qf G (- Mv x + y))) \<partial>lborel) = K"
    unfolding K_def by (rule nn_integral_lborel_translate[OF m])
  finally show ?thesis .
qed

lemma rhov_measurable [measurable]: "rhov t \<in> borel_measurable borel"
  by (intro borel_measurable_continuous_onI continuous_on_rhov)

lemma K_LS:
  "K * LS (\<lambda>x. rhoQ Q (x + u))
     = (\<integral>\<^sup>+y. ennreal (g y) * LS (\<lambda>x. rhov t (x + (u - y))) \<partial>lborel)"
proof -
  have "K * LS (\<lambda>x. rhoQ Q (x + u)) = (\<integral>\<^sup>+z. K * ennreal (rhoQ Q (iv z + u)) \<partial>count_space UNIV)"
    unfolding LS_def by (rule nn_integral_cmult[symmetric]) simp
  also have "\<dots> = (\<integral>\<^sup>+z. \<integral>\<^sup>+y. ennreal (rhov t (iv z + u - y) * g y) \<partial>lborel \<partial>count_space UNIV)"
    by (intro nn_integral_cong) (subst mixture_integral, rule mult.commute)
  also have "\<dots> = (\<integral>\<^sup>+y. \<integral>\<^sup>+z. ennreal (rhov t (iv z + u - y) * g y) \<partial>count_space UNIV \<partial>lborel)"
    by (rule nn_integral_count_space_nn_integral[symmetric]) auto
  also have "\<dots> = (\<integral>\<^sup>+y. ennreal (g y) * LS (\<lambda>x. rhov t (x + (u - y))) \<partial>lborel)"
  proof (intro nn_integral_cong)
    fix y :: "real^'n"
    have "(\<integral>\<^sup>+z. ennreal (rhov t (iv z + u - y) * g y) \<partial>count_space UNIV)
        = (\<integral>\<^sup>+z. ennreal (g y) * ennreal (rhov t (iv z + (u - y))) \<partial>count_space UNIV)"
      by (intro nn_integral_cong)
         (simp add: ennreal_mult rhov_pos g_def less_imp_le mult.commute add_diff_eq)
    also have "\<dots> = ennreal (g y) * LS (\<lambda>x. rhov t (x + (u - y)))"
      unfolding LS_def by (rule nn_integral_cmult) simp
    finally show "(\<integral>\<^sup>+z. ennreal (rhov t (iv z + u - y) * g y) \<partial>count_space UNIV)
        = ennreal (g y) * LS (\<lambda>x. rhov t (x + (u - y)))" .
  qed
  finally show ?thesis .
qed

theorem bound:
  assumes e: "eps1 t \<le> 1"
  shows "ennreal ((t * (1 - eps1 t)) ^ CARD('n)) * LS (\<lambda>x. rhoQ Q (x + w))
       \<le> ennreal ((t * (1 + eps1 t)) ^ CARD('n)) * LS (\<lambda>x. rhoQ Q (x + v))"
proof -
  define L where "L = ennreal ((t * (1 - eps1 t)) ^ CARD('n))"
  define U where "U = ennreal ((t * (1 + eps1 t)) ^ CARD('n))"
  define J where "J = (\<integral>\<^sup>+y. ennreal (g y) \<partial>(lborel :: (real^'n) measure))"
  have up: "K * LS (\<lambda>x. rhoQ Q (x + w)) \<le> U * J"
  proof -
    have "K * LS (\<lambda>x. rhoQ Q (x + w)) \<le> (\<integral>\<^sup>+y. U * ennreal (g y) \<partial>lborel)"
      unfolding K_LS U_def
      by (intro nn_integral_mono) (simp add: mult.commute mult_left_mono LS_rhov_bounds(2)[OF t e])
    also have "\<dots> = U * J" unfolding J_def by (rule nn_integral_cmult) simp
    finally show ?thesis .
  qed
  have lo: "L * J \<le> K * LS (\<lambda>x. rhoQ Q (x + v))"
  proof -
    have "L * J = (\<integral>\<^sup>+y. L * ennreal (g y) \<partial>lborel)"
      unfolding J_def by (rule nn_integral_cmult[symmetric]) simp
    also have "\<dots> \<le> K * LS (\<lambda>x. rhoQ Q (x + v))"
      unfolding K_LS L_def
      by (intro nn_integral_mono) (simp add: mult.commute mult_left_mono LS_rhov_bounds(1)[OF t e])
    finally show ?thesis .
  qed
  have "K * (L * LS (\<lambda>x. rhoQ Q (x + w))) = L * (K * LS (\<lambda>x. rhoQ Q (x + w)))"
    by (simp add: ac_simps)
  also have "\<dots> \<le> L * (U * J)" by (rule mult_left_mono[OF up]) simp
  also have "\<dots> = U * (L * J)" by (simp add: ac_simps)
  also have "\<dots> \<le> U * (K * LS (\<lambda>x. rhoQ Q (x + v)))" by (rule mult_left_mono[OF lo]) simp
  also have "\<dots> = K * (U * LS (\<lambda>x. rhoQ Q (x + v)))" by (simp add: ac_simps)
  finally have "K * (L * LS (\<lambda>x. rhoQ Q (x + w))) \<le> K * (U * LS (\<lambda>x. rhoQ Q (x + v)))" .
  then show ?thesis
    unfolding L_def U_def using K_pos K_finite by (simp add: ennreal_mult_le_mult_iff)
qed

end

theorem ns_smoothing:
  fixes Q :: "real^'n::finite^'n"
  assumes "0 < t" "pd (mat 1 - t\<^sup>2 *\<^sub>R Q)" "eps1 t \<le> 1"
  shows "ennreal ((t * (1 - eps1 t)) ^ CARD('n)) * LS (\<lambda>x. rhoQ Q (x + w))
       \<le> ennreal ((t * (1 + eps1 t)) ^ CARD('n)) * LS (\<lambda>x. rhoQ Q (x + v))"
  using ns_setup.bound[OF ns_setup.intro[OF assms(1,2)] assms(3)] .

end
