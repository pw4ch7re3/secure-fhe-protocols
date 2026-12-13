(*  Title:      Lattice_Sums.thy
    Sums over the integer lattice Z^n (n = CARD('n)) of Gaussian functions on R^n,
    and the n-dimensional spherical smoothing bound obtained coordinatewise from the
    one-dimensional Poisson bound.
*)

theory Lattice_Sums
  imports Poisson_Gauss_Bound
begin

section \<open>Integer points and lattice sums\<close>

definition iv :: "('n::finite \<Rightarrow> int) \<Rightarrow> real^'n" where
  "iv z = (\<chi> i. real_of_int (z i))"

lemma iv_nth [simp]: "iv z $ i = real_of_int (z i)"
  by (simp add: iv_def)

lemma iv_add: "iv (\<lambda>i. z i + w i) = iv z + iv w"
  by (simp add: vec_eq_iff)

lemma iv_diff: "iv (\<lambda>i. z i - w i) = iv z - iv w"
  by (simp add: vec_eq_iff)

lemma iv_inj: "iv z = iv w \<longleftrightarrow> z = w"
  by (auto simp: vec_eq_iff fun_eq_iff)

text \<open>Lattice sums of nonnegative functions, as integrals over the counting measure.\<close>

definition LS :: "(real^'n::finite \<Rightarrow> real) \<Rightarrow> ennreal" where
  "LS f = (\<integral>\<^sup>+z. ennreal (f (iv z)) \<partial>count_space UNIV)"

lemma LS_shift_lattice:
  "LS (\<lambda>x. f (x + iv w)) = LS f"
proof -
  have "LS (\<lambda>x. f (x + iv w)) = (\<integral>\<^sup>+z. ennreal (f (iv (\<lambda>i. z i + w i))) \<partial>count_space UNIV)"
    by (simp add: LS_def iv_add)
  also have "\<dots> = LS f"
    unfolding LS_def
    by (rule nn_integral_bij_count_space[where g = "\<lambda>z i. z i + w i"])
       (auto intro!: bij_betwI[where g = "\<lambda>z i. z i - w i"])
  finally show ?thesis .
qed

lemma LS_mono: "(\<And>x. f x \<le> g x) \<Longrightarrow> LS f \<le> LS g"
  unfolding LS_def by (intro nn_integral_mono) (simp add: ennreal_leI)

lemma LS_cmult: "0 \<le> c \<Longrightarrow> LS (\<lambda>x. c * f x) = ennreal c * LS f"
  unfolding LS_def
  by (subst nn_integral_cmult[symmetric]) (auto simp: ennreal_mult' intro!: nn_integral_cong)

section \<open>Spherical Gaussians\<close>

definition rhov :: "real \<Rightarrow> real^'n::finite \<Rightarrow> real" where
  "rhov t x = exp (- pi * (x \<bullet> x) / t\<^sup>2)"

lemma rhov_pos: "0 < rhov t x"
  by (simp add: rhov_def)

lemma rhov_prod: "rhov t x = (\<Prod>i\<in>UNIV. rho t (x $ i))"
proof -
  have "- pi * (x \<bullet> x) / t\<^sup>2 = (\<Sum>i\<in>UNIV. - pi * (x $ i)\<^sup>2 / t\<^sup>2)"
    by (simp add: inner_vec_def sum_divide_distrib sum_distrib_left power2_eq_square)
  then show ?thesis
    by (simp add: rhov_def rho_def exp_sum)
qed

lemma LS_rhov_prod:
  assumes t: "0 < t"
  shows "LS (\<lambda>x. rhov t (x + u)) = ennreal (\<Prod>i\<in>UNIV. \<Sum>\<^sub>\<infinity>k::int. rho t (u $ i + of_int k))"
proof -
  define f where "f i k = rho t (u $ i + of_int k)" for i k
  have f_nn: "0 \<le> f i k" for i k by (simp add: f_def rho_def)
  have f_abs: "Infinite_Set_Sum.abs_summable_on (f i) UNIV" for i
  proof -
    have "f i summable_on UNIV"
      unfolding f_def by (rule rho_int_has_sum[OF t])
    then have "Infinite_Sum.abs_summable_on (f i) UNIV"
      by (rule summable_on_iff_abs_summable_on_real[THEN iffD1])
    then show ?thesis by (rule abs_summable_equivalent[THEN iffD1])
  qed
  have tm: "rhov t (iv z + u) = (\<Prod>i\<in>UNIV. f i (z i))" for z
    by (simp add: rhov_prod f_def add.commute)
  have abs: "Infinite_Set_Sum.abs_summable_on (\<lambda>z. \<Prod>i\<in>UNIV. f i (z i)) (PiE UNIV (\<lambda>_. UNIV))"
    by (rule abs_summable_on_prod_PiE) (auto intro: f_abs)
  then have abs': "Infinite_Set_Sum.abs_summable_on (\<lambda>z. \<Prod>i\<in>UNIV. f i (z i)) UNIV" by simp
  have "LS (\<lambda>x. rhov t (x + u)) = (\<integral>\<^sup>+z. ennreal (\<Prod>i\<in>UNIV. f i (z i)) \<partial>count_space UNIV)"
    by (simp add: LS_def tm)
  also have "\<dots> = ennreal (infsetsum (\<lambda>z. \<Prod>i\<in>UNIV. f i (z i)) UNIV)"
    by (rule nn_integral_conv_infsetsum[OF abs']) (simp add: f_nn prod_nonneg)
  also have "infsetsum (\<lambda>z. \<Prod>i\<in>UNIV. f i (z i)) UNIV = infsum (\<lambda>z. \<Prod>i\<in>UNIV. f i (z i)) UNIV"
    by (rule infsetsum_infsum[OF abs'])
  also have "\<dots> = infsum (\<lambda>z. \<Prod>i\<in>UNIV. f i (z i)) (PiE UNIV (\<lambda>_. UNIV))" by simp
  also have "\<dots> = (\<Prod>i\<in>UNIV. infsum (f i) UNIV)"
  proof (rule infsum_prod_PiE_abs)
    show "Infinite_Sum.abs_summable_on (f i) UNIV" for i
      using f_abs[of i] by (rule abs_summable_equivalent[THEN iffD2])
  qed simp
  finally show ?thesis by (simp add: f_def[abs_def])
qed

theorem LS_rhov_bounds:
  assumes t: "0 < t" and e: "eps1 t \<le> 1"
  shows "ennreal ((t * (1 - eps1 t)) ^ CARD('n)) \<le> LS (\<lambda>x::real^'n. rhov t (x + u))"
    and "LS (\<lambda>x::real^'n. rhov t (x + u)) \<le> ennreal ((t * (1 + eps1 t)) ^ CARD('n))"
proof -
  define F where "F i = (\<Sum>\<^sub>\<infinity>k::int. rho t (u $ i + of_int k))" for i :: 'n
  have b: "t * (1 - eps1 t) \<le> F i \<and> F i \<le> t * (1 + eps1 t)" for i
    using rho_int_bound[OF t, of "u $ i"] by (simp add: F_def algebra_simps abs_le_iff)
  have nn: "0 \<le> t * (1 - eps1 t)" using t e by simp
  have "(\<Prod>i\<in>(UNIV::'n set). t * (1 - eps1 t)) \<le> (\<Prod>i\<in>UNIV. F i)"
    by (rule prod_mono) (use b nn in auto)
  then show "ennreal ((t * (1 - eps1 t)) ^ CARD('n)) \<le> LS (\<lambda>x::real^'n. rhov t (x + u))"
    by (simp add: LS_rhov_prod[OF t] F_def[symmetric] ennreal_leI)
  have "(\<Prod>i\<in>UNIV. F i) \<le> (\<Prod>i\<in>(UNIV::'n set). t * (1 + eps1 t))"
    by (rule prod_mono) (use b nn in \<open>auto intro: order_trans\<close>)
  then show "LS (\<lambda>x::real^'n. rhov t (x + u)) \<le> ennreal ((t * (1 + eps1 t)) ^ CARD('n))"
    by (simp add: LS_rhov_prod[OF t] F_def[symmetric] ennreal_leI)
qed

end
