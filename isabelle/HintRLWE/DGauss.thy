(*  Title:      DGauss.thy
    Discrete Gaussians on Z^n with an arbitrary positive definite precision matrix, and
    a "domination" toolkit: if p >= alpha * q pointwise, then any game run on p
    differs from the same game run on q by at most 1 - alpha.
*)

theory DGauss
  imports NS_Smoothing "FHE_Base.Prob_Distance"
begin

section \<open>Domination of subprobability distributions\<close>

definition dominates :: "real \<Rightarrow> 'a spmf \<Rightarrow> 'a spmf \<Rightarrow> bool" where
  "dominates \<alpha> p q \<longleftrightarrow> (\<forall>x. \<alpha> * spmf q x \<le> spmf p x)"

lemma dominates_refl: "dominates 1 p p"
  by (simp add: dominates_def)

lemma dominates_mono: "dominates \<alpha> p q \<Longrightarrow> \<beta> \<le> \<alpha> \<Longrightarrow> dominates \<beta> p q"
  unfolding dominates_def by (meson mult_right_mono order_trans pmf_nonneg)

lemma dominates_trans:
  assumes "dominates \<alpha> p q" "dominates \<beta> q r" "0 \<le> \<alpha>"
  shows "dominates (\<alpha> * \<beta>) p r"
  unfolding dominates_def
proof
  fix x
  have "\<alpha> * \<beta> * spmf r x = \<alpha> * (\<beta> * spmf r x)" by simp
  also have "\<dots> \<le> \<alpha> * spmf q x" using assms(2,3) by (simp add: dominates_def mult_left_mono)
  also have "\<dots> \<le> spmf p x" using assms(1) by (simp add: dominates_def)
  finally show "\<alpha> * \<beta> * spmf r x \<le> spmf p x" .
qed

lemma dominates_nn_integral:
  assumes d: "dominates \<alpha> p q" and a: "0 \<le> \<alpha>"
  shows "ennreal \<alpha> * (\<integral>\<^sup>+x. h x \<partial>measure_spmf q) \<le> (\<integral>\<^sup>+x. h x \<partial>measure_spmf p)"
proof -
  have "ennreal \<alpha> * (\<integral>\<^sup>+x. h x \<partial>measure_spmf q)
      = (\<integral>\<^sup>+x. ennreal \<alpha> * (ennreal (spmf q x) * h x) \<partial>count_space UNIV)"
    by (simp add: nn_integral_measure_spmf nn_integral_cmult)
  also have "\<dots> \<le> (\<integral>\<^sup>+x. ennreal (spmf p x) * h x \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix x
    have "ennreal \<alpha> * ennreal (spmf q x) \<le> ennreal (spmf p x)"
      using d a by (simp add: dominates_def ennreal_mult[symmetric] ennreal_leI)
    then show "ennreal \<alpha> * (ennreal (spmf q x) * h x) \<le> ennreal (spmf p x) * h x"
      by (simp add: mult.assoc[symmetric] mult_right_mono)
  qed
  also have "\<dots> = (\<integral>\<^sup>+x. h x \<partial>measure_spmf p)" by (simp add: nn_integral_measure_spmf)
  finally show ?thesis .
qed

lemma ennreal_mult_le_real:
  assumes "ennreal a * ennreal b \<le> ennreal c" "0 \<le> a" "0 \<le> b" "0 \<le> c"
  shows "a * b \<le> c"
  using assms by (simp add: ennreal_mult[symmetric])

lemma dominates_bind_left:
  assumes "dominates \<alpha> p q" "0 \<le> \<alpha>"
  shows "dominates \<alpha> (bind_spmf p f) (bind_spmf q f)"
  unfolding dominates_def
proof
  fix y
  have "ennreal \<alpha> * ennreal (spmf (bind_spmf q f) y) \<le> ennreal (spmf (bind_spmf p f) y)"
    unfolding ennreal_spmf_bind by (rule dominates_nn_integral[OF assms])
  then show "\<alpha> * spmf (bind_spmf q f) y \<le> spmf (bind_spmf p f) y"
    using assms(2) by (rule ennreal_mult_le_real) simp_all
qed

lemma dominates_bind_right:
  assumes d: "\<And>x. x \<in> set_spmf p \<Longrightarrow> dominates \<alpha> (f x) (g x)" and a: "0 \<le> \<alpha>"
  shows "dominates \<alpha> (bind_spmf p f) (bind_spmf p g)"
  unfolding dominates_def
proof
  fix y
  have "ennreal \<alpha> * ennreal (spmf (bind_spmf p g) y)
      = (\<integral>\<^sup>+x. ennreal \<alpha> * ennreal (spmf (g x) y) \<partial>measure_spmf p)"
    unfolding ennreal_spmf_bind by (simp add: nn_integral_cmult)
  also have "\<dots> \<le> (\<integral>\<^sup>+x. ennreal (spmf (f x) y) \<partial>measure_spmf p)"
  proof (rule nn_integral_mono_AE)
    show "AE x in measure_spmf p. ennreal \<alpha> * ennreal (spmf (g x) y) \<le> ennreal (spmf (f x) y)"
      using d a
      by (auto simp: AE_measure_spmf_iff dominates_def ennreal_mult[symmetric] intro!: ennreal_leI)
  qed
  also have "\<dots> = ennreal (spmf (bind_spmf p f) y)" by (simp add: ennreal_spmf_bind)
  finally show "\<alpha> * spmf (bind_spmf p g) y \<le> spmf (bind_spmf p f) y"
    using a by (rule ennreal_mult_le_real) simp_all
qed

lemma dominates_map:
  assumes "dominates \<alpha> p q" "0 \<le> \<alpha>"
  shows "dominates \<alpha> (map_spmf f p) (map_spmf f q)"
  unfolding map_spmf_conv_bind_spmf by (rule dominates_bind_left[OF assms])

subsection \<open>From domination to a bound on distinguishing advantage\<close>

lemma integrable_spmf_bounded:
  fixes h :: "'a \<Rightarrow> real"
  assumes "\<And>x. 0 \<le> h x" "\<And>x. h x \<le> 1"
  shows "integrable (measure_spmf p) h"
  by (rule measure_spmf.integrable_const_bound[where B = 1]) (use assms in auto)

lemma dominates_integral:
  fixes h :: "'a \<Rightarrow> real"
  assumes d: "dominates \<alpha> p q" and a: "0 \<le> \<alpha>"
    and h: "\<And>x. 0 \<le> h x" "\<And>x. h x \<le> 1"
  shows "\<alpha> * (\<integral>x. h x \<partial>measure_spmf q) \<le> (\<integral>x. h x \<partial>measure_spmf p)"
proof -
  have fin: "(\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf p) < \<infinity>"
  proof -
    have "(\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf p) \<le> (\<integral>\<^sup>+x. 1 \<partial>measure_spmf p)"
      using h by (intro nn_integral_mono) simp
    also have "\<dots> \<le> 1" by (simp add: measure_spmf.emeasure_space_le_1)
    finally show ?thesis by (simp add: le_less_trans)
  qed
  have ip: "(\<integral>x. h x \<partial>measure_spmf p) = enn2real (\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf p)"
    using h by (intro integral_eq_nn_integral) auto
  have iq: "(\<integral>x. h x \<partial>measure_spmf q) = enn2real (\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf q)"
    using h by (intro integral_eq_nn_integral) auto
  have "ennreal \<alpha> * (\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf q) \<le> (\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf p)"
    by (rule dominates_nn_integral[OF d a])
  then have "enn2real (ennreal \<alpha> * (\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf q))
      \<le> enn2real (\<integral>\<^sup>+x. ennreal (h x) \<partial>measure_spmf p)"
    using fin by (intro enn2real_mono) auto
  then show ?thesis using a by (simp add: ip iq enn2real_mult)
qed

lemma integral_measure_spmf_one:
  "lossless_spmf p \<Longrightarrow> (\<integral>x. (1::real) \<partial>measure_spmf p) = 1"
  by (simp add: lossless_spmf_def weight_spmf_def)

theorem dominates_bind_diff:
  assumes lp: "lossless_spmf p" and lq: "lossless_spmf q"
    and d: "dominates \<alpha> p q" and a: "0 \<le> \<alpha>" "\<alpha> \<le> 1"
  shows "\<bar>spmf (bind_spmf p f) y - spmf (bind_spmf q f) y\<bar> \<le> 1 - \<alpha>"
proof -
  define w where "w x = spmf (f x) y" for x
  have w: "0 \<le> w x" "w x \<le> 1" for x by (simp_all add: w_def pmf_le_1)
  have w': "0 \<le> 1 - w x" "1 - w x \<le> 1" for x using w[of x] by simp_all
  define P where "P = (\<integral>x. w x \<partial>measure_spmf p)"
  define Qv where "Qv = (\<integral>x. w x \<partial>measure_spmf q)"
  have P: "spmf (bind_spmf p f) y = P" by (simp add: spmf_bind P_def w_def)
  have Q: "spmf (bind_spmf q f) y = Qv" by (simp add: spmf_bind Qv_def w_def)
  have intp: "integrable (measure_spmf p) w" "integrable (measure_spmf q) w"
    by (rule integrable_spmf_bounded[OF w])+
  have Q1: "Qv \<le> 1"
  proof -
    have "Qv \<le> (\<integral>x. 1 \<partial>measure_spmf q)"
      unfolding Qv_def using intp w by (intro integral_mono) auto
    then show ?thesis using lq by (simp add: lossless_spmf_def)
  qed
  have Q0: "0 \<le> Qv" unfolding Qv_def using w by simp
  have c1: "\<alpha> * Qv \<le> P"
    unfolding P_def Qv_def by (rule dominates_integral[OF d a(1) w])
  have c2: "\<alpha> * (1 - Qv) \<le> 1 - P"
  proof -
    have "\<alpha> * (\<integral>x. 1 - w x \<partial>measure_spmf q) \<le> (\<integral>x. 1 - w x \<partial>measure_spmf p)"
      by (rule dominates_integral[OF d a(1) w'])
    moreover have "(\<integral>x. 1 - w x \<partial>measure_spmf q) = 1 - Qv"
      using intp lq by (simp add: Qv_def lossless_spmf_def)
    moreover have "(\<integral>x. 1 - w x \<partial>measure_spmf p) = 1 - P"
      using intp lp by (simp add: P_def lossless_spmf_def)
    ultimately show ?thesis by simp
  qed
  have "Qv - P \<le> 1 - \<alpha>"
  proof -
    have "Qv - P \<le> (1 - \<alpha>) * Qv" using c1 by (simp add: algebra_simps)
    also have "\<dots> \<le> 1 - \<alpha>" using Q1 a by (simp add: mult_left_le)
    finally show ?thesis .
  qed
  moreover have "P - Qv \<le> 1 - \<alpha>"
  proof -
    have "P - Qv \<le> (1 - \<alpha>) * (1 - Qv)" using c2 by (simp add: algebra_simps)
    also have "\<dots> \<le> 1 - \<alpha>" using Q0 a by (simp add: mult_left_le)
    finally show ?thesis .
  qed
  ultimately show ?thesis by (simp add: P Q abs_le_iff)
qed

lemma bind_spmf_diff_le:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<bar>spmf (f x) y - spmf (g x) y\<bar> \<le> \<epsilon>" "0 \<le> \<epsilon>"
  shows "\<bar>spmf (bind_spmf p f) y - spmf (bind_spmf p g) y\<bar> \<le> \<epsilon>"
proof -
  have i: "integrable (measure_spmf p) (\<lambda>x. spmf (f x) y)" "integrable (measure_spmf p) (\<lambda>x. spmf (g x) y)"
    by (rule integrable_spmf_bounded; simp add: pmf_le_1)+
  have "\<bar>spmf (bind_spmf p f) y - spmf (bind_spmf p g) y\<bar>
      = \<bar>\<integral>x. spmf (f x) y - spmf (g x) y \<partial>measure_spmf p\<bar>"
    using i by (simp add: spmf_bind)
  also have "\<dots> \<le> (\<integral>x. \<bar>spmf (f x) y - spmf (g x) y\<bar> \<partial>measure_spmf p)"
    by (rule integral_abs_bound[unfolded real_norm_def])
  also have "\<dots> \<le> (\<integral>x. \<epsilon> \<partial>measure_spmf p)"
    using i assms
    by (intro integral_mono_AE) (auto simp: AE_measure_spmf_iff)
  also have "\<dots> = \<epsilon> * weight_spmf p" by (simp add: weight_spmf_def)
  also have "\<dots> \<le> \<epsilon>" using assms(2) by (simp add: mult_left_le weight_spmf_le_1)
  finally show ?thesis .
qed

subsection \<open>Domination from a bounded likelihood ratio\<close>

lemma nn_integral_spmf_lossless:
  "lossless_spmf p \<Longrightarrow> (\<integral>\<^sup>+x. ennreal (spmf p x) \<partial>count_space UNIV) = 1"
  by (simp add: weight_spmf_eq_nn_integral_spmf[symmetric] lossless_spmf_def)

theorem dominates_ratio:
  assumes lp: "lossless_spmf p" and lq: "lossless_spmf q"
    and eq: "\<And>x. spmf p x = spmf q x * r x"
    and r: "\<And>x x'. \<gamma> * r x' \<le> r x" and g: "0 \<le> \<gamma>" and r0: "\<And>x. 0 \<le> r x"
  shows "dominates \<gamma> p q"
  unfolding dominates_def
proof
  fix x
  have "ennreal \<gamma> = ennreal \<gamma> * (\<integral>\<^sup>+y. ennreal (spmf p y) \<partial>count_space UNIV)"
    by (simp add: nn_integral_spmf_lossless[OF lp])
  also have "\<dots> = (\<integral>\<^sup>+y. ennreal (spmf q y) * ennreal (\<gamma> * r y) \<partial>count_space UNIV)"
    using g r0 by (simp add: nn_integral_cmult[symmetric] eq ennreal_mult[symmetric] ac_simps)
  also have "\<dots> \<le> (\<integral>\<^sup>+y. ennreal (spmf q y) * ennreal (r x) \<partial>count_space UNIV)"
    using r by (intro nn_integral_mono mult_left_mono ennreal_leI) (auto simp: r0)
  also have "\<dots> = ennreal (r x)"
    by (simp add: nn_integral_multc nn_integral_spmf_lossless[OF lq])
  finally have "\<gamma> \<le> r x" using r0 by (simp add: ennreal_le_iff)
  then show "\<gamma> * spmf q x \<le> spmf p x"
    by (simp add: eq mult.commute mult_right_mono)
qed

section \<open>Discrete Gaussians on Z^n\<close>

lemma rhoQ_le_rhov:
  assumes "pd Q"
  obtains s where "0 < s" "\<And>x. rhoQ Q x \<le> rhov s x"
proof -
  obtain l where l: "0 < l" "\<And>x. l * (x \<bullet> x) \<le> qf Q x" using pd_lower[OF assms] by blast
  define s where "s = sqrt (1 / l)"
  have s: "0 < s" "s\<^sup>2 = 1 / l" using l by (simp_all add: s_def)
  have "rhoQ Q x \<le> rhov s x" for x
  proof -
    have "pi * (l * (x \<bullet> x)) \<le> pi * qf Q x" using l(2)[of x] by (simp add: mult_left_mono)
    then show ?thesis using l(1) by (simp add: rhoQ_def rhov_def s(2) field_simps)
  qed
  with s(1) that show ?thesis by blast
qed

lemma LS_rhov_finite: "0 < t \<Longrightarrow> LS (\<lambda>x. rhov t (x + u)) < \<infinity>"
  by (simp add: LS_rhov_prod)

lemma LS_ge_point: "0 \<le> f (iv z) \<Longrightarrow> ennreal (f (iv z)) \<le> LS f"
proof -
  have "ennreal (f (iv z)) = (\<integral>\<^sup>+w. ennreal (f (iv w)) * indicator {z} w \<partial>count_space UNIV)"
    by (simp add: nn_integral_indicator_singleton)
  also have "\<dots> \<le> LS f" unfolding LS_def by (intro nn_integral_mono) (simp split: split_indicator)
  finally show ?thesis .
qed

definition gmass :: "real^'n::finite^'n \<Rightarrow> real^'n \<Rightarrow> real" where
  "gmass Q c = enn2real (LS (\<lambda>x. rhoQ Q (x - c)))"

lemma LS_rhoQ_finite:
  assumes "pd Q" shows "LS (\<lambda>x. rhoQ Q (x - c)) < \<infinity>"
proof -
  obtain s where s: "0 < s" "\<And>x. rhoQ Q x \<le> rhov s x" using rhoQ_le_rhov[OF assms] by blast
  have "LS (\<lambda>x. rhoQ Q (x - c)) \<le> LS (\<lambda>x. rhov s (x + (- c)))"
    using s(2) by (intro LS_mono) simp
  also have "\<dots> < \<infinity>" by (rule LS_rhov_finite[OF s(1)])
  finally show ?thesis .
qed

lemma LS_rhoQ_pos: "LS (\<lambda>x. rhoQ Q (x - c)) \<noteq> 0"
proof -
  have "0 < ennreal (rhoQ Q (iv (\<lambda>_. 0) - c))" by (simp add: rhoQ_pos)
  also have "\<dots> \<le> LS (\<lambda>x. rhoQ Q (x - c))" by (rule LS_ge_point) (simp add: rhoQ_pos less_imp_le)
  finally show ?thesis by simp
qed

lemma gmass_eq: "pd Q \<Longrightarrow> ennreal (gmass Q c) = LS (\<lambda>x. rhoQ Q (x - c))"
  unfolding gmass_def using LS_rhoQ_finite[of Q c] by (simp add: less_top[symmetric])

lemma gmass_pos: "pd Q \<Longrightarrow> 0 < gmass Q c"
  using LS_rhoQ_pos[of Q c] LS_rhoQ_finite[of Q c] unfolding gmass_def
  by (simp add: enn2real_positive_iff less_top[symmetric] zero_less_iff_neq_zero)

definition dgauss :: "real^'n::finite^'n \<Rightarrow> real^'n \<Rightarrow> ('n \<Rightarrow> int) spmf" where
  "dgauss Q c = spmf_of_pmf (embed_pmf (\<lambda>z. rhoQ Q (iv z - c) / gmass Q c))"

lemma dgauss_weights:
  assumes Q: "pd Q"
  shows "\<And>z. 0 \<le> rhoQ Q (iv z - c) / gmass Q c"
    and "(\<integral>\<^sup>+z. ennreal (rhoQ Q (iv z - c) / gmass Q c) \<partial>count_space UNIV) = 1"
proof -
  show "\<And>z. 0 \<le> rhoQ Q (iv z - c) / gmass Q c"
    using gmass_pos[OF Q, of c] rhoQ_pos[of Q] by (simp add: less_imp_le)
  have g: "0 < gmass Q c" by (rule gmass_pos[OF Q])
  have "(\<integral>\<^sup>+z. ennreal (rhoQ Q (iv z - c) / gmass Q c) \<partial>count_space UNIV)
      = (\<integral>\<^sup>+z. ennreal (rhoQ Q (iv z - c)) * ennreal (1 / gmass Q c) \<partial>count_space UNIV)"
    using g by (intro nn_integral_cong) (simp add: ennreal_mult[symmetric] rhoQ_pos less_imp_le)
  also have "\<dots> = LS (\<lambda>x. rhoQ Q (x - c)) * ennreal (1 / gmass Q c)"
    unfolding LS_def by (rule nn_integral_multc) simp
  also have "\<dots> = ennreal (gmass Q c) * ennreal (1 / gmass Q c)" by (simp add: gmass_eq[OF Q])
  also have "\<dots> = 1" using g by (simp add: ennreal_mult[symmetric])
  finally show "(\<integral>\<^sup>+z. ennreal (rhoQ Q (iv z - c) / gmass Q c) \<partial>count_space UNIV) = 1" .
qed

lemma spmf_dgauss: "pd Q \<Longrightarrow> spmf (dgauss Q c) z = rhoQ Q (iv z - c) / gmass Q c"
  unfolding dgauss_def by (simp add: pmf_embed_pmf[OF dgauss_weights])

lemma lossless_dgauss [simp]: "lossless_spmf (dgauss Q c)"
  by (simp add: dgauss_def)

end
