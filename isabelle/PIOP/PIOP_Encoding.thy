theory PIOP_Encoding
  imports Univariate_Checks
begin

section \<open>The encodings \<open>Ecd\<close>, \<open>REcd\<close> and \<open>Dcd\<close> (Sect. 4.2)\<close>

text \<open>Vectors in \<open>\<int>\<^sub>p\<^sup>N\<close> are functions on \<open>H\<close>; \<open>Dcd(w) = (\<lambda>h. w(h))\<close>.  \<open>Ecd\<close> is Lagrange
  interpolation on \<open>H\<close>; the paper takes its existence and uniqueness for granted, and
  describes \<open>REcd\<close> as uniform among the degree-\<open>< 2N\<close> interpolants, which we show are
  exactly \<open>Ecd(w) + z\<^sub>H \<rho>\<close> with \<open>deg \<rho> < N\<close>.\<close>

context mult_subgroup
begin

definition lag :: "'a \<Rightarrow> 'a poly" where
  "lag h = smult (1 / (\<Prod>g\<in>H - {h}. (h - g))) (\<Prod>g\<in>H - {h}. [:- g, 1:])"

lemma poly_lag:
  assumes "h \<in> H" "h' \<in> H"
  shows "poly (lag h) h' = (if h' = h then 1 else 0)"
proof (cases "h' = h")
  case True
  have "(\<Prod>g\<in>H - {h}. (h - g)) \<noteq> 0" using fin by (subst prod_zero_iff) auto
  then show ?thesis using True by (simp add: lag_def poly_prod)
next
  case False
  then have "h' \<in> H - {h}" using assms by auto
  then have "(\<Prod>g\<in>H - {h}. poly [:- g, 1:] h') = 0" using fin by (subst prod_zero_iff) auto
  then show ?thesis using False by (simp add: lag_def poly_prod)
qed

lemma degree_lag: "h \<in> H \<Longrightarrow> degree (lag h) \<le> N - 1"
proof -
  assume h: "h \<in> H"
  have "degree (\<Prod>g\<in>H - {h}. [:- g, 1:]) = card (H - {h})"
    by (subst degree_prod_eq_sum_degree) auto
  also have "\<dots> = N - 1" using h fin card_H by simp
  finally show ?thesis by (simp add: lag_def)
qed

definition Ecd :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a poly" where
  "Ecd w = (\<Sum>h\<in>H. smult (w h) (lag h))"

lemma poly_Ecd: "h' \<in> H \<Longrightarrow> poly (Ecd w) h' = w h'"
  by (simp add: Ecd_def poly_sum poly_lag fin if_distrib cong: if_cong)

lemma degree_Ecd: "degree (Ecd w) < N"
proof -
  have "degree (Ecd w) \<le> N - 1"
    unfolding Ecd_def by (rule degree_sum_le) (use fin degree_lag in auto)
  then show ?thesis using N_pos by simp
qed

theorem Ecd_unique:
  assumes "degree p < N" "\<And>h. h \<in> H \<Longrightarrow> poly p h = w h"
  shows "p = Ecd w"
  by (rule poly_eqI_degree[of H]) (use assms degree_Ecd poly_Ecd card_H in auto)

lemma Ecd_cong: "(\<And>h. h \<in> H \<Longrightarrow> w h = w' h) \<Longrightarrow> Ecd w = Ecd w'"
  by (simp add: Ecd_def)

theorem REcd_form:
  assumes "degree p < 2 * N" "\<And>h. h \<in> H \<Longrightarrow> poly p h = w h"
  shows "\<exists>\<rho>. degree \<rho> < N \<and> p = Ecd w + zH * \<rho>"
proof -
  have "\<forall>h\<in>H. poly (p - Ecd w) h = 0" using assms(2) poly_Ecd by simp
  then have "zH dvd p - Ecd w" using zero_test by blast
  then obtain \<rho> where \<rho>: "p - Ecd w = zH * \<rho>" by (auto elim: dvdE)
  have "degree (p - Ecd w) < 2 * N"
    using assms(1) degree_Ecd[of w] by (intro degree_diff_less) auto
  then have "degree \<rho> < N"
    using \<rho> zH_nonzero N_pos by (cases "\<rho> = 0") (auto simp: degree_mult_eq degree_zH)
  then show ?thesis using \<rho> by (intro exI[of _ \<rho>]) (simp add: algebra_simps)
qed

lemma REcd_degree:
  assumes "degree \<rho> < N" shows "degree (Ecd w + zH * \<rho>) < 2 * N"
proof -
  have "degree (zH * \<rho>) < 2 * N"
    using degree_mult_le[of zH \<rho>] assms by (simp add: degree_zH)
  then show ?thesis using degree_Ecd[of w] by (intro degree_add_less) auto
qed

lemma REcd_values: "h \<in> H \<Longrightarrow> poly (Ecd w + zH * \<rho>) h = w h"
  by (simp add: poly_Ecd zH_root)

subsection \<open>An enumeration \<open>h\<^sub>0, \<dots>, h\<^sub>N\<^sub>-\<^sub>1\<close> of \<open>H\<close>\<close>

definition hs :: "nat \<Rightarrow> 'a" where "hs = (SOME f. bij_betw f {..<N} H)"

lemma hs_bij: "bij_betw hs {..<N} H"
proof -
  obtain f where "bij_betw f {0..<card H} H" using ex_bij_betw_nat_finite[OF fin] by blast
  then have "\<exists>f. bij_betw f {..<N} H" by (auto simp: card_H atLeast0LessThan)
  then show ?thesis unfolding hs_def by (rule someI_ex)
qed

definition idx :: "'a \<Rightarrow> nat" where "idx h = the_inv_into {..<N} hs h"

lemma hs_in: "j < N \<Longrightarrow> hs j \<in> H"
  using hs_bij by (auto simp: bij_betw_def)

lemma idx_hs: "j < N \<Longrightarrow> idx (hs j) = j"
  using hs_bij by (simp add: idx_def bij_betw_def the_inv_into_f_f)

lemma hs_idx: "h \<in> H \<Longrightarrow> hs (idx h) = h"
  using hs_bij unfolding idx_def by (rule f_the_inv_into_f_bij_betw)

lemma idx_lt: "h \<in> H \<Longrightarrow> idx h < N"
  using hs_bij unfolding idx_def bij_betw_def by (auto intro: the_inv_into_into[where B = "{..<N}", simplified])

lemma sum_H_enum: "(\<Sum>h\<in>H. f h) = (\<Sum>j<N. f (hs j))"
  by (rule sum.reindex_bij_betw[OF hs_bij, symmetric])

end

end
