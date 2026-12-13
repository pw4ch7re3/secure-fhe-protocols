(*  Title:      Hint_Boundary.thy
    The boundary case t = sigma / sqrt 2 of Theorem 1 (the paper's sigma = sqrt 2 eta).
    eps1 is continuous on (0, oo) (Weierstrass M-test), so the bound of thm1, which holds
    for every t' < t, also holds at t by taking the limit t' -> t from the left.
*)

theory Hint_Boundary
  imports Negacyclic
begin

lemma continuous_on_eps1:
  assumes t0: "0 < t0"
  shows "continuous_on {t0..} eps1"
proof -
  let ?f = "\<lambda>m x. exp (- pi * x\<^sup>2 * (real m + 1)\<^sup>2)"
  have ul: "uniform_limit {t0..} (\<lambda>n x. \<Sum>i<n. ?f i x) (\<lambda>x. suminf (\<lambda>i. ?f i x)) sequentially"
  proof (rule Weierstrass_m_test[where M = "\<lambda>m. ?f m t0"])
    fix m x assume "x \<in> {t0..}"
    then have "t0\<^sup>2 \<le> x\<^sup>2" using t0 by (simp add: power_mono)
    then have "pi * t0\<^sup>2 * (real m + 1)\<^sup>2 \<le> pi * x\<^sup>2 * (real m + 1)\<^sup>2"
      by (intro mult_right_mono mult_left_mono) simp_all
    then show "norm (?f m x) \<le> ?f m t0" by simp
  next
    show "summable (\<lambda>m. ?f m t0)" by (rule summable_eps1[OF t0])
  qed
  have "continuous_on {t0..} (\<lambda>x. suminf (\<lambda>i. ?f i x))"
    by (rule uniform_limit_theorem[OF _ ul]) (auto intro!: always_eventually continuous_intros)
  then have "continuous_on {t0..} (\<lambda>x. 2 * suminf (\<lambda>i. ?f i x))"
    by (intro continuous_intros)
  then show ?thesis by (simp add: eps1_def[abs_def])
qed

lemma isCont_eps1: "0 < t \<Longrightarrow> isCont eps1 t"
  using continuous_on_interior[OF continuous_on_eps1[of "t / 2"], of t] by simp

text \<open>The loss as a function of t, and the limit argument.\<close>

definition loss :: "nat \<Rightarrow> real \<Rightarrow> real" where
  "loss n t = 1 - ((1 - eps1 t) / (1 + eps1 t)) ^ n"

lemma isCont_loss:
  assumes "0 < t" shows "isCont (loss n) t"
proof -
  have "0 \<le> eps1 t" by (rule eps1_nonneg[OF assms])
  then have "1 + eps1 t \<noteq> 0" by simp
  then show ?thesis
    unfolding loss_def[abs_def] using isCont_eps1[OF assms] by (intro continuous_intros) simp_all
qed

lemma loss_at_one: "eps1 t = 1 \<Longrightarrow> 0 < n \<Longrightarrow> loss n t = 1"
  by (simp add: loss_def)

lemma boundary_limit:
  assumes t: "0 < t" and e: "eps1 t < 1"
    and below: "\<And>t'. 0 < t' \<Longrightarrow> t' < t \<Longrightarrow> eps1 t' \<le> 1 \<Longrightarrow> X \<le> loss n t'"
  shows "X \<le> loss n t"
proof (rule tendsto_lowerbound[of "loss n" "loss n t" "at_left t"])
  show "(loss n \<longlongrightarrow> loss n t) (at_left t)"
    using isCont_loss[OF t] by (simp add: isCont_def filterlim_at_split)
  have "(eps1 \<longlongrightarrow> eps1 t) (at_left t)"
    using isCont_eps1[OF t] by (simp add: isCont_def filterlim_at_split)
  then have ev1: "eventually (\<lambda>t'. eps1 t' < 1) (at_left t)"
    using e by (rule order_tendstoD(2))
  have ev2: "eventually (\<lambda>t'. t' \<in> {0<..<t}) (at_left t)"
    by (rule eventually_at_left_real[OF t])
  show "eventually (\<lambda>t'. X \<le> loss n t') (at_left t)"
    using ev1 ev2 by eventually_elim (auto intro: below)
qed simp

context hint_rlwe
begin

text \<open>Theorem 1 with the closed condition 2 t^2 <= sigma^2, so t = sigma / sqrt 2 is allowed.\<close>

theorem thm1_closed:
  fixes Bs Be t :: real and A :: "('r, 'n, 'st) hint_adversary"
  assumes B0: "0 \<le> Bs" "0 \<le> Be"
    and cond_s: "1 / ss\<^sup>2 + Bs\<^sup>2 / sf\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and cond_e: "1 / se\<^sup>2 + Be\<^sup>2 / sg\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and t: "0 < t" "2 * t\<^sup>2 \<le> sig\<^sup>2" and e: "eps1 t \<le> 1"
    and valid: "\<And>a cs ce st. (cs, ce, st) \<in> set_spmf (fst A a) \<Longrightarrow> opbound cs Bs \<and> opbound ce Be"
  shows "hint_adv A \<le> rlwe_adv (red A) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))"
proof -
  have "hint_adv A - rlwe_adv (red A) \<le> loss (2 * CARD('n)) t"
  proof (cases "eps1 t = 1")
    case True
    have b: "0 \<le> spmf (hint_game rl A) True \<and> spmf (hint_game rl A) True \<le> 1" for rl
      by (simp add: pmf_le_1)
    have "hint_adv A \<le> 1"
      unfolding hint_adv_def abs_le_iff using b[of True] b[of False] by linarith
    moreover have "0 \<le> rlwe_adv (red A)" by (simp add: rlwe_adv_def)
    ultimately show ?thesis by (simp add: loss_at_one[OF True])
  next
    case False
    with e have e': "eps1 t < 1" by simp
    show ?thesis
    proof (rule boundary_limit[OF t(1) e'])
      fix t' assume t': "0 < t'" "t' < t" "eps1 t' \<le> 1"
      have "t'\<^sup>2 < t\<^sup>2" using t' by (simp add: power_strict_mono)
      with t(2) have "2 * t'\<^sup>2 < sig\<^sup>2" by simp
      then interpret P: hint_rlwe_params emb sig ss sf se sg Bs Be t'
        by unfold_locales (use B0 cond_s cond_e t' in simp_all)
      have "hint_adv A \<le> rlwe_adv (red A) + (1 - ((1 - eps1 t') / (1 + eps1 t')) ^ (2 * CARD('n)))"
        by (rule P.thm1) (rule valid)
      then show "hint_adv A - rlwe_adv (red A) \<le> loss (2 * CARD('n)) t'"
        by (simp add: loss_def)
    qed
  qed
  then show ?thesis by (simp add: loss_def)
qed

theorem thm1_l1_closed:
  fixes Bs Be t :: real and A :: "('r, 'n, 'st) hint_adversary"
  assumes B0: "0 \<le> Bs" "0 \<le> Be"
    and cond_s: "1 / ss\<^sup>2 + Bs\<^sup>2 / sf\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and cond_e: "1 / se\<^sup>2 + Be\<^sup>2 / sg\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and t: "0 < t" "2 * t\<^sup>2 \<le> sig\<^sup>2" and e: "eps1 t \<le> 1"
    and valid: "\<And>a cs ce st. (cs, ce, st) \<in> set_spmf (fst A a) \<Longrightarrow>
      (\<exists>c. cs = nc c \<and> (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Bs) \<and>
      (\<exists>c. ce = nc c \<and> (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Be)"
  shows "hint_adv A \<le> rlwe_adv (red A) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))"
proof (rule thm1_closed[OF B0 cond_s cond_e t e])
  fix a cs ce st assume "(cs, ce, st) \<in> set_spmf (fst A a)"
  then obtain c c' where "cs = nc c" "(\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Bs"
      "ce = nc c'" "(\<Sum>k<CARD('n). \<bar>real_of_int (c' k)\<bar>) \<le> Be"
    using valid by blast
  then show "opbound cs Bs \<and> opbound ce Be" by (simp add: nc_opbound)
qed

end

end
