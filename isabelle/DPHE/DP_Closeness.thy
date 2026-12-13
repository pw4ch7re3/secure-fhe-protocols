(*  Title:      DP_Closeness.thy
    Algebra of (epsilon, delta)-closeness on discrete subprobability distributions:
    transitivity with explicit delta bookkeeping, post-processing by randomised
    continuations, the distinguisher form, and its concrete computational variant
    in which the additive slack is an advantage function of the distinguisher.
*)

theory DP_Closeness
  imports FHE_Base.Prob_Hybrid
begin

section \<open>Closeness up to \<open>e\<^sup>\<epsilon>\<close> and \<open>\<delta>\<close>\<close>

text \<open>
  \<open>dp_close \<epsilon> \<delta> p q\<close> (from \<open>Prob_Distance\<close>) is the one-sided inequality
  \<open>Pr[p \<in> A] \<le> e\<^sup>\<epsilon> Pr[q \<in> A] + \<delta>\<close> for every event \<open>A\<close>.  The reference paper always asks
  for both directions; we call that \<open>dp_equiv\<close>.
\<close>

definition dp_equiv :: "real \<Rightarrow> real \<Rightarrow> 'a spmf \<Rightarrow> 'a spmf \<Rightarrow> bool" where
  "dp_equiv \<epsilon> \<delta> p q \<longleftrightarrow> dp_close \<epsilon> \<delta> p q \<and> dp_close \<epsilon> \<delta> q p"

lemma dp_close_nonneg: "dp_close \<epsilon> \<delta> p q \<Longrightarrow> 0 \<le> \<delta>"
  unfolding dp_close_def by (erule allE[where x = "{}"]) simp

lemma dp_close_refl: "0 \<le> \<epsilon> \<Longrightarrow> 0 \<le> \<delta> \<Longrightarrow> dp_close \<epsilon> \<delta> p p"
  unfolding dp_close_def
proof safe
  fix A
  assume "0 \<le> \<epsilon>" "0 \<le> \<delta>"
  then have "prob p A \<le> exp \<epsilon> * prob p A"
    using mult_right_mono[of 1 "exp \<epsilon>" "prob p A"] by simp
  then show "prob p A \<le> exp \<epsilon> * prob p A + \<delta>" using \<open>0 \<le> \<delta>\<close> by linarith
qed

lemma dp_close_trans:
  assumes "dp_close \<epsilon>1 \<delta>1 p q" "dp_close \<epsilon>2 \<delta>2 q r"
  shows "dp_close (\<epsilon>1 + \<epsilon>2) (\<delta>1 + exp \<epsilon>1 * \<delta>2) p r"
  unfolding dp_close_def
proof
  fix A
  have "prob p A \<le> exp \<epsilon>1 * prob q A + \<delta>1"
    using assms(1) by (simp add: dp_close_def)
  also have "exp \<epsilon>1 * prob q A \<le> exp \<epsilon>1 * (exp \<epsilon>2 * prob r A + \<delta>2)"
    using assms(2) by (intro mult_left_mono) (simp_all add: dp_close_def)
  finally show "prob p A \<le> exp (\<epsilon>1 + \<epsilon>2) * prob r A + (\<delta>1 + exp \<epsilon>1 * \<delta>2)"
    by (simp add: exp_add algebra_simps)
qed

lemma dp_equiv_sym: "dp_equiv \<epsilon> \<delta> p q \<Longrightarrow> dp_equiv \<epsilon> \<delta> q p"
  by (simp add: dp_equiv_def)

lemma sd_close_imp_dp_equiv: "sd_close \<delta> p q \<Longrightarrow> dp_equiv 0 \<delta> p q"
  by (simp add: dp_equiv_def sd_close_imp_dp_close sd_close_sym)

subsection \<open>Integrals of \<open>[0, 1]\<close>-valued functions\<close>

lemma nn_integral_dp_close:
  fixes g :: "'a \<Rightarrow> ennreal"
  assumes dp: "dp_close \<epsilon> \<delta> p q" and g: "\<And>x. g x \<le> 1"
  shows "(\<integral>\<^sup>+ x. g x \<partial>measure_spmf p) \<le> ennreal (exp \<epsilon>) * (\<integral>\<^sup>+ x. g x \<partial>measure_spmf q) + ennreal \<delta>"
proof -
  define S where "S = {x. exp \<epsilon> * spmf q x < spmf p x}"
  define D where "D x = indicator S x * ennreal (spmf p x - exp \<epsilon> * spmf q x)" for x
  have dl: "0 \<le> \<delta>" using dp by (rule dp_close_nonneg)
  have pt: "ennreal (spmf p x) * g x \<le> ennreal (exp \<epsilon>) * (ennreal (spmf q x) * g x) + D x" for x
  proof (cases "x \<in> S")
    case True
    then have pq: "exp \<epsilon> * spmf q x < spmf p x" by (simp add: S_def)
    have "ennreal (spmf p x) = ennreal (exp \<epsilon> * spmf q x) + ennreal (spmf p x - exp \<epsilon> * spmf q x)"
      using pq by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
    then have "ennreal (spmf p x) * g x
               = ennreal (exp \<epsilon>) * (ennreal (spmf q x) * g x) + ennreal (spmf p x - exp \<epsilon> * spmf q x) * g x"
      by (simp add: distrib_right ennreal_mult mult.assoc)
    also have "ennreal (spmf p x - exp \<epsilon> * spmf q x) * g x \<le> ennreal (spmf p x - exp \<epsilon> * spmf q x)"
      using mult_left_mono[OF g[of x], of "ennreal (spmf p x - exp \<epsilon> * spmf q x)"] by simp
    finally show ?thesis using True by (simp add: D_def add_left_mono)
  next
    case False
    then have "spmf p x \<le> exp \<epsilon> * spmf q x" by (simp add: S_def not_less)
    then have "ennreal (spmf p x) * g x \<le> ennreal (exp \<epsilon> * spmf q x) * g x"
      by (intro mult_right_mono) simp_all
    then show ?thesis using False by (simp add: D_def ennreal_mult mult.assoc)
  qed
  have ind: "(\<integral>\<^sup>+ x. indicator S x * ennreal (spmf r x) \<partial>count_space UNIV) = ennreal (prob r S)"
    for r :: "'a spmf"
  proof -
    have "(\<integral>\<^sup>+ x. indicator S x * ennreal (spmf r x) \<partial>count_space UNIV)
          = (\<integral>\<^sup>+ x. ennreal (spmf r x) * indicator S x \<partial>count_space UNIV)"
      by (simp add: mult.commute)
    also have "\<dots> = (\<integral>\<^sup>+ x. indicator S x \<partial>measure_spmf r)"
      by (rule nn_integral_measure_spmf[symmetric])
    also have "\<dots> = emeasure (measure_spmf r) S" by simp
    also have "\<dots> = ennreal (prob r S)" by (simp add: measure_spmf.emeasure_eq_measure)
    finally show ?thesis .
  qed
  have Dint: "(\<integral>\<^sup>+ x. D x \<partial>count_space UNIV) \<le> ennreal \<delta>"
  proof -
    have split: "(\<integral>\<^sup>+ x. D x \<partial>count_space UNIV)
                 + ennreal (exp \<epsilon>) * (\<integral>\<^sup>+ x. indicator S x * ennreal (spmf q x) \<partial>count_space UNIV)
               = (\<integral>\<^sup>+ x. indicator S x * ennreal (spmf p x) \<partial>count_space UNIV)"
    proof -
      have "D x + ennreal (exp \<epsilon>) * (indicator S x * ennreal (spmf q x)) = indicator S x * ennreal (spmf p x)" for x
        by (cases "x \<in> S")
           (simp_all add: D_def S_def ennreal_mult[symmetric] ennreal_plus[symmetric] del: ennreal_plus)
      then show ?thesis
        by (subst nn_integral_cmult[symmetric], simp, subst nn_integral_add[symmetric]) (simp_all add: D_def)
    qed
    have "prob p S \<le> exp \<epsilon> * prob q S + \<delta>"
      using dp by (simp add: dp_close_def)
    then have "ennreal (prob p S) \<le> ennreal (exp \<epsilon> * prob q S) + ennreal \<delta>"
      using dl by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
    then have "(\<integral>\<^sup>+ x. D x \<partial>count_space UNIV) + ennreal (exp \<epsilon> * prob q S)
               \<le> ennreal \<delta> + ennreal (exp \<epsilon> * prob q S)"
      using split by (simp add: ind add.commute ennreal_mult)
    then have "ennreal (exp \<epsilon> * prob q S) + (\<integral>\<^sup>+ x. D x \<partial>count_space UNIV)
               \<le> ennreal (exp \<epsilon> * prob q S) + ennreal \<delta>"
      by (simp add: add.commute)
    then show ?thesis
      by (simp add: ennreal_add_left_cancel_le)
  qed
  have "(\<integral>\<^sup>+ x. g x \<partial>measure_spmf p) = (\<integral>\<^sup>+ x. ennreal (spmf p x) * g x \<partial>count_space UNIV)"
    by (rule nn_integral_measure_spmf)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal (exp \<epsilon>) * (ennreal (spmf q x) * g x) + D x \<partial>count_space UNIV)"
    by (intro nn_integral_mono pt)
  also have "\<dots> = ennreal (exp \<epsilon>) * (\<integral>\<^sup>+ x. ennreal (spmf q x) * g x \<partial>count_space UNIV)
                  + (\<integral>\<^sup>+ x. D x \<partial>count_space UNIV)"
    by (subst nn_integral_add) (simp_all add: nn_integral_cmult)
  also have "(\<integral>\<^sup>+ x. ennreal (spmf q x) * g x \<partial>count_space UNIV) = (\<integral>\<^sup>+ x. g x \<partial>measure_spmf q)"
    by (rule nn_integral_measure_spmf[symmetric])
  finally show ?thesis using Dint by (meson add_left_mono order_trans)
qed

subsection \<open>Post-processing\<close>

lemma dp_close_bind:
  assumes "dp_close \<epsilon> \<delta> p q"
  shows "dp_close \<epsilon> \<delta> (bind_spmf p f) (bind_spmf q f)"
  unfolding dp_close_def
proof
  fix A
  have dl: "0 \<le> \<delta>" using assms by (rule dp_close_nonneg)
  have "ennreal (prob (bind_spmf p f) A) = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
    by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
  also have "\<dots> \<le> ennreal (exp \<epsilon>) * (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf q) + ennreal \<delta>"
    by (rule nn_integral_dp_close[OF assms])
       (simp add: measure_spmf.emeasure_eq_measure measure_spmf.subprob_measure_le_1)
  also have "(\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf q) = ennreal (prob (bind_spmf q f) A)"
    by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
  finally show "prob (bind_spmf p f) A \<le> exp \<epsilon> * prob (bind_spmf q f) A + \<delta>"
    using dl by (simp add: ennreal_mult[symmetric] ennreal_plus[symmetric] del: ennreal_plus)
qed

lemma dp_equiv_bind: "dp_equiv \<epsilon> \<delta> p q \<Longrightarrow> dp_equiv \<epsilon> \<delta> (bind_spmf p f) (bind_spmf q f)"
  by (simp add: dp_equiv_def dp_close_bind)

lemma dp_equiv_map: "dp_equiv \<epsilon> \<delta> p q \<Longrightarrow> dp_equiv \<epsilon> \<delta> (map_spmf f p) (map_spmf f q)"
  by (simp add: dp_equiv_def dp_close_map)

text \<open>Close continuations on the support of a common first stage.\<close>

lemma dp_close_bind_cont:
  assumes cont: "\<And>x. x \<in> set_spmf p \<Longrightarrow> dp_close \<epsilon> \<delta> (f x) (g x)" and dl: "0 \<le> \<delta>"
  shows "dp_close \<epsilon> \<delta> (bind_spmf p f) (bind_spmf p g)"
  unfolding dp_close_def
proof
  fix A
  have pt: "ennreal (spmf p x) * emeasure (measure_spmf (f x)) A
            \<le> ennreal (spmf p x) * (ennreal (exp \<epsilon>) * emeasure (measure_spmf (g x)) A + ennreal \<delta>)" for x
  proof (cases "x \<in> set_spmf p")
    case True
    have "prob (f x) A \<le> exp \<epsilon> * prob (g x) A + \<delta>"
      using cont[OF True] by (simp add: dp_close_def)
    then have "emeasure (measure_spmf (f x)) A \<le> ennreal (exp \<epsilon>) * emeasure (measure_spmf (g x)) A + ennreal \<delta>"
      using dl by (simp add: measure_spmf.emeasure_eq_measure ennreal_mult[symmetric]
                             ennreal_plus[symmetric] del: ennreal_plus)
    then show ?thesis by (rule mult_left_mono) simp
  next
    case False
    then show ?thesis by (simp add: in_set_spmf_iff_spmf)
  qed
  have "ennreal (prob (bind_spmf p f) A) = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
    by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
  also have "\<dots> = (\<integral>\<^sup>+ x. ennreal (spmf p x) * emeasure (measure_spmf (f x)) A \<partial>count_space UNIV)"
    by (rule nn_integral_measure_spmf)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal (spmf p x) * (ennreal (exp \<epsilon>) * emeasure (measure_spmf (g x)) A + ennreal \<delta>) \<partial>count_space UNIV)"
    by (intro nn_integral_mono pt)
  also have "\<dots> = (\<integral>\<^sup>+ x. ennreal (exp \<epsilon>) * emeasure (measure_spmf (g x)) A + ennreal \<delta> \<partial>measure_spmf p)"
    by (rule nn_integral_measure_spmf[symmetric])
  also have "\<dots> = ennreal (exp \<epsilon>) * (\<integral>\<^sup>+ x. emeasure (measure_spmf (g x)) A \<partial>measure_spmf p)
                  + (\<integral>\<^sup>+ x. ennreal \<delta> \<partial>measure_spmf p)"
    by (subst nn_integral_add) (simp_all add: nn_integral_cmult)
  also have "(\<integral>\<^sup>+ x. ennreal \<delta> \<partial>measure_spmf p) \<le> ennreal \<delta>"
  proof -
    have "(\<integral>\<^sup>+ x. ennreal \<delta> \<partial>measure_spmf p) = ennreal \<delta> * emeasure (measure_spmf p) (space (measure_spmf p))"
      by simp
    also have "\<dots> \<le> ennreal \<delta> * 1"
      by (intro mult_left_mono) (simp_all add: measure_spmf.emeasure_space_le_1)
    finally show ?thesis by simp
  qed
  also have "(\<integral>\<^sup>+ x. emeasure (measure_spmf (g x)) A \<partial>measure_spmf p) = ennreal (prob (bind_spmf p g) A)"
    by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
  finally show "prob (bind_spmf p f) A \<le> exp \<epsilon> * prob (bind_spmf p g) A + \<delta>"
    using dl by (simp add: add_left_mono ennreal_mult[symmetric] ennreal_plus[symmetric] del: ennreal_plus)
qed

subsection \<open>Distinguisher form\<close>

text \<open>A distinguisher is a randomised test \<open>D :: 'a \<Rightarrow> bool spmf\<close>; it accepts with
  probability \<open>accept p D\<close>.\<close>

definition accept :: "'a spmf \<Rightarrow> ('a \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "accept p D = spmf (bind_spmf p D) True"

lemma accept_conv_prob: "accept p D = prob (bind_spmf p D) {True}"
  by (simp add: accept_def spmf_conv_measure_spmf)

lemma accept_event: "accept p (\<lambda>x. return_spmf (x \<in> A)) = prob p A"
proof -
  have "accept p (\<lambda>x. return_spmf (x \<in> A)) = prob (map_spmf (\<lambda>x. x \<in> A) p) {True}"
    by (simp add: accept_conv_prob map_spmf_conv_bind_spmf)
  also have "\<dots> = prob p A"
    by (simp add: measure_map_spmf vimage_def)
  finally show ?thesis .
qed

lemma dp_close_iff_distinguishers:
  "dp_close \<epsilon> \<delta> p q \<longleftrightarrow> (\<forall>D. accept p D \<le> exp \<epsilon> * accept q D + \<delta>)"
proof
  assume dp: "dp_close \<epsilon> \<delta> p q"
  show "\<forall>D. accept p D \<le> exp \<epsilon> * accept q D + \<delta>"
  proof
    fix D :: "'a \<Rightarrow> bool spmf"
    have "dp_close \<epsilon> \<delta> (bind_spmf p D) (bind_spmf q D)" by (rule dp_close_bind[OF dp])
    then show "accept p D \<le> exp \<epsilon> * accept q D + \<delta>"
      by (simp add: accept_conv_prob dp_close_def)
  qed
next
  assume "\<forall>D. accept p D \<le> exp \<epsilon> * accept q D + \<delta>"
  then show "dp_close \<epsilon> \<delta> p q"
    unfolding dp_close_def
    by (metis accept_event)
qed

subsection \<open>Concrete computational closeness\<close>

text \<open>
  The paper states its guarantees for probabilistic polynomial-time distinguishers up to
  a negligible function.  We state them in concrete form: the slack is an arbitrary
  function \<open>adv\<close> of the distinguisher (in applications, the advantage of a reduction
  against a hardness assumption).  With a constant slack this is exactly \<open>dp_close\<close>;
  the asymptotic statements of the paper are instances.
\<close>

definition cdp_close :: "real \<Rightarrow> (('a \<Rightarrow> bool spmf) \<Rightarrow> real) \<Rightarrow> 'a spmf \<Rightarrow> 'a spmf \<Rightarrow> bool" where
  "cdp_close \<epsilon> adv p q \<longleftrightarrow> (\<forall>D. accept p D \<le> exp \<epsilon> * accept q D + adv D)"

lemma cdp_close_const_iff: "cdp_close \<epsilon> (\<lambda>_. \<delta>) p q \<longleftrightarrow> dp_close \<epsilon> \<delta> p q"
  by (simp add: cdp_close_def dp_close_iff_distinguishers)

lemma cdp_close_mono:
  "cdp_close \<epsilon> adv p q \<Longrightarrow> \<epsilon> \<le> \<epsilon>' \<Longrightarrow> (\<And>D. adv D \<le> adv' D) \<Longrightarrow> cdp_close \<epsilon>' adv' p q"
  unfolding cdp_close_def
proof safe
  fix D
  assume "\<forall>D. accept p D \<le> exp \<epsilon> * accept q D + adv D" "\<epsilon> \<le> \<epsilon>'" "\<And>D. adv D \<le> adv' D"
  moreover have "0 \<le> accept q D" by (simp add: accept_def)
  ultimately show "accept p D \<le> exp \<epsilon>' * accept q D + adv' D"
    by (smt (verit, best) exp_le_cancel_iff mult_right_mono)
qed

lemma cdp_close_trans:
  assumes "cdp_close \<epsilon>1 a1 p q" "cdp_close \<epsilon>2 a2 q r"
  shows "cdp_close (\<epsilon>1 + \<epsilon>2) (\<lambda>D. a1 D + exp \<epsilon>1 * a2 D) p r"
  unfolding cdp_close_def
proof
  fix D
  have "accept p D \<le> exp \<epsilon>1 * accept q D + a1 D"
    using assms(1) by (simp add: cdp_close_def)
  also have "exp \<epsilon>1 * accept q D \<le> exp \<epsilon>1 * (exp \<epsilon>2 * accept r D + a2 D)"
    using assms(2) by (intro mult_left_mono) (simp_all add: cdp_close_def)
  finally show "accept p D \<le> exp (\<epsilon>1 + \<epsilon>2) * accept r D + (a1 D + exp \<epsilon>1 * a2 D)"
    by (simp add: exp_add algebra_simps)
qed

text \<open>Post-processing: the reduction runs the post-processing itself.\<close>

lemma cdp_close_bind:
  assumes "cdp_close \<epsilon> adv p q"
  shows "cdp_close \<epsilon> (\<lambda>D. adv (\<lambda>x. bind_spmf (f x) D)) (bind_spmf p f) (bind_spmf q f)"
  using assms by (simp add: cdp_close_def accept_def bind_spmf_assoc)

text \<open>A common first stage, with a slack that is bounded on its support.\<close>

lemma accept_bind: "accept (bind_spmf p f) D = (\<integral> x. accept (f x) D \<partial>measure_spmf p)"
  by (simp add: accept_def bind_spmf_assoc spmf_bind)

lemma accept_nonneg: "0 \<le> accept p D" and accept_le_1: "accept p D \<le> 1"
  by (simp_all add: accept_def pmf_le_1)

lemma cdp_close_bind_cont:
  assumes cont: "\<And>x. x \<in> set_spmf p \<Longrightarrow> cdp_close \<epsilon> (a x) (f x) (g x)"
    and bnd: "\<And>x D. x \<in> set_spmf p \<Longrightarrow> a x D \<le> B D"
    and B: "\<And>D. 0 \<le> B D"
  shows "cdp_close \<epsilon> B (bind_spmf p f) (bind_spmf p g)"
  unfolding cdp_close_def
proof
  fix D
  have int: "integrable (measure_spmf p) (\<lambda>x. accept (h x) D)" for h :: "'a \<Rightarrow> 'b spmf"
    by (rule measure_spmf.integrable_const_bound[where B = 1]) (simp_all add: accept_nonneg accept_le_1)
  have "accept (bind_spmf p f) D = (\<integral> x. accept (f x) D \<partial>measure_spmf p)"
    by (rule accept_bind)
  also have "\<dots> \<le> (\<integral> x. exp \<epsilon> * accept (g x) D + B D \<partial>measure_spmf p)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf p) (\<lambda>x. accept (f x) D)" by (rule int)
    show "integrable (measure_spmf p) (\<lambda>x. exp \<epsilon> * accept (g x) D + B D)"
      using int[of g] by simp
    show "AE x in measure_spmf p. accept (f x) D \<le> exp \<epsilon> * accept (g x) D + B D"
      unfolding AE_measure_spmf_iff
    proof
      fix x assume x: "x \<in> set_spmf p"
      have "accept (f x) D \<le> exp \<epsilon> * accept (g x) D + a x D"
        using cont[OF x] by (simp add: cdp_close_def)
      then show "accept (f x) D \<le> exp \<epsilon> * accept (g x) D + B D"
        using bnd[OF x, of D] by linarith
    qed
  qed
  also have "\<dots> = exp \<epsilon> * (\<integral> x. accept (g x) D \<partial>measure_spmf p) + B D * weight_spmf p"
    using int[of g] by (simp add: weight_spmf_def)
  also have "B D * weight_spmf p \<le> B D"
    using B[of D] weight_spmf_le_1[of p] by (simp add: mult_left_le)
  also have "(\<integral> x. accept (g x) D \<partial>measure_spmf p) = accept (bind_spmf p g) D"
    by (rule accept_bind[symmetric])
  finally show "accept (bind_spmf p f) D \<le> exp \<epsilon> * accept (bind_spmf p g) D + B D"
    by simp
qed

end
