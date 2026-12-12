(*  Title:      Prob_Hybrid.thy
    Composition of statistical closeness through monadic bind, and the q-query
    hybrid bound for adaptive adversaries interacting with two close oracles.
*)

theory Prob_Hybrid
  imports Prob_Distance
begin

section \<open>Statistical closeness and sequential composition\<close>

lemma emeasure_bind_spmf:
  "emeasure (measure_spmf (bind_spmf p f)) A = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
proof -
  have meas: "measure_spmf \<circ> f \<in> measurable (measure_spmf p) (subprob_algebra (count_space UNIV))"
    by (auto simp add: measurable_def space_subprob_algebra)
  show ?thesis
    unfolding measure_spmf_bind
    by (subst emeasure_bind[OF _ meas]) (simp_all add: space_measure_spmf)
qed

text \<open>The key inequality: integrating a \<open>[0, 1]\<close>-valued function against two
  \<open>\<epsilon>\<close>-close distributions changes the result by at most \<open>\<epsilon>\<close>.\<close>

lemma nn_integral_sd_close:
  fixes g :: "'a \<Rightarrow> ennreal"
  assumes sd: "sd_close \<epsilon> p q" and g: "\<And>x. g x \<le> 1"
  shows "(\<integral>\<^sup>+ x. g x \<partial>measure_spmf p) \<le> (\<integral>\<^sup>+ x. g x \<partial>measure_spmf q) + ennreal \<epsilon>"
proof -
  define S where "S = {x. spmf q x < spmf p x}"
  define D where "D x = indicator S x * ennreal (spmf p x - spmf q x)" for x
  have eps: "0 \<le> \<epsilon>" using sd by (rule sd_close_nonneg)
  have pt: "ennreal (spmf p x) * g x \<le> ennreal (spmf q x) * g x + D x" for x
  proof (cases "x \<in> S")
    case True
    then have pq: "spmf q x < spmf p x" by (simp add: S_def)
    have "ennreal (spmf p x) = ennreal (spmf q x) + ennreal (spmf p x - spmf q x)"
      using pq by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
    then have "ennreal (spmf p x) * g x = ennreal (spmf q x) * g x + ennreal (spmf p x - spmf q x) * g x"
      by (simp add: distrib_right)
    also have "ennreal (spmf p x - spmf q x) * g x \<le> ennreal (spmf p x - spmf q x)"
      using mult_left_mono[OF g[of x], of "ennreal (spmf p x - spmf q x)"] by simp
    finally show ?thesis using True by (simp add: D_def add_left_mono)
  next
    case False
    then have "spmf p x \<le> spmf q x" by (simp add: S_def not_less)
    then have "ennreal (spmf p x) * g x \<le> ennreal (spmf q x) * g x"
      by (intro mult_right_mono) simp_all
    then show ?thesis using False by (simp add: D_def)
  qed
  have "(\<integral>\<^sup>+ x. g x \<partial>measure_spmf p) = (\<integral>\<^sup>+ x. ennreal (spmf p x) * g x \<partial>count_space UNIV)"
    by (rule nn_integral_measure_spmf)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal (spmf q x) * g x + D x \<partial>count_space UNIV)"
    by (intro nn_integral_mono pt)
  also have "\<dots> = (\<integral>\<^sup>+ x. ennreal (spmf q x) * g x \<partial>count_space UNIV) + (\<integral>\<^sup>+ x. D x \<partial>count_space UNIV)"
    by (rule nn_integral_add) simp_all
  also have "(\<integral>\<^sup>+ x. ennreal (spmf q x) * g x \<partial>count_space UNIV) = (\<integral>\<^sup>+ x. g x \<partial>measure_spmf q)"
    by (rule nn_integral_measure_spmf[symmetric])
  also have "(\<integral>\<^sup>+ x. D x \<partial>count_space UNIV) \<le> ennreal \<epsilon>"
  proof -
    have split: "(\<integral>\<^sup>+ x. D x \<partial>count_space UNIV) + (\<integral>\<^sup>+ x. indicator S x * ennreal (spmf q x) \<partial>count_space UNIV)
               = (\<integral>\<^sup>+ x. indicator S x * ennreal (spmf p x) \<partial>count_space UNIV)"
    proof -
      have "D x + indicator S x * ennreal (spmf q x) = indicator S x * ennreal (spmf p x)" for x
        by (cases "x \<in> S") (simp_all add: D_def S_def ennreal_plus[symmetric] del: ennreal_plus)
      then show ?thesis
        by (subst nn_integral_add[symmetric]) (simp_all add: D_def)
    qed
    have ind: "(\<integral>\<^sup>+ x. indicator S x * ennreal (spmf r x) \<partial>count_space UNIV) = ennreal (prob r S)" for r :: "'a spmf"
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
    have "prob p S \<le> prob q S + \<epsilon>"
      using sd by (auto simp add: sd_close_def abs_le_iff dest: spec[where x = S])
    then have "ennreal (prob p S) \<le> ennreal (prob q S) + ennreal \<epsilon>"
      using eps by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
    then have "(\<integral>\<^sup>+ x. D x \<partial>count_space UNIV) + ennreal (prob q S) \<le> ennreal \<epsilon> + ennreal (prob q S)"
      using split by (simp add: ind add.commute)
    then show ?thesis
      by (subst (asm) add.commute, subst (asm) (2) add.commute) (simp add: ennreal_add_left_cancel_le)
  qed
  finally show ?thesis by (simp add: add_left_mono)
qed

lemma prob_bind_le:
  assumes "sd_close \<epsilon> p q"
  shows "prob (bind_spmf p f) A \<le> prob (bind_spmf q f) A + \<epsilon>"
proof -
  have eps: "0 \<le> \<epsilon>" using assms by (rule sd_close_nonneg)
  have "ennreal (prob (bind_spmf p f) A) = emeasure (measure_spmf (bind_spmf p f)) A"
    by (simp add: measure_spmf.emeasure_eq_measure)
  also have "\<dots> = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
    by (rule emeasure_bind_spmf)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf q) + ennreal \<epsilon>"
    by (rule nn_integral_sd_close[OF assms]) (simp add: measure_spmf.emeasure_eq_measure measure_spmf.subprob_measure_le_1)
  also have "(\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf q) = ennreal (prob (bind_spmf q f) A)"
    by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
  finally show ?thesis
    using eps by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
qed

text \<open>Post-processing by a randomised continuation.\<close>

lemma sd_close_bind:
  assumes "sd_close \<epsilon> p q"
  shows "sd_close \<epsilon> (bind_spmf p f) (bind_spmf q f)"
  unfolding sd_close_def
proof
  fix A
  show "\<bar>prob (bind_spmf p f) A - prob (bind_spmf q f) A\<bar> \<le> \<epsilon>"
    using prob_bind_le[OF assms, of f A] prob_bind_le[OF sd_close_sym[OF assms], of f A]
    by linarith
qed

text \<open>Close continuations on the support.\<close>

lemma sd_close_bind_cont:
  assumes cont: "\<And>x. x \<in> set_spmf p \<Longrightarrow> sd_close \<epsilon> (f x) (g x)" and eps: "0 \<le> \<epsilon>"
  shows "sd_close \<epsilon> (bind_spmf p f) (bind_spmf p g)"
proof -
  have le: "prob (bind_spmf p f) A \<le> prob (bind_spmf p g) A + \<epsilon>"
    if cont': "\<And>x. x \<in> set_spmf p \<Longrightarrow> sd_close \<epsilon> (f x) (g x)" for f g :: "'a \<Rightarrow> 'b spmf" and A
  proof -
    have pt: "ennreal (spmf p x) * emeasure (measure_spmf (f x)) A
              \<le> ennreal (spmf p x) * (emeasure (measure_spmf (g x)) A + ennreal \<epsilon>)" for x
    proof (cases "x \<in> set_spmf p")
      case True
      have "prob (f x) A \<le> prob (g x) A + \<epsilon>"
        using cont'[OF True] by (auto simp add: sd_close_def abs_le_iff dest: spec[where x = A])
      then have "emeasure (measure_spmf (f x)) A \<le> emeasure (measure_spmf (g x)) A + ennreal \<epsilon>"
        using eps by (simp add: measure_spmf.emeasure_eq_measure ennreal_plus[symmetric] del: ennreal_plus)
      then show ?thesis by (rule mult_left_mono) simp
    next
      case False
      then show ?thesis by (simp add: in_set_spmf_iff_spmf)
    qed
    have "ennreal (prob (bind_spmf p f) A) = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
      by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
    also have "\<dots> = (\<integral>\<^sup>+ x. ennreal (spmf p x) * emeasure (measure_spmf (f x)) A \<partial>count_space UNIV)"
      by (rule nn_integral_measure_spmf)
    also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal (spmf p x) * (emeasure (measure_spmf (g x)) A + ennreal \<epsilon>) \<partial>count_space UNIV)"
      by (intro nn_integral_mono pt)
    also have "\<dots> = (\<integral>\<^sup>+ x. emeasure (measure_spmf (g x)) A + ennreal \<epsilon> \<partial>measure_spmf p)"
      by (rule nn_integral_measure_spmf[symmetric])
    also have "\<dots> = (\<integral>\<^sup>+ x. emeasure (measure_spmf (g x)) A \<partial>measure_spmf p) + (\<integral>\<^sup>+ x. ennreal \<epsilon> \<partial>measure_spmf p)"
      by (rule nn_integral_add) simp_all
    also have "(\<integral>\<^sup>+ x. ennreal \<epsilon> \<partial>measure_spmf p) \<le> ennreal \<epsilon>"
    proof -
      have "(\<integral>\<^sup>+ x. ennreal \<epsilon> \<partial>measure_spmf p) = ennreal \<epsilon> * emeasure (measure_spmf p) (space (measure_spmf p))"
        by simp
      also have "\<dots> \<le> ennreal \<epsilon> * 1"
        by (intro mult_left_mono) (simp_all add: measure_spmf.emeasure_space_le_1)
      finally show ?thesis by simp
    qed
    also have "(\<integral>\<^sup>+ x. emeasure (measure_spmf (g x)) A \<partial>measure_spmf p) = ennreal (prob (bind_spmf p g) A)"
      by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
    finally show ?thesis
      using eps by (simp add: add_left_mono ennreal_plus[symmetric] del: ennreal_plus)
  qed
  show ?thesis
    unfolding sd_close_def
  proof
    fix A
    show "\<bar>prob (bind_spmf p f) A - prob (bind_spmf p g) A\<bar> \<le> \<epsilon>"
      using le[of f g A] le[of g f A] cont by (fastforce intro: sd_close_sym simp add: abs_le_iff)
  qed
qed

lemma sd_close_bind2:
  assumes "sd_close \<epsilon> p q" "0 \<le> \<epsilon>'" "\<And>x. x \<in> set_spmf p \<Longrightarrow> sd_close \<epsilon>' (f x) (g x)"
  shows "sd_close (\<epsilon>' + \<epsilon>) (bind_spmf p f) (bind_spmf q g)"
  by (rule sd_close_trans[OF sd_close_bind_cont[OF assms(3,2)] sd_close_bind[OF assms(1)]])

section \<open>The q-query hybrid for adaptive adversaries\<close>

text \<open>
  If two stateful oracles answer every query (from every state) with \<open>\<epsilon>\<close>-close
  distributions, then an adversary that makes at most \<open>n\<close> queries cannot tell them
  apart with advantage more than \<open>n \<epsilon>\<close>: the joint distributions of its output and of
  the final oracle state are \<open>n \<epsilon>\<close>-close.
\<close>

lemma sd_close_spmf:
  "sd_close \<epsilon> p q \<Longrightarrow> \<bar>spmf p x - spmf q x\<bar> \<le> \<epsilon>"
  unfolding sd_close_def spmf_conv_measure_spmf by blast

theorem exec_gpv_sd_close_inv:
  assumes O: "\<And>s x. s \<in> I \<Longrightarrow> sd_close \<epsilon> (O1 s x) (O2 s x)"
    and pres: "\<And>s x y s'. s \<in> I \<Longrightarrow> (y, s') \<in> set_spmf (O1 s x) \<Longrightarrow> s' \<in> I"
    and eps: "0 \<le> \<epsilon>"
  shows "interaction_bounded_by (\<lambda>_. True) gpv (enat n) \<Longrightarrow> s \<in> I
         \<Longrightarrow> sd_close (real n * \<epsilon>) (exec_gpv O1 gpv s) (exec_gpv O2 gpv s)"
proof (induction n arbitrary: gpv s)
  case 0
  have "exec_gpv O1 gpv s = exec_gpv O2 gpv s"
    apply (subst (1 2) exec_gpv.simps)
    apply (rule bind_spmf_cong[OF refl])
    apply (rename_tac generat, case_tac generat)
     apply simp
    using interaction_bounded_by_IO[OF _ "0.prems"(1)] apply (fastforce simp add: zero_enat_def[symmetric])
    done
  then show ?case by (simp add: sd_close_refl)
next
  case (Suc n)
  show ?case
    apply (subst (1 2) exec_gpv.simps)
    apply (rule sd_close_bind_cont)
    subgoal for generat
    proof (cases generat)
      case (Pure x)
      then show ?thesis using eps by (simp add: sd_close_refl)
    next
      case (IO out c)
      assume g: "generat \<in> set_spmf (the_gpv gpv)"
      have bound: "interaction_bounded_by (\<lambda>_. True) (c input) (enat n)" for input
        using interaction_bounded_by_IO[OF g[unfolded IO] Suc.prems(1), of input]
        by (simp add: eSuc_enat[symmetric] eSuc_minus_1)
      have "sd_close (real n * \<epsilon> + \<epsilon>)
              (bind_spmf (O1 s out) (\<lambda>(x, y). exec_gpv O1 (c x) y))
              (bind_spmf (O2 s out) (\<lambda>(x, y). exec_gpv O2 (c x) y))"
        by (rule sd_close_bind2[OF O[OF Suc.prems(2)]])
           (auto simp add: eps intro: Suc.IH[OF bound] pres[OF Suc.prems(2)])
      then show ?thesis using IO by (simp add: algebra_simps)
    qed
    using eps by simp
qed

corollary exec_gpv_sd_close:
  assumes O: "\<And>s x. sd_close \<epsilon> (O1 s x) (O2 s x)" and eps: "0 \<le> \<epsilon>"
  shows "interaction_bounded_by (\<lambda>_. True) gpv (enat n)
         \<Longrightarrow> sd_close (real n * \<epsilon>) (exec_gpv O1 gpv s) (exec_gpv O2 gpv s)"
  by (rule exec_gpv_sd_close_inv[where I = UNIV]) (simp_all add: O eps)

text \<open>With \<open>\<epsilon> = 0\<close>: oracles that agree on an invariant give identical executions.\<close>

corollary exec_gpv_eq_inv:
  assumes O: "\<And>s x. s \<in> I \<Longrightarrow> O1 s x = O2 s x"
    and pres: "\<And>s x y s'. s \<in> I \<Longrightarrow> (y, s') \<in> set_spmf (O1 s x) \<Longrightarrow> s' \<in> I"
    and "interaction_bounded_by (\<lambda>_. True) gpv (enat n)" "s \<in> I"
  shows "exec_gpv O1 gpv s = exec_gpv O2 gpv s"
proof -
  have "sd_close (real n * 0) (exec_gpv O1 gpv s) (exec_gpv O2 gpv s)"
  proof -
    have O': "\<And>s x. s \<in> I \<Longrightarrow> sd_close 0 (O1 s x) (O2 s x)"
      using O by (simp add: sd_close_refl)
    show ?thesis by (rule exec_gpv_sd_close_inv[OF O' pres _ assms(3,4)]) simp_all
  qed
  note sd = this
  show ?thesis
  proof (rule spmf_eqI)
    fix x
    show "spmf (exec_gpv O1 gpv s) x = spmf (exec_gpv O2 gpv s) x"
      using sd_close_spmf[OF sd, of x] by simp
  qed
qed

text \<open>Consequence for games: the probability that the adversary outputs \<open>x\<close> (for
  instance \<open>True\<close>) differs by at most \<open>n \<epsilon>\<close> between the two oracles.\<close>

corollary exec_gpv_spmf_diff:
  assumes "\<And>s x. sd_close \<epsilon> (O1 s x) (O2 s x)" "0 \<le> \<epsilon>"
    and "interaction_bounded_by (\<lambda>_. True) gpv (enat n)"
  shows "\<bar>spmf (map_spmf fst (exec_gpv O1 gpv s)) x - spmf (map_spmf fst (exec_gpv O2 gpv s)) x\<bar>
         \<le> real n * \<epsilon>"
  by (rule sd_close_spmf[OF sd_close_map[OF exec_gpv_sd_close[OF assms]]])

end
