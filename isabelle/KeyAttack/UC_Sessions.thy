(*  Title:      UC_Sessions.thy
    Sequential composition: k sessions of the protocol, each with a fresh setup,
    run one after the other by an environment that keeps state between sessions
    and chooses each session adaptively from what it saw before.

    Generic part: if every single session is (eps, a)-close for two families of
    kernels P, Q, then k sessions are (k eps)-close with slack
    beta * (1 + e^eps + ... + e^((k-1) eps)), where beta bounds the single-session
    slack against the distinguishers of the hybrid argument (the remaining sessions
    followed by the final distinguisher).  The proof is the hybrid argument itself;
    no property of an execution model is assumed.

    Instance: the UC-style protocol of UC_Adversaries, in both directions.
*)

theory UC_Sessions
  imports UC_Adversaries
begin

lemma accept_bind_le:
  assumes le: "\<And>x. x \<in> set_spmf p \<Longrightarrow> accept (f x) D \<le> c * accept (g x) D + d"
    and c: "0 \<le> c" and d: "0 \<le> d"
  shows "accept (bind_spmf p f) D \<le> c * accept (bind_spmf p g) D + d"
proof -
  have int: "integrable (measure_spmf p) (\<lambda>x. accept (h x) D)" for h :: "'a \<Rightarrow> 'b spmf"
    by (rule measure_spmf.integrable_const_bound[where B = 1]) (simp_all add: accept_nonneg accept_le_1)
  have "accept (bind_spmf p f) D = (\<integral> x. accept (f x) D \<partial>measure_spmf p)"
    by (rule accept_bind)
  also have "\<dots> \<le> (\<integral> x. c * accept (g x) D + d \<partial>measure_spmf p)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf p) (\<lambda>x. accept (f x) D)" by (rule int)
    show "integrable (measure_spmf p) (\<lambda>x. c * accept (g x) D + d)"
      using int[of g] by simp
    show "AE x in measure_spmf p. accept (f x) D \<le> c * accept (g x) D + d"
      unfolding AE_measure_spmf_iff using le by blast
  qed
  also have "\<dots> = c * (\<integral> x. accept (g x) D \<partial>measure_spmf p) + d * measure (measure_spmf p) UNIV"
    using int[of g] by (simp add: weight_spmf_def)
  also have "\<dots> \<le> c * (\<integral> x. accept (g x) D \<partial>measure_spmf p) + d * 1"
    by (intro add_left_mono mult_left_mono d measure_spmf.subprob_measure_le_1)
  also have "(\<integral> x. accept (g x) D \<partial>measure_spmf p) = accept (bind_spmf p g) D"
    by (rule accept_bind[symmetric])
  finally show ?thesis by simp
qed

text \<open>\<open>k\<close> runs of a kernel.\<close>

primrec runs :: "('s \<Rightarrow> 's spmf) \<Rightarrow> nat \<Rightarrow> 's \<Rightarrow> 's spmf" where
  "runs P 0 s = return_spmf s"
| "runs P (Suc k) s = bind_spmf (P s) (runs P k)"

theorem sessions_close:
  fixes P Q :: "'s \<Rightarrow> 's spmf" and D :: "'s \<Rightarrow> bool spmf"
  assumes single: "\<And>s. cdp_close \<epsilon> (a s) (P s) (Q s)"
    and bnd: "\<And>s j. j < k \<Longrightarrow> a s (\<lambda>s'. bind_spmf (runs P j s') D) \<le> \<beta>"
    and eps: "0 \<le> \<epsilon>" and beta: "0 \<le> \<beta>"
  shows "accept (runs P k s) D
         \<le> exp (real k * \<epsilon>) * accept (runs Q k s) D + \<beta> * (\<Sum>i<k. exp (real i * \<epsilon>))"
  using bnd
proof (induction k arbitrary: s)
  case 0
  show ?case by simp
next
  case (Suc k)
  let ?S = "\<Sum>i<k. exp (real i * \<epsilon>)"
  have S0: "0 \<le> ?S" by (rule sum_nonneg) simp
  have IH: "accept (runs P k s') D \<le> exp (real k * \<epsilon>) * accept (runs Q k s') D + \<beta> * ?S" for s'
    by (rule Suc.IH) (rule Suc.prems, simp)
  have b: "a s (\<lambda>s'. bind_spmf (runs P k s') D) \<le> \<beta>" by (rule Suc.prems) simp
  have "accept (runs P (Suc k) s) D = accept (P s) (\<lambda>s'. bind_spmf (runs P k s') D)"
    by (simp add: accept_def)
  also have "\<dots> \<le> exp \<epsilon> * accept (Q s) (\<lambda>s'. bind_spmf (runs P k s') D) + \<beta>"
    using single[of s, unfolded cdp_close_def, rule_format, of "\<lambda>s'. bind_spmf (runs P k s') D"] b
    by linarith
  also have "accept (Q s) (\<lambda>s'. bind_spmf (runs P k s') D) = accept (bind_spmf (Q s) (runs P k)) D"
    by (simp add: accept_def)
  also have "accept (bind_spmf (Q s) (runs P k)) D
             \<le> exp (real k * \<epsilon>) * accept (bind_spmf (Q s) (runs Q k)) D + \<beta> * ?S"
    by (rule accept_bind_le[OF IH]) (simp_all add: beta S0)
  finally have "accept (runs P (Suc k) s) D
      \<le> exp \<epsilon> * (exp (real k * \<epsilon>) * accept (runs Q (Suc k) s) D + \<beta> * ?S) + \<beta>"
    by simp
  also have "\<dots> = exp (real (Suc k) * \<epsilon>) * accept (runs Q (Suc k) s) D
                   + \<beta> * (1 + exp \<epsilon> * ?S)"
    by (simp add: algebra_simps exp_add)
  also have "1 + exp \<epsilon> * ?S = (\<Sum>i<Suc k. exp (real i * \<epsilon>))"
  proof -
    have "exp \<epsilon> * ?S = (\<Sum>i<k. exp (real (Suc i) * \<epsilon>))"
      by (simp add: sum_distrib_left algebra_simps exp_add)
    moreover have "(\<Sum>i<Suc k. exp (real i * \<epsilon>)) = exp (real 0 * \<epsilon>) + (\<Sum>i<k. exp (real (Suc i) * \<epsilon>))"
      by (rule sum.lessThan_Suc_shift)
    ultimately show ?thesis by simp
  qed
  finally show ?case .
qed

context uc_compiler
begin

text \<open>One session, started by the environment in state \<open>s\<close>; its output is the next
  state.  Every session draws a fresh setup and a fresh public value.\<close>

abbreviation ideal_uc :: "'\<theta> \<Rightarrow> ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                          \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 'o) genv \<Rightarrow> 'o spmf" where
  "ideal_uc \<equiv> dphe_model.ideal_exec M sim_pre sim_post"

theorem uc_sessions:
  fixes A :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv"
    and Z :: "'s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv"
    and D :: "'s \<Rightarrow> bool spmf"
  assumes "\<And>s j. j < k \<Longrightarrow>
      uc_slack A (Z s) \<theta> (\<lambda>s'. bind_spmf (runs (\<lambda>s. real_uc \<theta> A (Z s)) j s') D) \<le> \<beta>"
    and "0 \<le> \<beta>"
  shows "accept (runs (\<lambda>s. real_uc \<theta> A (Z s)) k s) D
         \<le> exp (real k * \<epsilon>) * accept (runs (\<lambda>s. ideal_uc \<theta> A (Z s)) k s) D
           + \<beta> * (\<Sum>i<k. exp (real i * \<epsilon>))"
  by (rule sessions_close[where a = "\<lambda>s. uc_slack A (Z s) \<theta>"]) (rule uc_close(1) assms eps | assumption)+

theorem uc_sessions':
  fixes A :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv"
    and Z :: "'s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv"
    and D :: "'s \<Rightarrow> bool spmf"
  assumes "\<And>s j. j < k \<Longrightarrow>
      uc_slack A (Z s) \<theta> (\<lambda>s'. bind_spmf (runs (\<lambda>s. ideal_uc \<theta> A (Z s)) j s') D) \<le> \<beta>"
    and "0 \<le> \<beta>"
  shows "accept (runs (\<lambda>s. ideal_uc \<theta> A (Z s)) k s) D
         \<le> exp (real k * \<epsilon>) * accept (runs (\<lambda>s. real_uc \<theta> A (Z s)) k s) D
           + \<beta> * (\<Sum>i<k. exp (real i * \<epsilon>))"
  by (rule sessions_close[where a = "\<lambda>s. uc_slack A (Z s) \<theta>"]) (rule uc_close(2) assms eps | assumption)+

end

end
