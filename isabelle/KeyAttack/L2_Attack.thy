(*  Title:      L2_Attack.thy
    The recovery condition of the trapdoor-key attack in its l2 form.

    Ring_Attack bounds every coefficient of g r0 + f r3 by (||g||_1 + ||f||_1) B.
    Here each coefficient is written as a weighted sum of the 2N independent noise
    coefficients; the squares of the weights add up to ||g||_2^2 + ||f||_2^2
    (negacyclic multiplication permutes the coefficients up to sign).  For bounded
    noise with mean zero (centred binomial, uniform on an interval, truncated
    Gaussian) Hoeffding's inequality gives, for every coefficient,
      Pr[|coefficient| >= t] <= 2 exp(- t^2 / (2 B^2 (||g||_2^2 + ||f||_2^2))),
    so the attack fails with probability at most
      2 N exp(- q1^2 / (8 B^2 (||g||_2^2 + ||f||_2^2))).
*)

theory L2_Attack
  imports Ring_Attack "HOL-Probability.Hoeffding" "HOL-Probability.Product_PMF"
begin

section \<open>Negacyclic multiplication as a signed permutation\<close>

context negacyclic
begin

lemma coeff_red_shift:
  assumes v: "low v"
  shows "coeff (red (pCons 0 v)) i
         = (if i = 0 then - coeff v (N - 1) else if i < N then coeff v (i - 1) else 0)"
proof (cases i)
  case 0
  then show ?thesis by (simp add: red_shift[OF v])
next
  case (Suc k)
  show ?thesis
  proof (cases "Suc k < N")
    case True
    then show ?thesis using Suc by (simp add: red_shift[OF v])
  next
    case False
    then have "k = N - 1 \<or> N \<le> k" by auto
    then show ?thesis using Suc False v by (auto simp: red_shift[OF v] low_def)
  qed
qed

lemma red_monom_mult:
  assumes "j < N" "i < N"
  shows "coeff (red (monom 1 j * g)) i
         = (if j \<le> i then coeff (red g) (i - j) else - coeff (red g) (N + i - j))"
  using assms
proof (induction j arbitrary: i)
  case 0
  then show ?case by simp
next
  case (Suc j)
  have j: "j < N" using Suc.prems by simp
  have "monom 1 (Suc j) * g = pCons 0 (monom 1 j * g)" by (simp add: monom_Suc)
  then have e: "red (monom 1 (Suc j) * g) = red (pCons 0 (red (monom 1 j * g)))"
    using red_shift_cong[of "monom 1 j * g"] by simp
  show ?case
  proof (cases i)
    case 0
    have "coeff (red (monom 1 (Suc j) * g)) 0 = - coeff (red (monom 1 j * g)) (N - 1)"
      unfolding e by (simp add: coeff_red_shift)
    also have "\<dots> = - coeff (red g) (N - 1 - j)"
      using Suc.IH[of "N - 1"] j N by simp
    also have "N - 1 - j = N + 0 - Suc j" by simp
    finally show ?thesis using 0 by simp
  next
    case (Suc k)
    have k: "k < N" using Suc Suc.prems by simp
    have "coeff (red (monom 1 (Suc j) * g)) (Suc k) = coeff (red (monom 1 j * g)) k"
      unfolding e using Suc Suc.prems by (simp add: coeff_red_shift)
    also have "\<dots> = (if j \<le> k then coeff (red g) (k - j) else - coeff (red g) (N + k - j))"
      by (rule Suc.IH[OF j k])
    finally show ?thesis using Suc by simp
  qed
qed

lemma red_sum: "red (\<Sum>j\<in>A. h j) = (\<Sum>j\<in>A. red (h j))"
  by (induction A rule: infinite_finite_induct) (simp_all add: red_add)

lemma low_as_sum:
  assumes "low r"
  shows "r = (\<Sum>j<N. smult (coeff r j) (monom 1 j))"
proof (rule poly_eqI)
  fix i
  have eq: "(\<Sum>j<N. coeff r j * (if j = i then 1 else 0)) = (\<Sum>j<N. if j = i then coeff r j else 0)"
    by (rule sum.cong) simp_all
  have "coeff (\<Sum>j<N. smult (coeff r j) (monom 1 j)) i = (\<Sum>j<N. coeff r j * (if j = i then 1 else 0))"
    by (simp only: coeff_sum coeff_smult coeff_monom)
  also have "\<dots> = (if i < N then coeff r i else 0)" unfolding eq by (simp add: sum.delta)
  also have "\<dots> = coeff r i" using assms by (simp add: low_def)
  finally show "coeff r i = coeff (\<Sum>j<N. smult (coeff r j) (monom 1 j)) i" by simp
qed

definition wt :: "int poly \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "wt g i j = coeff (red (monom 1 j * g)) i"

lemma coeff_red_mult_sum:
  assumes r: "low r"
  shows "coeff (red (g * r)) i = (\<Sum>j<N. wt g i j * coeff r j)"
proof -
  have "g * r = g * (\<Sum>j<N. smult (coeff r j) (monom 1 j))"
    by (rule arg_cong[OF low_as_sum[OF r]])
  also have "\<dots> = (\<Sum>j<N. smult (coeff r j) (monom 1 j * g))"
    by (simp add: sum_distrib_left mult.commute)
  finally have "red (g * r) = (\<Sum>j<N. smult (coeff r j) (red (monom 1 j * g)))"
    by (simp add: red_sum red_smult)
  then show ?thesis by (simp add: coeff_sum wt_def mult.commute)
qed

definition l2sq :: "int poly \<Rightarrow> int" where
  "l2sq g = (\<Sum>k<N. (coeff (red g) k)\<^sup>2)"

lemma wt_sq_sum:
  assumes i: "i < N"
  shows "(\<Sum>j<N. (wt g i j)\<^sup>2) = l2sq g"
proof -
  define \<pi> where "\<pi> j = (if j \<le> i then i - j else N + i - j)" for j
  show ?thesis
    unfolding l2sq_def
    by (rule sum.reindex_bij_witness[where i = \<pi> and j = \<pi>])
       (use i in \<open>auto simp: \<pi>_def wt_def red_monom_mult\<close>)
qed

end

section \<open>Hoeffding's inequality for a weighted sum of bounded centred integers\<close>

lemma weighted_hoeffding:
  fixes chi :: "int pmf" and c :: "nat \<Rightarrow> real" and I :: "nat set" and B :: int
  assumes fin: "finite I"
    and supp: "\<And>x. x \<in> set_pmf chi \<Longrightarrow> \<bar>x\<bar> \<le> B"
    and mean: "measure_pmf.expectation chi real_of_int = 0"
    and S: "0 < (\<Sum>j\<in>I. (c j)\<^sup>2)" and B: "0 < B" and t: "0 \<le> t"
  shows "measure_pmf.prob (Pi_pmf I 0 (\<lambda>_. chi)) {x. t \<le> \<bar>\<Sum>j\<in>I. c j * real_of_int (x j)\<bar>}
         \<le> 2 * exp (- t\<^sup>2 / (2 * (real_of_int B)\<^sup>2 * (\<Sum>j\<in>I. (c j)\<^sup>2)))"
proof -
  let ?M = "Pi_pmf I 0 (\<lambda>_. chi)"
  let ?X = "\<lambda>j x. c j * real_of_int (x j)"
  have comp: "map_pmf (\<lambda>x. x j) ?M = chi" if "j \<in> I" for j
    using Pi_pmf_component[OF fin, of j 0 "\<lambda>_. chi"] that by simp
  have E0: "measure_pmf.expectation ?M (?X j) = 0" if "j \<in> I" for j
  proof -
    have "measure_pmf.expectation ?M (\<lambda>x. real_of_int (x j))
          = measure_pmf.expectation (map_pmf (\<lambda>x. x j) ?M) real_of_int" by simp
    also have "\<dots> = 0" unfolding comp[OF that] by (rule mean)
    finally show ?thesis by simp
  qed
  have ind0: "prob_space.indep_vars (measure_pmf ?M) (\<lambda>_. count_space UNIV) (\<lambda>j x. x j) I"
    by (rule indep_vars_Pi_pmf[OF fin])
  have ind: "prob_space.indep_vars (measure_pmf ?M) (\<lambda>_. borel) ?X I"
    by (rule prob_space.indep_vars_compose2[OF measure_pmf.prob_space_axioms ind0,
          where Y = "\<lambda>j v. c j * real_of_int v"]) simp
  interpret H: Hoeffding_ineq "measure_pmf ?M" I ?X "\<lambda>j. - \<bar>c j\<bar> * real_of_int B" "\<lambda>j. \<bar>c j\<bar> * real_of_int B"
    "\<Sum>j\<in>I. measure_pmf.expectation ?M (?X j)"
  proof unfold_locales
    show "finite I" by (rule fin)
    show "prob_space.indep_vars (measure_pmf ?M) (\<lambda>_. borel) ?X I" by (rule ind)
    show "AE x in measure_pmf ?M. ?X j x \<in> {- \<bar>c j\<bar> * real_of_int B..\<bar>c j\<bar> * real_of_int B}" if "j \<in> I" for j
    proof (rule AE_pmfI)
      fix x assume "x \<in> set_pmf ?M"
      then have "x j \<in> set_pmf (map_pmf (\<lambda>x. x j) ?M)" by auto
      then have "\<bar>x j\<bar> \<le> B" unfolding comp[OF that] by (rule supp)
      then have "\<bar>real_of_int (x j)\<bar> \<le> real_of_int B" by linarith
      then have "\<bar>c j * real_of_int (x j)\<bar> \<le> \<bar>c j\<bar> * real_of_int B"
        by (simp add: abs_mult mult_left_mono)
      then show "?X j x \<in> {- \<bar>c j\<bar> * real_of_int B..\<bar>c j\<bar> * real_of_int B}" by auto
    qed
  qed simp
  have mu: "(\<Sum>j\<in>I. measure_pmf.expectation ?M (?X j)) = 0" by (intro sum.neutral ballI E0)
  have sq: "(\<Sum>j\<in>I. (\<bar>c j\<bar> * real_of_int B - - \<bar>c j\<bar> * real_of_int B)\<^sup>2)
            = 4 * (real_of_int B)\<^sup>2 * (\<Sum>j\<in>I. (c j)\<^sup>2)"
  proof -
    have pt: "(\<bar>c j\<bar> * real_of_int B - - \<bar>c j\<bar> * real_of_int B)\<^sup>2 = 4 * (real_of_int B)\<^sup>2 * (c j)\<^sup>2" for j
    proof -
      have "(\<bar>c j\<bar> * real_of_int B - - \<bar>c j\<bar> * real_of_int B) = 2 * real_of_int B * \<bar>c j\<bar>" by simp
      then have "(\<bar>c j\<bar> * real_of_int B - - \<bar>c j\<bar> * real_of_int B)\<^sup>2 = (2 * real_of_int B * \<bar>c j\<bar>)\<^sup>2" by (rule arg_cong)
      also have "\<dots> = 4 * (real_of_int B)\<^sup>2 * (c j)\<^sup>2" by (simp add: power_mult_distrib)
      finally show ?thesis .
    qed
    show ?thesis unfolding pt by (simp add: sum_distrib_left)
  qed
  have pos: "0 < (\<Sum>j\<in>I. (\<bar>c j\<bar> * real_of_int B - - \<bar>c j\<bar> * real_of_int B)\<^sup>2)"
    unfolding sq using S B by simp
  have "measure_pmf.prob ?M {x \<in> space (measure_pmf ?M). t \<le> \<bar>(\<Sum>j\<in>I. ?X j x) - (\<Sum>j\<in>I. measure_pmf.expectation ?M (?X j))\<bar>}
        \<le> 2 * exp (- 2 * t\<^sup>2 / (\<Sum>j\<in>I. (\<bar>c j\<bar> * real_of_int B - - \<bar>c j\<bar> * real_of_int B)\<^sup>2))"
    by (rule H.Hoeffding_ineq_abs_ge[OF t pos])
  also have "- 2 * t\<^sup>2 / (\<Sum>j\<in>I. (\<bar>c j\<bar> * real_of_int B - - \<bar>c j\<bar> * real_of_int B)\<^sup>2)
             = - t\<^sup>2 / (2 * (real_of_int B)\<^sup>2 * (\<Sum>j\<in>I. (c j)\<^sup>2))"
    unfolding sq by (simp add: field_simps)
  finally show ?thesis unfolding mu by simp
qed

lemma sum_split_double:
  fixes h :: "nat \<Rightarrow> 'a :: comm_monoid_add"
  shows "(\<Sum>j<2 * n. h j) = (\<Sum>j<n. h j) + (\<Sum>j<n. h (n + j))"
proof -
  have "(\<Sum>j<2 * n. h j) = sum h {0..<n} + sum h {n..<n + n}"
    by (simp add: lessThan_atLeast0 sum.atLeastLessThan_concat mult_2)
  also have "sum h {n..<n + n} = sum (\<lambda>j. h (j + n)) {0..<n}"
    using sum.shift_bounds_nat_ivl[of h 0 n n] by simp
  finally show ?thesis by (simp add: lessThan_atLeast0 add.commute)
qed

section \<open>The attack with the l2 condition\<close>

context ckks_ring
begin

context
  fixes chi :: "int pmf"
    and B :: int
    and f g :: "int poly"
  assumes supp: "\<And>x. x \<in> set_pmf chi \<Longrightarrow> \<bar>x\<bar> \<le> B"
    and mean: "measure_pmf.expectation chi real_of_int = 0"
    and B: "0 < B"
    and S: "0 < l2sq g + l2sq f"
begin

text \<open>The \<open>2N\<close> coefficients of \<open>r\<^sub>0\<close> and \<open>r\<^sub>3\<close>, independent with distribution \<open>chi\<close>.\<close>

definition draws :: "(nat \<Rightarrow> int) pmf" where
  "draws = Pi_pmf {..<2 * N} 0 (\<lambda>_. chi)"

definition r0_of :: "(nat \<Rightarrow> int) \<Rightarrow> int poly" where
  "r0_of x = Poly (map x [0..<N])"

definition r3_of :: "(nat \<Rightarrow> int) \<Rightarrow> int poly" where
  "r3_of x = Poly (map (\<lambda>j. x (N + j)) [0..<N])"

lemma coeff_r0: "coeff (r0_of x) j = (if j < N then x j else 0)"
  by (simp add: r0_of_def coeff_Poly_eq nth_default_def)

lemma coeff_r3: "coeff (r3_of x) j = (if j < N then x (N + j) else 0)"
  by (simp add: r3_of_def coeff_Poly_eq nth_default_def)

lemma low_r: "low (r0_of x)" "low (r3_of x)"
  by (simp_all add: low_def coeff_r0 coeff_r3)

definition cw :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "cw i j = (if j < N then real_of_int (wt g i j) else real_of_int (wt f i (j - N)))"

lemma coeff_lin:
  "real_of_int (coeff (red (g * r0_of x + f * r3_of x)) i) = (\<Sum>j<2 * N. cw i j * real_of_int (x j))"
proof -
  have "coeff (red (g * r0_of x + f * r3_of x)) i
        = (\<Sum>j<N. wt g i j * x j) + (\<Sum>j<N. wt f i j * x (N + j))"
    by (simp add: red_add coeff_red_mult_sum[OF low_r(1)] coeff_red_mult_sum[OF low_r(2)]
        coeff_r0 coeff_r3)
  then show ?thesis by (simp add: sum_split_double cw_def)
qed

lemma cw_sq:
  assumes "i < N"
  shows "(\<Sum>j<2 * N. (cw i j)\<^sup>2) = real_of_int (l2sq g + l2sq f)"
proof -
  have "(\<Sum>j<2 * N. (cw i j)\<^sup>2)
        = real_of_int (\<Sum>j<N. (wt g i j)\<^sup>2) + real_of_int (\<Sum>j<N. (wt f i j)\<^sup>2)"
    by (simp add: sum_split_double cw_def)
  then show ?thesis by (simp add: wt_sq_sum[OF assms])
qed

lemma coeff_tail:
  assumes i: "i < N" and t: "0 \<le> t"
  shows "measure_pmf.prob draws {x. t \<le> \<bar>real_of_int (coeff (red (g * r0_of x + f * r3_of x)) i)\<bar>}
         \<le> 2 * exp (- t\<^sup>2 / (2 * (real_of_int B)\<^sup>2 * real_of_int (l2sq g + l2sq f)))"
proof -
  have pos: "0 < (\<Sum>j<2 * N. (cw i j)\<^sup>2)" unfolding cw_sq[OF i] using S by simp
  show ?thesis
    unfolding coeff_lin draws_def cw_sq[OF i, symmetric]
    by (rule weighted_hoeffding[OF _ supp mean pos B t]) simp_all
qed

definition l2_fail :: real where
  "l2_fail = 2 * real N * exp (- (real_of_int q1)\<^sup>2 / (8 * (real_of_int B)\<^sup>2 * real_of_int (l2sq g + l2sq f)))"

lemma not_small_le:
  "measure_pmf.prob draws {x. \<not> small (g * r0_of x + f * r3_of x)} \<le> l2_fail"
proof -
  let ?e = "\<lambda>x. g * r0_of x + f * r3_of x"
  let ?A = "\<lambda>i. {x. real_of_int q1 / 2 \<le> \<bar>real_of_int (coeff (red (?e x)) i)\<bar>}"
  have sub: "{x. \<not> small (?e x)} \<subseteq> (\<Union>i\<in>{..<N}. ?A i)"
  proof
    fix x assume "x \<in> {x. \<not> small (?e x)}"
    then obtain i where i: "\<not> 2 * \<bar>coeff (red (?e x)) i\<bar> < q1" by (auto simp: small_def)
    have "i < N"
    proof (rule ccontr)
      assume "\<not> i < N"
      then have "coeff (red (?e x)) i = 0" using low_red[of "?e x"] by (simp add: low_def)
      with i q1 show False by simp
    qed
    moreover have "real_of_int q1 / 2 \<le> \<bar>real_of_int (coeff (red (?e x)) i)\<bar>"
    proof -
      have "q1 \<le> 2 * \<bar>coeff (red (?e x)) i\<bar>" using i by simp
      then have "real_of_int q1 \<le> real_of_int (2 * \<bar>coeff (red (?e x)) i\<bar>)" by (rule of_int_le_iff[THEN iffD2])
      then show ?thesis by simp
    qed
    ultimately show "x \<in> (\<Union>i\<in>{..<N}. ?A i)" by blast
  qed
  have each: "measure_pmf.prob draws (?A i)
              \<le> 2 * exp (- (real_of_int q1)\<^sup>2 / (8 * (real_of_int B)\<^sup>2 * real_of_int (l2sq g + l2sq f)))"
    if "i \<in> {..<N}" for i
  proof -
    have "measure_pmf.prob draws (?A i)
          \<le> 2 * exp (- (real_of_int q1 / 2)\<^sup>2 / (2 * (real_of_int B)\<^sup>2 * real_of_int (l2sq g + l2sq f)))"
      by (rule coeff_tail) (use that q1 in simp_all)
    also have "- (real_of_int q1 / 2)\<^sup>2 / (2 * (real_of_int B)\<^sup>2 * real_of_int (l2sq g + l2sq f))
               = - (real_of_int q1)\<^sup>2 / (8 * (real_of_int B)\<^sup>2 * real_of_int (l2sq g + l2sq f))"
      by (simp add: power2_eq_square field_simps)
    finally show ?thesis .
  qed
  have "measure_pmf.prob draws {x. \<not> small (?e x)} \<le> measure_pmf.prob draws (\<Union>i\<in>{..<N}. ?A i)"
    by (rule measure_pmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> (\<Sum>i\<in>{..<N}. measure_pmf.prob draws (?A i))"
    by (rule measure_pmf.finite_measure_subadditive_finite) simp_all
  also have "\<dots> \<le> (\<Sum>i\<in>{..<N}. 2 * exp (- (real_of_int q1)\<^sup>2 / (8 * (real_of_int B)\<^sup>2 * real_of_int (l2sq g + l2sq f))))"
    by (rule sum_mono) (rule each)
  also have "\<dots> = l2_fail" by (simp add: l2_fail_def)
  finally show ?thesis .
qed

text \<open>The sender's message with this noise, and the attack.\<close>

context
  fixes ek1 :: "int poly"
    and c1 :: "'\<theta> \<Rightarrow> int poly"
    and rep :: "int poly \<Rightarrow> int poly"
    and first :: "'\<theta> \<Rightarrow> int poly \<Rightarrow> int poly \<Rightarrow> int poly spmf"
    and finv :: "int poly"
  assumes rep: "\<And>x. alg.congQ (rep x) x"
    and first: "\<And>\<theta> r0 r3. lossless_spmf (first \<theta> r0 r3)"
    and td: "alg.congQ (f * ek1) g"
    and inv: "alg.cong0 (f * finv) 1"
begin

definition sender_l2 :: "'\<theta> \<Rightarrow> (int poly \<times> int poly) spmf" where
  "sender_l2 \<theta> = bind_spmf (spmf_of_pmf draws) (\<lambda>x.
     bind_spmf (first \<theta> (r0_of x) (r3_of x)) (\<lambda>a.
       return_spmf (a, rep (ek1 * r0_of x + r3_of x + [:q1:] * c1 \<theta>))))"

definition guess_l2 :: "'\<theta> \<Rightarrow> int poly \<times> int poly \<Rightarrow> bool" where
  "guess_l2 \<theta> ct \<longleftrightarrow> alg.cong0 (finv * dec (f * snd ct)) (c1 \<theta>)"

lemma lossless_sender_l2 [simp]: "lossless_spmf (sender_l2 \<theta>)"
  by (simp add: sender_l2_def first)

lemma sender_l2_bad:
  assumes "\<And>x a. small (g * r0_of x + f * r3_of x)
             \<Longrightarrow> (a, rep (ek1 * r0_of x + r3_of x + [:q1:] * c1 \<theta>)) \<notin> A"
  shows "prob (sender_l2 \<theta>) A \<le> l2_fail"
proof -
  have "prob (sender_l2 \<theta>) A \<le> prob (spmf_of_pmf draws) {x. \<not> small (g * r0_of x + f * r3_of x)}"
    unfolding sender_l2_def
    by (rule prob_bind_le_bad) (use assms in auto)
  also have "\<dots> \<le> l2_fail" using not_small_le by simp
  finally show ?thesis .
qed

theorem l2_attack_miss_own: "prob (sender_l2 \<theta>) {ct. \<not> guess_l2 \<theta> ct} \<le> l2_fail"
proof (rule sender_l2_bad)
  fix x a
  assume sm: "small (g * r0_of x + f * r3_of x)"
  show "(a, rep (ek1 * r0_of x + r3_of x + [:q1:] * c1 \<theta>)) \<notin> {ct. \<not> guess_l2 \<theta> ct}"
    using alg.trapdoor_recovers[OF td inv rep sm, of "c1 \<theta>"] by (simp add: guess_l2_def)
qed

theorem l2_attack_hit: "1 - l2_fail \<le> prob (sender_l2 \<theta>) {ct. guess_l2 \<theta> ct}"
proof -
  have "prob (sender_l2 \<theta>) {ct. guess_l2 \<theta> ct} = 1 - prob (sender_l2 \<theta>) {ct. \<not> guess_l2 \<theta> ct}"
    by (rule prob_compl_lossless) simp
  with l2_attack_miss_own[of \<theta>] show ?thesis by linarith
qed

theorem l2_attack_miss:
  assumes ne: "\<not> alg.cong0 (c1 \<theta>') (c1 \<theta>)"
  shows "prob (sender_l2 \<theta>') {ct. guess_l2 \<theta> ct} \<le> l2_fail"
proof (rule sender_l2_bad)
  fix x a
  assume sm: "small (g * r0_of x + f * r3_of x)"
  have "\<not> alg.cong0 (finv * dec (f * rep (ek1 * r0_of x + r3_of x + [:q1:] * c1 \<theta>'))) (c1 \<theta>)"
    using alg.trapdoor_recovers[OF td inv rep sm, of "c1 \<theta>'"] ne alg.cong0_sym alg.cong0_trans by blast
  then show "(a, rep (ek1 * r0_of x + r3_of x + [:q1:] * c1 \<theta>')) \<notin> {ct. guess_l2 \<theta> ct}"
    by (simp add: guess_l2_def)
qed

end

end

end

end
