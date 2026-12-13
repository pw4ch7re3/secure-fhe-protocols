(*  Title:      Bhattacharyya.thy
    The Bhattacharyya coefficient BC(p, q) = sum_x sqrt(p x * q x) of two pmfs (an spmf is a
    pmf on 'a option, so failure is an outcome like any other). BC is supermultiplicative
    under (adaptive) composition, and the L1 distance is at most 2 sqrt(1 - BC^2). For
    many queries this gives a loss growing with the square root of the number of queries.
*)

theory Bhattacharyya
  imports Gaussian_Smudging
begin

section \<open>Definition and basic facts\<close>

definition bc :: "'a pmf \<Rightarrow> 'a pmf \<Rightarrow> ennreal" where
  "bc p q = (\<integral>\<^sup>+ x. ennreal (sqrt (pmf p x * pmf q x)) \<partial>count_space UNIV)"

lemma ennreal_le_sqrt:
  fixes X :: ennreal
  assumes "X ^ 2 \<le> ennreal r"
  shows "X \<le> ennreal (sqrt r)"
proof (cases "0 \<le> r")
  case False
  then have "X ^ 2 \<le> 0" using assms by (simp add: ennreal_neg)
  then have "X ^ 2 = 0" using le_zero_eq by blast
  then have "X = 0" by simp
  then show ?thesis by simp
next
  case True
  have "X ^ 2 < \<top>" using assms ennreal_less_top le_less_trans by blast
  then have "X < \<top>" by (simp add: power_less_top_ennreal)
  then obtain x where x: "X = ennreal x" "0 \<le> x" by (cases X) auto
  have "ennreal (x ^ 2) \<le> ennreal r" using assms x by (simp add: ennreal_power)
  then have "x ^ 2 \<le> r" using True by (subst (asm) ennreal_le_iff) simp_all
  then have "x \<le> sqrt r" using x(2) by (simp add: real_le_rsqrt)
  then show ?thesis using x by (simp add: Extended_Nonnegative_Real.ennreal_leI)
qed

lemma ennreal_add2: "0 \<le> a \<Longrightarrow> 0 \<le> b \<Longrightarrow> ennreal a + 2 * ennreal b = ennreal (a + 2 * b)"
  by (simp add: ennreal_mult)

lemma sqrt_mult_split: "0 \<le> a \<Longrightarrow> 0 \<le> b \<Longrightarrow> 0 \<le> c \<Longrightarrow> 0 \<le> d \<Longrightarrow>
  sqrt (a * b) * sqrt (c * d) = sqrt (a * c) * sqrt (b * d)"
  by (simp add: real_sqrt_mult[symmetric] mult_ac)

lemma sq_sqrt_ennreal: "0 \<le> a \<Longrightarrow> (ennreal (sqrt a)) ^ 2 = ennreal a"
  by (subst ennreal_power) simp_all

lemma sq_sqrt_pmf: "(ennreal (sqrt (pmf p x))) ^ 2 = ennreal (pmf p x)"
  by (subst ennreal_power) simp_all

lemma bc_le_1: "bc p q \<le> 1"
proof -
  have "(bc p q) ^ 2 \<le> (\<integral>\<^sup>+ x. ennreal (sqrt (pmf p x)) ^ 2 \<partial>count_space UNIV)
                     * (\<integral>\<^sup>+ x. ennreal (sqrt (pmf q x)) ^ 2 \<partial>count_space UNIV)"
  proof -
    have "bc p q = (\<integral>\<^sup>+ x. ennreal (sqrt (pmf p x)) * ennreal (sqrt (pmf q x)) \<partial>count_space UNIV)"
      unfolding bc_def by (intro nn_integral_cong) (simp add: real_sqrt_mult ennreal_mult)
    then show ?thesis by (simp only:) (rule Cauchy_Schwarz_nn_integral; simp)
  qed
  also have "\<dots> = 1"
    by (simp add: sq_sqrt_pmf nn_integral_pmf_eq_1)
  finally have "(bc p q) ^ 2 \<le> ennreal 1" by simp
  then show ?thesis using ennreal_le_sqrt[of "bc p q" 1] by simp
qed

lemma bc_real:
  obtains b where "bc p q = ennreal b" "0 \<le> b" "b \<le> 1"
proof -
  have lt: "bc p q < \<top>" using bc_le_1[of p q] ennreal_one_less_top le_less_trans by blast
  have "enn2real (bc p q) \<le> 1" using bc_le_1[of p q] by (intro enn2real_leI) simp_all
  then show ?thesis using lt by (intro that[of "enn2real (bc p q)"]) simp_all
qed

lemma bc_refl: "bc p p = 1"
  unfolding bc_def by (simp add: nn_integral_pmf_eq_1)

lemma bc_sym: "bc p q = bc q p"
  unfolding bc_def by (simp add: mult.commute)

section \<open>Composition\<close>

lemma ennreal_pmf_bind_count:
  "ennreal (pmf (bind_pmf p f) y) = (\<integral>\<^sup>+ z. ennreal (pmf p z * pmf (f z) y) \<partial>count_space UNIV)"
  by (simp add: ennreal_pmf_bind nn_integral_measure_pmf ennreal_mult)

lemma bc_bind:
  "(\<integral>\<^sup>+ z. ennreal (sqrt (pmf p z * pmf p' z)) * bc (f z) (f' z) \<partial>count_space UNIV)
   \<le> bc (bind_pmf p f) (bind_pmf p' f')"
proof -
  define S where "S = set_pmf p"
  define g where "g z y = ennreal (sqrt (pmf p z * pmf (f z) y)) * ennreal (sqrt (pmf p' z * pmf (f' z) y))" for z y
  have g0: "g z y = 0" if "z \<notin> S" for z y
    using that by (simp add: g_def S_def set_pmf_iff)
  have g0': "g z = (\<lambda>_. 0)" if "z \<notin> S" for z
    using that by (simp add: fun_eq_iff g0)
  have "(\<integral>\<^sup>+ z. ennreal (sqrt (pmf p z * pmf p' z)) * bc (f z) (f' z) \<partial>count_space UNIV)
        = (\<integral>\<^sup>+ z. \<integral>\<^sup>+ y. g z y \<partial>count_space UNIV \<partial>count_space UNIV)"
  proof (rule nn_integral_cong)
    fix z
    have "ennreal (sqrt (pmf p z * pmf p' z)) * bc (f z) (f' z)
          = (\<integral>\<^sup>+ y. ennreal (sqrt (pmf p z * pmf p' z)) * ennreal (sqrt (pmf (f z) y * pmf (f' z) y)) \<partial>count_space UNIV)"
      unfolding bc_def by (rule nn_integral_cmult[symmetric]) simp
    also have "\<dots> = (\<integral>\<^sup>+ y. g z y \<partial>count_space UNIV)"
      by (intro nn_integral_cong)
         (simp add: g_def ennreal_mult[symmetric] sqrt_mult_split)
    finally show "ennreal (sqrt (pmf p z * pmf p' z)) * bc (f z) (f' z) = (\<integral>\<^sup>+ y. g z y \<partial>count_space UNIV)" .
  qed
  also have "\<dots> = (\<integral>\<^sup>+ z. \<integral>\<^sup>+ y. g z y \<partial>count_space UNIV \<partial>count_space S)"
    using g0 by (subst nn_integral_count_space_indicator[of S])
       (auto intro!: nn_integral_cong simp: g0' split: split_indicator)
  also have "\<dots> = (\<integral>\<^sup>+ y. \<integral>\<^sup>+ z. g z y \<partial>count_space S \<partial>count_space UNIV)"
    by (rule nn_integral_count_space_nn_integral[symmetric]) (simp_all add: S_def)
  also have "\<dots> \<le> (\<integral>\<^sup>+ y. ennreal (sqrt (pmf (bind_pmf p f) y * pmf (bind_pmf p' f') y)) \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix y
    have "(\<integral>\<^sup>+ z. g z y \<partial>count_space S) \<le> (\<integral>\<^sup>+ z. g z y \<partial>count_space UNIV)"
      by (subst nn_integral_count_space_indicator) (auto intro!: nn_integral_mono split: split_indicator)
    also have "\<dots> \<le> ennreal (sqrt (pmf (bind_pmf p f) y * pmf (bind_pmf p' f') y))"
    proof (rule ennreal_le_sqrt)
      have "(\<integral>\<^sup>+ z. g z y \<partial>count_space UNIV) ^ 2
            \<le> (\<integral>\<^sup>+ z. ennreal (sqrt (pmf p z * pmf (f z) y)) ^ 2 \<partial>count_space UNIV)
              * (\<integral>\<^sup>+ z. ennreal (sqrt (pmf p' z * pmf (f' z) y)) ^ 2 \<partial>count_space UNIV)"
        unfolding g_def by (rule Cauchy_Schwarz_nn_integral) simp_all
      also have "\<dots> = ennreal (pmf (bind_pmf p f) y) * ennreal (pmf (bind_pmf p' f') y)"
        by (simp add: sq_sqrt_ennreal ennreal_pmf_bind_count)
      also have "\<dots> = ennreal (pmf (bind_pmf p f) y * pmf (bind_pmf p' f') y)"
        by (simp add: ennreal_mult)
      finally show "(\<integral>\<^sup>+ z. g z y \<partial>count_space UNIV) ^ 2 \<le> ennreal (pmf (bind_pmf p f) y * pmf (bind_pmf p' f') y)" .
    qed
    finally show "(\<integral>\<^sup>+ z. g z y \<partial>count_space S) \<le> ennreal (sqrt (pmf (bind_pmf p f) y * pmf (bind_pmf p' f') y))" .
  qed
  also have "\<dots> = bc (bind_pmf p f) (bind_pmf p' f')" by (simp add: bc_def)
  finally show ?thesis .
qed

text \<open>The same first step on both sides.\<close>

lemma bc_bind_same:
  "(\<integral>\<^sup>+ z. ennreal (pmf p z) * bc (f z) (f' z) \<partial>count_space UNIV) \<le> bc (bind_pmf p f) (bind_pmf p f')"
  using bc_bind[of p p f f'] by simp

lemma bc_bind_lower:
  assumes "\<And>z. z \<in> set_pmf p \<Longrightarrow> z \<in> set_pmf p' \<Longrightarrow> c \<le> bc (f z) (f' z)"
  shows "bc p p' * c \<le> bc (bind_pmf p f) (bind_pmf p' f')"
proof -
  have "bc p p' * c = (\<integral>\<^sup>+ z. ennreal (sqrt (pmf p z * pmf p' z)) * c \<partial>count_space UNIV)"
    unfolding bc_def by (rule nn_integral_multc[symmetric]) simp
  also have "\<dots> \<le> (\<integral>\<^sup>+ z. ennreal (sqrt (pmf p z * pmf p' z)) * bc (f z) (f' z) \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix z
    show "ennreal (sqrt (pmf p z * pmf p' z)) * c \<le> ennreal (sqrt (pmf p z * pmf p' z)) * bc (f z) (f' z)"
    proof (cases "z \<in> set_pmf p \<and> z \<in> set_pmf p'")
      case True
      then show ?thesis using assms by (intro mult_left_mono) simp_all
    next
      case False
      then show ?thesis by (auto simp add: set_pmf_iff)
    qed
  qed
  also have "\<dots> \<le> bc (bind_pmf p f) (bind_pmf p' f')" by (rule bc_bind)
  finally show ?thesis .
qed

section \<open>From the Bhattacharyya coefficient to statistical distance\<close>

lemma nn_integral_sq_diff:
  "(\<integral>\<^sup>+ x. ennreal ((sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2) \<partial>count_space UNIV) + 2 * bc p q = 2"
proof -
  have "(\<integral>\<^sup>+ x. ennreal ((sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2) \<partial>count_space UNIV) + 2 * bc p q
        = (\<integral>\<^sup>+ x. ennreal ((sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2) + 2 * ennreal (sqrt (pmf p x * pmf q x)) \<partial>count_space UNIV)"
    unfolding bc_def by (subst nn_integral_add) (simp_all add: nn_integral_cmult)
  also have "\<dots> = (\<integral>\<^sup>+ x. ennreal (pmf p x) + ennreal (pmf q x) \<partial>count_space UNIV)"
  proof (rule nn_integral_cong)
    fix x
    have "(sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2 + 2 * sqrt (pmf p x * pmf q x) = pmf p x + pmf q x"
      by (simp add: power2_diff real_sqrt_mult)
    then show "ennreal ((sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2) + 2 * ennreal (sqrt (pmf p x * pmf q x))
               = ennreal (pmf p x) + ennreal (pmf q x)"
      using ennreal_add2[of "(sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2" "sqrt (pmf p x * pmf q x)"]
      by (simp add: ennreal_plus[symmetric] del: ennreal_plus)
  qed
  also have "\<dots> = 2"
    by (subst nn_integral_add) (simp_all add: nn_integral_pmf_eq_1)
  finally show ?thesis .
qed

lemma nn_integral_sq_sum:
  "(\<integral>\<^sup>+ x. ennreal ((sqrt (pmf p x) + sqrt (pmf q x))\<^sup>2) \<partial>count_space UNIV) = 2 + 2 * bc p q"
proof -
  have "(\<integral>\<^sup>+ x. ennreal ((sqrt (pmf p x) + sqrt (pmf q x))\<^sup>2) \<partial>count_space UNIV)
        = (\<integral>\<^sup>+ x. ennreal (pmf p x) + ennreal (pmf q x) + 2 * ennreal (sqrt (pmf p x * pmf q x)) \<partial>count_space UNIV)"
  proof (rule nn_integral_cong)
    fix x
    have "(sqrt (pmf p x) + sqrt (pmf q x))\<^sup>2 = pmf p x + pmf q x + 2 * sqrt (pmf p x * pmf q x)"
      by (simp add: power2_sum real_sqrt_mult)
    then show "ennreal ((sqrt (pmf p x) + sqrt (pmf q x))\<^sup>2)
               = ennreal (pmf p x) + ennreal (pmf q x) + 2 * ennreal (sqrt (pmf p x * pmf q x))"
      by (simp add: ennreal_plus ennreal_mult'')
  qed
  also have "\<dots> = 2 + 2 * bc p q"
    unfolding bc_def by (simp add: nn_integral_add nn_integral_cmult nn_integral_pmf_eq_1 one_add_one)
  finally show ?thesis .
qed

lemma l1_le_bc:
  "(\<integral>\<^sup>+ x. ennreal \<bar>pmf p x - pmf q x\<bar> \<partial>count_space UNIV) \<le> ennreal (2 * sqrt (1 - (enn2real (bc p q))\<^sup>2))"
proof -
  obtain b where b: "bc p q = ennreal b" "0 \<le> b" "b \<le> 1" by (rule bc_real)
  define H where "H = (\<integral>\<^sup>+ x. ennreal ((sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2) \<partial>count_space UNIV)"
  have "H + ennreal (2 * b) = ennreal 2"
    using nn_integral_sq_diff[of p q] b by (simp add: H_def ennreal_mult)
  then have Hfin: "H \<noteq> \<top>" by (metis ennreal_add_eq_top ennreal_neq_top)
  then obtain h where h: "H = ennreal h" "0 \<le> h" by (cases H) auto
  have "ennreal (h + 2 * b) = ennreal 2"
    using \<open>H + ennreal (2 * b) = ennreal 2\<close> h b by simp
  then have "h + 2 * b = 2" using h(2) b(2) by (subst (asm) ennreal_inj) simp_all
  then have H: "H = ennreal (2 - 2 * b)" using h by simp
  have P: "(\<integral>\<^sup>+ x. ennreal ((sqrt (pmf p x) + sqrt (pmf q x))\<^sup>2) \<partial>count_space UNIV) = ennreal (2 + 2 * b)"
    using nn_integral_sq_sum[of p q] b by (simp add: ennreal_plus ennreal_mult)
  define F where "F x = ennreal \<bar>sqrt (pmf p x) - sqrt (pmf q x)\<bar>" for x
  define G where "G x = ennreal (sqrt (pmf p x) + sqrt (pmf q x))" for x
  have FG: "F x * G x = ennreal \<bar>pmf p x - pmf q x\<bar>" for x
  proof -
    have "\<bar>sqrt (pmf p x) - sqrt (pmf q x)\<bar> * (sqrt (pmf p x) + sqrt (pmf q x)) = \<bar>pmf p x - pmf q x\<bar>"
    proof -
      have "\<bar>sqrt (pmf p x) - sqrt (pmf q x)\<bar> * (sqrt (pmf p x) + sqrt (pmf q x))
            = \<bar>(sqrt (pmf p x) - sqrt (pmf q x)) * (sqrt (pmf p x) + sqrt (pmf q x))\<bar>"
        by (simp add: abs_mult)
      also have "(sqrt (pmf p x) - sqrt (pmf q x)) * (sqrt (pmf p x) + sqrt (pmf q x)) = pmf p x - pmf q x"
        by (simp add: algebra_simps)
      finally show ?thesis .
    qed
    then show ?thesis by (simp add: F_def G_def ennreal_mult[symmetric] del: ennreal_plus)
  qed
  have F2: "F x ^ 2 = ennreal ((sqrt (pmf p x) - sqrt (pmf q x))\<^sup>2)" for x
    by (simp add: F_def ennreal_power)
  have G2: "G x ^ 2 = ennreal ((sqrt (pmf p x) + sqrt (pmf q x))\<^sup>2)" for x
    by (simp add: G_def ennreal_power del: ennreal_plus)
  have "(\<integral>\<^sup>+ x. ennreal \<bar>pmf p x - pmf q x\<bar> \<partial>count_space UNIV) ^ 2
        \<le> (\<integral>\<^sup>+ x. F x ^ 2 \<partial>count_space UNIV) * (\<integral>\<^sup>+ x. G x ^ 2 \<partial>count_space UNIV)"
    unfolding FG[symmetric] by (rule Cauchy_Schwarz_nn_integral) simp_all
  also have "\<dots> = ennreal ((2 - 2 * b) * (2 + 2 * b))"
    using b by (simp add: F2 G2 H_def[symmetric] H P ennreal_mult)
  also have "(2 - 2 * b) * (2 + 2 * b) = (2 * sqrt (1 - b\<^sup>2))\<^sup>2"
  proof -
    have "b\<^sup>2 \<le> 1" using b by (simp add: power_le_one)
    then show ?thesis by (simp add: power_mult_distrib algebra_simps power2_eq_square)
  qed
  finally have "(\<integral>\<^sup>+ x. ennreal \<bar>pmf p x - pmf q x\<bar> \<partial>count_space UNIV) \<le> ennreal (sqrt ((2 * sqrt (1 - b\<^sup>2))\<^sup>2))"
    by (rule ennreal_le_sqrt)
  moreover have "sqrt ((2 * sqrt (1 - b\<^sup>2))\<^sup>2) = 2 * sqrt (1 - b\<^sup>2)"
  proof -
    have "b\<^sup>2 \<le> 1" using b by (simp add: power_le_one)
    then have "0 \<le> 2 * sqrt (1 - b\<^sup>2)" by simp
    then show ?thesis by (simp only: real_sqrt_abs abs_of_nonneg)
  qed
  ultimately show ?thesis using b by simp
qed

lemma l1_spmf_le_pmf:
  fixes p q :: "'a spmf"
  shows "(\<integral>\<^sup>+ x. ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV)
         \<le> (\<integral>\<^sup>+ x. ennreal \<bar>pmf p x - pmf q x\<bar> \<partial>count_space UNIV)"
proof -
  have "(\<integral>\<^sup>+ x. ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV)
        = (\<integral>\<^sup>+ x. ennreal \<bar>pmf p x - pmf q x\<bar> \<partial>count_space (range Some))"
    by (subst nn_integral_count_space_reindex) simp_all
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal \<bar>pmf p x - pmf q x\<bar> \<partial>count_space UNIV)"
    by (subst nn_integral_count_space_indicator) (auto intro!: nn_integral_mono split: split_indicator)
  finally show ?thesis .
qed

theorem sd_close_bc:
  fixes p q :: "'a spmf"
  assumes b: "ennreal b \<le> bc p q" "0 \<le> b"
  shows "sd_close (2 * sqrt (1 - b\<^sup>2)) p q"
proof -
  obtain c where c: "bc p q = ennreal c" "0 \<le> c" "c \<le> 1" by (rule bc_real)
  have bc': "b \<le> c" using b c by (simp add: ennreal_le_iff)
  have "b\<^sup>2 \<le> c\<^sup>2" using bc' b(2) by (simp add: power_mono)
  then have mono: "2 * sqrt (1 - c\<^sup>2) \<le> 2 * sqrt (1 - b\<^sup>2)" by simp
  show ?thesis
  proof (rule sd_close_l1)
    have "(\<integral>\<^sup>+ x. ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV)
          \<le> (\<integral>\<^sup>+ x. ennreal \<bar>pmf p x - pmf q x\<bar> \<partial>count_space UNIV)" by (rule l1_spmf_le_pmf)
    also have "\<dots> \<le> ennreal (2 * sqrt (1 - (enn2real (bc p q))\<^sup>2))" by (rule l1_le_bc)
    also have "\<dots> = ennreal (2 * sqrt (1 - c\<^sup>2))" using c by simp
    also have "\<dots> \<le> ennreal (2 * sqrt (1 - b\<^sup>2))" using mono by (rule Extended_Nonnegative_Real.ennreal_leI)
    finally show "(\<integral>\<^sup>+ x. ennreal \<bar>spmf p x - spmf q x\<bar> \<partial>count_space UNIV) \<le> ennreal (2 * sqrt (1 - b\<^sup>2))" .
    have "b \<le> 1" using bc' c by simp
    then have "b\<^sup>2 \<le> 1" using b(2) by (simp add: power_le_one)
    then show "0 \<le> 2 * sqrt (1 - b\<^sup>2)" by simp
  qed
qed


section \<open>Adaptive composition for oracle interactions\<close>

lemma bc_return_same: "bc (return_pmf x) (return_pmf x) = 1"
  by (rule bc_refl)

lemma bc_bind_spmf_lower:
  fixes p p' :: "'a spmf"
  assumes c1: "c \<le> 1"
    and c: "\<And>z. Some z \<in> set_pmf p \<Longrightarrow> Some z \<in> set_pmf p' \<Longrightarrow> c \<le> bc (f z) (f' z)"
  shows "bc p p' * c \<le> bc (bind_spmf p f) (bind_spmf p' f')"
  unfolding bind_spmf_def
proof (rule bc_bind_lower)
  fix z assume "z \<in> set_pmf p" "z \<in> set_pmf p'"
  then show "c \<le> bc (case z of None \<Rightarrow> return_pmf None | Some a' \<Rightarrow> f a')
                      (case z of None \<Rightarrow> return_pmf None | Some a' \<Rightarrow> f' a')"
    using c1 c by (cases z) (simp_all add: bc_refl)
qed

lemma run_gpv_step:
  "run_gpv Orc gpv s = bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
     | IO out c \<Rightarrow> bind_spmf (Orc s out) (\<lambda>(y, s'). run_gpv Orc (c y) s'))"
  by (subst exec_gpv.simps)
     (auto simp add: map_spmf_bind_spmf o_def split_def intro!: bind_spmf_cong split: generat.split)

theorem run_gpv_bc:
  fixes O1 O2 :: "'s \<Rightarrow> 'o \<Rightarrow> ('i \<times> 's) spmf"
  assumes step: "\<And>s x. s \<in> I \<Longrightarrow> ennreal \<beta> \<le> bc (O1 s x) (O2 s x)"
    and pres: "\<And>s x y s'. s \<in> I \<Longrightarrow> Some (y, s') \<in> set_pmf (O1 s x) \<Longrightarrow> s' \<in> I"
    and \<beta>: "0 \<le> \<beta>" "\<beta> \<le> 1"
  shows "interaction_bounded_by (\<lambda>_. True) gpv (enat n) \<Longrightarrow> s \<in> I
         \<Longrightarrow> ennreal (\<beta> ^ n) \<le> bc (run_gpv O1 gpv s) (run_gpv O2 gpv s)"
proof (induction n arbitrary: gpv s)
  case 0
  have "bc (the_gpv gpv) (the_gpv gpv) * ennreal (\<beta> ^ 0)
        \<le> bc (run_gpv O1 gpv s) (run_gpv O2 gpv s)"
    unfolding run_gpv_step[of O1 gpv s] run_gpv_step[of O2 gpv s]
  proof (rule bc_bind_spmf_lower)
    fix g assume g: "Some g \<in> set_pmf (the_gpv gpv)"
    show "ennreal (\<beta> ^ 0) \<le> bc (case g of Pure x \<Rightarrow> return_spmf x
                 | IO out c \<Rightarrow> bind_spmf (O1 s out) (\<lambda>(y, s'). run_gpv O1 (c y) s'))
               (case g of Pure x \<Rightarrow> return_spmf x
                 | IO out c \<Rightarrow> bind_spmf (O2 s out) (\<lambda>(y, s'). run_gpv O2 (c y) s'))"
    proof (cases g)
      case (Pure x)
      then show ?thesis by (simp add: bc_refl)
    next
      case (IO out c)
      have gIO: "IO out c \<in> set_spmf (the_gpv gpv)" using g IO by (simp add: in_set_spmf)
      have "enat 0 \<noteq> 0"
        using interaction_bounded_by_IO[OF gIO "0.prems"(1), of undefined] by simp
      then show ?thesis by (simp add: zero_enat_def)
    qed
  qed simp
  then show ?case by (simp add: bc_refl)
next
  case (Suc n)
  have "bc (the_gpv gpv) (the_gpv gpv) * ennreal (\<beta> ^ Suc n)
        \<le> bc (run_gpv O1 gpv s) (run_gpv O2 gpv s)"
    unfolding run_gpv_step[of O1 gpv s] run_gpv_step[of O2 gpv s]
  proof (rule bc_bind_spmf_lower)
    show "ennreal (\<beta> ^ Suc n) \<le> 1" using \<beta> by (simp add: power_le_one mult_le_one)
    fix g assume g: "Some g \<in> set_pmf (the_gpv gpv)"
    show "ennreal (\<beta> ^ Suc n) \<le> bc (case g of Pure x \<Rightarrow> return_spmf x
                 | IO out c \<Rightarrow> bind_spmf (O1 s out) (\<lambda>(y, s'). run_gpv O1 (c y) s'))
               (case g of Pure x \<Rightarrow> return_spmf x
                 | IO out c \<Rightarrow> bind_spmf (O2 s out) (\<lambda>(y, s'). run_gpv O2 (c y) s'))"
    proof (cases g)
      case (Pure x)
      then show ?thesis using \<beta> by (simp add: bc_refl power_le_one mult_le_one)
    next
      case (IO out c)
      have gIO: "IO out c \<in> set_spmf (the_gpv gpv)" using g IO by (simp add: in_set_spmf)
      have bound: "interaction_bounded_by (\<lambda>_. True) (c input) (enat n)" for input
        using interaction_bounded_by_IO[OF gIO Suc.prems(1), of input]
        by (simp add: eSuc_enat[symmetric] eSuc_minus_1)
      have "bc (O1 s out) (O2 s out) * ennreal (\<beta> ^ n)
            \<le> bc (bind_spmf (O1 s out) (\<lambda>(y, s'). run_gpv O1 (c y) s'))
                 (bind_spmf (O2 s out) (\<lambda>(y, s'). run_gpv O2 (c y) s'))"
      proof (rule bc_bind_spmf_lower)
        show "ennreal (\<beta> ^ n) \<le> 1" using \<beta> by (simp add: power_le_one)
        fix w assume w: "Some w \<in> set_pmf (O1 s out)" and "Some w \<in> set_pmf (O2 s out)"
        obtain y s' where w_eq: "w = (y, s')" by fastforce
        have "s' \<in> I" using pres[OF Suc.prems(2)] w w_eq by simp
        then show "ennreal (\<beta> ^ n) \<le> bc ((\<lambda>(y, s'). run_gpv O1 (c y) s') w) ((\<lambda>(y, s'). run_gpv O2 (c y) s') w)"
          using Suc.IH[OF bound] w_eq by simp
      qed
      moreover have "ennreal (\<beta> ^ Suc n) \<le> bc (O1 s out) (O2 s out) * ennreal (\<beta> ^ n)"
      proof -
        have "ennreal (\<beta> ^ Suc n) = ennreal \<beta> * ennreal (\<beta> ^ n)"
          using \<beta> by (simp add: ennreal_mult[symmetric])
        also have "\<dots> \<le> bc (O1 s out) (O2 s out) * ennreal (\<beta> ^ n)"
          by (rule mult_right_mono[OF step[OF Suc.prems(2)]]) simp
        finally show ?thesis .
      qed
      ultimately show ?thesis using IO by simp
    qed
  qed
  then show ?case by (simp add: bc_refl)
qed


lemma exec_gpv_step:
  "exec_gpv Orc gpv s = bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf (x, s)
     | IO out c \<Rightarrow> bind_spmf (Orc s out) (\<lambda>(y, s'). exec_gpv Orc (c y) s'))"
  by (subst exec_gpv.simps) (auto simp add: split_def intro!: bind_spmf_cong split: generat.split)

lemma bc_map_spmf_mono: "bc p q \<le> bc (map_spmf f p) (map_spmf f q)"
proof -
  have "bc p q * 1 \<le> bc (bind_spmf p (\<lambda>z. return_spmf (f z))) (bind_spmf q (\<lambda>z. return_spmf (f z)))"
    by (rule bc_bind_spmf_lower) (simp_all add: bc_refl)
  then show ?thesis by (simp add: map_spmf_conv_bind_spmf)
qed

lemma one_minus_exp_neg_le: "1 - exp (- x) \<le> (x :: real)"
  using exp_ge_add_one_self[of "- x"] by simp

theorem exec_gpv_bc:
  fixes O1 O2 :: "'s \<Rightarrow> 'o \<Rightarrow> ('i \<times> 's) spmf"
  assumes step: "\<And>s x. s \<in> I \<Longrightarrow> ennreal \<beta> \<le> bc (O1 s x) (O2 s x)"
    and pres: "\<And>s x y s'. s \<in> I \<Longrightarrow> Some (y, s') \<in> set_pmf (O1 s x) \<Longrightarrow> s' \<in> I"
    and \<beta>: "0 \<le> \<beta>" "\<beta> \<le> 1"
  shows "interaction_bounded_by (\<lambda>_. True) gpv (enat n) \<Longrightarrow> s \<in> I
         \<Longrightarrow> ennreal (\<beta> ^ n) \<le> bc (exec_gpv O1 gpv s) (exec_gpv O2 gpv s)"
proof (induction n arbitrary: gpv s)
  case 0
  have "bc (the_gpv gpv) (the_gpv gpv) * ennreal (\<beta> ^ 0)
        \<le> bc (exec_gpv O1 gpv s) (exec_gpv O2 gpv s)"
    unfolding exec_gpv_step[of O1 gpv s] exec_gpv_step[of O2 gpv s]
  proof (rule bc_bind_spmf_lower)
    fix g assume g: "Some g \<in> set_pmf (the_gpv gpv)"
    show "ennreal (\<beta> ^ 0) \<le> bc (case g of Pure x \<Rightarrow> return_spmf (x, s)
                 | IO out c \<Rightarrow> bind_spmf (O1 s out) (\<lambda>(y, s'). exec_gpv O1 (c y) s'))
               (case g of Pure x \<Rightarrow> return_spmf (x, s)
                 | IO out c \<Rightarrow> bind_spmf (O2 s out) (\<lambda>(y, s'). exec_gpv O2 (c y) s'))"
    proof (cases g)
      case (Pure x)
      then show ?thesis by (simp add: bc_refl)
    next
      case (IO out c)
      have gIO: "IO out c \<in> set_spmf (the_gpv gpv)" using g IO by (simp add: in_set_spmf)
      have "enat 0 \<noteq> 0"
        using interaction_bounded_by_IO[OF gIO "0.prems"(1), of undefined] by simp
      then show ?thesis by (simp add: zero_enat_def)
    qed
  qed simp
  then show ?case by (simp add: bc_refl)
next
  case (Suc n)
  have "bc (the_gpv gpv) (the_gpv gpv) * ennreal (\<beta> ^ Suc n)
        \<le> bc (exec_gpv O1 gpv s) (exec_gpv O2 gpv s)"
    unfolding exec_gpv_step[of O1 gpv s] exec_gpv_step[of O2 gpv s]
  proof (rule bc_bind_spmf_lower)
    show "ennreal (\<beta> ^ Suc n) \<le> 1" using \<beta> by (simp add: power_le_one mult_le_one)
    fix g assume g: "Some g \<in> set_pmf (the_gpv gpv)"
    show "ennreal (\<beta> ^ Suc n) \<le> bc (case g of Pure x \<Rightarrow> return_spmf (x, s)
                 | IO out c \<Rightarrow> bind_spmf (O1 s out) (\<lambda>(y, s'). exec_gpv O1 (c y) s'))
               (case g of Pure x \<Rightarrow> return_spmf (x, s)
                 | IO out c \<Rightarrow> bind_spmf (O2 s out) (\<lambda>(y, s'). exec_gpv O2 (c y) s'))"
    proof (cases g)
      case (Pure x)
      then show ?thesis using \<beta> by (simp add: bc_refl power_le_one mult_le_one)
    next
      case (IO out c)
      have gIO: "IO out c \<in> set_spmf (the_gpv gpv)" using g IO by (simp add: in_set_spmf)
      have bound: "interaction_bounded_by (\<lambda>_. True) (c input) (enat n)" for input
        using interaction_bounded_by_IO[OF gIO Suc.prems(1), of input]
        by (simp add: eSuc_enat[symmetric] eSuc_minus_1)
      have "bc (O1 s out) (O2 s out) * ennreal (\<beta> ^ n)
            \<le> bc (bind_spmf (O1 s out) (\<lambda>(y, s'). exec_gpv O1 (c y) s'))
                 (bind_spmf (O2 s out) (\<lambda>(y, s'). exec_gpv O2 (c y) s'))"
      proof (rule bc_bind_spmf_lower)
        show "ennreal (\<beta> ^ n) \<le> 1" using \<beta> by (simp add: power_le_one)
        fix w assume w: "Some w \<in> set_pmf (O1 s out)" and "Some w \<in> set_pmf (O2 s out)"
        obtain y s' where w_eq: "w = (y, s')" by fastforce
        have "s' \<in> I" using pres[OF Suc.prems(2)] w w_eq by simp
        then show "ennreal (\<beta> ^ n) \<le> bc ((\<lambda>(y, s'). exec_gpv O1 (c y) s') w) ((\<lambda>(y, s'). exec_gpv O2 (c y) s') w)"
          using Suc.IH[OF bound] w_eq by simp
      qed
      moreover have "ennreal (\<beta> ^ Suc n) \<le> bc (O1 s out) (O2 s out) * ennreal (\<beta> ^ n)"
      proof -
        have "ennreal (\<beta> ^ Suc n) = ennreal \<beta> * ennreal (\<beta> ^ n)"
          using \<beta> by (simp add: ennreal_mult[symmetric])
        also have "\<dots> \<le> bc (O1 s out) (O2 s out) * ennreal (\<beta> ^ n)"
          by (rule mult_right_mono[OF step[OF Suc.prems(2)]]) simp
        finally show ?thesis .
      qed
      ultimately show ?thesis using IO by simp
    qed
  qed
  then show ?case by (simp add: bc_refl)
qed


section \<open>A lower bound on BC from the chi-square moment\<close>

lemma ennreal_mult2: "0 \<le> a \<Longrightarrow> 0 \<le> b \<Longrightarrow> ennreal a * ennreal b = ennreal (a * b)"
  by (simp add: ennreal_mult)

theorem bc_ge_moment:
  fixes p q :: "'a pmf"
  assumes supp: "\<And>x. pmf q x = 0 \<Longrightarrow> pmf p x = 0"
    and M: "(\<integral>\<^sup>+ x. ennreal ((pmf p x)\<^sup>2 / pmf q x) \<partial>count_space UNIV) = ennreal C"
    and C: "0 < C"
  shows "ennreal (1 / sqrt C) \<le> bc p q"
proof -
  define r where "r x = sqrt (sqrt (pmf p x * pmf q x))" for x
  define t where "t x = pmf p x / r x" for x
  have r0: "0 \<le> r x" for x by (simp add: r_def)
  have t0: "0 \<le> t x" for x by (simp add: t_def r_def)
  have rt: "r x * t x = pmf p x" for x
  proof (cases "r x = 0")
    case True
    then have "pmf p x * pmf q x = 0" by (simp add: r_def)
    then have "pmf p x = 0" using supp[of x] by auto
    then show ?thesis by (simp add: t_def)
  next
    case False
    then show ?thesis by (simp add: t_def)
  qed
  have r2: "ennreal (r x) ^ 2 = ennreal (sqrt (pmf p x * pmf q x))" for x
    by (simp add: r_def ennreal_power)
  have t2: "ennreal (t x) ^ 2 = ennreal (sqrt (pmf p x)) * ennreal (pmf p x / sqrt (pmf q x))" for x
  proof (cases "pmf p x = 0 \<or> pmf q x = 0")
    case True
    then have "pmf p x = 0" using supp[of x] by auto
    then show ?thesis by (simp add: t_def)
  next
    case False
    then have pp: "0 < pmf p x" and qp: "0 < pmf q x" using pmf_nonneg[of p x] pmf_nonneg[of q x] by auto
    have "(t x)\<^sup>2 = (pmf p x)\<^sup>2 / sqrt (pmf p x * pmf q x)"
      by (simp add: t_def r_def power_divide real_sqrt_pow2 del: real_sqrt_mult)
    also have "\<dots> = sqrt (pmf p x) * (pmf p x / sqrt (pmf q x))"
    proof -
      have sp: "(sqrt (pmf p x))\<^sup>2 = pmf p x" using pp by simp
      have "sqrt (pmf p x) > 0" "sqrt (pmf q x) > 0" using pp qp by simp_all
      then show ?thesis
        by (subst (1 3) sp[symmetric]) (simp add: real_sqrt_mult field_simps power2_eq_square)
    qed
    finally have E: "(t x)\<^sup>2 = sqrt (pmf p x) * (pmf p x / sqrt (pmf q x))" .
    have "ennreal (t x) ^ 2 = ennreal ((t x)\<^sup>2)" using t0[of x] by (simp add: ennreal_power)
    also have "\<dots> = ennreal (sqrt (pmf p x)) * ennreal (pmf p x / sqrt (pmf q x))"
      unfolding E by (rule ennreal_mult) simp_all
    finally show ?thesis .
  qed
  have a2: "ennreal (sqrt (pmf p x)) ^ 2 = ennreal (pmf p x)" for x by (rule sq_sqrt_pmf)
  have b2: "ennreal (pmf p x / sqrt (pmf q x)) ^ 2 = ennreal ((pmf p x)\<^sup>2 / pmf q x)" for x
    by (simp add: ennreal_power power_divide)
  define T where "T = (\<integral>\<^sup>+ x. ennreal (t x) ^ 2 \<partial>count_space UNIV)"
  have "1 ^ 2 \<le> bc p q * T"
  proof -
    have I1: "(\<integral>\<^sup>+ x. ennreal (r x) * ennreal (t x) \<partial>count_space UNIV) = 1"
      by (simp add: ennreal_mult2 r0 t0 rt nn_integral_pmf_eq_1)
    have "(\<integral>\<^sup>+ x. ennreal (r x) * ennreal (t x) \<partial>count_space UNIV) ^ 2
          \<le> (\<integral>\<^sup>+ x. ennreal (r x) ^ 2 \<partial>count_space UNIV) * T"
      unfolding T_def by (rule Cauchy_Schwarz_nn_integral) simp_all
    then show ?thesis by (simp only: I1 r2 bc_def[symmetric])
  qed
  moreover have "T ^ 2 \<le> ennreal C"
  proof -
    have "T ^ 2 \<le> (\<integral>\<^sup>+ x. ennreal (sqrt (pmf p x)) ^ 2 \<partial>count_space UNIV)
                 * (\<integral>\<^sup>+ x. ennreal (pmf p x / sqrt (pmf q x)) ^ 2 \<partial>count_space UNIV)"
      unfolding T_def t2 by (rule Cauchy_Schwarz_nn_integral) simp_all
    also have "\<dots> = ennreal C" by (simp only: a2 b2 M nn_integral_pmf_eq_1) simp
    finally show ?thesis .
  qed
  ultimately have "1 \<le> (bc p q) ^ 2 * ennreal C"
  proof -
    assume A: "1 ^ 2 \<le> bc p q * T" and B: "T ^ 2 \<le> ennreal C"
    have "(1::ennreal) = (1 ^ 2) ^ 2" by simp
    also have "\<dots> \<le> (bc p q * T) ^ 2" using A by (intro power_mono) simp_all
    also have "\<dots> = (bc p q) ^ 2 * T ^ 2" by (simp add: power_mult_distrib)
    also have "\<dots> \<le> (bc p q) ^ 2 * ennreal C" using B by (intro mult_left_mono) simp_all
    finally show ?thesis .
  qed
  moreover obtain b where b: "bc p q = ennreal b" "0 \<le> b" "b \<le> 1" by (rule bc_real)
  ultimately have L: "1 \<le> (ennreal b) ^ 2 * ennreal C" by simp
  have "(ennreal b) ^ 2 * ennreal C = ennreal (b\<^sup>2 * C)"
    using b(2) C by (simp add: ennreal_power ennreal_mult2)
  then have "ennreal 1 \<le> ennreal (b\<^sup>2 * C)" using L by simp
  then have "1 \<le> b\<^sup>2 * C" using b C by (subst (asm) ennreal_le_iff) simp_all
  then have "1 / C \<le> b\<^sup>2" using C by (simp add: field_simps)
  then have "sqrt (1 / C) \<le> sqrt (b\<^sup>2)" by (rule real_sqrt_le_mono)
  then have "1 / sqrt C \<le> b" using b(2) by (simp add: real_sqrt_divide)
  then show ?thesis using b by (simp add: Extended_Nonnegative_Real.ennreal_leI)
qed

lemma nn_integral_option_None0:
  fixes f :: "'a option \<Rightarrow> ennreal"
  assumes "f None = 0"
  shows "(\<integral>\<^sup>+ x. f x \<partial>count_space UNIV) = (\<integral>\<^sup>+ x. f (Some x) \<partial>count_space UNIV)"
proof -
  have "(\<integral>\<^sup>+ x. f (Some x) \<partial>count_space UNIV) = (\<integral>\<^sup>+ x. f x \<partial>count_space (range Some))"
    by (subst nn_integral_count_space_reindex) simp_all
  also have "\<dots> = (\<integral>\<^sup>+ x. f x \<partial>count_space UNIV)"
  proof (subst nn_integral_count_space_indicator, simp, intro nn_integral_cong)
    fix x :: "'a option"
    show "f x * indicator (range Some) x = f x" using assms by (cases x) simp_all
  qed
  finally show ?thesis by simp
qed

section \<open>Shifted discrete Gaussians\<close>

theorem gaussian_bc:
  assumes s: "0 < s"
  shows "ennreal (exp (- pi * (real_of_int e)\<^sup>2 / s\<^sup>2))
         \<le> bc (map_spmf (\<lambda>u. e + u) (discrete_gaussian s)) (discrete_gaussian s)"
proof -
  define a where "a = pi * (real_of_int e)\<^sup>2 / s\<^sup>2"
  define C where "C = exp (2 * pi * (real_of_int e)\<^sup>2 / s\<^sup>2)"
  let ?p = "map_spmf (\<lambda>u. e + u) (discrete_gaussian s)"
  let ?q = "discrete_gaussian s"
  have pNone: "pmf ?p None = 0"
    by (simp add: pmf_None_eq_weight_spmf lossless_weight_spmfD)
  have qNone: "pmf ?q None = 0"
    by (simp add: pmf_None_eq_weight_spmf lossless_weight_spmfD)
  have supp: "pmf ?p x = 0" if "pmf ?q x = 0" for x
  proof (cases x)
    case None then show ?thesis using pNone by simp
  next
    case (Some y)
    then show ?thesis using that spmf_pos[OF s, of y] by simp
  qed
  have M: "(\<integral>\<^sup>+ x. ennreal ((pmf ?p x)\<^sup>2 / pmf ?q x) \<partial>count_space UNIV) = ennreal C"
    unfolding C_def
    by (subst nn_integral_option_None0) (simp_all add: pNone spmf_shift[OF s] chi2_moment[OF s])
  have Cpos: "0 < C" unfolding C_def by simp
  have "ennreal (1 / sqrt C) \<le> bc ?p ?q"
    using bc_ge_moment[where p="?p" and q="?q" and C=C] supp M Cpos by blast
  moreover have "1 / sqrt C = exp (- a)"
  proof -
    have "sqrt C = exp a"
      by (rule real_sqrt_unique) (simp_all add: C_def a_def power2_eq_square exp_add[symmetric])
    then show ?thesis by (simp add: exp_minus field_simps)
  qed
  ultimately show ?thesis by (simp add: a_def)
qed

corollary gaussian_bc_bounded:
  assumes s: "0 < s" and e: "\<bar>e\<bar> \<le> B"
  shows "ennreal (exp (- pi * (real_of_int B)\<^sup>2 / s\<^sup>2))
         \<le> bc (map_spmf (\<lambda>u. e + u) (discrete_gaussian s)) (discrete_gaussian s)"
proof -
  have "(real_of_int e)\<^sup>2 \<le> (real_of_int B)\<^sup>2"
    using e by (simp add: abs_le_square_iff[symmetric])
  then have "pi * (real_of_int e)\<^sup>2 / s\<^sup>2 \<le> pi * (real_of_int B)\<^sup>2 / s\<^sup>2"
    using s by (simp add: divide_right_mono)
  then have "exp (- pi * (real_of_int B)\<^sup>2 / s\<^sup>2) \<le> exp (- pi * (real_of_int e)\<^sup>2 / s\<^sup>2)" by simp
  then show ?thesis
    by (rule order_trans[OF Extended_Nonnegative_Real.ennreal_leI gaussian_bc[OF s]])
qed

end
