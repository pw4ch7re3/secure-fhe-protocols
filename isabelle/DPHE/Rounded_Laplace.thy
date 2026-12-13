(*  Title:      Rounded_Laplace.thy
    The rounded Laplace distribution round(t), t ~ Lap(b): its probability mass
    function obtained from the continuous Laplace distribution of the AFP entry
    Differential_Privacy, its exact tail, the shift (privacy) bound, and the
    N-dimensional Laplace mechanism on integer vectors used by the reference paper
    (M(theta, x) = f(theta, x) + round(t), t ~ Lap(N tau / eps)^N).
*)

theory Rounded_Laplace
  imports DP_Closeness Differential_Privacy.Laplace_Distribution
begin

section \<open>The continuous Laplace distribution and rounding\<close>

definition lap_measure :: "real \<Rightarrow> real measure" where
  "lap_measure b = density lborel (laplace_density b 0)"

lemma prob_space_lap_measure: "0 < b \<Longrightarrow> prob_space (lap_measure b)"
  unfolding lap_measure_def by (rule prob_space_laplacian_density)

lemma sets_lap_measure [simp, measurable_cong]: "sets (lap_measure b) = sets borel"
  by (simp add: lap_measure_def)

lemma space_lap_measure [simp]: "space (lap_measure b) = UNIV"
  by (simp add: lap_measure_def)

lemma singleton_null_lap_measure: "{a} \<in> null_sets (lap_measure b)"
proof -
  have m: "(\<lambda>x. ennreal (laplace_density b 0 x)) \<in> borel_measurable lborel" by measurable
  have "AE x in lborel. x \<in> {a} \<longrightarrow> ennreal (laplace_density b 0 x) = 0"
    using AE_lborel_singleton[of a] by eventually_elim auto
  then show ?thesis
    unfolding lap_measure_def null_sets_density_iff[OF m] by simp
qed

lemma emeasure_lap_atMost:
  "0 < b \<Longrightarrow> emeasure (lap_measure b) {..a} = ennreal (laplace_CDF b 0 a)"
  unfolding lap_measure_def by (rule emeasure_laplace_density)

lemma emeasure_lap_lessThan:
  assumes "0 < b"
  shows "emeasure (lap_measure b) {..<a} = ennreal (laplace_CDF b 0 a)"
proof -
  have "{..<a} = {..a} - {a}" by auto
  then have "emeasure (lap_measure b) {..<a} = emeasure (lap_measure b) {..a}"
    by (simp add: emeasure_Diff_null_set[OF singleton_null_lap_measure])
  then show ?thesis using emeasure_lap_atMost[OF assms] by simp
qed

lemma laplace_CDF_mono:
  assumes b: "0 < b" and "x \<le> y"
  shows "laplace_CDF b 0 x \<le> laplace_CDF b 0 y"
proof -
  have "emeasure (lap_measure b) {..<x} \<le> emeasure (lap_measure b) {..<y}"
    using \<open>x \<le> y\<close> by (intro emeasure_mono) auto
  then show ?thesis
    by (simp add: emeasure_lap_lessThan[OF b] ennreal_le_iff[OF laplace_CDF_nonneg])
qed

lemma measurable_round_real [measurable]: "(round :: real \<Rightarrow> int) \<in> borel \<rightarrow>\<^sub>M count_space UNIV"
  unfolding round_def[abs_def] by measurable

lemma round_eq_iff: "round x = k \<longleftrightarrow> real_of_int k - 1/2 \<le> x \<and> x < real_of_int k + 1/2"
  unfolding round_def floor_eq_iff by auto

definition rlap_measure :: "real \<Rightarrow> int measure" where
  "rlap_measure b = distr (lap_measure b) (count_space UNIV) round"

definition rlap_mass :: "real \<Rightarrow> int \<Rightarrow> real" where
  "rlap_mass b k = laplace_CDF b 0 (real_of_int k + 1/2) - laplace_CDF b 0 (real_of_int k - 1/2)"

lemma rlap_mass_nonneg: "0 < b \<Longrightarrow> 0 \<le> rlap_mass b k"
  unfolding rlap_mass_def using laplace_CDF_mono[of b "real_of_int k - 1/2" "real_of_int k + 1/2"] by simp

lemma emeasure_rlap_singleton:
  assumes b: "0 < b"
  shows "emeasure (rlap_measure b) {k} = ennreal (rlap_mass b k)"
proof -
  have pre: "round -` {k} = {..<real_of_int k + 1/2} - {..<real_of_int k - 1/2}"
  proof (rule Set.set_eqI)
    fix x :: real
    have "x \<in> round -` {k} \<longleftrightarrow> round x = k" by simp
    also have "\<dots> \<longleftrightarrow> real_of_int k - 1/2 \<le> x \<and> x < real_of_int k + 1/2" by (rule round_eq_iff)
    also have "\<dots> \<longleftrightarrow> x \<in> {..<real_of_int k + 1/2} - {..<real_of_int k - 1/2}" by auto
    finally show "x \<in> round -` {k} \<longleftrightarrow> x \<in> {..<real_of_int k + 1/2} - {..<real_of_int k - 1/2}" .
  qed
  have "emeasure (rlap_measure b) {k} = emeasure (lap_measure b) (round -` {k})"
    unfolding rlap_measure_def by (subst emeasure_distr) simp_all
  also have "\<dots> = emeasure (lap_measure b) ({..<real_of_int k + 1/2} - {..<real_of_int k - 1/2})"
    by (simp only: pre)
  also have "\<dots> = emeasure (lap_measure b) {..<real_of_int k + 1/2} - emeasure (lap_measure b) {..<real_of_int k - 1/2}"
  proof -
    interpret L: prob_space "lap_measure b" by (rule prob_space_lap_measure[OF b])
    show ?thesis by (intro emeasure_Diff) (auto simp: L.emeasure_finite)
  qed
  also have "\<dots> = ennreal (rlap_mass b k)"
    unfolding rlap_mass_def emeasure_lap_lessThan[OF b]
    by (rule ennreal_minus) simp
  finally show ?thesis .
qed

lemma prob_space_rlap_measure: "0 < b \<Longrightarrow> prob_space (rlap_measure b)"
  unfolding rlap_measure_def by (intro prob_space.prob_space_distr prob_space_lap_measure) simp_all

lemma nn_integral_rlap_mass:
  assumes b: "0 < b"
  shows "(\<integral>\<^sup>+ k. ennreal (rlap_mass b k) \<partial>count_space UNIV) = 1"
proof -
  have "(\<integral>\<^sup>+ k. ennreal (rlap_mass b k) \<partial>count_space UNIV) = (\<integral>\<^sup>+ k. emeasure (rlap_measure b) {k} \<partial>count_space UNIV)"
    by (simp add: emeasure_rlap_singleton[OF b])
  also have "\<dots> = emeasure (rlap_measure b) UNIV"
    by (rule emeasure_countable_singleton[symmetric]) (simp_all add: rlap_measure_def)
  also have "\<dots> = 1"
    using prob_space.emeasure_space_1[OF prob_space_rlap_measure[OF b]] by (simp add: rlap_measure_def)
  finally show ?thesis .
qed

section \<open>The rounded Laplace distribution as an spmf\<close>

text \<open>For \<open>b \<le> 0\<close> the definition is irrelevant; we use the point mass at \<open>0\<close> there.\<close>

definition rlap_pmf :: "real \<Rightarrow> int pmf" where
  "rlap_pmf b = (if 0 < b then embed_pmf (rlap_mass b) else return_pmf 0)"

definition rlap :: "real \<Rightarrow> int spmf" where
  "rlap b = spmf_of_pmf (rlap_pmf b)"

lemma pmf_rlap_pmf: "0 < b \<Longrightarrow> pmf (rlap_pmf b) k = rlap_mass b k"
  unfolding rlap_pmf_def
  by (simp add: pmf_embed_pmf rlap_mass_nonneg nn_integral_rlap_mass)

lemma spmf_rlap: "0 < b \<Longrightarrow> spmf (rlap b) k = rlap_mass b k"
  by (simp add: rlap_def pmf_rlap_pmf)

lemma lossless_rlap [simp]: "lossless_spmf (rlap b)"
  by (simp add: rlap_def)

text \<open>Faithfulness: the spmf is exactly the distribution of \<open>round t\<close> for \<open>t ~ Lap(b)\<close>.\<close>

theorem measure_rlap_pmf: "0 < b \<Longrightarrow> measure_pmf (rlap_pmf b) = rlap_measure b"
  by (rule measure_eqI_countable[where A = UNIV])
     (simp_all add: rlap_measure_def emeasure_pmf_single pmf_rlap_pmf emeasure_rlap_singleton[unfolded rlap_measure_def])

lemma prob_rlap_conv_lap:
  assumes b: "0 < b"
  shows "prob (rlap b) A = measure (lap_measure b) (round -` A)"
proof -
  have "prob (rlap b) A = measure (rlap_measure b) A"
    by (simp add: rlap_def measure_rlap_pmf[OF b])
  also have "\<dots> = measure (lap_measure b) (round -` A)"
    unfolding rlap_measure_def by (subst measure_distr) simp_all
  finally show ?thesis .
qed

section \<open>Closed form, symmetry and the shift bound\<close>

lemma rlap_mass_closed:
  assumes b: "0 < b"
  shows "rlap_mass b k = (if k = 0 then 1 - exp (- 1 / (2 * b))
                          else (exp (1 / (2 * b)) - exp (- 1 / (2 * b))) / 2 * exp (- \<bar>real_of_int k\<bar> / b))"
proof (cases k "0::int" rule: linorder_cases)
  case less
  then have k: "real_of_int k \<le> -1" by simp
  have e1: "exp ((real_of_int k + 1/2) / b) = exp (1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b)"
    using k b by (simp add: exp_add[symmetric] field_simps)
  have e2: "exp ((real_of_int k - 1/2) / b) = exp (- 1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b)"
    using k b by (simp add: exp_add[symmetric] field_simps)
  have "laplace_CDF b 0 (real_of_int k + 1/2) = exp ((real_of_int k + 1/2) / b) / 2"
    using k b by (simp add: laplace_CDF_def)
  also have "\<dots> = exp (1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2"
    by (simp only: e1)
  finally have c1: "laplace_CDF b 0 (real_of_int k + 1/2) = exp (1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2" .
  have "laplace_CDF b 0 (real_of_int k - 1/2) = exp ((real_of_int k - 1/2) / b) / 2"
    using k b by (simp add: laplace_CDF_def)
  also have "\<dots> = exp (- 1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2"
    by (simp only: e2)
  finally have c2: "laplace_CDF b 0 (real_of_int k - 1/2) = exp (- 1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2" .
  have alg: "\<And>A B E :: real. A * E / 2 - B * E / 2 = (A - B) / 2 * E" by (simp add: field_simps)
  have "rlap_mass b k = (exp (1 / (2 * b)) - exp (- 1 / (2 * b))) / 2 * exp (- \<bar>real_of_int k\<bar> / b)"
    unfolding rlap_mass_def c1 c2 by (rule alg)
  then show ?thesis using less by simp
next
  case equal
  have "exp (- (1/2) / b) = exp (- 1 / (2 * b))" using b by (simp add: field_simps)
  then show ?thesis
    using equal b by (simp add: rlap_mass_def laplace_CDF_def field_simps)
next
  case greater
  then have k: "1 \<le> real_of_int k" by simp
  have e1: "exp (- (real_of_int k - 1/2) / b) = exp (1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b)"
    using k b by (simp add: exp_add[symmetric] field_simps)
  have e2: "exp (- (real_of_int k + 1/2) / b) = exp (- 1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b)"
    using k b by (simp add: exp_add[symmetric] field_simps)
  have "laplace_CDF b 0 (real_of_int k + 1/2) = 1 - exp (- (real_of_int k + 1/2) / b) / 2"
    using k b by (simp add: laplace_CDF_def)
  also have "\<dots> = 1 - exp (- 1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2"
    by (simp only: e2)
  finally have c1: "laplace_CDF b 0 (real_of_int k + 1/2) = 1 - exp (- 1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2" .
  have "laplace_CDF b 0 (real_of_int k - 1/2) = 1 - exp (- (real_of_int k - 1/2) / b) / 2"
    using k b by (simp add: laplace_CDF_def)
  also have "\<dots> = 1 - exp (1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2"
    by (simp only: e1)
  finally have c2: "laplace_CDF b 0 (real_of_int k - 1/2) = 1 - exp (1 / (2 * b)) * exp (- \<bar>real_of_int k\<bar> / b) / 2" .
  have alg: "\<And>A B E :: real. (1 - B * E / 2) - (1 - A * E / 2) = (A - B) / 2 * E" by (simp add: field_simps)
  have "rlap_mass b k = (exp (1 / (2 * b)) - exp (- 1 / (2 * b))) / 2 * exp (- \<bar>real_of_int k\<bar> / b)"
    unfolding rlap_mass_def c1 c2 by (rule alg)
  then show ?thesis using greater by simp
qed

lemma rlap_mass_uminus: "0 < b \<Longrightarrow> rlap_mass b (- k) = rlap_mass b k"
  by (simp add: rlap_mass_closed)

text \<open>Write \<open>a = e\<^bsup>1/(2b)\<^esup>\<close>; then \<open>e\<^bsup>1/b\<^esup> = a\<^sup>2\<close> and the masses are rational in \<open>a\<close>.\<close>

lemma rlap_mass_a:
  assumes b: "0 < b"
  defines "a \<equiv> exp (1 / (2 * b))"
  shows "rlap_mass b 0 = 1 - 1 / a"
    and "k \<noteq> 0 \<Longrightarrow> rlap_mass b k = (a - 1 / a) / 2 * exp (- \<bar>real_of_int k\<bar> / b)"
    and "rlap_mass b 1 = (a - 1 / a) / 2 / (a * a)"
    and "exp (1 / b) = a * a"
proof -
  have a0: "0 < a" by (simp add: a_def)
  have "exp (- (1 / (2 * b))) * a = 1"
    unfolding a_def by (simp add: exp_add[symmetric])
  then have m: "exp (- (1 / (2 * b))) = 1 / a"
    by (intro eq_divide_imp) (use a0 in auto)
  have m_raw: "exp (- 1 / (2 * b)) = 1 / a" by (simp only: divide_minus_left m)
  show "rlap_mass b 0 = 1 - 1 / a" using b by (simp add: rlap_mass_closed m)
  show "k \<noteq> 0 \<Longrightarrow> rlap_mass b k = (a - 1 / a) / 2 * exp (- \<bar>real_of_int k\<bar> / b)"
    using b by (simp add: rlap_mass_closed m a_def[symmetric])
  have h: "1 / b = 1 / (2 * b) + 1 / (2 * b)" using b by (simp add: field_simps)
  show aa: "exp (1 / b) = a * a" unfolding a_def by (subst h) (simp only: exp_add)
  have "exp (- \<bar>real_of_int (1::int)\<bar> / b) * exp (1 / b) = 1"
    by (simp add: exp_add[symmetric])
  then have e: "exp (- \<bar>real_of_int (1::int)\<bar> / b) = 1 / (a * a)"
    using aa a0 by (simp add: field_simps)
  have "rlap_mass b 1 = (a - 1 / a) / 2 * exp (- \<bar>real_of_int (1::int)\<bar> / b)"
    using b by (simp only: rlap_mass_closed one_neq_zero if_False m_raw a_def[symmetric])
  then show "rlap_mass b 1 = (a - 1 / a) / 2 / (a * a)"
    by (simp only: e) simp
qed

lemma rlap_mass_step_pos:
  assumes b: "0 < b" and k: "1 \<le> k"
  shows "rlap_mass b k = exp (1 / b) * rlap_mass b (k + 1)"
proof -
  have "exp (- \<bar>real_of_int k\<bar> / b) = exp (1 / b) * exp (- \<bar>real_of_int (k + 1)\<bar> / b)"
    using k b by (simp add: exp_add[symmetric] field_simps)
  then show ?thesis using k b by (simp add: rlap_mass_closed)
qed

lemma rlap_mass_0_1:
  assumes b: "0 < b"
  shows "rlap_mass b 0 \<le> exp (1 / b) * rlap_mass b 1" and "rlap_mass b 1 \<le> rlap_mass b 0"
proof -
  define a where "a = exp (1 / (2 * b))"
  have a1: "1 < a" using b by (simp add: a_def)
  note m = rlap_mass_a[OF b, folded a_def]
  have "0 \<le> (a - 1)\<^sup>2 / a" using a1 by simp
  also have "(a - 1)\<^sup>2 / a = (a * a) * ((a - 1 / a) / 2 / (a * a)) * 2 - 2 * (1 - 1 / a)"
    using a1 by (simp add: field_simps power2_eq_square)
  finally show "rlap_mass b 0 \<le> exp (1 / b) * rlap_mass b 1" by (simp add: m)
  have "0 \<le> (a - 1)\<^sup>2 * (2 * a + 1) / (2 * a * a * a)" using a1 by simp
  also have "(a - 1)\<^sup>2 * (2 * a + 1) / (2 * a * a * a) = (1 - 1 / a) - (a - 1 / a) / 2 / (a * a)"
    using a1 by (simp add: field_simps power2_eq_square)
  finally show "rlap_mass b 1 \<le> rlap_mass b 0" by (simp add: m)
qed

lemma rlap_mass_step:
  assumes b: "0 < b"
  shows "rlap_mass b k \<le> exp (1 / b) * rlap_mass b (k + 1)"
    and "rlap_mass b (k + 1) \<le> exp (1 / b) * rlap_mass b k"
proof -
  have e1: "1 \<le> exp (1 / b)" using b by simp
  have nn: "\<And>j. 0 \<le> rlap_mass b j" using b by (rule rlap_mass_nonneg)
  have le_e: "\<And>x. 0 \<le> x \<Longrightarrow> x \<le> exp (1 / b) * x" using e1 by (simp add: mult_le_cancel_right1)
  consider "1 \<le> k" | "k = 0" | "k = -1" | "k \<le> -2" by linarith
  then have "rlap_mass b k \<le> exp (1 / b) * rlap_mass b (k + 1) \<and>
             rlap_mass b (k + 1) \<le> exp (1 / b) * rlap_mass b k"
  proof cases
    case 1
    have eq: "rlap_mass b k = exp (1 / b) * rlap_mass b (k + 1)" by (rule rlap_mass_step_pos[OF b 1])
    have "rlap_mass b (k + 1) \<le> rlap_mass b k"
      using eq e1 nn[of "k + 1"] by (simp add: mult_le_cancel_right1)
    then show ?thesis using eq le_e[OF nn[of k]] by linarith
  next
    case 2
    then show ?thesis using rlap_mass_0_1[OF b] le_e[OF nn[of 0]] by simp
  next
    case 3
    have "rlap_mass b (-1) = rlap_mass b 1" using rlap_mass_uminus[OF b, of 1] by simp
    then show ?thesis using 3 rlap_mass_0_1[OF b] le_e[OF nn[of 1]] le_e[OF nn[of 0]] by (simp; linarith)
  next
    case 4
    have k': "1 \<le> - k - 1" using 4 by simp
    have eq: "rlap_mass b (- k - 1) = exp (1 / b) * rlap_mass b (- k)"
      using rlap_mass_step_pos[OF b k'] by simp
    have s1: "rlap_mass b (k + 1) = rlap_mass b (- k - 1)"
      using rlap_mass_uminus[OF b, of "k + 1"] by simp
    have s2: "rlap_mass b k = rlap_mass b (- k)"
      using rlap_mass_uminus[OF b, of k] by simp
    have "rlap_mass b k \<le> rlap_mass b (k + 1)"
      using eq e1 nn[of "- k"] s1 s2 by (simp add: mult_le_cancel_right1)
    moreover have "rlap_mass b (k + 1) = exp (1 / b) * rlap_mass b k" using eq s1 s2 by simp
    ultimately show ?thesis using le_e[OF nn[of "k + 1"]] by linarith
  qed
  then show "rlap_mass b k \<le> exp (1 / b) * rlap_mass b (k + 1)"
    and "rlap_mass b (k + 1) \<le> exp (1 / b) * rlap_mass b k" by simp_all
qed

lemma rlap_mass_shift_nat:
  assumes b: "0 < b"
  shows "rlap_mass b k \<le> exp (real n / b) * rlap_mass b (k + int n)"
    and "rlap_mass b k \<le> exp (real n / b) * rlap_mass b (k - int n)"
proof -
  have nn: "\<And>j. 0 \<le> rlap_mass b j" using b by (rule rlap_mass_nonneg)
  show "rlap_mass b k \<le> exp (real n / b) * rlap_mass b (k + int n)"
  proof (induction n)
    case (Suc n)
    have "rlap_mass b k \<le> exp (real n / b) * rlap_mass b (k + int n)" by (rule Suc.IH)
    also have "\<dots> \<le> exp (real n / b) * (exp (1 / b) * rlap_mass b (k + int n + 1))"
      by (intro mult_left_mono rlap_mass_step(1)[OF b]) simp
    also have "\<dots> = exp (real (Suc n) / b) * rlap_mass b (k + int (Suc n))"
      by (simp add: exp_add[symmetric] add_divide_distrib algebra_simps)
    finally show ?case .
  qed simp
  show "rlap_mass b k \<le> exp (real n / b) * rlap_mass b (k - int n)"
  proof (induction n)
    case (Suc n)
    have "rlap_mass b k \<le> exp (real n / b) * rlap_mass b (k - int n)" by (rule Suc.IH)
    also have "rlap_mass b (k - int n) = rlap_mass b ((k - int n - 1) + 1)" by simp
    also have "\<dots> \<le> exp (1 / b) * rlap_mass b (k - int n - 1)"
      by (rule rlap_mass_step(2)[OF b])
    finally have "rlap_mass b k \<le> exp (real n / b) * (exp (1 / b) * rlap_mass b (k - int n - 1))"
      by (simp add: mult_left_mono)
    also have "\<dots> = exp (real (Suc n) / b) * rlap_mass b (k - int (Suc n))"
      by (simp add: exp_add[symmetric] add_divide_distrib algebra_simps)
    finally show ?case .
  qed simp
qed

theorem rlap_mass_shift:
  assumes b: "0 < b"
  shows "rlap_mass b k \<le> exp (\<bar>real_of_int d\<bar> / b) * rlap_mass b (k + d)"
proof (cases "0 \<le> d")
  case True
  then obtain n where "d = int n" by (metis nonneg_eq_int)
  then show ?thesis using rlap_mass_shift_nat(1)[OF b, of k n] by simp
next
  case False
  define n where "n = nat (- d)"
  then have "d = - int n" using False by simp
  then show ?thesis using rlap_mass_shift_nat(2)[OF b, of k n] by simp
qed

section \<open>Exact tail\<close>

theorem prob_rlap_tail:
  assumes b: "0 < b" and a: "0 \<le> a"
  shows "prob (rlap b) {k. a < \<bar>real_of_int k\<bar>} = exp (- (real_of_int \<lfloor>a\<rfloor> + 1/2) / b)"
proof -
  define c where "c = real_of_int \<lfloor>a\<rfloor> + 1/2"
  have c: "1/2 \<le> c" using a by (simp add: c_def)
  interpret L: prob_space "lap_measure b" by (rule prob_space_lap_measure[OF b])
  have abs_iff: "a < \<bar>real_of_int k\<bar> \<longleftrightarrow> \<lfloor>a\<rfloor> + 1 \<le> k \<or> k \<le> - \<lfloor>a\<rfloor> - 1" for k
  proof -
    have "a < \<bar>real_of_int k\<bar> \<longleftrightarrow> \<lfloor>a\<rfloor> < \<bar>k\<bar>"
      by (metis floor_less_iff of_int_abs)
    then show ?thesis by linarith
  qed
  have pre: "round -` {k. a < \<bar>real_of_int k\<bar>} = {c..} \<union> {..< - c}"
  proof (rule Set.set_eqI, rule iffI)
    fix x :: real assume "x \<in> round -` {k. a < \<bar>real_of_int k\<bar>}"
    then have "\<lfloor>a\<rfloor> + 1 \<le> round x \<or> round x \<le> - \<lfloor>a\<rfloor> - 1" by (simp add: abs_iff)
    then show "x \<in> {c..} \<union> {..< - c}"
      unfolding round_def le_floor_iff floor_le_iff c_def by auto
  next
    fix x :: real assume "x \<in> {c..} \<union> {..< - c}"
    then have "\<lfloor>a\<rfloor> + 1 \<le> round x \<or> round x \<le> - \<lfloor>a\<rfloor> - 1"
      unfolding round_def le_floor_iff floor_le_iff c_def by auto
    then show "x \<in> round -` {k. a < \<bar>real_of_int k\<bar>}" by (simp add: abs_iff)
  qed
  have m1: "measure (lap_measure b) {..<y} = laplace_CDF b 0 y" for y
    using emeasure_lap_lessThan[OF b, of y] by (simp add: L.emeasure_eq_measure)
  have m2: "measure (lap_measure b) {y..} = 1 - laplace_CDF b 0 y" for y
  proof -
    have "{y..} = space (lap_measure b) - {..<y}" by auto
    then show ?thesis using L.prob_compl[of "{..<y}"] by (simp add: m1)
  qed
  have "prob (rlap b) {k. a < \<bar>real_of_int k\<bar>} = measure (lap_measure b) ({c..} \<union> {..< - c})"
    by (simp only: prob_rlap_conv_lap[OF b] pre)
  also have "\<dots> = measure (lap_measure b) {c..} + measure (lap_measure b) {..< - c}"
    using c by (intro L.finite_measure_Union) auto
  also have "\<dots> = exp (- c / b)"
    using c b by (simp add: m1 m2 laplace_CDF_def)
  finally show ?thesis by (simp add: c_def)
qed

corollary prob_rlap_tail_le:
  assumes "0 < b" "0 \<le> a"
  shows "prob (rlap b) {k. a < \<bar>real_of_int k\<bar>} \<le> exp (- (a - 1/2) / b)"
proof -
  have "- (real_of_int \<lfloor>a\<rfloor> + 1/2) \<le> - (a - 1/2)"
    using real_of_int_floor_gt_diff_one[of a] by linarith
  then have "- (real_of_int \<lfloor>a\<rfloor> + 1/2) / b \<le> - (a - 1/2) / b"
    by (rule divide_right_mono) (use assms(1) in simp)
  then show ?thesis using assms by (simp add: prob_rlap_tail)
qed

section \<open>Pointwise likelihood ratios give pure DP\<close>

lemma dp_close_pointwise:
  assumes "\<And>y. spmf p y \<le> exp \<epsilon> * spmf q y"
  shows "dp_close \<epsilon> 0 p q"
  unfolding dp_close_def
proof
  fix A
  have "ennreal (prob p A) = (\<integral>\<^sup>+ y. ennreal (spmf p y) * indicator A y \<partial>count_space UNIV)"
    by (simp add: measure_spmf.emeasure_eq_measure[symmetric] nn_integral_measure_spmf[symmetric])
  also have "\<dots> \<le> (\<integral>\<^sup>+ y. ennreal (exp \<epsilon>) * (ennreal (spmf q y) * indicator A y) \<partial>count_space UNIV)"
    using assms by (intro nn_integral_mono) (auto simp: ennreal_mult[symmetric] split: split_indicator)
  also have "\<dots> = ennreal (exp \<epsilon>) * ennreal (prob q A)"
    by (simp add: nn_integral_cmult nn_integral_measure_spmf[symmetric] measure_spmf.emeasure_eq_measure)
  finally show "prob p A \<le> exp \<epsilon> * prob q A + 0"
    by (simp add: ennreal_mult[symmetric])
qed

section \<open>Independent sampling of a list\<close>

lemma sequence_spmf_Cons:
  "sequence_spmf (p # ps) = map_spmf (\<lambda>(x, xs). x # xs) (pair_spmf p (sequence_spmf ps))"
  by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf bind_spmf_assoc)

lemma spmf_sequence_Cons_Cons:
  "spmf (sequence_spmf (p # ps)) (y # ys) = spmf p y * spmf (sequence_spmf ps) ys"
proof -
  have "inj (\<lambda>(x :: 'a, xs). x # xs)" by (auto simp: inj_def)
  then show ?thesis
    unfolding sequence_spmf_Cons using spmf_map_inj'[of "\<lambda>(x, xs). x # xs" _ "(y, ys)"] by simp
qed

lemma spmf_sequence_Cons_Nil: "spmf (sequence_spmf (p # ps)) [] = 0"
proof -
  have "(\<lambda>(x, xs). x # xs) -` {[]} = ({} :: ('a \<times> 'a list) set)" by auto
  then show ?thesis unfolding sequence_spmf_Cons spmf_map by simp
qed

lemma spmf_sequence_Nil_Cons: "spmf (sequence_spmf []) (y # ys) = 0"
  by simp

lemma lossless_sequence_spmf [simp]:
  "(\<And>p. p \<in> set ps \<Longrightarrow> lossless_spmf p) \<Longrightarrow> lossless_spmf (sequence_spmf ps)"
  by (induction ps) simp_all

lemma sequence_spmf_ratio:
  assumes "length ps = length qs" "length qs = length es"
    and "\<And>i y. i < length ps \<Longrightarrow> spmf (ps ! i) y \<le> exp (es ! i) * spmf (qs ! i) y"
  shows "spmf (sequence_spmf ps) ys \<le> exp (sum_list es) * spmf (sequence_spmf qs) ys"
  using assms
proof (induction ps qs es arbitrary: ys rule: list_induct3)
  case Nil
  then show ?case by (cases ys) simp_all
next
  case (Cons p ps q qs e es)
  show ?case
  proof (cases ys)
    case Nil
    then show ?thesis by (simp only: spmf_sequence_Cons_Nil)
  next
    case (Cons y ys')
    have h: "spmf p y \<le> exp e * spmf q y" using Cons.prems[of 0] by simp
    have t: "spmf (sequence_spmf ps) ys' \<le> exp (sum_list es) * spmf (sequence_spmf qs) ys'"
    proof (rule Cons.IH)
      fix i z assume "i < length ps"
      then show "spmf (ps ! i) z \<le> exp (es ! i) * spmf (qs ! i) z"
        using Cons.prems[of "Suc i" z] by simp
    qed
    have "spmf (sequence_spmf (p # ps)) ys = spmf p y * spmf (sequence_spmf ps) ys'"
      by (simp only: Cons spmf_sequence_Cons_Cons)
    also have "\<dots> \<le> (exp e * spmf q y) * (exp (sum_list es) * spmf (sequence_spmf qs) ys')"
      by (intro mult_mono h t) simp_all
    also have "\<dots> = exp (sum_list (e # es)) * spmf (sequence_spmf (q # qs)) ys"
      by (simp only: Cons spmf_sequence_Cons_Cons) (simp add: exp_add mult_ac)
    finally show ?thesis .
  qed
qed

lemma prob_sequence_spmf_exists_le:
  "prob (sequence_spmf ps) {ys. \<exists>y\<in>set ys. P y} \<le> (\<Sum>p\<leftarrow>ps. prob p {y. P y})"
proof (induction ps)
  case Nil
  have "[] \<notin> {ys. \<exists>y\<in>set ys. P y}" by simp
  then show ?case by (simp add: measure_spmf_return_spmf measure_return)
next
  case (Cons p ps)
  let ?E = "{ys. \<exists>y\<in>set ys. P y}"
  have pre: "(\<lambda>(x, xs). x # xs) -` ?E = ({y. P y} \<times> UNIV) \<union> (UNIV \<times> ?E)" by auto
  have "prob (sequence_spmf (p # ps)) ?E = prob (pair_spmf p (sequence_spmf ps)) (({y. P y} \<times> UNIV) \<union> (UNIV \<times> ?E))"
    by (simp only: sequence_spmf_Cons measure_map_spmf pre)
  also have "\<dots> \<le> prob (pair_spmf p (sequence_spmf ps)) ({y. P y} \<times> UNIV)
                  + prob (pair_spmf p (sequence_spmf ps)) (UNIV \<times> ?E)"
    by (rule measure_Un_le) simp_all
  also have "\<dots> = prob p {y. P y} * weight_spmf (sequence_spmf ps) + weight_spmf p * prob (sequence_spmf ps) ?E"
    by (simp add: measure_pair_spmf_times weight_spmf_def)
  also have "\<dots> \<le> prob p {y. P y} + prob (sequence_spmf ps) ?E"
    by (intro add_mono mult_left_le mult_left_le_one_le weight_spmf_le_1 weight_spmf_nonneg) simp_all
  finally show ?case using Cons.IH by simp
qed

section \<open>The Laplace mechanism on integer vectors\<close>

text \<open>\<open>lap_noise b n\<close> is \<open>round(t)\<close> for \<open>t \<leftarrow> Lap(b)\<^sup>n\<close>; \<open>lap_mech b v\<close> is \<open>v + round(t)\<close>.\<close>

definition lap_noise :: "real \<Rightarrow> nat \<Rightarrow> int list spmf" where
  "lap_noise b n = sequence_spmf (replicate n (rlap b))"

definition lap_mech :: "real \<Rightarrow> int list \<Rightarrow> int list spmf" where
  "lap_mech b v = sequence_spmf (map (\<lambda>c. map_spmf ((+) c) (rlap b)) v)"

lemma lap_mech_conv_lap_noise: "lap_mech b v = map_spmf (map2 (+) v) (lap_noise b (length v))"
proof (induction v)
  case Nil
  then show ?case by (simp add: lap_mech_def lap_noise_def)
next
  case (Cons c v)
  show ?case
    using Cons.IH
    by (simp add: lap_mech_def lap_noise_def map_spmf_conv_bind_spmf bind_spmf_assoc)
qed

lemma lossless_lap_mech [simp]: "lossless_spmf (lap_mech b v)"
  unfolding lap_mech_def by (rule lossless_sequence_spmf) auto

lemma lossless_lap_noise [simp]: "lossless_spmf (lap_noise b n)"
  unfolding lap_noise_def by (rule lossless_sequence_spmf) auto

lemma spmf_shift_rlap: "0 < b \<Longrightarrow> spmf (map_spmf ((+) c) (rlap b)) y = rlap_mass b (y - c)"
proof -
  assume b: "0 < b"
  have "inj ((+) c :: int \<Rightarrow> int)" by (simp add: inj_def)
  from spmf_map_inj'[OF this, of "rlap b" "y - c"] show ?thesis by (simp add: spmf_rlap[OF b])
qed

definition l1_dist :: "int list \<Rightarrow> int list \<Rightarrow> real" where
  "l1_dist v w = (\<Sum>(x, y)\<leftarrow>zip v w. \<bar>real_of_int (x - y)\<bar>)"

theorem lap_mech_ratio:
  assumes b: "0 < b" and len: "length v = length w"
  shows "spmf (lap_mech b v) y \<le> exp (l1_dist v w / b) * spmf (lap_mech b w) y"
proof -
  let ?es = "map (\<lambda>(x, y). \<bar>real_of_int (x - y)\<bar> / b) (zip v w)"
  have "spmf (lap_mech b v) y \<le> exp (sum_list ?es) * spmf (lap_mech b w) y"
    unfolding lap_mech_def
  proof (rule sequence_spmf_ratio)
    fix i z
    assume i: "i < length (map (\<lambda>c. map_spmf ((+) c) (rlap b)) v)"
    then have iv: "i < length v" by simp
    have "rlap_mass b (z - v ! i) \<le> exp (\<bar>real_of_int (v ! i - w ! i)\<bar> / b) * rlap_mass b (z - v ! i + (v ! i - w ! i))"
      by (rule rlap_mass_shift[OF b])
    then show "spmf (map (\<lambda>c. map_spmf ((+) c) (rlap b)) v ! i) z
               \<le> exp (?es ! i) * spmf (map (\<lambda>c. map_spmf ((+) c) (rlap b)) w ! i) z"
      using iv len by (simp add: spmf_shift_rlap[OF b])
  qed (use len in simp_all)
  also have "sum_list ?es = l1_dist v w / b"
    unfolding l1_dist_def by (induction v w rule: list_induct2') (simp_all add: add_divide_distrib)
  finally show ?thesis .
qed

corollary lap_mech_dp:
  assumes "0 < b" "length v = length w"
  shows "dp_close (l1_dist v w / b) 0 (lap_mech b v) (lap_mech b w)"
  by (rule dp_close_pointwise[OF lap_mech_ratio[OF assms]])

end
