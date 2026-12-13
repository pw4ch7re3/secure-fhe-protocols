(*  Title:      Rounded_Shift_Laplace.thy
    The distribution of round(c + t) for t <- Lap(b) and a real centre c, as a
    distribution on the integers, and its differential privacy in c.

    This is the one-coordinate core of the mechanism M = round(f + t) (repair (B) of
    the output mechanism of Theorem 8): the exact value f may be non-integral.

    Built on the continuous Laplace mechanism of the AFP entry Differential_Privacy
    (Sato, Minamide); rounding is a post-processing.
*)

theory Rounded_Shift_Laplace
  imports
    Differential_Privacy.Differential_Privacy_Laplace_Mechanism
    "HOL-Probability.SPMF"
begin

section \<open>Rounding\<close>

lemma round_add_of_int: "round (real_of_int z + t) = z + round t"
proof (rule round_unique)
  show "real_of_int z + t - 1 / 2 < real_of_int (z + round t)"
    using of_int_round_gt[of t] by simp
  show "real_of_int (z + round t) \<le> real_of_int z + t + 1 / 2"
    using of_int_round_le[of t] by simp
qed

lemma measurable_round_real: "(round :: real \<Rightarrow> int) \<in> borel \<rightarrow>\<^sub>M count_space UNIV"
  unfolding round_def by measurable

lemma measurable_round_Lap: "(round :: real \<Rightarrow> int) \<in> Lap_dist b c \<rightarrow>\<^sub>M count_space UNIV"
  unfolding measurable_cong_sets[OF sets_Lap_dist refl] by (rule measurable_round_real)

section \<open>The rounded mechanism as a measure on the integers\<close>

definition rl_measure :: "real \<Rightarrow> real \<Rightarrow> int measure" where
  "rl_measure b c = distr (Lap_dist b c) (count_space UNIV) round"

lemma prob_space_rl_measure: "prob_space (rl_measure b c)"
  unfolding rl_measure_def
  by (rule prob_space.prob_space_distr[OF prob_space_Lap_dist measurable_round_Lap])

lemma sets_rl_measure [simp]: "sets (rl_measure b c) = UNIV"
  by (simp add: rl_measure_def)

lemma space_rl_measure [simp]: "space (rl_measure b c) = UNIV"
  by (simp add: rl_measure_def)

lemma measure_rl_measure:
  "measure (rl_measure b c) A = measure (Lap_dist b c) (round -` A)"
  unfolding rl_measure_def
  by (subst measure_distr[OF measurable_round_Lap]) (simp_all add: space_Lap_dist)

lemma rl_measure_ratio:
  assumes b: "0 < b" and xy: "\<bar>x - y\<bar> \<le> r"
  shows "measure (rl_measure b x) A \<le> exp (r / b) * measure (rl_measure b y) A"
proof -
  have all: "\<forall>S \<in> sets (Lap_dist b x).
               measure (Lap_dist b x) S - exp (r / b) * measure (Lap_dist b y) S \<le> 0"
    by (subst DP_divergence_forall) (rule DP_divergence_Lap_dist'[OF b xy])
  have "round -` A \<inter> space (Lap_dist b x) \<in> sets (Lap_dist b x)"
    by (rule measurable_sets[OF measurable_round_Lap]) simp
  then have "round -` A \<in> sets (Lap_dist b x)" by (simp add: space_Lap_dist)
  with all have "measure (Lap_dist b x) (round -` A)
                 - exp (r / b) * measure (Lap_dist b y) (round -` A) \<le> 0"
    by blast
  then show ?thesis by (simp add: measure_rl_measure)
qed

section \<open>As a distribution with a mass function\<close>

definition rl_mass :: "real \<Rightarrow> real \<Rightarrow> int \<Rightarrow> real" where
  "rl_mass b c k = measure (rl_measure b c) {k}"

lemma rl_mass_nonneg: "0 \<le> rl_mass b c k"
  by (simp add: rl_mass_def)

lemma emeasure_rl_singletons:
  "(\<integral>\<^sup>+ k. ennreal (rl_mass b c k) \<partial>count_space A) = emeasure (rl_measure b c) A"
proof -
  interpret prob_space "rl_measure b c" by (rule prob_space_rl_measure)
  have "emeasure (rl_measure b c) A = (\<integral>\<^sup>+ k. emeasure (rl_measure b c) {k} \<partial>count_space A)"
    by (rule emeasure_countable_singleton) simp_all
  then show ?thesis by (simp add: rl_mass_def emeasure_eq_measure)
qed

lemma rl_mass_sum: "(\<integral>\<^sup>+ k. ennreal (rl_mass b c k) \<partial>count_space UNIV) = 1"
proof -
  interpret prob_space "rl_measure b c" by (rule prob_space_rl_measure)
  have "emeasure (rl_measure b c) UNIV = 1" using emeasure_space_1 by simp
  then show ?thesis by (simp add: emeasure_rl_singletons)
qed

definition rl_pmf :: "real \<Rightarrow> real \<Rightarrow> int pmf" where
  "rl_pmf b c = embed_pmf (rl_mass b c)"

lemma pmf_rl_pmf: "pmf (rl_pmf b c) k = rl_mass b c k"
  unfolding rl_pmf_def by (rule pmf_embed_pmf[OF rl_mass_nonneg rl_mass_sum])

lemma measure_rl_pmf: "measure (measure_pmf (rl_pmf b c)) A = measure (rl_measure b c) A"
proof -
  have "emeasure (measure_pmf (rl_pmf b c)) A
        = (\<integral>\<^sup>+ k. ennreal (pmf (rl_pmf b c) k) \<partial>count_space A)"
    by (rule nn_integral_pmf[symmetric])
  also have "\<dots> = emeasure (rl_measure b c) A"
    by (simp add: pmf_rl_pmf emeasure_rl_singletons)
  finally show ?thesis by (simp add: measure_def)
qed

text \<open>\<open>rround b c\<close> is the distribution of \<open>round(c + t)\<close>, \<open>t \<leftarrow> Lap(b)\<close>.\<close>

definition rround :: "real \<Rightarrow> real \<Rightarrow> int spmf" where
  "rround b c = spmf_of_pmf (rl_pmf b c)"

lemma lossless_rround [simp]: "lossless_spmf (rround b c)"
  by (simp add: rround_def)

theorem measure_rround:
  "measure (measure_spmf (rround b c)) A = measure (Lap_dist b c) (round -` A)"
  by (simp add: rround_def measure_rl_pmf measure_rl_measure)

theorem rround_ratio:
  assumes "0 < b" and "\<bar>x - y\<bar> \<le> r"
  shows "measure (measure_spmf (rround b x)) A
         \<le> exp (r / b) * measure (measure_spmf (rround b y)) A"
  using rl_measure_ratio[OF assms, of A] by (simp add: rround_def measure_rl_pmf)

section \<open>Integral shifts commute with the rounding\<close>

lemma Lap_dist_shift_distr:
  "Lap_dist b (c + w) = distr (Lap_dist b c) borel (\<lambda>r. w + r)"
proof -
  have m: "(\<lambda>r. w + r) \<in> Lap_dist b c \<rightarrow>\<^sub>M borel"
    unfolding measurable_cong_sets[OF sets_Lap_dist refl] by measurable
  have ne: "space (Lap_dist b c) \<noteq> {}" by (simp add: space_Lap_dist)
  show ?thesis
    unfolding Lap_dist_shift by (rule bind_return_distr'[OF ne m])
qed

theorem rround_shift:
  "map_spmf (\<lambda>k. w + k) (rround b c) = rround b (real_of_int w + c)"
proof (rule spmf_eqI)
  fix k :: int
  have m: "(\<lambda>r. real_of_int w + r) \<in> Lap_dist b c \<rightarrow>\<^sub>M borel"
    unfolding measurable_cong_sets[OF sets_Lap_dist refl] by measurable
  have rb: "(round :: real \<Rightarrow> int) -` {k} \<in> sets borel"
    using measurable_sets[OF measurable_round_real, of "{k}"] by simp
  have pre: "(round :: real \<Rightarrow> int) -` ((\<lambda>k. w + k) -` {k})
             = (\<lambda>r. real_of_int w + r) -` (round -` {k})"
    by (auto simp: round_add_of_int)
  have "spmf (map_spmf (\<lambda>k. w + k) (rround b c)) k
        = measure (measure_spmf (rround b c)) ((\<lambda>k. w + k) -` {k})"
    by (simp add: spmf_conv_measure_spmf measure_map_spmf)
  also have "\<dots> = measure (Lap_dist b c) ((\<lambda>r. real_of_int w + r) -` (round -` {k}))"
    by (simp only: measure_rround pre)
  also have "\<dots> = measure (distr (Lap_dist b c) borel (\<lambda>r. real_of_int w + r)) (round -` {k})"
    by (subst measure_distr[OF m rb]) (simp add: space_Lap_dist)
  also have "\<dots> = measure (Lap_dist b (c + real_of_int w)) (round -` {k})"
    by (simp only: Lap_dist_shift_distr)
  also have "\<dots> = spmf (rround b (real_of_int w + c)) k"
    by (simp add: spmf_conv_measure_spmf measure_rround add.commute)
  finally show "spmf (map_spmf (\<lambda>k. w + k) (rround b c)) k = spmf (rround b (real_of_int w + c)) k" .
qed

end
