(*  Title:      Rounding_Mismatch.thy
    The output mechanism of Theorem 8 when the evaluated function is not integral.

    The paper's ideal mechanism is M(theta, x) = f(theta, x) + round(t), and its proof of
    sender's privacy compares y = f + e_Eval + round(t) (real protocol) with
    y' = f + round(t') (simulator).  The decrypted y is an integer vector.  If f is not
    integral (after a rescaling step the plaintext function is m / q, Lemma 8), then
    e_Eval is not integral either, y and y' have disjoint supports, and no epsilon works.

    Two repairs: (A) make the plaintext semantics of rescaling a rounding, so that f is
    integral; (B) round after adding the noise, M = round(f + t).  For (B), the real
    output is exactly round(f + e_Eval + t), so privacy follows from the Laplace mechanism
    on reals with shift e_Eval and post-processing.
*)

theory Rounding_Mismatch
  imports Leak_Attack Attack_Prob
begin

section \<open>Disjoint supports are never close\<close>

lemma disjoint_support_not_dp:
  assumes ll: "lossless_spmf p" and dj: "set_spmf p \<inter> set_spmf q = {}" and \<delta>: "\<delta> < 1"
  shows "\<not> dp_close \<epsilon> \<delta> p q"
proof -
  have "prob p UNIV \<le> prob p (set_spmf p)" by (rule prob_mono_support) simp
  moreover have "prob p UNIV = 1"
    using ll by (simp add: lossless_spmf_def weight_spmf_def)
  ultimately have hit: "1 - 0 \<le> prob p (set_spmf p)" by simp
  have "prob q (set_spmf p) = 0" by (rule prob_zero_support) (use dj in auto)
  then have miss: "prob q (set_spmf p) \<le> 0" by simp
  have small: "\<delta> < 1 - (1 + exp \<epsilon>) * 0" using \<delta> by simp
  show ?thesis by (rule leak_not_dp_close[OF hit miss small])
qed

section \<open>One coordinate of the output\<close>

text \<open>\<open>D\<close> is the distribution of \<open>round(t)\<close>; \<open>f\<close> the exact value and \<open>e\<close> the evaluation
  error.  The decrypted coefficient \<open>f + e\<close> is an integer.\<close>

definition real_out :: "real \<Rightarrow> real \<Rightarrow> int spmf \<Rightarrow> real spmf" where
  "real_out f e D = map_spmf (\<lambda>k. f + e + real_of_int k) D"

definition ideal_out :: "real \<Rightarrow> int spmf \<Rightarrow> real spmf" where
  "ideal_out f D = map_spmf (\<lambda>k. f + real_of_int k) D"

theorem paper_mechanism_mismatch:
  assumes D: "lossless_spmf D"
    and int: "f + e \<in> \<int>" and nint: "f \<notin> \<int>"
    and \<delta>: "\<delta> < 1"
  shows "\<not> dp_close \<epsilon> \<delta> (real_out f e D) (ideal_out f D)"
proof (rule disjoint_support_not_dp[OF _ _ \<delta>])
  show "lossless_spmf (real_out f e D)" using D by (simp add: real_out_def)
  show "set_spmf (real_out f e D) \<inter> set_spmf (ideal_out f D) = {}"
  proof (rule ccontr)
    assume "set_spmf (real_out f e D) \<inter> set_spmf (ideal_out f D) \<noteq> {}"
    then obtain k k' where eq: "f + e + real_of_int k = f + real_of_int k'"
      by (auto simp: real_out_def ideal_out_def)
    have "f + e + real_of_int k \<in> \<int>" by (rule Ints_add[OF int Ints_of_int])
    then have 1: "f + real_of_int k' \<in> \<int>" by (simp only: eq)
    have "f + real_of_int k' - real_of_int k' \<in> \<int>" by (rule Ints_diff[OF 1 Ints_of_int])
    then show False using nint by simp
  qed
qed

section \<open>Repair (B): round after adding the noise\<close>

lemma round_add_of_int: "round (real_of_int z + t) = z + round t"
proof (rule round_unique)
  show "real_of_int z + t - 1 / 2 < real_of_int (z + round t)"
    using of_int_round_gt[of t] by simp
  show "real_of_int (z + round t) \<le> real_of_int z + t + 1 / 2"
    using of_int_round_le[of t] by simp
qed

text \<open>For every noise value \<open>t\<close>, the real protocol's output coefficient equals the rounding
  of \<open>f + e + t\<close>.  With \<open>M = round(f + t)\<close>, real and ideal outputs are the same
  post-processing of the Laplace mechanism at two points that differ by \<open>e\<close>.\<close>

theorem real_output_is_rounding:
  assumes int: "f + e = real_of_int w"
  shows "f + e + real_of_int (round t) = real_of_int (round (f + e + t))"
  by (simp add: int round_add_of_int)

end
