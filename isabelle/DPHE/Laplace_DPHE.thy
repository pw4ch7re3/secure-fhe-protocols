(*  Title:      Laplace_DPHE.thy
    Definition 12 (uniformly RO-stable prediction), the DP-prediction part of the
    Laplace mechanism M(theta, x) = f(theta, x) + round(t), t ~ Lap(N tau / eps)^N,
    Theorem 9 of the reference paper, and the usefulness bound of Theorem 8 with the
    corrected tail estimate (and a counterexample to the bound stated in the paper).
*)

theory Laplace_DPHE
  imports DPHE_Definition Rounded_Laplace
begin

section \<open>The sup norm on integer vectors\<close>

definition linf :: "int list \<Rightarrow> real" where
  "linf v = real_of_int (foldr (\<lambda>x m. max \<bar>x\<bar> m) v 0)"

lemma linf_Nil [simp]: "linf [] = 0"
  and linf_Cons [simp]: "linf (x # v) = max \<bar>real_of_int x\<bar> (linf v)"
  by (simp_all add: linf_def)

lemma linf_nonneg: "0 \<le> linf v"
  by (induction v) (auto simp: max_def)

lemma linf_gt_iff: "0 \<le> a \<Longrightarrow> a < linf v \<longleftrightarrow> (\<exists>x\<in>set v. a < \<bar>real_of_int x\<bar>)"
  by (induction v) (auto simp: less_max_iff_disj)

lemma linf_le_iff: "0 \<le> a \<Longrightarrow> linf v \<le> a \<longleftrightarrow> (\<forall>x\<in>set v. \<bar>real_of_int x\<bar> \<le> a)"
  using linf_gt_iff[of a v] by (meson not_less)

lemma abs_le_linf: "x \<in> set v \<Longrightarrow> \<bar>real_of_int x\<bar> \<le> linf v"
  by (induction v) auto

lemma linf_add_le: "linf (map2 (+) u v) \<le> linf u + linf v"
proof -
  have "\<bar>real_of_int z\<bar> \<le> linf u + linf v" if z: "z \<in> set (map2 (+) u v)" for z
  proof -
    obtain x y where xy: "(x, y) \<in> set (zip u v)" "z = x + y" using z by force
    have "\<bar>real_of_int z\<bar> \<le> \<bar>real_of_int x\<bar> + \<bar>real_of_int y\<bar>" using xy(2) by simp
    also have "\<dots> \<le> linf u + linf v"
      using xy(1) by (intro add_mono abs_le_linf) (auto dest: set_zip_leftD set_zip_rightD)
    finally show ?thesis .
  qed
  then show ?thesis
    by (subst linf_le_iff) (simp_all add: add_nonneg_nonneg linf_nonneg)
qed

lemma linf_diff_map2: "length u = length v \<Longrightarrow> map2 (-) (map2 (+) u v) u = (v :: int list)"
  by (induction u v rule: list_induct2) simp_all

lemma l1_dist_le_linf:
  assumes "length v = length w" "\<And>i. i < length v \<Longrightarrow> \<bar>real_of_int (v ! i - w ! i)\<bar> \<le> \<xi>"
  shows "l1_dist v w \<le> real (length v) * \<xi>"
  using assms
proof (induction v w rule: list_induct2)
  case Nil
  then show ?case by (simp add: l1_dist_def)
next
  case (Cons x v y w)
  have h: "\<bar>real_of_int (x - y)\<bar> \<le> \<xi>" using Cons.prems[of 0] by simp
  have t: "l1_dist v w \<le> real (length v) * \<xi>"
  proof (rule Cons.IH)
    fix i assume "i < length v"
    then show "\<bar>real_of_int (v ! i - w ! i)\<bar> \<le> \<xi>" using Cons.prems[of "Suc i"] by simp
  qed
  have "l1_dist (x # v) (y # w) = \<bar>real_of_int (x - y)\<bar> + l1_dist v w" by (simp add: l1_dist_def)
  also have "\<dots> \<le> \<xi> + real (length v) * \<xi>" using h t by simp
  finally show ?case by (simp add: algebra_simps)
qed

section \<open>Tail of the N-dimensional noise\<close>

theorem lap_noise_tail:
  assumes b: "0 < b" and a: "0 \<le> a"
  shows "prob (lap_noise b n) {t. a < linf t} \<le> real n * exp (- (real_of_int \<lfloor>a\<rfloor> + 1/2) / b)"
proof -
  have "prob (lap_noise b n) {t. a < linf t} = prob (lap_noise b n) {t. \<exists>x\<in>set t. a < \<bar>real_of_int x\<bar>}"
    using a by (simp add: linf_gt_iff)
  also have "\<dots> \<le> (\<Sum>p\<leftarrow>replicate n (rlap b). prob p {x. a < \<bar>real_of_int x\<bar>})"
    unfolding lap_noise_def by (rule prob_sequence_spmf_exists_le)
  also have "\<dots> = real n * exp (- (real_of_int \<lfloor>a\<rfloor> + 1/2) / b)"
    by (simp add: sum_list_replicate prob_rlap_tail[OF b a])
  finally show ?thesis .
qed

section \<open>Definition 12 and the DP-prediction property of the Laplace mechanism\<close>

text \<open>
  The paper's plaintexts are elements of \<open>R = \<int>[X]/(X\<^sup>N + 1)\<close>, i.e. integer coefficient
  vectors of length \<open>N\<close>.  \<open>f \<theta> x\<close> is such a vector.
\<close>

definition ro_stable :: "('\<theta> \<Rightarrow> '\<theta> \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> ('\<theta> \<Rightarrow> 'x \<Rightarrow> int list) \<Rightarrow> real \<Rightarrow> bool" where
  "ro_stable adj N f \<xi> \<longleftrightarrow>
     (\<forall>\<theta> x. length (f \<theta> x) = N) \<and>
     (\<forall>\<theta> \<theta>' x. adj \<theta> \<theta>' \<longrightarrow> (\<forall>i < N. \<bar>real_of_int (f \<theta> x ! i - f \<theta>' x ! i)\<bar> \<le> \<xi>))"

definition lap_M :: "nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> ('\<theta> \<Rightarrow> 'x \<Rightarrow> int list) \<Rightarrow> '\<theta> \<Rightarrow> 'x \<Rightarrow> int list spmf" where
  "lap_M N \<tau> \<epsilon> f \<theta> x = lap_mech (real N * \<tau> / \<epsilon>) (f \<theta> x)"

text \<open>First step of the proof of Theorem 9: \<open>M\<close> is a \<open>(\<xi>/\<tau>)\<epsilon>\<close>-DP prediction.\<close>

theorem lap_M_dp_prediction:
  assumes st: "ro_stable adj N f \<xi>" and N: "0 < N" and \<tau>: "0 < \<tau>" and \<epsilon>: "0 < \<epsilon>"
    and a: "adj \<theta> \<theta>'"
  shows "dp_close (\<xi> / \<tau> * \<epsilon>) 0 (lap_M N \<tau> \<epsilon> f \<theta> x) (lap_M N \<tau> \<epsilon> f \<theta>' x)"
proof -
  define b where "b = real N * \<tau> / \<epsilon>"
  have b: "0 < b" using N \<tau> \<epsilon> by (simp add: b_def)
  have len: "length (f \<theta> x) = N" "length (f \<theta>' x) = N" using st by (simp_all add: ro_stable_def)
  have l1: "l1_dist (f \<theta> x) (f \<theta>' x) \<le> real N * \<xi>"
    using l1_dist_le_linf[of "f \<theta> x" "f \<theta>' x" \<xi>] st a len by (simp add: ro_stable_def)
  have "dp_close (l1_dist (f \<theta> x) (f \<theta>' x) / b) 0 (lap_mech b (f \<theta> x)) (lap_mech b (f \<theta>' x))"
    using len by (intro lap_mech_dp b) simp
  moreover have "l1_dist (f \<theta> x) (f \<theta>' x) / b \<le> \<xi> / \<tau> * \<epsilon>"
  proof -
    have "l1_dist (f \<theta> x) (f \<theta>' x) / b \<le> real N * \<xi> / b"
      using l1 b by (simp add: divide_right_mono)
    also have "real N * \<xi> / b = \<xi> / \<tau> * \<epsilon>" using N \<tau> \<epsilon> by (simp add: b_def field_simps)
    finally show ?thesis .
  qed
  ultimately show ?thesis
    unfolding lap_M_def b_def[symmetric] by (rule dp_close_mono) simp
qed

section \<open>Theorem 9\<close>

text \<open>
  Theorem 9: if \<open>f\<close> is uniformly RO-stable with rate \<open>\<xi>\<close> and the protocol has
  \<open>\<epsilon>\<close>-sender privacy for \<open>M = lap_M\<close> (this is the sender's-privacy part of Theorem 8),
  then every real execution is a \<open>(2 + \<xi>/\<tau>)\<epsilon>\<close>-DP prediction.  The slack is collected
  exactly as in Theorem 5, with \<open>\<delta>\<^sub>M = 0\<close>.
\<close>

theorem thm9:
  fixes real_exec :: "'\<theta> \<Rightarrow> 'adv \<Rightarrow> 'env \<Rightarrow> 'out spmf"
    and ideal_pre :: "'sim \<Rightarrow> 'env \<Rightarrow> ('x \<times> 'st) spmf"
    and ideal_post :: "'sim \<Rightarrow> 'env \<Rightarrow> 'st \<Rightarrow> int list \<Rightarrow> 'out spmf"
  assumes st: "ro_stable adj N f \<xi>" and N: "0 < N" and \<tau>: "0 < \<tau>" and \<epsilon>: "0 < \<epsilon>"
    and sp: "dphe_model.sender_private (lap_M N \<tau> \<epsilon> f) real_exec ideal_pre ideal_post \<epsilon> adv"
    and a: "adj \<theta> \<theta>'"
  shows "cdp_close ((2 + \<xi> / \<tau>) * \<epsilon>)
           (\<lambda>D. adv A Z \<theta> D + exp (\<epsilon> + \<xi> / \<tau> * \<epsilon>) * adv A Z \<theta>' D)
           (real_exec \<theta> A Z) (real_exec \<theta>' A Z)"
proof -
  interpret m: dphe_model adj "lap_M N \<tau> \<epsilon> f" real_exec ideal_pre ideal_post .
  have "m.dp_prediction (\<xi> / \<tau> * \<epsilon>) (\<lambda>_ _. 0)"
    unfolding m.dp_prediction_const_iff using lap_M_dp_prediction[OF st N \<tau> \<epsilon>] by blast
  from m.composition_CDP_DPHE[OF sp this _ _ a, of 0 A Z]
  show ?thesis by (simp add: algebra_simps)
qed

section \<open>Usefulness (Theorem 8), corrected\<close>

text \<open>
  The honest receiver obtains \<open>y = f(\<theta>, x) + e\<^sub>E\<^sub>v\<^sub>a\<^sub>l + round(t)\<close> with
  \<open>\<parallel>e\<^sub>E\<^sub>v\<^sub>a\<^sub>l\<parallel>\<^sub>\<infinity> \<le> \<tau>\<close> and \<open>t \<leftarrow> Lap(b)\<^sup>N\<close> independent of \<open>e\<^sub>E\<^sub>v\<^sub>a\<^sub>l\<close>.  The evaluation error may be
  random and may depend on \<open>\<theta>\<close> and \<open>x\<close>; only its bound is used.
\<close>

definition honest_out :: "real \<Rightarrow> int list \<Rightarrow> int list spmf \<Rightarrow> int list spmf" where
  "honest_out b fv E = do {
     e \<leftarrow> E;
     t \<leftarrow> lap_noise b (length fv);
     return_spmf (map2 (+) (map2 (+) fv e) t) }"

lemma length_set_sequence_spmf: "ys \<in> set_spmf (sequence_spmf ps) \<Longrightarrow> length ys = length ps"
  by (induction ps arbitrary: ys) auto

lemma length_set_lap_noise: "t \<in> set_spmf (lap_noise b n) \<Longrightarrow> length t = n"
  unfolding lap_noise_def by (drule length_set_sequence_spmf) simp

lemma prob_mono_support:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> x \<in> A \<Longrightarrow> x \<in> B"
  shows "prob p A \<le> prob p B"
  by (rule measure_spmf.finite_measure_mono_AE) (simp_all add: AE_measure_spmf_iff assms)

lemma prob_bind_spmf_le:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> prob (f x) A \<le> c" and c: "0 \<le> c"
  shows "prob (bind_spmf p f) A \<le> c"
proof -
  have "ennreal (prob (bind_spmf p f) A) = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
    by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal c \<partial>measure_spmf p)"
  proof (rule nn_integral_mono_AE)
    show "AE x in measure_spmf p. emeasure (measure_spmf (f x)) A \<le> ennreal c"
      unfolding AE_measure_spmf_iff
    proof
      fix x assume x: "x \<in> set_spmf p"
      have "prob (f x) A \<le> c" by (rule assms(1)[OF x])
      then show "emeasure (measure_spmf (f x)) A \<le> ennreal c"
        using c by (simp add: measure_spmf.emeasure_eq_measure)
    qed
  qed
  also have "\<dots> = ennreal c * emeasure (measure_spmf p) (space (measure_spmf p))" by simp
  also have "\<dots> \<le> ennreal c * 1"
    by (intro mult_left_mono) (simp_all add: measure_spmf.emeasure_space_le_1)
  finally show ?thesis using c by simp
qed

theorem usefulness:
  assumes b: "0 < b" and \<eta>: "\<tau> \<le> \<eta>"
    and E: "\<And>e. e \<in> set_spmf E \<Longrightarrow> length e = length fv \<and> linf e \<le> \<tau>"
  shows "prob (honest_out b fv E) {y. \<eta> < linf (map2 (-) y fv)}
         \<le> real (length fv) * exp (- (real_of_int \<lfloor>\<eta> - \<tau>\<rfloor> + 1/2) / b)"
  unfolding honest_out_def
proof (rule prob_bind_spmf_le)
  fix e assume e: "e \<in> set_spmf E"
  have le: "length e = length fv" "linf e \<le> \<tau>" using E[OF e] by simp_all
  have "prob (lap_noise b (length fv) \<bind> (\<lambda>t. return_spmf (map2 (+) (map2 (+) fv e) t)))
             {y. \<eta> < linf (map2 (-) y fv)}
        = prob (lap_noise b (length fv)) {t. \<eta> < linf (map2 (-) (map2 (+) (map2 (+) fv e) t) fv)}"
    by (simp add: map_spmf_conv_bind_spmf[symmetric] measure_map_spmf vimage_def)
  also have "\<dots> \<le> prob (lap_noise b (length fv)) {t. \<eta> - \<tau> < linf t}"
  proof (rule prob_mono_support)
    fix t
    assume "t \<in> set_spmf (lap_noise b (length fv))"
      and gt: "t \<in> {t. \<eta> < linf (map2 (-) (map2 (+) (map2 (+) fv e) t) fv)}"
    then have lt: "length t = length fv" by (simp add: length_set_lap_noise)
    have l1: "length fv = length e" and l2: "length e = length t" using lt le(1) by simp_all
    have "map2 (-) (map2 (+) (map2 (+) fv e) t) fv = map2 (+) e t"
      using l1 l2 by (induction fv e t rule: list_induct3) simp_all
    then have "\<eta> < linf (map2 (+) e t)" using gt by simp
    also have "\<dots> \<le> linf e + linf t" by (rule linf_add_le)
    finally show "t \<in> {t. \<eta> - \<tau> < linf t}" using le(2) by simp
  qed
  also have "\<dots> \<le> real (length fv) * exp (- (real_of_int \<lfloor>\<eta> - \<tau>\<rfloor> + 1/2) / b)"
    using \<eta> by (intro lap_noise_tail b) simp
  finally show "prob (lap_noise b (length fv) \<bind> (\<lambda>t. return_spmf (map2 (+) (map2 (+) fv e) t)))
             {y. \<eta> < linf (map2 (-) y fv)} \<le> real (length fv) * exp (- (real_of_int \<lfloor>\<eta> - \<tau>\<rfloor> + 1/2) / b)" .
qed simp

text \<open>In the paper's parameters \<open>b = N\<tau>/\<epsilon>\<close>, this is at most
  \<open>N \<cdot> exp(-\<epsilon>(\<eta> - \<tau> - 1/2)/(N\<tau>))\<close>.\<close>

corollary usefulness_paper_params:
  assumes N: "length fv = N" "0 < N" and \<tau>: "0 < \<tau>" and \<epsilon>: "0 < \<epsilon>" and \<eta>: "\<tau> \<le> \<eta>"
    and E: "\<And>e. e \<in> set_spmf E \<Longrightarrow> length e = length fv \<and> linf e \<le> \<tau>"
  shows "prob (honest_out (real N * \<tau> / \<epsilon>) fv E) {y. \<eta> < linf (map2 (-) y fv)}
         \<le> real N * exp (- \<epsilon> * (\<eta> - \<tau> - 1/2) / (real N * \<tau>))"
proof -
  define b where "b = real N * \<tau> / \<epsilon>"
  have b: "0 < b" using N \<tau> \<epsilon> by (simp add: b_def)
  have "prob (honest_out b fv E) {y. \<eta> < linf (map2 (-) y fv)}
        \<le> real N * exp (- (real_of_int \<lfloor>\<eta> - \<tau>\<rfloor> + 1/2) / b)"
    using usefulness[OF b \<eta> E] N by simp
  also have "\<dots> \<le> real N * exp (- (\<eta> - \<tau> - 1/2) / b)"
  proof -
    have "- (real_of_int \<lfloor>\<eta> - \<tau>\<rfloor> + 1/2) \<le> - (\<eta> - \<tau> - 1/2)"
      using real_of_int_floor_gt_diff_one[of "\<eta> - \<tau>"] by linarith
    then have "- (real_of_int \<lfloor>\<eta> - \<tau>\<rfloor> + 1/2) / b \<le> - (\<eta> - \<tau> - 1/2) / b"
      by (rule divide_right_mono) (use b in simp)
    then show ?thesis by (intro mult_left_mono) simp_all
  qed
  also have "- (\<eta> - \<tau> - 1/2) / b = - \<epsilon> * (\<eta> - \<tau> - 1/2) / (real N * \<tau>)"
    using N \<tau> \<epsilon> by (simp add: b_def field_simps)
  finally show ?thesis by (simp add: b_def)
qed

section \<open>The usefulness bound stated in the paper does not hold\<close>

text \<open>
  The proof of Theorem 8 (Appendix D.6) concludes
  \<open>Pr[\<parallel>y - f(\<theta>, x)\<parallel>\<^sub>\<infinity> > \<eta>] \<le> \<onehalf> exp(-\<epsilon>(\<eta> - \<tau> - 1/2)/(N\<tau>))\<close> for every evaluation error
  with \<open>\<parallel>e\<^sub>E\<^sub>v\<^sub>a\<^sub>l\<parallel>\<^sub>\<infinity> \<le> \<tau>\<close>.  Already for \<open>N = 1\<close>, \<open>\<tau> = 1\<close>, \<open>\<epsilon> = 1/4\<close>, \<open>\<eta> = 2\<close>, \<open>e\<^sub>E\<^sub>v\<^sub>a\<^sub>l = 0\<close>
  the probability is \<open>exp(-5/8) > \<onehalf> exp(-1/8)\<close>: the paper uses a one-sided tail of a
  single coordinate, while the event is two-sided and ranges over \<open>N\<close> coordinates.
\<close>

theorem paper_usefulness_bound_fails:
  defines "N \<equiv> 1::nat" and "\<tau> \<equiv> 1::real" and "\<epsilon> \<equiv> 1/4::real" and "\<eta> \<equiv> 2::real"
    and "fv \<equiv> [0::int]" and "E \<equiv> return_spmf [0::int]"
  shows "(\<forall>e \<in> set_spmf E. length e = N \<and> linf e \<le> \<tau>)"
    and "prob (honest_out (real N * \<tau> / \<epsilon>) fv E) {y. \<eta> < linf (map2 (-) y fv)}
         > 1/2 * exp (- \<epsilon> * (\<eta> - \<tau> - 1/2) / (real N * \<tau>))"
proof -
  show "\<forall>e \<in> set_spmf E. length e = N \<and> linf e \<le> \<tau>" by (simp add: E_def N_def \<tau>_def)
  have b: "real N * \<tau> / \<epsilon> = 4" by (simp add: N_def \<tau>_def \<epsilon>_def)
  have out: "honest_out 4 fv E = map_spmf (\<lambda>k. [k]) (rlap 4)"
    by (simp add: honest_out_def fv_def E_def lap_noise_def map_spmf_conv_bind_spmf)
  have pre: "(\<lambda>k. [k]) -` {y. \<eta> < linf (map2 (-) y fv)} = {k. \<eta> < \<bar>real_of_int k\<bar>}"
    by (auto simp: fv_def max_def)
  have "prob (honest_out 4 fv E) {y. \<eta> < linf (map2 (-) y fv)} = prob (rlap 4) {k. \<eta> < \<bar>real_of_int k\<bar>}"
    by (simp only: out measure_map_spmf pre)
  also have "\<dots> = exp (- (real_of_int \<lfloor>\<eta>\<rfloor> + 1/2) / 4)"
    by (rule prob_rlap_tail) (simp_all add: \<eta>_def)
  also have "\<dots> = exp (- 5 / 8)"
    by (simp add: \<eta>_def)
  finally have lhs: "prob (honest_out (real N * \<tau> / \<epsilon>) fv E) {y. \<eta> < linf (map2 (-) y fv)} = exp (- 5 / 8)"
    by (simp only: b)
  have rhs: "- \<epsilon> * (\<eta> - \<tau> - 1/2) / (real N * \<tau>) = - 1 / 8"
    by (simp add: N_def \<tau>_def \<epsilon>_def \<eta>_def)
  have sq: "exp (1/2 :: real) ^ 2 = exp 1"
    by (simp add: power2_eq_square exp_add[symmetric])
  have "exp (1/2 :: real) ^ 2 < 2 ^ 2"
    unfolding sq using e_less_272 by simp
  then have e2: "exp (1/2 :: real) < 2"
    by (rule power_less_imp_less_base) simp
  have q: "exp (- 1 / 8 :: real) = exp (- 5 / 8) * exp (1/2)"
    by (simp add: exp_add[symmetric])
  have "exp (- 5 / 8 :: real) * exp (1/2) < exp (- 5 / 8) * 2"
    using e2 by simp
  then have "1/2 * exp (- 1 / 8 :: real) < exp (- 5 / 8)"
    unfolding q by linarith
  then show "prob (honest_out (real N * \<tau> / \<epsilon>) fv E) {y. \<eta> < linf (map2 (-) y fv)}
         > 1/2 * exp (- \<epsilon> * (\<eta> - \<tau> - 1/2) / (real N * \<tau>))"
    unfolding lhs rhs .
qed

end
