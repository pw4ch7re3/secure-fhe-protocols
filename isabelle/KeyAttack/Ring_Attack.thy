(*  Title:      Ring_Attack.thy
    The trapdoor-key attack on the protocol Pi_CKKS (Fig. 7 of Hwang, Min, Seo, Song,
    ASIACRYPT 2025) in the ring R = Z[X]/(X^N + 1), for every ring dimension N, every
    homomorphic evaluation and every receiver statement:

    if the malicious receiver knows (f, g) with f ek1 = g in R_{Q1}, f invertible in
    R_{q0}, and 2 (||f||_1 + ||g||_1) B < q1, then it recovers the second component c1
    of the evaluation result, except with probability 2 N Pr[|DG_sigma| > B].

    Special cases: ek1 = 0, a short ek1, and NTRU keys ek1 = g / f.
*)

theory Ring_Attack
  imports Negacyclic Trapdoor_Algebra Leak_Attack Attack_Prob
begin

section \<open>General probability facts\<close>

lemma prob_bind_le_bad:
  assumes "\<And>x. x \<in> set_spmf p \<Longrightarrow> x \<notin> Bad \<Longrightarrow> set_spmf (f x) \<inter> A = {}"
  shows "prob (bind_spmf p f) A \<le> prob p Bad"
proof -
  have "ennreal (prob (bind_spmf p f) A) = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
    by (metis emeasure_bind_spmf measure_spmf.emeasure_eq_measure)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. indicator Bad x \<partial>measure_spmf p)"
  proof (intro nn_integral_mono_AE, simp add: AE_measure_spmf_iff, intro ballI)
    fix x
    assume x: "x \<in> set_spmf p"
    show "emeasure (measure_spmf (f x)) A \<le> indicator Bad x"
    proof (cases "x \<in> Bad")
      case True
      then show ?thesis by (simp add: measure_spmf.subprob_emeasure_le_1)
    next
      case False
      have "prob (f x) A \<le> prob (f x) {}"
        by (rule prob_mono_support) (use assms[OF x False] in auto)
      then have "prob (f x) A = 0" by (simp add: measure_le_0_iff)
      then show ?thesis by (simp add: measure_spmf.emeasure_eq_measure)
    qed
  qed
  also have "\<dots> = emeasure (measure_spmf p) Bad" by simp
  finally show ?thesis by (simp add: measure_spmf.emeasure_eq_measure)
qed

lemma prob_compl_lossless:
  assumes "lossless_spmf p"
  shows "prob p {x. P x} = 1 - prob p {x. \<not> P x}"
proof -
  have 1: "{x. P x} = space (measure_spmf p) - {x. \<not> P x}"
    by (auto simp: space_measure_spmf)
  have 2: "prob p (space (measure_spmf p) - {x. \<not> P x})
           = prob p (space (measure_spmf p)) - prob p {x. \<not> P x}"
    by (rule measure_spmf.finite_measure_compl) simp
  have 3: "prob p (space (measure_spmf p)) = 1"
    using assms by (simp add: lossless_spmf_def weight_spmf_def space_measure_spmf)
  show ?thesis by (simp only: 1 2 3)
qed

section \<open>The protocol in the ring\<close>

locale ckks_ring = negacyclic +
  fixes q0 q1 :: int and \<sigma> :: real
  assumes q1: "0 < q1" and \<sigma>: "0 < \<sigma>"
begin

text \<open>The receiver's decoding: divide the canonical representative by \<open>q\<^sub>1\<close> and round,
  coefficient by coefficient.\<close>

definition dec :: "int poly \<Rightarrow> int poly" where
  "dec p = Poly (map (\<lambda>i. round (real_of_int (coeff (red p) i) / real_of_int q1)) [0..<N])"

definition small :: "int poly \<Rightarrow> bool" where
  "small e \<longleftrightarrow> (\<forall>i. 2 * \<bar>coeff (red e) i\<bar> < q1)"

lemma coeff_dec:
  "coeff (dec p) i = (if i < N then round (real_of_int (coeff (red p) i) / real_of_int q1) else 0)"
  by (simp add: dec_def coeff_Poly_eq nth_default_def)

lemma round_div_q1:
  assumes "2 * \<bar>e\<bar> < q1"
  shows "round (real_of_int (e + q1 * z) / real_of_int q1) = z"
proof (rule round_unique)
  have e: "2 * \<bar>real_of_int e\<bar> < real_of_int q1"
    using assms by (metis of_int_less_iff of_int_mult of_int_numeral of_int_abs)
  have q: "0 < real_of_int q1" using q1 by simp
  have eq: "real_of_int (e + q1 * z) / real_of_int q1 = real_of_int z + real_of_int e / real_of_int q1"
    using q by (simp add: field_simps)
  have "\<bar>real_of_int e / real_of_int q1\<bar> < 1 / 2"
    using e q by (simp add: field_simps abs_if split: if_splits)
  then show "real_of_int (e + q1 * z) / real_of_int q1 - 1 / 2 < real_of_int z"
    and "real_of_int z \<le> real_of_int (e + q1 * z) / real_of_int q1 + 1 / 2"
    unfolding eq by linarith+
qed

sublocale alg: rq P "[:q0:]" "[:q1:]" small dec
proof
  fix e c k m :: "int poly"
  assume sm: "small e"
  let ?x = "e + [:q1:] * c + [:q0:] * [:q1:] * k + P * m"
  have rx: "red ?x = red e + smult q1 (red c) + smult (q1 * q0) (red k)"
    by (simp add: red_add red_smult)
  have "dec ?x = red c + smult q0 (red k)"
  proof (rule poly_eqI)
    fix i
    show "coeff (dec ?x) i = coeff (red c + smult q0 (red k)) i"
    proof (cases "i < N")
      case True
      let ?z = "coeff (red c) i + q0 * coeff (red k) i"
      have ce: "coeff (red ?x) i = coeff (red e) i + q1 * ?z"
        unfolding rx by (simp add: algebra_simps)
      have se: "2 * \<bar>coeff (red e) i\<bar> < q1" using sm by (simp add: small_def)
      have "coeff (dec ?x) i = round (real_of_int (coeff (red ?x) i) / real_of_int q1)"
        using True by (simp only: coeff_dec if_True)
      also have "\<dots> = round (real_of_int (coeff (red e) i + q1 * ?z) / real_of_int q1)"
        by (simp only: ce)
      also have "\<dots> = ?z" by (rule round_div_q1[OF se])
      finally show ?thesis by simp
    next
      case False
      have "low (red c + smult q0 (red k))" by (intro low_add low_smult) simp_all
      with False show ?thesis by (simp add: coeff_dec low_def)
    qed
  qed
  moreover obtain u where "c = red c + P * u" using red_decomp by blast
  ultimately have "dec ?x = c + [:q0:] * red k + P * (- u)"
    by (simp add: algebra_simps)
  then show "\<exists>t u. dec ?x = c + [:q0:] * t + P * u" by blast
qed

text \<open>Smallness of \<open>g r\<^sub>0 + f r\<^sub>3\<close> from the \<open>\<ell>\<^sub>1\<close> norms of the trapdoor and the sup norms of
  the sender's Gaussians.\<close>

lemma small_trapdoor_noise:
  assumes r0: "low r0" "bnd B r0" and r3: "low r3" "bnd B r3"
    and B: "2 * ((l1 g + l1 f) * B) < q1"
  shows "small (g * r0 + f * r3)"
  unfolding small_def
proof
  fix i
  have "bnd (l1 g * B + l1 f * B) (red (g * r0) + red (f * r3))"
    by (intro bnd_add red_mult_bnd r0 r3)
  then have "\<bar>coeff (red (g * r0 + f * r3)) i\<bar> \<le> (l1 g + l1 f) * B"
    by (simp add: bnd_def red_add algebra_simps)
  with B show "2 * \<bar>coeff (red (g * r0 + f * r3)) i\<bar> < q1" by linarith
qed

section \<open>The sender's Gaussian polynomials\<close>

definition noise :: "int poly spmf" where
  "noise = map_spmf Poly (sequence_spmf (replicate N (discrete_gaussian \<sigma>)))"

lemma lossless_noise [simp]: "lossless_spmf noise"
proof -
  have "lossless_spmf (sequence_spmf (replicate N (discrete_gaussian \<sigma>)))"
    by (rule lossless_sequence_spmf) auto
  then show ?thesis by (simp add: noise_def)
qed

lemma low_noise: "r \<in> set_spmf noise \<Longrightarrow> low r"
  by (auto simp: noise_def low_def coeff_Poly_eq nth_default_def dest!: length_set_sequence_spmf)

definition ptail :: "int \<Rightarrow> real" where
  "ptail B = prob (discrete_gaussian \<sigma>) {y. B < \<bar>y\<bar>}"

lemma noise_tail:
  assumes B: "0 \<le> B"
  shows "prob noise {r. \<not> bnd B r} \<le> real N * ptail B"
proof -
  have sub: "Poly -` {r. \<not> bnd B r} \<subseteq> {ys. \<exists>y\<in>set ys. B < \<bar>y\<bar>}"
  proof
    fix ys :: "int list"
    assume "ys \<in> Poly -` {r. \<not> bnd B r}"
    then obtain i where i: "\<not> \<bar>coeff (Poly ys) i\<bar> \<le> B" by (auto simp: bnd_def)
    then have "i < length ys" using B by (auto simp: coeff_Poly_eq nth_default_def split: if_splits)
    with i have "ys ! i \<in> set ys" "B < \<bar>ys ! i\<bar>" by (simp_all add: coeff_Poly_eq nth_default_def)
    then show "ys \<in> {ys. \<exists>y\<in>set ys. B < \<bar>y\<bar>}" by blast
  qed
  have "prob noise {r. \<not> bnd B r}
        = prob (sequence_spmf (replicate N (discrete_gaussian \<sigma>))) (Poly -` {r. \<not> bnd B r})"
    by (simp add: noise_def measure_map_spmf)
  also have "\<dots> \<le> prob (sequence_spmf (replicate N (discrete_gaussian \<sigma>))) {ys. \<exists>y\<in>set ys. B < \<bar>y\<bar>}"
    by (rule measure_spmf.finite_measure_mono[OF sub]) simp
  also have "\<dots> \<le> (\<Sum>p\<leftarrow>replicate N (discrete_gaussian \<sigma>). prob p {y. B < \<bar>y\<bar>})"
    by (rule prob_sequence_spmf_exists_le)
  also have "\<dots> = real N * ptail B"
    by (simp add: sum_list_replicate ptail_def)
  finally show ?thesis .
qed

section \<open>The sender's message and the attack\<close>

text \<open>
  The receiver's statement fixes \<open>ek\<^sub>1\<close>; the evaluation result \<open>c\<^sub>1 \<theta>\<close> is an arbitrary
  function of the sender's input (the receiver knows the statement, so it can compute
  \<open>c\<^sub>1 \<theta>\<close> for every candidate \<open>\<theta>\<close>).  \<open>rep\<close> is the sender's choice of representative
  modulo \<open>Q\<^sub>1\<close> and \<open>P\<close>, and \<open>first\<close> the first component of \<open>ct\<^bsub>out\<^esub>\<close> (it involves
  \<open>ek\<^sub>0\<close>, \<open>r\<^sub>1\<close>, \<open>r\<^sub>2\<close> and the Laplace noise; the attack ignores it).
\<close>

context
  fixes ek1 :: "int poly"
    and c1 :: "'\<theta> \<Rightarrow> int poly"
    and rep :: "int poly \<Rightarrow> int poly"
    and first :: "'\<theta> \<Rightarrow> int poly \<Rightarrow> int poly \<Rightarrow> int poly spmf"
    and f g finv :: "int poly"
    and B :: int
  assumes rep: "\<And>x. alg.congQ (rep x) x"
    and first: "\<And>\<theta> r0 r3. lossless_spmf (first \<theta> r0 r3)"
    and td: "alg.congQ (f * ek1) g"
    and inv: "alg.cong0 (f * finv) 1"
    and B: "0 \<le> B" "2 * ((l1 g + l1 f) * B) < q1"
begin

definition sender_out :: "'\<theta> \<Rightarrow> (int poly \<times> int poly) spmf" where
  "sender_out \<theta> = bind_spmf (pair_spmf noise noise) (\<lambda>(r0, r3).
     bind_spmf (first \<theta> r0 r3) (\<lambda>a.
       return_spmf (a, rep (ek1 * r0 + r3 + [:q1:] * c1 \<theta>))))"

text \<open>The receiver's test for a candidate \<open>\<theta>\<close>.\<close>

definition guess :: "'\<theta> \<Rightarrow> int poly \<times> int poly \<Rightarrow> bool" where
  "guess \<theta> ct \<longleftrightarrow> alg.cong0 (finv * dec (f * snd ct)) (c1 \<theta>)"

lemma lossless_sender_out [simp]: "lossless_spmf (sender_out \<theta>)"
  by (simp add: sender_out_def first lossless_pair_spmfI split_def)

definition bad :: "(int poly \<times> int poly) set" where
  "bad = {(r0, r3). r0 \<in> {r. \<not> bnd B r} \<or> r3 \<in> {r. \<not> bnd B r}}"

lemma prob_bad: "prob (pair_spmf noise noise) bad \<le> 2 * real N * ptail B"
proof -
  have eq: "bad = ({r. \<not> bnd B r} \<times> UNIV) \<union> (UNIV \<times> {r. \<not> bnd B r})"
    unfolding bad_def by auto
  have "prob (pair_spmf noise noise) bad \<le> prob noise {r. \<not> bnd B r} + prob noise {r. \<not> bnd B r}"
    unfolding eq by (rule prob_pair_union_le)
  then show ?thesis using noise_tail[OF B(1)] by linarith
qed

lemma good_recovers:
  assumes "(r0, r3) \<in> set_spmf (pair_spmf noise noise)" "(r0, r3) \<notin> bad"
  shows "alg.cong0 (finv * dec (f * rep (ek1 * r0 + r3 + [:q1:] * c1 \<theta>))) (c1 \<theta>)"
proof -
  have l: "low r0" "low r3" using assms(1) by (auto dest: low_noise)
  have b: "bnd B r0" "bnd B r3" using assms(2) by (auto simp: bad_def)
  show ?thesis
    by (rule alg.trapdoor_recovers[OF td inv rep small_trapdoor_noise[OF l(1) b(1) l(2) b(2) B(2)]])
qed

lemma sender_out_bad:
  assumes "\<And>r0 r3 a. (r0, r3) \<in> set_spmf (pair_spmf noise noise) \<Longrightarrow> (r0, r3) \<notin> bad
             \<Longrightarrow> (a, rep (ek1 * r0 + r3 + [:q1:] * c1 \<theta>)) \<notin> A"
  shows "prob (sender_out \<theta>) A \<le> prob (pair_spmf noise noise) bad"
  unfolding sender_out_def
proof (rule prob_bind_le_bad)
  fix x
  assume x: "x \<in> set_spmf (pair_spmf noise noise)" "x \<notin> bad"
  obtain r0 r3 where e: "x = (r0, r3)" by (cases x)
  show "set_spmf ((\<lambda>(r0, r3). bind_spmf (first \<theta> r0 r3)
          (\<lambda>a. return_spmf (a, rep (ek1 * r0 + r3 + [:q1:] * c1 \<theta>)))) x) \<inter> A = {}"
    using assms[of r0 r3] x unfolding e by auto
qed

theorem attack_miss_own:
  "prob (sender_out \<theta>) {ct. \<not> guess \<theta> ct} \<le> 2 * real N * ptail B"
proof -
  have "prob (sender_out \<theta>) {ct. \<not> guess \<theta> ct} \<le> prob (pair_spmf noise noise) bad"
  proof (rule sender_out_bad)
    fix r0 r3 a
    assume a: "(r0, r3) \<in> set_spmf (pair_spmf noise noise)" "(r0, r3) \<notin> bad"
    show "(a, rep (ek1 * r0 + r3 + [:q1:] * c1 \<theta>)) \<notin> {ct. \<not> guess \<theta> ct}"
      using good_recovers[OF a, of \<theta>] by (simp add: guess_def)
  qed
  with prob_bad show ?thesis by linarith
qed

theorem attack_hit:
  "1 - 2 * real N * ptail B \<le> prob (sender_out \<theta>) {ct. guess \<theta> ct}"
proof -
  have "prob (sender_out \<theta>) {ct. guess \<theta> ct} = 1 - prob (sender_out \<theta>) {ct. \<not> guess \<theta> ct}"
    by (rule prob_compl_lossless) simp
  with attack_miss_own[of \<theta>] show ?thesis by linarith
qed

theorem attack_miss:
  assumes ne: "\<not> alg.cong0 (c1 \<theta>') (c1 \<theta>)"
  shows "prob (sender_out \<theta>') {ct. guess \<theta> ct} \<le> 2 * real N * ptail B"
proof -
  have "prob (sender_out \<theta>') {ct. guess \<theta> ct} \<le> prob (pair_spmf noise noise) bad"
  proof (rule sender_out_bad)
    fix r0 r3 a
    assume a: "(r0, r3) \<in> set_spmf (pair_spmf noise noise)" "(r0, r3) \<notin> bad"
    have "\<not> alg.cong0 (finv * dec (f * rep (ek1 * r0 + r3 + [:q1:] * c1 \<theta>'))) (c1 \<theta>)"
      using good_recovers[OF a, of \<theta>'] ne alg.cong0_sym alg.cong0_trans by blast
    then show "(a, rep (ek1 * r0 + r3 + [:q1:] * c1 \<theta>')) \<notin> {ct. guess \<theta> ct}"
      by (simp add: guess_def)
  qed
  with prob_bad show ?thesis by linarith
qed

text \<open>V4: the stand-alone game is lost for every \<open>\<epsilon>\<close>.\<close>

theorem attack_spind:
  assumes ne: "\<not> alg.cong0 (c1 \<theta>') (c1 \<theta>)"
  shows "1 - (1 + exp \<epsilon>) * (2 * real N * ptail B)
         \<le> spind_adv \<epsilon> (sender_out \<theta>) (sender_out \<theta>') (\<lambda>ct. return_spmf (ct \<in> {ct. guess \<theta> ct}))"
  by (rule leak_spind_adv[OF attack_hit attack_miss[OF ne]])

text \<open>V3 and V5: in every execution model whose real execution (for some adversary and
  environment) is the sender's message, no simulator meets Definition 11, and the real
  execution is not a DP prediction.\<close>

theorem attack_no_simulator:
  fixes M :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> 'y spmf"
    and real_exec :: "'\<theta> \<Rightarrow> 'adv \<Rightarrow> 'env \<Rightarrow> (int poly \<times> int poly) spmf"
  assumes sp: "dphe_model.sender_private M real_exec ideal_pre ideal_post \<epsilon> adv"
    and re: "\<And>\<theta>. real_exec \<theta> A Z = sender_out \<theta>"
    and Mdp: "\<And>x. dp_close \<epsilon>M 0 (M \<theta> x) (M \<theta>' x)"
    and ne: "\<not> alg.cong0 (c1 \<theta>') (c1 \<theta>)"
  defines "D \<equiv> (\<lambda>ct. return_spmf (ct \<in> {ct. guess \<theta> ct}))"
  shows "1 - (1 + exp (2 * \<epsilon> + \<epsilon>M)) * (2 * real N * ptail B)
         \<le> adv A Z \<theta> D + exp (\<epsilon> + \<epsilon>M) * adv A Z \<theta>' D"
  unfolding D_def
  by (rule dphe_model.leak_no_simulator[OF sp Mdp])
     (simp_all add: re attack_hit attack_miss[OF ne])

theorem attack_not_dp_prediction:
  assumes ne: "\<not> alg.cong0 (c1 \<theta>') (c1 \<theta>)"
    and small: "\<delta>' < 1 - (1 + exp \<epsilon>') * (2 * real N * ptail B)"
  shows "\<not> dp_close \<epsilon>' \<delta>' (sender_out \<theta>) (sender_out \<theta>')"
  by (rule leak_not_dp_close[OF attack_hit attack_miss[OF ne] small])

end

section \<open>Special keys\<close>

text \<open>The two simplest trapdoors.  For \<open>ek\<^sub>1 = 0\<close> take \<open>f = 1\<close>, \<open>g = 0\<close>; for a short
  \<open>ek\<^sub>1 = u\<close> take \<open>f = 1\<close>, \<open>g = u\<close>.  In both cases the receiver simply rounds the second
  component of the sender's message.\<close>

lemma l1_zero [simp]: "l1 0 = 0"
  by (simp add: l1_def)

lemma l1_one [simp]: "l1 1 = 1"
  by (simp add: l1_def)

theorem zero_key_hit:
  assumes rep: "\<And>x. alg.congQ (rep x) x"
    and first: "\<And>\<theta> r0 r3. lossless_spmf (first \<theta> r0 r3)"
    and B: "0 \<le> B" "2 * B < q1"
  shows "1 - 2 * real N * ptail B \<le> prob (sender_out 0 c1 rep first \<theta>) {ct. guess c1 1 1 \<theta> ct}"
  by (rule attack_hit[where g = 0, OF rep first])
     (use B in simp_all)

theorem zero_key_not_dp_prediction:
  assumes rep: "\<And>x. alg.congQ (rep x) x"
    and first: "\<And>\<theta> r0 r3. lossless_spmf (first \<theta> r0 r3)"
    and B: "0 \<le> B" "2 * B < q1"
    and ne: "\<not> alg.cong0 (c1 \<theta>') (c1 \<theta>)"
    and small: "\<delta>' < 1 - (1 + exp \<epsilon>') * (2 * real N * ptail B)"
  shows "\<not> dp_close \<epsilon>' \<delta>' (sender_out 0 c1 rep first \<theta>) (sender_out 0 c1 rep first \<theta>')"
  by (rule attack_not_dp_prediction[where g = 0 and f = 1 and finv = 1, OF rep first])
     (use B ne small in simp_all)

theorem short_key_hit:
  assumes rep: "\<And>x. alg.congQ (rep x) x"
    and first: "\<And>\<theta> r0 r3. lossless_spmf (first \<theta> r0 r3)"
    and B: "0 \<le> B" "2 * ((l1 u + 1) * B) < q1"
  shows "1 - 2 * real N * ptail B \<le> prob (sender_out u c1 rep first \<theta>) {ct. guess c1 1 1 \<theta> ct}"
  by (rule attack_hit[where g = u, OF rep first])
     (use B in simp_all)

theorem short_key_not_dp_prediction:
  assumes rep: "\<And>x. alg.congQ (rep x) x"
    and first: "\<And>\<theta> r0 r3. lossless_spmf (first \<theta> r0 r3)"
    and B: "0 \<le> B" "2 * ((l1 u + 1) * B) < q1"
    and ne: "\<not> alg.cong0 (c1 \<theta>') (c1 \<theta>)"
    and small: "\<delta>' < 1 - (1 + exp \<epsilon>') * (2 * real N * ptail B)"
  shows "\<not> dp_close \<epsilon>' \<delta>' (sender_out u c1 rep first \<theta>) (sender_out u c1 rep first \<theta>')"
  by (rule attack_not_dp_prediction[where g = u and f = 1 and finv = 1, OF rep first])
     (use B ne small in simp_all)

section \<open>The tail of the sender's Gaussians\<close>

lemma ptail_le:
  assumes B: "0 \<le> B"
  defines "r \<equiv> exp (- pi * real_of_int (B + 1) / \<sigma>\<^sup>2)"
  shows "ptail B \<le> 2 * (r ^ nat (B + 1) / (1 - r))"
proof -
  have "{y. B < \<bar>y\<bar>} = {k. B + 1 \<le> \<bar>k\<bar>}" by auto
  then show ?thesis
    unfolding ptail_def r_def using gaussian_tail[OF \<sigma>, of "B + 1"] B by simp
qed

end

end
