(*  Title:      Thm8_Counterexample.thy
    The protocol Pi_CKKS of Fig. 7 of the reference paper is not sender-private
    against malicious receivers: a receiver that sets ek1 = 0 passes F_ZKAoK and
    learns the second component c1 of the homomorphic evaluation result.
    Concrete instance: ring dimension N = 1 (R = Z[X]/(X+1), which is Z), two RNS
    moduli q0, q1, f(theta, x) = theta * x evaluated as Round(Mul((Delta theta, 0), ct)).
*)

theory Thm8_Counterexample
  imports Laplace_DPHE FHE_Base.Discrete_Gaussian
begin

section \<open>A tail bound for the discrete Gaussian\<close>

lemma spmf_discrete_gaussian_le_rho:
  assumes s: "0 < s"
  shows "spmf (discrete_gaussian s) k \<le> rho s k"
proof -
  have "rho s k / gauss_norm s \<le> rho s k / 1"
    by (rule divide_left_mono)
       (use gauss_norm_ge_1[OF s] gauss_norm_pos[OF s] rho_nonneg[of s k] in simp_all)
  then show ?thesis by (simp add: spmf_discrete_gaussian[OF s])
qed

lemma rho_le_geometric:
  assumes s: "0 < s" and T: "0 \<le> T" and k: "T \<le> \<bar>k\<bar>"
  shows "rho s k \<le> exp (- pi * real_of_int T / s\<^sup>2) ^ nat \<bar>k\<bar>"
proof -
  define a where "a = real_of_int \<bar>k\<bar>"
  define t where "t = real_of_int T"
  have t0: "0 \<le> t" unfolding t_def using T by simp
  have a0: "0 \<le> a" unfolding a_def by simp
  have ta: "t \<le> a" unfolding t_def a_def using k by (simp only: of_int_le_iff)
  have sq: "(real_of_int k)\<^sup>2 = a * a"
    unfolding a_def by (simp add: power2_eq_square)
  have na: "real (nat \<bar>k\<bar>) = a" unfolding a_def by simp
  have m: "t * a \<le> a * a" by (rule mult_right_mono[OF ta a0])
  have "pi * (t * a) / s\<^sup>2 \<le> pi * (a * a) / s\<^sup>2"
    by (intro divide_right_mono mult_left_mono m) simp_all
  then have le: "- (pi * (a * a) / s\<^sup>2) \<le> - (pi * (t * a) / s\<^sup>2)" by simp
  have ex: "real (nat \<bar>k\<bar>) * (- pi * t / s\<^sup>2) = - (pi * (t * a) / s\<^sup>2)"
    unfolding na by (simp add: algebra_simps)
  have "rho s k = exp (- (pi * (a * a) / s\<^sup>2))"
    by (simp add: rho_def sq)
  also have "\<dots> \<le> exp (- (pi * (t * a) / s\<^sup>2))"
    using le by simp
  also have "\<dots> = exp (real (nat \<bar>k\<bar>) * (- pi * t / s\<^sup>2))"
    by (simp only: ex)
  also have "\<dots> = exp (- pi * t / s\<^sup>2) ^ nat \<bar>k\<bar>"
    by (rule exp_of_nat_mult)
  finally show ?thesis unfolding t_def .
qed

lemma gaussian_tail_one_side:
  assumes s: "0 < s" and T: "1 \<le> T"
  defines "r \<equiv> exp (- pi * real_of_int T / s\<^sup>2)"
  shows "prob (discrete_gaussian s) {T..} \<le> r ^ nat T / (1 - r)"
proof -
  let ?p = "discrete_gaussian s"
  have r0: "0 \<le> r" by (simp add: r_def)
  have "0 < pi * real_of_int T / s\<^sup>2"
    using s T by (intro divide_pos_pos mult_pos_pos) simp_all
  then have "- pi * real_of_int T / s\<^sup>2 < 0" by simp
  then have r1: "r < 1" unfolding r_def by (simp only: exp_less_one_iff)
  have nr: "norm r < 1" using r0 r1 by simp
  have bij: "bij_betw (\<lambda>n. T + int n) UNIV {T..}"
    by (rule bij_betwI[where g = "\<lambda>k. nat (k - T)"]) auto
  have bijeq: "(\<integral>\<^sup>+ n. ennreal (spmf ?p (T + int n)) \<partial>count_space UNIV)
               = (\<integral>\<^sup>+ k. ennreal (spmf ?p k) \<partial>count_space {T..})"
    by (rule nn_integral_bij_count_space[OF bij])
  have sm: "summable (\<lambda>n. r ^ nat T * r ^ n)"
    by (rule summable_mult) (rule summable_geometric[OF nr])
  have nn: "0 \<le> r ^ nat T / (1 - r)" using r0 r1 by simp
  have "ennreal (prob ?p {T..}) = emeasure (measure_spmf ?p) {T..}"
    by (simp only: measure_spmf.emeasure_eq_measure)
  also have "\<dots> = (\<integral>\<^sup>+ k. ennreal (spmf ?p k) \<partial>count_space {T..})"
    by (simp only: nn_integral_spmf)
  also have "\<dots> = (\<integral>\<^sup>+ n. ennreal (spmf ?p (T + int n)) \<partial>count_space UNIV)"
    by (simp only: bijeq)
  also have "\<dots> \<le> (\<integral>\<^sup>+ n. ennreal (r ^ nat T * r ^ n) \<partial>count_space UNIV)"
  proof (rule nn_integral_mono)
    fix n :: nat
    have e: "nat \<bar>T + int n\<bar> = nat T + n" using T by arith
    have "spmf ?p (T + int n) \<le> rho s (T + int n)"
      by (rule spmf_discrete_gaussian_le_rho[OF s])
    also have "\<dots> \<le> exp (- pi * real_of_int T / s\<^sup>2) ^ nat \<bar>T + int n\<bar>"
      by (rule rho_le_geometric[OF s]) (use T in auto)
    finally have le: "spmf ?p (T + int n) \<le> r ^ nat T * r ^ n"
      by (simp only: e power_add r_def)
    have "0 \<le> r ^ nat T * r ^ n" using r0 by simp
    then show "ennreal (spmf ?p (T + int n)) \<le> ennreal (r ^ nat T * r ^ n)"
      using le by (simp add: ennreal_le_iff)
  qed
  also have "\<dots> = (\<Sum>n. ennreal (r ^ nat T * r ^ n))"
    by (rule nn_integral_count_space_nat)
  also have "\<dots> = ennreal (\<Sum>n. r ^ nat T * r ^ n)"
    by (rule suminf_ennreal2[OF _ sm]) (use r0 in simp)
  also have "(\<Sum>n. r ^ nat T * r ^ n) = r ^ nat T / (1 - r)"
    by (simp add: suminf_mult[OF summable_geometric[OF nr]] suminf_geometric[OF nr])
  finally have "ennreal (prob ?p {T..}) \<le> ennreal (r ^ nat T / (1 - r))" .
  then show ?thesis using nn by (simp only: ennreal_le_iff)
qed

lemma gaussian_tail:
  assumes s: "0 < s" and T: "1 \<le> T"
  defines "r \<equiv> exp (- pi * real_of_int T / s\<^sup>2)"
  shows "prob (discrete_gaussian s) {k. T \<le> \<bar>k\<bar>} \<le> 2 * (r ^ nat T / (1 - r))"
proof -
  let ?p = "discrete_gaussian s"
  have eq: "{k. T \<le> \<bar>k\<bar>} = {T..} \<union> {..- T}" by auto
  have vi: "uminus -` {..- T} = {T..}" by auto
  have "prob ?p {..- T} = prob (map_spmf uminus ?p) {..- T}"
    by (simp only: map_uminus_discrete_gaussian[OF s])
  also have "\<dots> = prob ?p {T..}"
    by (simp only: measure_map_spmf vi)
  finally have neg: "prob ?p {..- T} = prob ?p {T..}" .
  have "prob ?p ({T..} \<union> {..- T}) \<le> prob ?p {T..} + prob ?p {..- T}"
    by (rule measure_Un_le) simp_all
  then have "prob ?p {k. T \<le> \<bar>k\<bar>} \<le> prob ?p {T..} + prob ?p {T..}"
    by (simp only: eq neg)
  then show ?thesis
    using gaussian_tail_one_side[OF s T] unfolding r_def by linarith
qed

section \<open>The protocol for \<open>N = 1\<close>\<close>

text \<open>
  Parameters: RNS moduli \<open>q\<^sub>0, q\<^sub>1 > 1\<close>, \<open>Q\<^sub>1 = q\<^sub>0 q\<^sub>1\<close>, scaling factor \<open>0 < \<Delta> < q\<^sub>0\<close>, Gaussian
  widths \<open>\<sigma>\<close> (for \<open>r\<^sub>0, r\<^sub>3\<close>), \<open>\<sigma>\<^sub>1, \<sigma>\<^sub>2\<close> (for \<open>r\<^sub>1, r\<^sub>2\<close>), Laplace scale \<open>b\<close>.
  With \<open>N = 1\<close> we have \<open>R = \<int>\<close> and the automorphisms \<open>\<phi>, \<psi>\<close> are the identity; the
  gadget vector is \<open>g = (q\<^sub>1)\<close>.
\<close>

record stmt =
  ek0 :: int  ek1 :: int  rlk0 :: int  rlk1 :: int  rtk0 :: int  rtk1 :: int
  cjk0 :: int  cjk1 :: int  ct0 :: int  ct1 :: int

record wit =
  s_of :: int  e_ek :: int  e_rlk :: int  e_rtk :: int  e_cjk :: int  e_ct :: int  x_in :: int

locale ckks_n1 =
  fixes q0 q1 \<Delta> :: int and \<sigma> \<sigma>1 \<sigma>2 b :: real and h :: int and B :: int
  assumes q0: "1 < q0" and q1: "1 < q1" and \<Delta>: "0 < \<Delta>" "\<Delta> < q0"
    and \<sigma>: "0 < \<sigma>" "0 < \<sigma>1" "0 < \<sigma>2" and b: "0 < b" and h: "0 \<le> h" and B: "0 \<le> B"
begin

abbreviation "Q1 \<equiv> q0 * q1"

text \<open>The relation \<open>R\<^sub>C\<^sub>K\<^sub>K\<^sub>S\<close> of Fig. 8 for \<open>N = 1\<close>, one input ciphertext, \<open>X = {x. \<bar>x\<bar> \<le> 1}\<close>,
  all error bounds equal to \<open>B\<close>; equations hold modulo \<open>Q\<^sub>1\<close>.\<close>

definition R_ckks :: "stmt \<Rightarrow> wit \<Rightarrow> bool" where
  "R_ckks st w \<longleftrightarrow>
     \<bar>s_of w\<bar> \<le> 1 \<and> \<bar>s_of w\<bar> \<le> h \<and>
     \<bar>e_ek w\<bar> \<le> B \<and> \<bar>e_rlk w\<bar> \<le> B \<and> \<bar>e_rtk w\<bar> \<le> B \<and> \<bar>e_cjk w\<bar> \<le> B \<and> \<bar>e_ct w\<bar> \<le> B \<and>
     \<bar>x_in w\<bar> \<le> 1 \<and>
     (ek0 st + s_of w * ek1 st) mod Q1 = (e_ek w) mod Q1 \<and>
     (rlk0 st + s_of w * rlk1 st) mod Q1 = (s_of w * s_of w * q1 + e_rlk w) mod Q1 \<and>
     (rtk0 st + s_of w * rtk1 st) mod Q1 = (s_of w * q1 + e_rtk w) mod Q1 \<and>
     (cjk0 st + s_of w * cjk1 st) mod Q1 = (s_of w * q1 + e_cjk w) mod Q1 \<and>
     (ct0 st + s_of w * ct1 st) mod Q1 = (x_in w + e_ct w) mod Q1"

text \<open>Homomorphic evaluation of \<open>f(\<theta>, x) = \<theta> x\<close>: multiply by the trivial ciphertext
  \<open>(\<Delta>\<theta>, 0)\<close> (so \<open>d\<^sub>2 = 0\<close> and no relinearisation term), then \<open>Round\<close> to level 0.\<close>

definition rnd :: "int \<Rightarrow> int" where
  "rnd c = round (real_of_int c / real_of_int q1)"

definition eval :: "int \<Rightarrow> stmt \<Rightarrow> int \<times> int" where
  "eval \<theta> st = (rnd ((\<Delta> * \<theta> * ct0 st) mod Q1) mod q0, rnd ((\<Delta> * \<theta> * ct1 st) mod Q1) mod q0)"

text \<open>Step 3 of Fig. 7, with \<open>ek = (ek\<^sub>0, ek\<^sub>1)\<close> taken from the receiver's statement.\<close>

definition sender_out :: "int \<Rightarrow> stmt \<Rightarrow> (int \<times> int) spmf" where
  "sender_out \<theta> st = do {
     r0 \<leftarrow> discrete_gaussian \<sigma>; r1 \<leftarrow> discrete_gaussian \<sigma>1;
     r2 \<leftarrow> discrete_gaussian \<sigma>2; r3 \<leftarrow> discrete_gaussian \<sigma>;
     t \<leftarrow> rlap b;
     let (c0, c1) = eval \<theta> st;
     return_spmf ((r0 * ek0 st + r1 + r2 + q1 * (c0 + t)) mod Q1, (r0 * ek1 st + r3 + q1 * c1) mod Q1) }"

section \<open>The attack\<close>

text \<open>The malicious receiver: secret key \<open>0\<close>, all errors \<open>0\<close>, input \<open>x = 0\<close>, and
  \<open>ek\<^sub>1 = 0\<close>, \<open>ct = (0, q\<^sub>1)\<close>.\<close>

definition att_st :: stmt where
  "att_st = \<lparr>ek0 = 0, ek1 = 0, rlk0 = 0, rlk1 = 0, rtk0 = 0, rtk1 = 0, cjk0 = 0, cjk1 = 0, ct0 = 0, ct1 = q1\<rparr>"

definition att_w :: wit where
  "att_w = \<lparr>s_of = 0, e_ek = 0, e_rlk = 0, e_rtk = 0, e_cjk = 0, e_ct = 0, x_in = 0\<rparr>"

lemma att_in_R: "R_ckks att_st att_w"
  using h B by (simp add: R_ckks_def att_st_def att_w_def)

lemma eval_att: "snd (eval \<theta> att_st) = (\<Delta> * \<theta>) mod q0"
proof -
  have "(\<Delta> * \<theta> * q1) mod Q1 = ((\<Delta> * \<theta>) mod q0) * q1"
    using q1 by (simp add: mod_mult_mult2)
  moreover have "rnd (q1 * m) = m" for m
    using q1 by (simp add: rnd_def)
  ultimately show ?thesis
    using q0 by (simp add: eval_def att_st_def)
qed

text \<open>The receiver's test: is the second component \<open>q\<^sub>1 (\<Delta>\<theta> mod q\<^sub>0)\<close> plus a small value?\<close>

definition test :: "int \<Rightarrow> int \<times> int \<Rightarrow> bool spmf" where
  "test \<theta> ct = return_spmf (\<exists>z. 2 * \<bar>z\<bar> < q1 \<and> (snd ct) mod Q1 = (q1 * ((\<Delta> * \<theta>) mod q0) + z) mod Q1)"

lemma sender_out_att:
  "map_spmf snd (sender_out \<theta> att_st) = map_spmf (\<lambda>r3. (r3 + q1 * ((\<Delta> * \<theta>) mod q0)) mod Q1) (discrete_gaussian \<sigma>)"
  using eval_att[of \<theta>]
  by (simp add: sender_out_def map_spmf_conv_bind_spmf bind_spmf_const lossless_weight_spmfD
                split_def Let_def att_st_def bind_spmf_assoc)

lemma accept_test:
  "accept (sender_out \<theta> att_st) (test \<theta>') =
   prob (discrete_gaussian \<sigma>) {r3. \<exists>z. 2 * \<bar>z\<bar> < q1 \<and>
           ((r3 + q1 * ((\<Delta> * \<theta>) mod q0)) mod Q1) mod Q1 = (q1 * ((\<Delta> * \<theta>') mod q0) + z) mod Q1}"
proof -
  have "accept (sender_out \<theta> att_st) (test \<theta>') = accept (map_spmf snd (sender_out \<theta> att_st))
          (\<lambda>v. return_spmf (\<exists>z. 2 * \<bar>z\<bar> < q1 \<and> (v) mod Q1 = (q1 * ((\<Delta> * \<theta>') mod q0) + z) mod Q1))"
    by (simp add: accept_def test_def[abs_def] bind_map_spmf o_def)
  also have "\<dots> = prob (map_spmf snd (sender_out \<theta> att_st))
          {v. \<exists>z. 2 * \<bar>z\<bar> < q1 \<and> (v) mod Q1 = (q1 * ((\<Delta> * \<theta>') mod q0) + z) mod Q1}"
    by (rule accept_event[unfolded mem_Collect_eq, where A = "Collect _", simplified])
  also have "\<dots> = prob (discrete_gaussian \<sigma>) {r3. \<exists>z. 2 * \<bar>z\<bar> < q1 \<and>
           ((r3 + q1 * ((\<Delta> * \<theta>) mod q0)) mod Q1) mod Q1 = (q1 * ((\<Delta> * \<theta>') mod q0) + z) mod Q1}"
    by (simp add: sender_out_att measure_map_spmf vimage_def)
  finally show ?thesis .
qed

lemma accept_same:
  "1 - prob (discrete_gaussian \<sigma>) {r. q1 \<le> 2 * \<bar>r\<bar>} \<le> accept (sender_out \<theta> att_st) (test \<theta>)"
proof -
  have "{r. 2 * \<bar>r\<bar> < q1} \<subseteq> {r3. \<exists>z. 2 * \<bar>z\<bar> < q1 \<and>
           ((r3 + q1 * ((\<Delta> * \<theta>) mod q0)) mod Q1) mod Q1 = (q1 * ((\<Delta> * \<theta>) mod q0) + z) mod Q1}"
    by (auto simp: add.commute intro!: exI[where x = "_"])
  then have "prob (discrete_gaussian \<sigma>) {r. 2 * \<bar>r\<bar> < q1} \<le> accept (sender_out \<theta> att_st) (test \<theta>)"
    unfolding accept_test by (rule measure_spmf.finite_measure_mono) (simp_all add: space_measure_spmf)
  moreover have "prob (discrete_gaussian \<sigma>) {r. 2 * \<bar>r\<bar> < q1} = 1 - prob (discrete_gaussian \<sigma>) {r. q1 \<le> 2 * \<bar>r\<bar>}"
  proof -
    let ?p = "discrete_gaussian \<sigma>" and ?B = "{r. q1 \<le> 2 * \<bar>r\<bar>}"
    have eq: "{r. 2 * \<bar>r\<bar> < q1} = space (measure_spmf ?p) - ?B"
      by (auto simp: space_measure_spmf)
    have "prob ?p (space (measure_spmf ?p) - ?B) = prob ?p (space (measure_spmf ?p)) - prob ?p ?B"
      by (rule measure_spmf.finite_measure_Diff) (simp_all add: space_measure_spmf)
    moreover have "prob ?p (space (measure_spmf ?p)) = 1"
      using lossless_discrete_gaussian[of \<sigma>] by (simp only: lossless_spmf_def weight_spmf_def)
    ultimately show ?thesis by (simp only: eq)
  qed
  ultimately show ?thesis by simp
qed

lemma accept_other:
  assumes ne: "(\<Delta> * \<theta>) mod q0 \<noteq> (\<Delta> * \<theta>') mod q0"
  shows "accept (sender_out \<theta> att_st) (test \<theta>') \<le> prob (discrete_gaussian \<sigma>) {r. q1 \<le> 2 * \<bar>r\<bar>}"
proof -
  have "{r3. \<exists>z. 2 * \<bar>z\<bar> < q1 \<and>
           ((r3 + q1 * ((\<Delta> * \<theta>) mod q0)) mod Q1) mod Q1 = (q1 * ((\<Delta> * \<theta>') mod q0) + z) mod Q1}
        \<subseteq> {r. q1 \<le> 2 * \<bar>r\<bar>}"
  proof safe
    fix r3 z
    assume z: "2 * \<bar>z\<bar> < q1"
      and c: "((r3 + q1 * ((\<Delta> * \<theta>) mod q0)) mod Q1) mod Q1 = (q1 * ((\<Delta> * \<theta>') mod q0) + z) mod Q1"
    define d where "d = (\<Delta> * \<theta>) mod q0 - (\<Delta> * \<theta>') mod q0"
    have b1: "0 \<le> (\<Delta> * \<theta>) mod q0" "(\<Delta> * \<theta>) mod q0 < q0"
             "0 \<le> (\<Delta> * \<theta>') mod q0" "(\<Delta> * \<theta>') mod q0 < q0" using q0 by simp_all
    have d0: "d \<noteq> 0" using ne by (simp add: d_def)
    have d1: "\<bar>d\<bar> < q0" unfolding d_def abs_less_iff using b1 by linarith
    have "Q1 dvd (r3 + q1 * d - z)"
      using c by (simp add: d_def mod_eq_dvd_iff algebra_simps)
    then obtain j where j: "r3 + q1 * d - z = q0 * q1 * j" by (auto elim: dvdE)
    define k where "k = q0 * j - d"
    have k0: "k \<noteq> 0"
    proof
      assume "k = 0"
      then have "d = q0 * j" by (simp add: k_def)
      then have "q0 dvd d" by simp
      with d0 d1 q0 show False using dvd_imp_le_int[of d q0] by simp
    qed
    have r3: "r3 = q1 * k + z" using j by (simp add: k_def algebra_simps)
    have "q1 \<le> \<bar>q1 * k\<bar>" using k0 q1 by (simp add: abs_mult)
    then show "q1 \<le> 2 * \<bar>r3\<bar>" using r3 z by linarith
  qed
  then show ?thesis
    unfolding accept_test by (rule measure_spmf.finite_measure_mono) simp
qed

section \<open>No simulator exists\<close>

text \<open>
  The real execution, with the dummy adversary and the attacking environment that
  outputs the sender's ciphertext, is \<open>sender_out \<theta> att_st\<close> (the statement passes
  \<open>F\<^sub>Z\<^sub>K\<^sub>A\<^sub>o\<^sub>K\<close>).  The ideal world is arbitrary: any pre-processing producing the input
  to \<open>F\<^sub>\<theta>\<close> and any post-processing of its output (this covers every simulator).
  \<open>F\<^sub>\<theta>\<close> uses the paper's mechanism \<open>M(\<theta>, x) = f(\<theta>, x) + round(t)\<close> with
  \<open>f(\<theta>, x) = \<theta> x\<close> on \<open>X = {-1, 0, 1}\<close> (inputs outside \<open>X\<close> are mapped to 0) and
  \<theta> adjacent to \<open>\<theta>'\<close> iff \<open>\<bar>\<theta> - \<theta>'\<bar> \<le> 1\<close>.
\<close>

definition f_lin :: "int \<Rightarrow> int \<Rightarrow> int list" where
  "f_lin \<theta> x = [if \<bar>x\<bar> \<le> 1 then \<theta> * x else 0]"

definition M_lin :: "int \<Rightarrow> int \<Rightarrow> int list spmf" where
  "M_lin \<theta> x = lap_mech b (f_lin \<theta> x)"

lemma M_lin_dp: "\<bar>\<theta> - \<theta>'\<bar> \<le> 1 \<Longrightarrow> dp_close (1 / b) 0 (M_lin \<theta> x) (M_lin \<theta>' x)"
proof -
  assume a: "\<bar>\<theta> - \<theta>'\<bar> \<le> 1"
  have "l1_dist (f_lin \<theta> x) (f_lin \<theta>' x) \<le> 1"
  proof (cases "\<bar>x\<bar> \<le> 1")
    case True
    have "\<bar>\<theta> * x - \<theta>' * x\<bar> = \<bar>\<theta> - \<theta>'\<bar> * \<bar>x\<bar>" by (simp add: abs_mult[symmetric] algebra_simps)
    also have "\<dots> \<le> 1 * 1" using a True by (intro mult_mono) simp_all
    finally have i: "\<bar>\<theta> * x - \<theta>' * x\<bar> \<le> 1" by simp
    have "real_of_int \<bar>\<theta> * x - \<theta>' * x\<bar> \<le> 1" using i by (simp only: of_int_le_1_iff)
    then have i2: "\<bar>real_of_int (\<theta> * x - \<theta>' * x)\<bar> \<le> 1" by (simp only: of_int_abs)
    show ?thesis using True i2 by (simp add: l1_dist_def f_lin_def)
  qed (simp add: l1_dist_def f_lin_def)
  then have le: "l1_dist (f_lin \<theta> x) (f_lin \<theta>' x) / b \<le> 1 / b" using b by (simp add: divide_right_mono)
  have len: "length (f_lin \<theta> x) = length (f_lin \<theta>' x)" by (simp add: f_lin_def)
  show ?thesis unfolding M_lin_def by (rule dp_close_mono[OF lap_mech_dp[OF b len] le order_refl])
qed

abbreviation real_att :: "int \<Rightarrow> unit \<Rightarrow> unit \<Rightarrow> (int \<times> int) spmf" where
  "real_att \<equiv> \<lambda>\<theta> _ _. sender_out \<theta> att_st"

theorem no_simulator:
  fixes adv :: "unit \<Rightarrow> unit \<Rightarrow> int \<Rightarrow> (int \<times> int \<Rightarrow> bool spmf) \<Rightarrow> real"
  assumes sp: "dphe_model.sender_private M_lin real_att
                 (\<lambda>(S :: (int \<times> 'st) spmf \<times> ('st \<Rightarrow> int list \<Rightarrow> (int \<times> int) spmf)) (_ :: unit). fst S)
                 (\<lambda>S (_ :: unit). snd S) \<epsilon> adv" and \<epsilon>: "0 \<le> \<epsilon>"
  defines "p \<equiv> prob (discrete_gaussian \<sigma>) {r. q1 \<le> 2 * \<bar>r\<bar>}"
  shows "1 - (1 + exp (2 * \<epsilon> + 1 / b)) * p
         \<le> adv () () \<theta> (test \<theta>) + exp (\<epsilon> + 1 / b) * adv () () (\<theta> + 1) (test \<theta>)"
proof -
  interpret att: dphe_model "\<lambda>\<theta> \<theta>'. \<bar>\<theta> - \<theta>'\<bar> \<le> 1" M_lin real_att
    "\<lambda>(S :: (int \<times> 'st) spmf \<times> ('st \<Rightarrow> int list \<Rightarrow> (int \<times> int) spmf)) (_ :: unit). fst S"
    "\<lambda>S (_ :: unit). snd S" .
  obtain S where S: "\<And>\<theta>. cdp_close \<epsilon> (adv () () \<theta>) (sender_out \<theta> att_st) (att.ideal_exec \<theta> S ())"
                    "\<And>\<theta>. cdp_close \<epsilon> (adv () () \<theta>) (att.ideal_exec \<theta> S ()) (sender_out \<theta> att_st)"
    using sp unfolding att.sender_private_def by blast
  have Mdp: "cdp_close (1 / b) (\<lambda>_. 0) (M_lin \<theta> x) (M_lin (\<theta> + 1) x)" for x
    using M_lin_dp[of \<theta> "\<theta> + 1" x] by (simp add: cdp_close_const_iff)
  have chain: "cdp_close (2 * \<epsilon> + 1 / b)
      (\<lambda>D. adv () () \<theta> D + exp \<epsilon> * 0 + exp (\<epsilon> + 1 / b) * adv () () (\<theta> + 1) D)
      (sender_out \<theta> att_st) (sender_out (\<theta> + 1) att_st)"
    by (rule att.real_exec_cdp_close[OF S(1) S(2) Mdp, where BM = "\<lambda>_. 0"]) simp_all
  have ne: "(\<Delta> * \<theta>) mod q0 \<noteq> (\<Delta> * (\<theta> + 1)) mod q0"
  proof
    assume "(\<Delta> * \<theta>) mod q0 = (\<Delta> * (\<theta> + 1)) mod q0"
    then have "q0 dvd (\<Delta> * \<theta> - \<Delta> * (\<theta> + 1))" by (simp only: mod_eq_dvd_iff)
    also have "\<Delta> * \<theta> - \<Delta> * (\<theta> + 1) = - \<Delta>" by (simp add: algebra_simps)
    finally have "q0 dvd \<Delta>" by (simp only: dvd_minus_iff)
    with \<Delta> show False by (simp add: zdvd_not_zless)
  qed
  have "1 - p \<le> accept (sender_out \<theta> att_st) (test \<theta>)"
    unfolding p_def by (rule accept_same)
  also have "\<dots> \<le> exp (2 * \<epsilon> + 1 / b) * accept (sender_out (\<theta> + 1) att_st) (test \<theta>)
                  + (adv () () \<theta> (test \<theta>) + exp (\<epsilon> + 1 / b) * adv () () (\<theta> + 1) (test \<theta>))"
    using chain by (simp add: cdp_close_def)
  also have "accept (sender_out (\<theta> + 1) att_st) (test \<theta>) \<le> p"
    unfolding p_def using ne by (intro accept_other) simp
  finally show ?thesis by (simp add: algebra_simps mult_left_mono)
qed

end

section \<open>Concrete parameters\<close>

text \<open>
  With \<open>\<sigma> = 16\<close> (above the bound \<open>2\<surd>2 \<eta>\<^bsub>2^-128\<^esub>(\<int>) \<approx> 15.1\<close> required by Theorem 8)
  and \<open>q\<^sub>1 = 2\<^sup>2\<^sup>0\<close>, the tail \<open>p\<close> is below \<open>10\<^sup>-\<^sup>8\<close>; hence for all \<open>\<epsilon> \<le> 5\<close> and \<open>1/b \<le> 5\<close> the
  slack of any simulator is at least \<open>1/2\<close> for one of two adjacent sender inputs:
  sender privacy fails with non-negligible slack.
\<close>

lemma concrete_tail:
  "prob (discrete_gaussian 16) {r. (2::int)^20 \<le> 2 * \<bar>r\<bar>} \<le> 1 / 10^8"
proof -
  define T :: int where "T = 2^19"
  have T: "1 \<le> T" by (simp add: T_def)
  have set: "{r. (2::int)^20 \<le> 2 * \<bar>r\<bar>} = {k. T \<le> \<bar>k\<bar>}" by (auto simp: T_def)
  define c where "c = pi * real_of_int T / 16\<^sup>2"
  define r where "r = exp (- c)"
  have c1: "1 \<le> c" using pi_gt3 by (simp add: c_def T_def)
  have r: "0 < r" "r \<le> 1/2"
  proof -
    show "0 < r" by (simp add: r_def)
    have "2 \<le> 1 + c" using c1 by simp
    also have "1 + c \<le> exp c" by (rule exp_ge_add_one_self)
    finally show "r \<le> 1/2" by (simp add: r_def exp_minus field_simps)
  qed
  have rc: "r \<le> 1 / (1 + c)"
    using exp_ge_add_one_self[of c] c1 by (simp add: r_def exp_minus field_simps)
  have c6: "6000 \<le> 1 + c" using pi_gt3 by (simp add: c_def T_def)
  have "1 / (1 + c) \<le> 1 / 6000" using c6 c1 by (intro divide_left_mono) simp_all
  then have r6: "r \<le> 1 / 6000" using rc by linarith
  have rT3: "r ^ nat T \<le> r ^ 3" by (rule power_decreasing) (use r in \<open>simp_all add: T_def\<close>)
  have r3: "r ^ 3 \<le> (1 / 6000) ^ 3" using r r6 by (intro power_mono) simp_all
  have "prob (discrete_gaussian 16) {k. T \<le> \<bar>k\<bar>} \<le> 2 * (r ^ nat T / (1 - r))"
    using gaussian_tail[of 16 T] T by (simp add: r_def c_def)
  also have "\<dots> \<le> 2 * (r ^ 3 / (1/2))"
    using r rT3 by (intro mult_left_mono frac_le) simp_all
  also have "\<dots> = 4 * r ^ 3" by simp
  also have "\<dots> \<le> 4 * (1 / 6000) ^ 3" using r3 by simp
  also have "\<dots> \<le> 1 / 10^8" by (simp add: power_divide)
  finally show ?thesis by (simp only: set)
qed

theorem paper_thm8_fails:
  fixes q0 \<Delta> :: int and \<sigma>1 \<sigma>2 b :: real and h B :: int
  assumes "ckks_n1 q0 (2^20) \<Delta> 16 \<sigma>1 \<sigma>2 b h B"
    and sp: "dphe_model.sender_private (ckks_n1.M_lin b)
               (\<lambda>\<theta> (_ :: unit) (_ :: unit). ckks_n1.sender_out q0 (2^20) \<Delta> 16 \<sigma>1 \<sigma>2 b \<theta> (ckks_n1.att_st (2^20)))
               (\<lambda>(S :: (int \<times> 'st) spmf \<times> ('st \<Rightarrow> int list \<Rightarrow> (int \<times> int) spmf)) (_ :: unit). fst S)
               (\<lambda>S (_ :: unit). snd S) \<epsilon> adv"
    and \<epsilon>: "0 \<le> \<epsilon>" "\<epsilon> \<le> 5" and b5: "1 / b \<le> 5"
  shows "1/2 \<le> adv () () \<theta> (ckks_n1.test q0 (2^20) \<Delta> \<theta>)
              + exp (\<epsilon> + 1 / b) * adv () () (\<theta> + 1) (ckks_n1.test q0 (2^20) \<Delta> \<theta>)"
proof -
  interpret ckks_n1 q0 "2^20" \<Delta> 16 \<sigma>1 \<sigma>2 b h B by (rule assms(1))
  define p where "p = prob (discrete_gaussian 16) {r. (2::int)^20 \<le> 2 * \<bar>r\<bar>}"
  have p: "p \<le> 1 / 10^8" "0 \<le> p" unfolding p_def by (rule concrete_tail, rule measure_nonneg)
  have "2 * \<epsilon> + 1 / b \<le> 15" using \<epsilon> b5 by linarith
  then have "exp (2 * \<epsilon> + 1 / b) \<le> exp 15" by (simp only: exp_le_cancel_iff)
  also have "exp (15 :: real) = exp 1 ^ 15" by (simp flip: exp_of_nat_mult)
  also have "\<dots> \<le> 3 ^ 15" using e_less_272 by (intro power_mono) simp_all
  finally have e: "exp (2 * \<epsilon> + 1 / b) \<le> 3 ^ 15" .
  have "(1 + exp (2 * \<epsilon> + 1 / b)) * p \<le> (1 + 3 ^ 15) * (1 / 10^8)"
    using e p by (intro mult_mono) simp_all
  also have "\<dots> \<le> 1/2" by simp
  finally have "1/2 \<le> 1 - (1 + exp (2 * \<epsilon> + 1 / b)) * p" by simp
  also have "\<dots> \<le> adv () () \<theta> (test \<theta>) + exp (\<epsilon> + 1 / b) * adv () () (\<theta> + 1) (test \<theta>)"
    unfolding p_def by (rule no_simulator[OF sp \<epsilon>(1)])
  finally show ?thesis .
qed

end
