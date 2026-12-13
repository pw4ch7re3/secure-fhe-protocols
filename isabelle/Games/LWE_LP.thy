(* Title:      LWE_LP.thy
   Author:     secure-fhe-protocols contributors

   Decision LWE as an explicit game, and a Lindner-Peikert-style variant of the LWE
   scheme whose IND-CPA security reduces to two decision-LWE instances (no leftover hash
   lemma is needed because the encryption randomness is an LWE secret). The result is an
   end-to-end IND-CPA-D bound for the flooded scheme in terms of LWE advantages only.
*)

theory LWE_LP
  imports LWE_Instance
begin

section \<open>Decision LWE\<close>

type_synonym mat = "nat \<times> nat \<Rightarrow> int"
type_synonym vec = "nat \<Rightarrow> int"

text \<open>Uniform matrices with \<open>R\<close> rows and \<open>C\<close> columns, and uniform vectors of length \<open>R\<close>,
  over \<open>{0..<q}\<close>. Entries outside the index range are \<open>undefined\<close> (extensional functions),
  so a distinguisher cannot tell the cases apart by looking outside the range.\<close>

definition unif_mat :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> mat spmf" where
  "unif_mat q R C = spmf_of_set (PiE ({..<R} \<times> {..<C}) (\<lambda>_. {0..<q}))"

definition unif_vec :: "int \<Rightarrow> nat \<Rightarrow> vec spmf" where
  "unif_vec q R = spmf_of_set (PiE {..<R} (\<lambda>_. {0..<q}))"

definition mat_vec :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> mat \<Rightarrow> vec \<Rightarrow> vec \<Rightarrow> vec" where
  "mat_vec q R C A s e = restrict (\<lambda>i. ((\<Sum>j<C. A (i, j) * s j) + e i) mod q) {..<R}"

text \<open>\<open>R\<close> LWE samples in dimension \<open>C\<close> with secret distribution \<open>\<chi>s\<close> and error distribution
  \<open>\<chi>e\<close>, against uniform samples. The decision-LWE assumption says that \<open>lwe_adv\<close> is small
  for efficient distinguishers; it is a hypothesis, never proved.\<close>

definition lwe_real :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vec spmf \<Rightarrow> vec spmf \<Rightarrow> (mat \<times> vec) spmf" where
  "lwe_real q R C \<chi>s \<chi>e =
     bind_spmf (unif_mat q R C) (\<lambda>A. bind_spmf \<chi>s (\<lambda>s. bind_spmf \<chi>e (\<lambda>e.
       return_spmf (A, mat_vec q R C A s e))))"

definition lwe_ideal :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (mat \<times> vec) spmf" where
  "lwe_ideal q R C = bind_spmf (unif_mat q R C) (\<lambda>A. bind_spmf (unif_vec q R) (\<lambda>y. return_spmf (A, y)))"

definition lwe_adv :: "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> vec spmf \<Rightarrow> vec spmf \<Rightarrow> (mat \<times> vec \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "lwe_adv q R C \<chi>s \<chi>e \<D> =
     \<bar>spmf (bind_spmf (lwe_real q R C \<chi>s \<chi>e) \<D>) True - spmf (bind_spmf (lwe_ideal q R C) \<D>) True\<bar>"

subsection \<open>Uniform distributions under bijections\<close>

lemma map_spmf_of_set_bij:
  assumes "bij_betw f A B"
  shows "map_spmf f (spmf_of_set A) = spmf_of_set B"
  using assms by (simp add: bij_betw_def)

text \<open>A uniform \<open>(C+1) \<times> R\<close> matrix is a uniform \<open>R \<times> C\<close> matrix (transposed) together with
  a uniform vector of length \<open>R\<close> (its last row).\<close>

definition split_mat :: "nat \<Rightarrow> nat \<Rightarrow> mat \<Rightarrow> mat \<times> vec" where
  "split_mat R C Mt = (restrict (\<lambda>(i, j). Mt (j, i)) ({..<R} \<times> {..<C}), restrict (\<lambda>i. Mt (C, i)) {..<R})"

definition join_mat :: "nat \<Rightarrow> nat \<Rightarrow> mat \<times> vec \<Rightarrow> mat" where
  "join_mat R C Ab = restrict (\<lambda>(j, i). if j < C then fst Ab (i, j) else snd Ab i) ({..<Suc C} \<times> {..<R})"

lemma bij_split_mat:
  "bij_betw (split_mat R C) (PiE ({..<Suc C} \<times> {..<R}) (\<lambda>_. X))
                            (PiE ({..<R} \<times> {..<C}) (\<lambda>_. X) \<times> PiE {..<R} (\<lambda>_. X))"
proof (rule bij_betw_byWitness[where f' = "join_mat R C"])
  show "\<forall>a\<in>PiE ({..<Suc C} \<times> {..<R}) (\<lambda>_. X). join_mat R C (split_mat R C a) = a"
  proof
    fix Mt assume Mt: "Mt \<in> PiE ({..<Suc C} \<times> {..<R}) (\<lambda>_. X)"
    show "join_mat R C (split_mat R C Mt) = Mt"
    proof (rule ext)
      fix x :: "nat \<times> nat"
      obtain j i where x: "x = (j, i)" by fastforce
      show "join_mat R C (split_mat R C Mt) x = Mt x"
        using Mt by (cases "j < Suc C \<and> i < R")
          (auto simp add: x join_mat_def split_mat_def less_Suc_eq PiE_def extensional_def)
    qed
  qed
  show "\<forall>a'\<in>PiE ({..<R} \<times> {..<C}) (\<lambda>_. X) \<times> PiE {..<R} (\<lambda>_. X). split_mat R C (join_mat R C a') = a'"
  proof
    fix Ab assume Ab: "Ab \<in> PiE ({..<R} \<times> {..<C}) (\<lambda>_. X) \<times> PiE {..<R} (\<lambda>_. X)"
    obtain A b where Ab_eq: "Ab = (A, b)" by fastforce
    have "restrict (\<lambda>(i, j). join_mat R C (A, b) (j, i)) ({..<R} \<times> {..<C}) = A"
    proof (rule ext)
      fix x :: "nat \<times> nat"
      obtain i j where x: "x = (i, j)" by fastforce
      show "restrict (\<lambda>(i, j). join_mat R C (A, b) (j, i)) ({..<R} \<times> {..<C}) x = A x"
        using Ab by (auto simp add: x Ab_eq join_mat_def PiE_def extensional_def)
    qed
    moreover have "restrict (\<lambda>i. join_mat R C (A, b) (C, i)) {..<R} = b"
      using Ab by (auto simp add: Ab_eq join_mat_def PiE_def extensional_def fun_eq_iff)
    ultimately show "split_mat R C (join_mat R C Ab) = Ab"
      by (simp add: split_mat_def Ab_eq)
  qed
  show "split_mat R C ` PiE ({..<Suc C} \<times> {..<R}) (\<lambda>_. X)
        \<subseteq> PiE ({..<R} \<times> {..<C}) (\<lambda>_. X) \<times> PiE {..<R} (\<lambda>_. X)"
    by (auto simp add: split_mat_def PiE_def Pi_def)
  show "join_mat R C ` (PiE ({..<R} \<times> {..<C}) (\<lambda>_. X) \<times> PiE {..<R} (\<lambda>_. X))
        \<subseteq> PiE ({..<Suc C} \<times> {..<R}) (\<lambda>_. X)"
    by (auto simp add: join_mat_def PiE_def Pi_def less_Suc_eq)
qed

lemma split_unif_mat:
  "map_spmf (split_mat R C) (unif_mat q (Suc C) R) = pair_spmf (unif_mat q R C) (unif_vec q R)"
  by (simp add: unif_mat_def unif_vec_def map_spmf_of_set_bij[OF bij_split_mat] pair_spmf_of_set)

text \<open>Adding a fixed value modulo \<open>q\<close> to one coordinate keeps a vector uniform.\<close>

lemma shift_unif_vec:
  assumes q: "0 < q" and k: "k < R"
  shows "map_spmf (\<lambda>y. y(k := (y k + m) mod q)) (unif_vec q R) = unif_vec q R"
proof -
  define P where "P = PiE {..<R} (\<lambda>_. {0..<q::int})"
  define h where "h = (\<lambda>d (y :: vec). y(k := (y k + d) mod q))"
  have mem: "h d y \<in> P" if "y \<in> P" for d y
    unfolding P_def
  proof (rule PiE_I)
    fix i assume i: "i \<in> {..<R}"
    show "h d y i \<in> {0..<q}"
    proof (cases "i = k")
      case True
      then show ?thesis using q by (simp add: h_def)
    next
      case False
      then have "h d y i = y i" by (simp add: h_def)
      also have "y i \<in> {0..<q}" using that i unfolding P_def by (rule PiE_mem)
      finally show ?thesis .
    qed
  next
    fix i assume i: "i \<notin> {..<R}"
    then have "i \<noteq> k" using k by auto
    then have "h d y i = y i" by (simp add: h_def)
    also have "y i = undefined" using that i unfolding P_def by (rule PiE_arb)
    finally show "h d y i = undefined" .
  qed
  have inv: "h (- d) (h d y) = y" if "y \<in> P" for d y
  proof -
    have yk: "0 \<le> y k" "y k < q" using PiE_mem[OF that[unfolded P_def], of k] k by auto
    have "((y k + d) mod q + - d) mod q = (y k + d + - d) mod q" by (rule mod_add_left_eq)
    also have "\<dots> = y k mod q" by simp
    also have "\<dots> = y k" using yk by (rule mod_pos_pos_trivial)
    finally have *: "((y k + d) mod q + - d) mod q = y k" .
    have "h (- d) (h d y) = y(k := ((y k + d) mod q + - d) mod q)"
      unfolding h_def by (rule ext) simp
    also have "\<dots> = y" unfolding * by (rule fun_upd_triv)
    finally show ?thesis .
  qed
  have inv': "h m (h (- m) y) = y" if "y \<in> P" for y
    using inv[OF that, of "- m"] by (simp only: minus_minus)
  have "bij_betw (h m) P P"
  proof (rule bij_betw_byWitness[where f' = "h (- m)"])
    show "\<forall>a\<in>P. h (- m) (h m a) = a" using inv by blast
    show "\<forall>a'\<in>P. h m (h (- m) a') = a'" using inv' by blast
    show "h m ` P \<subseteq> P" using mem by blast
    show "h (- m) ` P \<subseteq> P" using mem by blast
  qed
  then have "map_spmf (h m) (spmf_of_set P) = spmf_of_set P" by (rule map_spmf_of_set_bij)
  then show ?thesis unfolding unif_vec_def P_def h_def .
qed

lemma lossless_unif_vec:
  assumes "0 < q" shows "lossless_spmf (unif_vec q R)"
proof -
  have "restrict (\<lambda>_. 0) {..<R} \<in> PiE {..<R} (\<lambda>_. {0..<q})"
    using assms by (intro PiE_I) auto
  then have "PiE {..<R} (\<lambda>_. {0..<q}) \<noteq> {}" by blast
  moreover have "finite (PiE {..<R} (\<lambda>_. {0..<q}))" by (intro finite_PiE) auto
  ultimately show ?thesis unfolding unif_vec_def by (subst lossless_spmf_of_set) blast
qed

section \<open>A Lindner-Peikert-style scheme\<close>

text \<open>Public key \<open>(A, b = A s + e)\<close> with \<open>A\<close> uniform of size \<open>mdim \<times> n\<close> and short \<open>s, e\<close>.
  Encryption of \<open>m\<close> with short \<open>r, e1, e2\<close>: \<open>u = A^T r + e1\<close>, \<open>v = b^T r + e2 + m\<close>.
  Then \<open>v - \<langle>u, s\<rangle> = m + \<langle>e, r\<rangle> + e2 - \<langle>e1, s\<rangle>\<close>.\<close>

locale lp_scheme =
  fixes n mdim :: nat
    and q Bs Be Br B1 B2 M T S :: int
    and \<chi>s \<chi>e \<chi>r \<chi>1 :: "vec spmf"
    and \<chi>2 :: "int spmf"
  assumes lp_params: "M + T * (int mdim * Br * Be + B2 + int n * B1 * Bs) < q div 2"
    and lp_T_ge: "1 \<le> T" and lp_M_nonneg: "0 \<le> M" and lp_S_nonneg: "0 \<le> S"
    and B_nonneg: "0 \<le> Bs" "0 \<le> Be" "0 \<le> Br" "0 \<le> B1" "0 \<le> B2"
    and s_bound: "\<lbrakk> s \<in> set_spmf \<chi>s; j < n \<rbrakk> \<Longrightarrow> \<bar>s j\<bar> \<le> Bs"
    and e_bound: "\<lbrakk> e \<in> set_spmf \<chi>e; i < mdim \<rbrakk> \<Longrightarrow> \<bar>e i\<bar> \<le> Be"
    and r_bound: "\<lbrakk> r \<in> set_spmf \<chi>r; i < mdim \<rbrakk> \<Longrightarrow> \<bar>r i\<bar> \<le> Br"
    and e1_bound: "\<lbrakk> e1 \<in> set_spmf \<chi>1; j < n \<rbrakk> \<Longrightarrow> \<bar>e1 j\<bar> \<le> B1"
    and e2_bound: "e2 \<in> set_spmf \<chi>2 \<Longrightarrow> \<bar>e2\<bar> \<le> B2"
    and lossless_rand: "lossless_spmf \<chi>r" "lossless_spmf \<chi>1" "lossless_spmf \<chi>2"
begin

sublocale lwe_core n q M T S "int mdim * Br * Be + B2 + int n * B1 * Bs"
  using lp_params lp_T_ge lp_M_nonneg lp_S_nonneg B_nonneg by unfold_locales simp_all

subsection \<open>Key generation and encryption\<close>

definition lp_key_gen :: "((mat \<times> vec) \<times> vec) spmf" where
  "lp_key_gen =
     bind_spmf (unif_mat q mdim n) (\<lambda>A. bind_spmf \<chi>s (\<lambda>s. bind_spmf \<chi>e (\<lambda>e.
       return_spmf ((A, mat_vec q mdim n A s e), s))))"

definition lp_rand :: "(vec \<times> vec \<times> int) spmf" where
  "lp_rand = pair_spmf \<chi>r (pair_spmf \<chi>1 \<chi>2)"

definition lp_encr :: "mat \<times> vec \<Rightarrow> int \<Rightarrow> vec \<times> vec \<times> int \<Rightarrow> lwe_ct" where
  "lp_encr pk m \<rho> = (case \<rho> of (r, e1, e2) \<Rightarrow>
     LCt (restrict (\<lambda>j. ((\<Sum>i<mdim. fst pk (i, j) * r i) + e1 j) mod q) {..<n})
         ((((\<Sum>i<mdim. snd pk i * r i) + e2) mod q + m) mod q) 1 M)"

definition lp_enc :: "mat \<times> vec \<Rightarrow> int \<Rightarrow> lwe_ct spmf" where
  "lp_enc pk m = map_spmf (lp_encr pk m) lp_rand"

lemma dot_restrict: "dot (restrict u {..<n}) s = dot u s"
  by (simp add: dot_def)

lemma lp_good_enc:
  assumes key: "(pk, s) \<in> set_spmf lp_key_gen" and m: "lwe_valid_plain m"
    and ct: "ct \<in> set_spmf (lp_enc pk m)"
  shows "lwe_good pk s ct m"
proof -
  obtain A e where s: "s \<in> set_spmf \<chi>s" and e: "e \<in> set_spmf \<chi>e"
    and pk: "pk = (A, mat_vec q mdim n A s e)"
    using key by (auto simp add: lp_key_gen_def)
  obtain r e1 e2 where r: "r \<in> set_spmf \<chi>r" and e1: "e1 \<in> set_spmf \<chi>1" and e2: "e2 \<in> set_spmf \<chi>2"
    and ct_eq: "ct = lp_encr pk m (r, e1, e2)"
    using ct by (auto simp add: lp_enc_def lp_rand_def)
  define E where "E = (\<Sum>i<mdim. e i * r i) + e2 - (\<Sum>j<n. e1 j * s j)"
  \<comment> \<open>noise bound\<close>
  have "\<bar>\<Sum>i<mdim. e i * r i\<bar> \<le> (\<Sum>i<mdim. \<bar>e i * r i\<bar>)" by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>i<mdim. Be * Br)"
    using e_bound[OF e] r_bound[OF r] B_nonneg
    by (intro sum_mono) (auto simp add: abs_mult intro: mult_mono)
  finally have b1: "\<bar>\<Sum>i<mdim. e i * r i\<bar> \<le> int mdim * Br * Be" by (simp add: mult_ac)
  have "\<bar>\<Sum>j<n. e1 j * s j\<bar> \<le> (\<Sum>j<n. \<bar>e1 j * s j\<bar>)" by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>j<n. B1 * Bs)"
    using e1_bound[OF e1] s_bound[OF s] B_nonneg
    by (intro sum_mono) (auto simp add: abs_mult intro: mult_mono)
  finally have b2: "\<bar>\<Sum>j<n. e1 j * s j\<bar> \<le> int n * B1 * Bs" by (simp add: mult_ac)
  have E_le: "\<bar>E\<bar> \<le> 1 * (int mdim * Br * Be + B2 + int n * B1 * Bs)"
    using b1 b2 e2_bound[OF e2] unfolding E_def mult_1_left by arith
  \<comment> \<open>congruence\<close>
  have "[ct_v ct - dot (ct_u ct) s
         = ((\<Sum>i<mdim. ((\<Sum>j<n. A (i, j) * s j) + e i) * r i) + e2 + m)
           - dot (\<lambda>j. (\<Sum>i<mdim. A (i, j) * r i) + e1 j) s] (mod q)"
  proof (rule cong_diff)
    have "[(\<Sum>i<mdim. mat_vec q mdim n A s e i * r i) = (\<Sum>i<mdim. ((\<Sum>j<n. A (i, j) * s j) + e i) * r i)] (mod q)"
      by (intro cong_sum cong_mult) (simp_all add: mat_vec_def cong_mod_left)
    then have "[(\<Sum>i<mdim. mat_vec q mdim n A s e i * r i) + e2 + m
                 = (\<Sum>i<mdim. ((\<Sum>j<n. A (i, j) * s j) + e i) * r i) + e2 + m] (mod q)"
      by (intro cong_add cong_refl)
    moreover have "[ct_v ct = (\<Sum>i<mdim. mat_vec q mdim n A s e i * r i) + e2 + m] (mod q)"
      unfolding ct_eq pk lp_encr_def cong_def by (simp add: mod_add_left_eq)
    ultimately show "[ct_v ct = (\<Sum>i<mdim. ((\<Sum>j<n. A (i, j) * s j) + e i) * r i) + e2 + m] (mod q)"
      by (rule cong_trans[rotated])
    show "[dot (ct_u ct) s = dot (\<lambda>j. (\<Sum>i<mdim. A (i, j) * r i) + e1 j) s] (mod q)"
      unfolding ct_eq pk lp_encr_def by (simp add: dot_restrict dot_mod_cong)
  qed
  also have "((\<Sum>i<mdim. ((\<Sum>j<n. A (i, j) * s j) + e i) * r i) + e2 + m)
             - dot (\<lambda>j. (\<Sum>i<mdim. A (i, j) * r i) + e1 j) s = m + E"
  proof -
    have "(\<Sum>j<n. (\<Sum>i<mdim. A (i, j) * r i) * s j) = (\<Sum>i<mdim. (\<Sum>j<n. A (i, j) * s j) * r i)"
      by (simp add: sum_distrib_left sum_distrib_right sum.swap[of _ "{..<n}"] mult_ac)
    then show ?thesis
      by (simp add: E_def dot_def distrib_right sum.distrib algebra_simps)
  qed
  finally have cong: "[ct_v ct - dot (ct_u ct) s = m + E] (mod q)" .
  show ?thesis
    using params m cong E_le lp_T_ge
    by (auto simp add: lwe_good_def lwe_valid_plain_def ct_eq lp_encr_def intro!: exI[of _ E])
qed

subsection \<open>The scheme is an instance of the noise-flooding framework\<close>

sublocale nf: noise_flooding lp_key_gen lp_enc lwe_dec lwe_eval lwe_ev lwe_valid_plain
  lwe_valid_circ lwe_eval_ok "uniform_noise S" lwe_small lwe_delta lwe_good
  by unfold_locales (auto intro: smudge delta_nonneg lp_good_enc good_eval good_small)

subsection \<open>Lazy and eager sampling in the single-challenge game\<close>

text \<open>A one-shot left-or-right oracle that samples the challenge from \<open>D\<close>, and one that
  computes it deterministically by \<open>F\<close>.\<close>

fun o_lazy :: "(mat \<times> vec \<Rightarrow> int \<Rightarrow> lwe_ct spmf) \<Rightarrow> (mat \<times> vec) \<times> bool \<times> bool \<Rightarrow> int \<times> int
               \<Rightarrow> (lwe_ct \<times> ((mat \<times> vec) \<times> bool \<times> bool)) spmf" where
  "o_lazy D (pk, c, used) (m0, m1) =
     (if used then return_pmf None else do {
        _ :: unit \<leftarrow> assert_spmf (lwe_valid_plain m0 \<and> lwe_valid_plain m1);
        ct \<leftarrow> D pk (if c then m0 else m1);
        return_spmf (ct, (pk, c, True)) })"

fun o_ct :: "(mat \<times> vec \<Rightarrow> int \<Rightarrow> lwe_ct) \<Rightarrow> (mat \<times> vec) \<times> bool \<times> bool \<Rightarrow> int \<times> int
             \<Rightarrow> (lwe_ct \<times> ((mat \<times> vec) \<times> bool \<times> bool)) spmf" where
  "o_ct F (pk, c, used) (m0, m1) =
     (if used then return_pmf None else do {
        _ :: unit \<leftarrow> assert_spmf (lwe_valid_plain m0 \<and> lwe_valid_plain m1);
        return_spmf (F pk (if c then m0 else m1), (pk, c, True)) })"

lemma sc_oracle_eq: "nf.sc_oracle = o_lazy lp_enc"
  by (intro ext) (auto simp add: nf.sc_oracle.simps)

lemma run_used: "run_gpv (o_ct F) gpv (pk, c, True) = run_gpv (o_lazy D) gpv (pk, c, True)"
proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. s1 = s2 \<and> snd (snd s1)"])
  fix s1 s2 :: "(mat \<times> vec) \<times> bool \<times> bool" and x :: "int \<times> int"
  assume "s1 = s2 \<and> snd (snd s1)"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = s2' \<and> snd (snd s1'))
               (o_ct F s1 x) (o_lazy D s2 x)"
    by (cases s1; cases x) auto
qed simp

lemma eager:
  assumes "lossless_spmf \<rho>d"
  shows "run_gpv (o_lazy (\<lambda>pk m. map_spmf (G pk m) \<rho>d)) gpv (pk, c, False)
         = bind_spmf \<rho>d (\<lambda>\<rho>. run_gpv (o_ct (\<lambda>pk m. G pk m \<rho>)) gpv (pk, c, False))"
    (is "?L = ?R")
proof -
  let ?D = "\<lambda>pk m. map_spmf (G pk m) \<rho>d"
  have "?R = bind_spmf \<rho>d (\<lambda>\<rho>. bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (o_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (o_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s')))"
    by (subst run_gpv_unfold) (rule refl)
  also have "\<dots> = bind_spmf (the_gpv gpv) (\<lambda>g. bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (o_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (o_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s')))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (o_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (o_lazy ?D) (k y) s'))"
  proof (rule bind_spmf_cong[OF refl])
    fix g
    show "bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (o_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (o_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s'))
          = (case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (o_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (o_lazy ?D) (k y) s'))"
    proof (cases g)
      case (Pure x)
      then show ?thesis using assms by (simp add: bind_spmf_const lossless_weight_spmfD)
    next
      case (IO out k)
      obtain m0 m1 where out: "out = (m0, m1)" by fastforce
      define P where "P = (lwe_valid_plain m0 \<and> lwe_valid_plain m1)"
      define m' where "m' = (if c then m0 else m1)"
      have "bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (o_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (o_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s'))
            = bind_spmf \<rho>d (\<lambda>\<rho>. bind_spmf (assert_spmf P)
                (\<lambda>_. run_gpv (o_lazy ?D) (k (G pk m' \<rho>)) (pk, c, True)))"
        by (simp add: IO out run_used[where D = ?D] P_def m'_def[symmetric])
      also have "\<dots> = bind_spmf (assert_spmf P)
                (\<lambda>_. bind_spmf \<rho>d (\<lambda>\<rho>. run_gpv (o_lazy ?D) (k (G pk m' \<rho>)) (pk, c, True)))"
        by (rule bind_commute_spmf)
      also have "\<dots> = (case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (o_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (o_lazy ?D) (k y) s'))"
        by (simp add: IO out P_def m'_def[symmetric] bind_map_spmf o_def)
      finally show ?thesis .
    qed
  qed
  also have "\<dots> = ?L"
    by (subst (2) run_gpv_unfold) (rule refl)
  finally show ?thesis by simp
qed

subsection \<open>IND-CPA from two decision-LWE instances\<close>

text \<open>The first reduction plays the single-challenge game with the LWE sample as public
  key. The second embeds an LWE sample of dimension \<open>mdim\<close> (secret \<open>r\<close>) with \<open>n + 1\<close>
  rows: the first \<open>n\<close> rows are \<open>A^T\<close>, the last is \<open>b\<close>; the sample answers the challenge.\<close>

definition D1 :: "(mat \<times> vec \<Rightarrow> (bool, int \<times> int, lwe_ct) gpv) \<Rightarrow> bool \<Rightarrow> mat \<times> vec \<Rightarrow> bool spmf" where
  "D1 \<B> c pk = run_gpv nf.sc_oracle (\<B> pk) (pk, c, False)"

definition ct_of :: "vec \<Rightarrow> int \<Rightarrow> lwe_ct" where
  "ct_of y m = LCt (restrict y {..<n}) ((y n + m) mod q) 1 M"

definition D2 :: "(mat \<times> vec \<Rightarrow> (bool, int \<times> int, lwe_ct) gpv) \<Rightarrow> bool \<Rightarrow> mat \<times> vec \<Rightarrow> bool spmf" where
  "D2 \<B> c My = (case My of (Mt, y) \<Rightarrow>
     run_gpv (o_ct (\<lambda>_. ct_of y)) (\<B> (split_mat mdim n Mt)) (split_mat mdim n Mt, c, False))"

definition comb_err :: "vec \<times> int \<Rightarrow> vec" where
  "comb_err ee = (\<lambda>j. if j < n then fst ee j else snd ee)"

definition \<chi>' :: "vec spmf" where
  "\<chi>' = map_spmf comb_err (pair_spmf \<chi>1 \<chi>2)"

lemma game0: "nf.sc_run \<B> c = bind_spmf (lwe_real q mdim n \<chi>s \<chi>e) (D1 \<B> c)"
  by (simp add: fhe.sc_run_def lp_key_gen_def lwe_real_def D1_def)

lemma ct_of_real:
  "ct_of (mat_vec q (Suc n) mdim Mt r (comb_err (e1, e2))) = (\<lambda>m. lp_encr (split_mat mdim n Mt) m (r, e1, e2))"
proof (rule ext)
  fix m
  have u: "restrict (mat_vec q (Suc n) mdim Mt r (comb_err (e1, e2))) {..<n}
           = restrict (\<lambda>j. ((\<Sum>i<mdim. fst (split_mat mdim n Mt) (i, j) * r i) + e1 j) mod q) {..<n}"
    by (auto simp add: fun_eq_iff mat_vec_def comb_err_def split_mat_def intro!: sum.cong)
  have v: "mat_vec q (Suc n) mdim Mt r (comb_err (e1, e2)) n
           = ((\<Sum>i<mdim. snd (split_mat mdim n Mt) i * r i) + e2) mod q"
    by (auto simp add: mat_vec_def comb_err_def split_mat_def intro!: sum.cong)
  show "ct_of (mat_vec q (Suc n) mdim Mt r (comb_err (e1, e2))) m = lp_encr (split_mat mdim n Mt) m (r, e1, e2)"
    by (simp add: ct_of_def lp_encr_def u v)
qed

lemma lossless_lp_rand: "lossless_spmf lp_rand"
  using lossless_rand by (auto simp add: lp_rand_def pair_spmf_alt_def)

lemma run_pk_fix:
  "run_gpv (o_lazy D) gpv (p0, c, u) = run_gpv (o_lazy (\<lambda>_. D p0)) gpv (p0, c, u)"
proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. s1 = s2 \<and> fst s1 = p0"])
  fix s1 s2 :: "(mat \<times> vec) \<times> bool \<times> bool" and x :: "int \<times> int"
  assume "s1 = s2 \<and> fst s1 = p0"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = s2' \<and> fst s1' = p0)
               (o_lazy D s1 x) (o_lazy (\<lambda>_. D p0) s2 x)"
    by (cases s1; cases x) (auto intro!: rel_spmf_bind_reflI)
qed simp

lemma game1:
  "bind_spmf (lwe_ideal q mdim n) (D1 \<B> c) = bind_spmf (lwe_real q (Suc n) mdim \<chi>r \<chi>') (D2 \<B> c)"
proof -
  have "bind_spmf (lwe_real q (Suc n) mdim \<chi>r \<chi>') (D2 \<B> c)
        = bind_spmf (unif_mat q (Suc n) mdim) (\<lambda>Mt. bind_spmf lp_rand (\<lambda>\<rho>.
            run_gpv (o_ct (\<lambda>_ m. lp_encr (split_mat mdim n Mt) m \<rho>)) (\<B> (split_mat mdim n Mt))
              (split_mat mdim n Mt, c, False)))"
    by (simp add: lwe_real_def \<chi>'_def lp_rand_def D2_def bind_map_spmf o_def ct_of_real pair_spmf_alt_def)
  also have "\<dots> = bind_spmf (unif_mat q (Suc n) mdim) (\<lambda>Mt.
            run_gpv (o_lazy (\<lambda>_ m. map_spmf (lp_encr (split_mat mdim n Mt) m) lp_rand))
              (\<B> (split_mat mdim n Mt)) (split_mat mdim n Mt, c, False))"
  proof (rule bind_spmf_cong[OF refl])
    fix Mt
    show "bind_spmf lp_rand (\<lambda>\<rho>. run_gpv (o_ct (\<lambda>_ m. lp_encr (split_mat mdim n Mt) m \<rho>))
              (\<B> (split_mat mdim n Mt)) (split_mat mdim n Mt, c, False))
          = run_gpv (o_lazy (\<lambda>_ m. map_spmf (lp_encr (split_mat mdim n Mt) m) lp_rand))
              (\<B> (split_mat mdim n Mt)) (split_mat mdim n Mt, c, False)"
      by (rule eager[OF lossless_lp_rand, of "\<lambda>_ m. lp_encr (split_mat mdim n Mt) m", symmetric])
  qed
  also have "\<dots> = bind_spmf (unif_mat q (Suc n) mdim) (\<lambda>Mt. D1 \<B> c (split_mat mdim n Mt))"
  proof (rule bind_spmf_cong[OF refl])
    fix Mt
    have "run_gpv (o_lazy lp_enc) (\<B> (split_mat mdim n Mt)) (split_mat mdim n Mt, c, False)
          = run_gpv (o_lazy (\<lambda>_. lp_enc (split_mat mdim n Mt))) (\<B> (split_mat mdim n Mt))
              (split_mat mdim n Mt, c, False)"
      by (rule run_pk_fix)
    then show "run_gpv (o_lazy (\<lambda>_ m. map_spmf (lp_encr (split_mat mdim n Mt) m) lp_rand))
              (\<B> (split_mat mdim n Mt)) (split_mat mdim n Mt, c, False)
          = D1 \<B> c (split_mat mdim n Mt)"
      unfolding D1_def sc_oracle_eq by (simp add: lp_enc_def[abs_def])
  qed
  also have "\<dots> = bind_spmf (map_spmf (split_mat mdim n) (unif_mat q (Suc n) mdim)) (D1 \<B> c)"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (lwe_ideal q mdim n) (D1 \<B> c)"
    by (simp add: split_unif_mat lwe_ideal_def pair_spmf_alt_def)
  finally show ?thesis by simp
qed

lemma ct_of_shift: "ct_of y m = ct_of (y(n := (y n + m) mod q)) 0"
  by (simp add: ct_of_def)

lemma game2:
  "bind_spmf (lwe_ideal q (Suc n) mdim) (D2 \<B> c) = bind_spmf (lwe_ideal q (Suc n) mdim) (D2 \<B> True)"
proof -
  have q: "0 < q" by (rule q_pos)
  let ?U = "unif_vec q (Suc n)"
  let ?D0 = "\<lambda>_ _. map_spmf (\<lambda>y. ct_of y 0) ?U"
  have step: "bind_spmf ?U (\<lambda>y. run_gpv (o_ct (\<lambda>_. ct_of y)) gpv (pk, c', False))
              = run_gpv (o_lazy ?D0) gpv (pk, c', False)" for gpv pk c'
  proof -
    have shiftm: "map_spmf (\<lambda>y. ct_of y m) ?U = map_spmf (\<lambda>y. ct_of y 0) ?U" for m
    proof -
      have "map_spmf (\<lambda>y. ct_of y m) ?U
            = map_spmf (\<lambda>y. ct_of y 0) (map_spmf (\<lambda>y. y(n := (y n + m) mod q)) ?U)"
        by (simp add: spmf.map_comp o_def ct_of_shift[of _ m])
      then show ?thesis by (simp add: shift_unif_vec[OF q])
    qed
    have D_eq: "(\<lambda>(_ :: mat \<times> vec) m. map_spmf (\<lambda>y. ct_of y m) ?U) = ?D0"
      by (intro ext) (rule shiftm)
    then have "o_lazy (\<lambda>_ m. map_spmf (\<lambda>y. ct_of y m) ?U) = o_lazy ?D0"
      by (simp only: D_eq)
    moreover have "run_gpv (o_lazy (\<lambda>_ m. map_spmf (\<lambda>y. ct_of y m) ?U)) gpv (pk, c', False)
                   = bind_spmf ?U (\<lambda>y. run_gpv (o_ct (\<lambda>_. ct_of y)) gpv (pk, c', False))"
      by (rule eager[OF lossless_unif_vec[OF q], of "\<lambda>_ m y. ct_of y m"])
    ultimately show ?thesis by simp
  qed
  have indep: "run_gpv (o_lazy ?D0) gpv (pk, c', False) = run_gpv (o_lazy ?D0) gpv (pk, True, False)" for gpv pk c'
  proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. fst s1 = fst s2 \<and> snd (snd s1) = snd (snd s2)"])
    fix s1 s2 :: "(mat \<times> vec) \<times> bool \<times> bool" and x :: "int \<times> int"
    assume "fst s1 = fst s2 \<and> snd (snd s1) = snd (snd s2)"
    then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> fst s1' = fst s2' \<and> snd (snd s1') = snd (snd s2'))
                 (o_lazy ?D0 s1 x) (o_lazy ?D0 s2 x)"
      by (cases s1; cases s2; cases x) (auto intro!: rel_spmf_bind_reflI)
  qed simp
  show ?thesis
    by (simp add: lwe_ideal_def D2_def step indep[of _ _ c])
qed

lemma abs_chain4: "\<bar>a - e\<bar> \<le> \<bar>a - b\<bar> + \<bar>b - c\<bar> + \<bar>c - d\<bar> + \<bar>d - e\<bar>" for a b c d e :: real
  by linarith

theorem lp_sc_cpa:
  "nf.sc_dist_adv \<B>
   \<le> lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
     + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False)"
proof -
  define G0 where "G0 c = spmf (bind_spmf (lwe_real q mdim n \<chi>s \<chi>e) (D1 \<B> c)) True" for c
  define G1 where "G1 c = spmf (bind_spmf (lwe_ideal q mdim n) (D1 \<B> c)) True" for c
  define H1 where "H1 c = spmf (bind_spmf (lwe_real q (Suc n) mdim \<chi>r \<chi>') (D2 \<B> c)) True" for c
  define G2 where "G2 c = spmf (bind_spmf (lwe_ideal q (Suc n) mdim) (D2 \<B> c)) True" for c
  have g1: "G1 c = H1 c" for c unfolding G1_def H1_def by (simp only: game1)
  have g2: "G2 False = G2 True" unfolding G2_def by (rule arg_cong[where f = "\<lambda>p. spmf p True", OF game2])
  have a1: "\<bar>G0 c - G1 c\<bar> = lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> c)" for c
    by (simp only: G0_def G1_def lwe_adv_def)
  have a2: "\<bar>H1 c - G2 c\<bar> = lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> c)" for c
    by (simp only: H1_def G2_def lwe_adv_def)
  have "nf.sc_dist_adv \<B> = \<bar>G0 True - G0 False\<bar>"
    unfolding nf.sc_dist_adv_def G0_def by (simp only: game0)
  also have "\<dots> \<le> \<bar>G0 True - G1 True\<bar> + \<bar>G1 True - G2 True\<bar> + \<bar>G2 True - G1 False\<bar>
                  + \<bar>G1 False - G0 False\<bar>"
    by (rule abs_chain4)
  also have "\<bar>G1 True - G2 True\<bar> = \<bar>H1 True - G2 True\<bar>" by (simp only: g1)
  also have "\<bar>G2 True - G1 False\<bar> = \<bar>H1 False - G2 False\<bar>"
    by (simp only: g1 g2 abs_minus_commute)
  also have "\<bar>G1 False - G0 False\<bar> = \<bar>G0 False - G1 False\<bar>" by (rule abs_minus_commute)
  finally show ?thesis by (simp only: a1 a2)
qed

subsection \<open>End-to-end bound for the flooded scheme\<close>

text \<open>For an IND-CPA-D adversary with at most \<open>k\<close> oracle queries against the flooded
  scheme, the advantage is at most \<open>k/2\<close> times the sum of four decision-LWE advantages of
  explicit distinguishers, plus \<open>k \<cdot> T \<cdot> E0 / (2S + 1)\<close> with
  \<open>E0 = mdim \<cdot> Br \<cdot> Be + B2 + n \<cdot> B1 \<cdot> Bs\<close>.\<close>

theorem lp_flooded_cpad:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)" and k: "0 < k"
    and lossless: "lossless_spmf (nf.lr_run (nf.reduction \<A>) False)"
  defines "\<B> \<equiv> nf.red_hyb k (nf.reduction \<A>)"
  shows "\<bar>spmf (nf.cpadD_game lwe_eval_ok nf.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
           + real k * (real_of_int (T * (int mdim * Br * Be + B2 + int n * B1 * Bs)) / real_of_int (2 * S + 1))"
proof -
  have "\<bar>spmf (nf.cpadD_game lwe_eval_ok nf.D_flood \<A>) True - 1/2\<bar>
        \<le> real k / 2 * nf.sc_dist_adv \<B> + real k * lwe_delta"
    unfolding \<B>_def by (rule nf.flooded_cpad_from_sc_cpa[OF bound k lossless])
  also have "\<dots> \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
                  + real k * lwe_delta"
    by (intro add_right_mono mult_left_mono lp_sc_cpa) simp
  finally show ?thesis by (simp add: lwe_delta_def)
qed

end

end
