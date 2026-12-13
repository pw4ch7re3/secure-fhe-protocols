(* Title:      LWE_Instance.thy
   Author:     secure-fhe-protocols contributors

   A concrete approximate scheme: Regev-style LWE public-key encryption over Z_q with
   integer plaintexts and linear homomorphic evaluation. It instantiates the
   noise-flooding locale, which yields a concrete IND-CPA-D bound.
*)

theory LWE_Instance
  imports Hybrid_CPA "HOL-Number_Theory.Cong"
begin

section \<open>An LWE-based linearly homomorphic scheme\<close>

text \<open>A ciphertext carries its LWE pair \<open>(u, v)\<close> and two public tags that depend only on
  the evaluated circuit: \<open>ct_t\<close> bounds the noise in units of a fresh ciphertext's noise,
  and \<open>ct_mu\<close> bounds the absolute value of the plaintext. The tags let the evaluator check
  publicly that a result still decrypts (the \<open>eval_ok\<close> check of the IND-CPA-D oracle).\<close>

datatype lwe_ct = LCt (ct_u: "nat \<Rightarrow> int") (ct_v: int) (ct_t: int) (ct_mu: int)

text \<open>The parts shared by the LWE-based schemes: decryption by rounding, linear
  evaluation with tags, the admissibility check and the invariant. \<open>E0\<close> bounds the noise of
  a fresh ciphertext, \<open>M\<close> the plaintexts, \<open>T\<close> the noise budget and \<open>S\<close> the flooding width.\<close>

locale lwe_core =
  fixes n :: nat
    and q M T S E0 :: int
  assumes params: "M + T * E0 < q div 2"
    and T_ge: "1 \<le> T" and M_nonneg: "0 \<le> M" and S_nonneg: "0 \<le> S" and E0_nonneg: "0 \<le> E0"
begin

definition dot :: "(nat \<Rightarrow> int) \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> int" where
  "dot u s = (\<Sum>j<n. u j * s j)"

definition centered :: "int \<Rightarrow> int" where
  "centered x = (x + q div 2) mod q - q div 2"

lemma q_pos: "0 < q"
proof -
  have "0 \<le> M + T * E0" using M_nonneg T_ge E0_nonneg by simp
  then have "0 < q div 2" using params by simp
  then show ?thesis by simp
qed

lemma centered_cong:
  assumes "[x = y] (mod q)" "\<bar>y\<bar> < q div 2"
  shows "centered x = y"
proof -
  have "(x + q div 2) mod q = (y + q div 2) mod q"
    using assms(1) by (metis cong_add cong_def cong_refl)
  also have "(y + q div 2) mod q = y + q div 2"
    using assms(2) q_pos by (intro mod_pos_pos_trivial) linarith+
  finally show ?thesis by (simp add: centered_def)
qed

subsection \<open>Decryption and evaluation\<close>

definition lwe_dec :: "(nat \<Rightarrow> int) \<Rightarrow> lwe_ct \<Rightarrow> int" where
  "lwe_dec s ct = centered (ct_v ct - dot (ct_u ct) s)"

definition lin :: "int list \<Rightarrow> lwe_ct list \<Rightarrow> lwe_ct" where
  "lin c cts = LCt (\<lambda>j. (\<Sum>i<length c. c ! i * ct_u (cts ! i) j) mod q)
                  ((\<Sum>i<length c. c ! i * ct_v (cts ! i)) mod q)
                  (\<Sum>i<length c. \<bar>c ! i\<bar> * ct_t (cts ! i))
                  (\<Sum>i<length c. \<bar>c ! i\<bar> * ct_mu (cts ! i))"

definition lwe_eval :: "'pk \<Rightarrow> int list \<Rightarrow> lwe_ct list \<Rightarrow> lwe_ct spmf" where
  "lwe_eval pk c cts = return_spmf (lin c cts)"

definition lwe_ev :: "int list \<Rightarrow> int list \<Rightarrow> int" where
  "lwe_ev c ms = (\<Sum>i<length c. c ! i * ms ! i)"

definition lwe_valid_plain :: "int \<Rightarrow> bool" where
  "lwe_valid_plain m \<longleftrightarrow> \<bar>m\<bar> \<le> M"

definition lwe_valid_circ :: "int list \<Rightarrow> nat \<Rightarrow> bool" where
  "lwe_valid_circ c k \<longleftrightarrow> length c = k"

text \<open>The public admissibility check: the noise and plaintext tags of the result stay
  within the decryption budget.\<close>

definition lwe_eval_ok :: "'pk \<Rightarrow> int list \<Rightarrow> lwe_ct list \<Rightarrow> bool" where
  "lwe_eval_ok pk c cts \<longleftrightarrow> ct_t (lin c cts) \<le> T \<and> ct_mu (lin c cts) + T * E0 < q div 2"

subsection \<open>Flooding parameters and the invariant\<close>

definition lwe_small :: "int \<Rightarrow> bool" where
  "lwe_small e \<longleftrightarrow> \<bar>e\<bar> \<le> T * E0"

definition lwe_delta :: real where
  "lwe_delta = real_of_int (T * E0) / real_of_int (2 * S + 1)"

definition lwe_good :: "'pk \<Rightarrow> (nat \<Rightarrow> int) \<Rightarrow> lwe_ct \<Rightarrow> int \<Rightarrow> bool" where
  "lwe_good pk s ct m \<longleftrightarrow>
     \<bar>m\<bar> \<le> ct_mu ct \<and> 0 \<le> ct_t ct \<and> ct_t ct \<le> T \<and> ct_mu ct + T * E0 < q div 2 \<and>
     (\<exists>e. \<bar>e\<bar> \<le> ct_t ct * E0 \<and> [ct_v ct - dot (ct_u ct) s = m + e] (mod q))"

lemma dot_mod_cong:
  "[dot (\<lambda>j. X j mod q) s = dot X s] (mod q)"
  unfolding dot_def by (intro cong_sum cong_mult) (simp_all add: cong_mod_left)

lemma good_eval:
  assumes c: "lwe_valid_circ c (length cts)" and ok: "lwe_eval_ok pk c cts"
    and g: "list_all2 (lwe_good pk s) cts ms" and ct: "ct \<in> set_spmf (lwe_eval pk c cts)"
  shows "lwe_good pk s ct (lwe_ev c ms)"
proof -
  have ct_eq: "ct = lin c cts" using ct by (simp add: lwe_eval_def)
  have len: "length cts = length c" "length ms = length c"
    using c g by (auto simp add: lwe_valid_circ_def list_all2_conv_all_nth)
  have gi: "\<And>i. i < length c \<Longrightarrow> lwe_good pk s (cts ! i) (ms ! i)"
    using g len by (simp add: list_all2_conv_all_nth)
  have "\<forall>i<length c. \<exists>e. \<bar>e\<bar> \<le> ct_t (cts ! i) * E0
                         \<and> [ct_v (cts ! i) - dot (ct_u (cts ! i)) s = ms ! i + e] (mod q)"
    using gi by (simp add: lwe_good_def)
  then obtain f where f: "\<And>i. i < length c \<Longrightarrow> \<bar>f i\<bar> \<le> ct_t (cts ! i) * E0
                         \<and> [ct_v (cts ! i) - dot (ct_u (cts ! i)) s = ms ! i + f i] (mod q)"
    by metis
  define e where "e = (\<Sum>i<length c. c ! i * f i)"
  \<comment> \<open>plaintext bound\<close>
  have "\<bar>lwe_ev c ms\<bar> \<le> (\<Sum>i<length c. \<bar>c ! i * ms ! i\<bar>)"
    unfolding lwe_ev_def by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>i<length c. \<bar>c ! i\<bar> * ct_mu (cts ! i))"
    using gi by (intro sum_mono) (auto simp add: abs_mult lwe_good_def intro: mult_left_mono)
  finally have mu: "\<bar>lwe_ev c ms\<bar> \<le> ct_mu (lin c cts)" by (simp add: lin_def)
  \<comment> \<open>noise tag\<close>
  have t0: "0 \<le> ct_t (lin c cts)"
    using gi by (auto simp add: lin_def lwe_good_def intro!: sum_nonneg)
  have "\<bar>e\<bar> \<le> (\<Sum>i<length c. \<bar>c ! i * f i\<bar>)"
    unfolding e_def by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>i<length c. \<bar>c ! i\<bar> * (ct_t (cts ! i) * E0))"
    using f by (intro sum_mono) (auto simp add: abs_mult intro: mult_left_mono)
  also have "\<dots> = ct_t (lin c cts) * E0"
    by (simp add: lin_def sum_distrib_right mult.assoc)
  finally have e_le: "\<bar>e\<bar> \<le> ct_t (lin c cts) * E0" .
  \<comment> \<open>congruence\<close>
  have "[ct_v (lin c cts) - dot (ct_u (lin c cts)) s
         = (\<Sum>i<length c. c ! i * ct_v (cts ! i))
           - dot (\<lambda>j. \<Sum>i<length c. c ! i * ct_u (cts ! i) j) s] (mod q)"
    unfolding lin_def by (intro cong_diff) (simp_all add: cong_mod_left dot_mod_cong)
  also have "(\<Sum>i<length c. c ! i * ct_v (cts ! i)) - dot (\<lambda>j. \<Sum>i<length c. c ! i * ct_u (cts ! i) j) s
             = (\<Sum>i<length c. c ! i * (ct_v (cts ! i) - dot (ct_u (cts ! i)) s))"
    by (simp add: dot_def sum_distrib_left sum_distrib_right sum.swap[of _ "{..<n}"]
                  right_diff_distrib sum_subtractf mult.assoc)
  also have "[\<dots> = (\<Sum>i<length c. c ! i * (ms ! i + f i))] (mod q)"
    using f by (intro cong_sum cong_mult) auto
  also have "(\<Sum>i<length c. c ! i * (ms ! i + f i)) = lwe_ev c ms + e"
    by (simp add: lwe_ev_def e_def distrib_left sum.distrib)
  finally have cong: "[ct_v (lin c cts) - dot (ct_u (lin c cts)) s = lwe_ev c ms + e] (mod q)" .
  show ?thesis
    using mu t0 e_le cong ok unfolding ct_eq lwe_good_def lwe_eval_ok_def by blast
qed

lemma good_small:
  assumes "lwe_good pk s ct m"
  shows "lwe_small (lwe_dec s ct - m)"
proof -
  obtain e where e: "\<bar>e\<bar> \<le> ct_t ct * E0" and cong: "[ct_v ct - dot (ct_u ct) s = m + e] (mod q)"
    using assms by (auto simp add: lwe_good_def)
  have t: "0 \<le> ct_t ct" "ct_t ct \<le> T" and mu: "\<bar>m\<bar> \<le> ct_mu ct" "ct_mu ct + T * E0 < q div 2"
    using assms by (auto simp add: lwe_good_def)
  have "ct_t ct * E0 \<le> T * E0" using t E0_nonneg by (intro mult_right_mono) auto
  then have eT: "\<bar>e\<bar> \<le> T * E0" using e by simp
  then have "\<bar>m + e\<bar> < q div 2" using mu by linarith
  then have "lwe_dec s ct = m + e"
    unfolding lwe_dec_def by (rule centered_cong[OF cong])
  then show ?thesis using eT by (simp add: lwe_small_def)
qed

lemma delta_nonneg: "0 \<le> lwe_delta"
  using T_ge E0_nonneg S_nonneg by (simp add: lwe_delta_def)

lemma smudge: "lwe_small e \<Longrightarrow> sd_close lwe_delta (map_spmf (\<lambda>u. e + u) (uniform_noise S)) (uniform_noise S)"
  unfolding lwe_delta_def lwe_small_def by (rule smudge_uniform_bounded[OF S_nonneg])

end

section \<open>Regev-style encryption with binary randomness\<close>

locale lwe_scheme =
  fixes n mdim :: nat
    and q Be M T S :: int
    and err :: "(nat \<Rightarrow> int) spmf"
  assumes lwe_params: "M + T * (int mdim * Be) < q div 2"
    and lwe_T_ge: "1 \<le> T" and Be_nonneg: "0 \<le> Be" and lwe_M_nonneg: "0 \<le> M"
    and lwe_S_nonneg: "0 \<le> S"
    and err_bound: "\<lbrakk> e \<in> set_spmf err; i < mdim \<rbrakk> \<Longrightarrow> \<bar>e i\<bar> \<le> Be"
begin

sublocale lwe_core n q M T S "int mdim * Be"
  using lwe_params lwe_T_ge Be_nonneg lwe_M_nonneg lwe_S_nonneg by unfold_locales simp_all

subsection \<open>Key generation and encryption\<close>

definition lwe_key_gen :: "(((nat \<Rightarrow> nat \<Rightarrow> int) \<times> (nat \<Rightarrow> int)) \<times> (nat \<Rightarrow> int)) spmf" where
  "lwe_key_gen = do {
     A \<leftarrow> spmf_of_set (PiE {..<mdim} (\<lambda>_. PiE {..<n} (\<lambda>_. {0..<q})));
     s \<leftarrow> spmf_of_set (PiE {..<n} (\<lambda>_. {0..<q}));
     e \<leftarrow> err;
     return_spmf ((A, \<lambda>i. ((\<Sum>j<n. A i j * s j) + e i) mod q), s) }"

definition bits :: "(nat \<Rightarrow> int) set" where
  "bits = PiE {..<mdim} (\<lambda>_. {0, 1})"

definition lwe_enc :: "(nat \<Rightarrow> nat \<Rightarrow> int) \<times> (nat \<Rightarrow> int) \<Rightarrow> int \<Rightarrow> lwe_ct spmf" where
  "lwe_enc pk m = map_spmf (\<lambda>r. LCt (\<lambda>j. (\<Sum>i<mdim. r i * fst pk i j) mod q)
                                     (((\<Sum>i<mdim. r i * snd pk i) + m) mod q) 1 M)
                     (spmf_of_set bits)"

lemma key_gen_support:
  assumes "(pk, s) \<in> set_spmf lwe_key_gen"
  obtains e where "\<And>i. i < mdim \<Longrightarrow> \<bar>e i\<bar> \<le> Be"
    and "snd pk = (\<lambda>i. ((\<Sum>j<n. fst pk i j * s j) + e i) mod q)"
proof -
  from assms obtain A e where "e \<in> set_spmf err"
    and "pk = (A, \<lambda>i. ((\<Sum>j<n. A i j * s j) + e i) mod q)"
    by (auto simp add: lwe_key_gen_def)
  then show ?thesis by (intro that[of e]) (auto simp add: err_bound)
qed

lemma good_enc:
  assumes key: "(pk, s) \<in> set_spmf lwe_key_gen" and m: "lwe_valid_plain m"
    and ct: "ct \<in> set_spmf (lwe_enc pk m)"
  shows "lwe_good pk s ct m"
proof -
  obtain e where e: "\<And>i. i < mdim \<Longrightarrow> \<bar>e i\<bar> \<le> Be"
    and b: "snd pk = (\<lambda>i. ((\<Sum>j<n. fst pk i j * s j) + e i) mod q)"
    using key_gen_support[OF key] by blast
  obtain r where r: "r \<in> bits"
    and ct_eq: "ct = LCt (\<lambda>j. (\<Sum>i<mdim. r i * fst pk i j) mod q)
                          (((\<Sum>i<mdim. r i * snd pk i) + m) mod q) 1 M"
  proof -
    have "finite bits" by (simp add: bits_def finite_PiE)
    with ct show ?thesis using that by (auto simp add: lwe_enc_def)
  qed
  define A where "A = fst pk"
  have r01: "\<And>i. i < mdim \<Longrightarrow> r i \<in> {0, 1}"
    using r by (auto simp add: bits_def PiE_def Pi_def)
  define err_sum where "err_sum = (\<Sum>i<mdim. r i * e i)"
  have "\<bar>err_sum\<bar> \<le> (\<Sum>i<mdim. \<bar>r i * e i\<bar>)"
    unfolding err_sum_def by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>i<mdim. Be)"
  proof (rule sum_mono)
    fix i assume "i \<in> {..<mdim}"
    then have "i < mdim" by simp
    then show "\<bar>r i * e i\<bar> \<le> Be" using r01[of i] e[of i] by auto
  qed
  finally have err_le: "\<bar>err_sum\<bar> \<le> 1 * (int mdim * Be)" by simp
  have "[ct_v ct - dot (ct_u ct) s
         = ((\<Sum>i<mdim. r i * ((\<Sum>j<n. A i j * s j) + e i)) + m) - dot (\<lambda>j. \<Sum>i<mdim. r i * A i j) s] (mod q)"
  proof -
    have "[ct_v ct = (\<Sum>i<mdim. r i * ((\<Sum>j<n. A i j * s j) + e i)) + m] (mod q)"
      unfolding ct_eq b A_def by (simp add: cong_mod_left) (intro cong_add cong_sum cong_mult; simp add: cong_mod_left)
    moreover have "[dot (ct_u ct) s = dot (\<lambda>j. \<Sum>i<mdim. r i * A i j) s] (mod q)"
      unfolding ct_eq A_def by (simp add: dot_mod_cong)
    ultimately show ?thesis by (rule cong_diff)
  qed
  also have "((\<Sum>i<mdim. r i * ((\<Sum>j<n. A i j * s j) + e i)) + m) - dot (\<lambda>j. \<Sum>i<mdim. r i * A i j) s
             = m + err_sum"
  proof -
    have "dot (\<lambda>j. \<Sum>i<mdim. r i * A i j) s = (\<Sum>i<mdim. r i * (\<Sum>j<n. A i j * s j))"
      unfolding dot_def by (simp add: sum_distrib_left sum_distrib_right sum.swap[of _ "{..<n}"] mult.assoc)
    then show ?thesis
      by (simp add: err_sum_def distrib_left sum.distrib)
  qed
  finally have cong: "[ct_v ct - dot (ct_u ct) s = m + err_sum] (mod q)" .
  show ?thesis
    using params m cong err_le T_ge
    by (auto simp add: lwe_good_def lwe_valid_plain_def ct_eq intro!: exI[of _ err_sum])
qed

subsection \<open>The scheme is an instance of the noise-flooding framework\<close>

sublocale nf: noise_flooding lwe_key_gen lwe_enc lwe_dec lwe_eval lwe_ev lwe_valid_plain
  lwe_valid_circ lwe_eval_ok "uniform_noise S" lwe_small lwe_delta lwe_good
  by unfold_locales (auto intro: smudge delta_nonneg good_enc good_eval good_small)

text \<open>Concrete IND-CPA-D bound for the scheme with uniform flooding \<open>U[-S, S]\<close>: an
  adversary making at most \<open>k\<close> oracle queries has advantage at most \<open>k/2\<close> times the
  single-challenge IND-CPA distinguishing advantage of the reduction, plus
  \<open>k \<cdot> T \<cdot> mdim \<cdot> Be / (2S + 1)\<close>.\<close>

theorem lwe_flooded_cpad:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)" and k: "0 < k"
    and lossless: "lossless_spmf (nf.lr_run (nf.reduction \<A>) False)"
  shows "\<bar>spmf (nf.cpadD_game lwe_eval_ok nf.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * nf.sc_dist_adv (nf.red_hyb k (nf.reduction \<A>))
           + real k * (real_of_int (T * int mdim * Be) / real_of_int (2 * S + 1))"
  using nf.flooded_cpad_from_sc_cpa[OF bound k lossless]
  by (simp add: lwe_delta_def mult.assoc)

end

end
