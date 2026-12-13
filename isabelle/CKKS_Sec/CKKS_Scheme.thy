(*  Title:      CKKS_Scheme.thy
    The CKKS-style public-key scheme: keys pk = (a s + e, a) with secret key -s,
    encryption (v b + e0 + m, v a + e1), approximate decryption, and evaluation of
    circuits with additions and multiplications by public plaintexts, with public noise
    tags. Instantiates noise flooding with a coefficient-wise discrete Gaussian.
*)

theory CKKS_Scheme
  imports CKKS_PKE
begin

datatype pcirc = PIn nat | PAdd pcirc pcirc | PMul "real poly" pcirc

datatype ckct = CCt (cc: ct) (ce: real) (cmu: real)

locale ckks_pke = negacyclic N for N :: nat +
  fixes q :: int
    and \<chi>s \<chi>e \<chi>v \<chi>0 \<chi>1 :: "real poly spmf"
    and Bs Be Bv B0 B1 M :: real
    and Emax :: int
    and \<sigma> :: real
  assumes ck_q_pos: "0 < q"
    and supp_s: "s \<in> set_spmf \<chi>s \<Longrightarrow> ints s \<and> degree s < N \<and> ninf s \<le> Bs"
    and supp_e: "e \<in> set_spmf \<chi>e \<Longrightarrow> ints e \<and> degree e < N \<and> ninf e \<le> Be"
    and supp_v: "v \<in> set_spmf \<chi>v \<Longrightarrow> ints v \<and> degree v < N \<and> ninf v \<le> Bv"
    and supp_0: "e0 \<in> set_spmf \<chi>0 \<Longrightarrow> ints e0 \<and> degree e0 < N \<and> ninf e0 \<le> B0"
    and supp_1: "e1 \<in> set_spmf \<chi>1 \<Longrightarrow> ints e1 \<and> degree e1 < N \<and> ninf e1 \<le> B1"
    and lossless_enc_rand: "lossless_spmf \<chi>v" "lossless_spmf \<chi>0" "lossless_spmf \<chi>1"
    and E0_le: "real N * Bv * Be + B0 + real N * B1 * Bs \<le> real_of_int Emax"
    and ck_params: "M + real_of_int Emax < real_of_int q / 2"
    and ck_sigma_pos: "0 < \<sigma>"
begin

abbreviation (input) E0 :: real where
  "E0 \<equiv> real N * Bv * Be + B0 + real N * B1 * Bs"

subsection \<open>The scheme\<close>

definition ck_key_gen :: "((real poly \<times> real poly) \<times> real poly) spmf" where
  "ck_key_gen = bind_spmf (Ur q) (\<lambda>a. bind_spmf \<chi>s (\<lambda>s. bind_spmf \<chi>e (\<lambda>e.
     return_spmf ((canon q (a * s + e), a), - s))))"

definition ck_rand :: "(real poly \<times> real poly \<times> real poly) spmf" where
  "ck_rand = pair_spmf \<chi>v (pair_spmf \<chi>0 \<chi>1)"

definition ck_encr :: "real poly \<times> real poly \<Rightarrow> real poly \<Rightarrow> real poly \<times> real poly \<times> real poly \<Rightarrow> ct" where
  "ck_encr pk m \<rho> = (case \<rho> of (v, e0, e1) \<Rightarrow>
     (canon q (v * fst pk + e0 + m), canon q (v * snd pk + e1)))"

definition ck_enc :: "real poly \<times> real poly \<Rightarrow> real poly \<Rightarrow> ckct spmf" where
  "ck_enc pk m = map_spmf (\<lambda>\<rho>. CCt (ck_encr pk m \<rho>) E0 M) ck_rand"

definition ck_dec :: "real poly \<Rightarrow> ckct \<Rightarrow> real poly" where
  "ck_dec sk ct = dec (of_int q) sk (cc ct)"

fun pev :: "pcirc \<Rightarrow> real poly list \<Rightarrow> real poly" where
  "pev (PIn i) ms = ms ! i"
| "pev (PAdd a b) ms = pev a ms + pev b ms"
| "pev (PMul p a) ms = rd (p * pev a ms)"

fun pvalid :: "pcirc \<Rightarrow> nat \<Rightarrow> bool" where
  "pvalid (PIn i) k \<longleftrightarrow> i < k"
| "pvalid (PAdd a b) k \<longleftrightarrow> pvalid a k \<and> pvalid b k"
| "pvalid (PMul p a) k \<longleftrightarrow> reduced p \<and> pvalid a k"

fun pevalc :: "pcirc \<Rightarrow> ckct list \<Rightarrow> ckct" where
  "pevalc (PIn i) cts = cts ! i"
| "pevalc (PAdd a b) cts = (let x = pevalc a cts; y = pevalc b cts in
     CCt (ct_add (cc x) (cc y)) (ce x + ce y) (cmu x + cmu y))"
| "pevalc (PMul p a) cts = (let x = pevalc a cts in
     CCt (ct_pmul p (cc x)) (norm1 p * ce x) (norm1 p * cmu x))"

definition ck_eval :: "real poly \<times> real poly \<Rightarrow> pcirc \<Rightarrow> ckct list \<Rightarrow> ckct spmf" where
  "ck_eval pk c cts = return_spmf (pevalc c cts)"

definition ck_valid :: "real poly \<Rightarrow> bool" where
  "ck_valid m \<longleftrightarrow> ints m \<and> degree m < N \<and> ninf m \<le> M"

definition ck_eval_ok :: "real poly \<times> real poly \<Rightarrow> pcirc \<Rightarrow> ckct list \<Rightarrow> bool" where
  "ck_eval_ok pk c cts \<longleftrightarrow> ce (pevalc c cts) \<le> real_of_int Emax
     \<and> cmu (pevalc c cts) + real_of_int Emax < real_of_int q / 2"

definition ck_small :: "real poly \<Rightarrow> bool" where
  "ck_small e \<longleftrightarrow> ints e \<and> degree e < N \<and> ninf e \<le> real_of_int Emax"

definition cgood0 :: "real poly \<Rightarrow> ckct \<Rightarrow> real poly \<Rightarrow> bool" where
  "cgood0 sk ct m \<longleftrightarrow> noisy (of_int q) sk (cc ct) m (ce ct) \<and> ct_ok (cc ct) \<and> ints sk
     \<and> ints m \<and> degree m < N \<and> ninf m \<le> cmu ct"

definition ck_good :: "real poly \<times> real poly \<Rightarrow> real poly \<Rightarrow> ckct \<Rightarrow> real poly \<Rightarrow> bool" where
  "ck_good pk sk ct m \<longleftrightarrow> cgood0 sk ct m \<and> ce ct \<le> real_of_int Emax
     \<and> cmu ct + real_of_int Emax < real_of_int q / 2"

subsection \<open>Evaluation keeps the invariant\<close>

lemma ninf_rd_mult_comm:
  assumes "degree p < N" "degree m < N"
  shows "ninf (rd (p * m)) \<le> norm1 p * ninf m"
  using ninf_rd_mult[OF assms(2,1)] by (simp add: mult.commute)

theorem cgood0_evalc:
  assumes "pvalid c (length cts)" "list_all2 (cgood0 sk) cts ms"
  shows "cgood0 sk (pevalc c cts) (pev c ms)"
  using assms(1)
proof (induction c)
  case (PIn i)
  then show ?case using assms(2) by (simp add: list_all2_conv_all_nth)
next
  case (PAdd a b)
  then have ga: "cgood0 sk (pevalc a cts) (pev a ms)" and gb: "cgood0 sk (pevalc b cts) (pev b ms)" by simp_all
  have "ninf (pev a ms + pev b ms) \<le> cmu (pevalc a cts) + cmu (pevalc b cts)"
    using ga gb ninf_add[of "pev a ms" "pev b ms"] unfolding cgood0_def by linarith
  then show ?case
    using ga gb unfolding cgood0_def
    by (simp add: Let_def noisy_add ct_ok_add ints_add degree_lt_add)
next
  case (PMul p a)
  then have ga: "cgood0 sk (pevalc a cts) (pev a ms)" and p: "reduced p" by simp_all
  have pd: "ints p" "degree p < N" using p by (simp_all add: reduced_def)
  have "ninf (rd (p * pev a ms)) \<le> norm1 p * ninf (pev a ms)"
    using ga pd by (intro ninf_rd_mult_comm) (simp_all add: cgood0_def)
  also have "\<dots> \<le> norm1 p * cmu (pevalc a cts)"
    using ga norm1_nonneg[of p] by (intro mult_left_mono) (simp_all add: cgood0_def)
  finally have mu: "ninf (rd (p * pev a ms)) \<le> norm1 p * cmu (pevalc a cts)" .
  show ?case
    using ga p pd mu unfolding cgood0_def
    by (simp add: Let_def noisy_pmul ct_ok_pmul ints_rd ints_mult degree_rd)
qed

lemma ck_good_eval:
  assumes c: "pvalid c (length cts)" and ok: "ck_eval_ok pk c cts"
    and g: "list_all2 (ck_good pk sk) cts ms" and ct: "ct \<in> set_spmf (ck_eval pk c cts)"
  shows "ck_good pk sk ct (pev c ms)"
proof -
  have "list_all2 (cgood0 sk) cts ms" using g by (rule list_all2_mono) (simp add: ck_good_def)
  then have "cgood0 sk (pevalc c cts) (pev c ms)" by (rule cgood0_evalc[OF c])
  then show ?thesis using ok ct by (simp add: ck_eval_def ck_good_def ck_eval_ok_def)
qed

subsection \<open>Fresh ciphertexts\<close>

lemma fresh_phase:
  assumes s: "ints s" "degree s < N" and e: "ints e" "degree e < N" and v: "ints v" "degree v < N"
    and e0: "ints e0" "degree e0 < N" and e1: "ints e1" "degree e1 < N"
    and m: "ints m" "degree m < N" and a: "ints a"
  defines "b \<equiv> canon q (a * s + e)"
  shows "pcong (of_int q) (phase (- s) (canon q (v * b + e0 + m), canon q (v * a + e1)))
                         (m + (e0 + rd (v * e) - rd (e1 * s)))"
proof -
  let ?X0 = "v * b + e0 + m" and ?X1 = "v * a + e1"
  note pcong_trans[trans]
  have ib: "ints b" by (simp add: b_def canon_def ints_pv)
  have i0: "ints ?X0" using v ib e0 m by auto
  have i1: "ints ?X1" using v a e1 by auto
  have c0: "pcong (of_int q) (canon q ?X0) (rd ?X0)" by (rule pcong_canon[OF ck_q_pos i0])
  have c1: "pcong (of_int q) (canon q ?X1 * (- s)) (rd ?X1 * (- s))"
    using pcong_mult_left[OF ints_uminus[OF s(1)] pcong_canon[OF ck_q_pos i1]] by (simp add: mult.commute)
  have "pcong (of_int q) (phase (- s) (canon q ?X0, canon q ?X1)) (rd (rd ?X0 + rd ?X1 * (- s)))"
    unfolding phase_def fst_conv snd_conv by (rule pcong_rd[OF pcong_add[OF c0 c1]])
  also have "rd (rd ?X0 + rd ?X1 * (- s)) = rd (v * b + e0 + m - (v * a + e1) * s)"
  proof -
    have "rd (rd ?X1 * (- s)) = - rd (?X1 * s)" by (simp add: rd_mult_left rd_uminus)
    then show ?thesis by (simp only: rd_add rd_diff rd_rd)
  qed
  also have "pcong (of_int q) (rd (v * b + e0 + m - (v * a + e1) * s))
                              (rd (v * rd (a * s + e) + e0 + m - (v * a + e1) * s))"
  proof (rule pcong_rd)
    have "pcong (of_int q) b (rd (a * s + e))"
      unfolding b_def by (rule pcong_canon[OF ck_q_pos]) (use a s e in auto)
    then have "pcong (of_int q) (v * b) (v * rd (a * s + e))" by (rule pcong_mult_left[OF v(1)])
    then show "pcong (of_int q) (v * b + e0 + m - (v * a + e1) * s) (v * rd (a * s + e) + e0 + m - (v * a + e1) * s)"
      by (intro pcong_diff pcong_add pcong_refl)
  qed
  also have "rd (v * rd (a * s + e) + e0 + m - (v * a + e1) * s) = m + (e0 + rd (v * e) - rd (e1 * s))"
  proof -
    have "rd (v * rd (a * s + e)) = rd (v * (a * s) + v * e)" by (simp add: rd_mult_right distrib_left)
    moreover have "rd ((v * a + e1) * s) = rd (v * (a * s)) + rd (e1 * s)"
      by (simp add: distrib_right rd_add mult.assoc)
    ultimately show ?thesis
      using e0(2) m(2) by (simp add: rd_add rd_diff rd_id algebra_simps)
  qed
  finally show ?thesis .
qed

lemma ck_good_enc:
  assumes key: "(pk, sk) \<in> set_spmf ck_key_gen" and m: "ck_valid m" and ct: "ct \<in> set_spmf (ck_enc pk m)"
  shows "ck_good pk sk ct m"
proof -
  obtain a s e where a: "a \<in> set_spmf (Ur q)" and s: "s \<in> set_spmf \<chi>s" and e: "e \<in> set_spmf \<chi>e"
    and pk: "pk = (canon q (a * s + e), a)" and sk: "sk = - s"
    using key by (auto simp add: ck_key_gen_def)
  obtain v e0 e1 where v: "v \<in> set_spmf \<chi>v" and e0: "e0 \<in> set_spmf \<chi>0" and e1: "e1 \<in> set_spmf \<chi>1"
    and ct_eq: "ct = CCt (ck_encr pk m (v, e0, e1)) E0 M"
    using ct by (auto simp add: ck_enc_def ck_rand_def)
  have ia: "ints a" using a by (auto simp add: Ur_def ints_pv)
  note S = supp_s[OF s] and Ee = supp_e[OF e] and V = supp_v[OF v] and Z0 = supp_0[OF e0] and Z1 = supp_1[OF e1]
  have mm: "ints m" "degree m < N" "ninf m \<le> M" using m by (simp_all add: ck_valid_def)
  define err where "err = e0 + rd (v * e) - rd (e1 * s)"
  have pc: "pcong (of_int q) (phase sk (cc ct)) (m + err)"
    unfolding err_def ct_eq sk using S Ee V Z0 Z1 mm ia
    by (simp add: ck_encr_def pk fresh_phase)
  have dg: "degree err < N"
    unfolding err_def using Z0 by (intro degree_lt_diff degree_lt_add degree_rd) simp_all
  have "ninf err \<le> ninf e0 + ninf (rd (v * e)) + ninf (rd (e1 * s))"
    unfolding err_def using ninf_diff ninf_add by (meson add_mono order_trans order_refl)
  also have "\<dots> \<le> B0 + real N * Bv * Be + real N * B1 * Bs"
  proof -
    have "ninf (rd (v * e)) \<le> real N * ninf v * ninf e" using V Ee by (intro ninf_rd_mult_N) simp_all
    also have "\<dots> \<le> real N * Bv * Be"
      using V Ee ninf_nonneg[of v] ninf_nonneg[of e] by (intro mult_mono) (simp_all add: mult_left_mono)
    finally have 1: "ninf (rd (v * e)) \<le> real N * Bv * Be" .
    have "ninf (rd (e1 * s)) \<le> real N * ninf e1 * ninf s" using Z1 S by (intro ninf_rd_mult_N) simp_all
    also have "\<dots> \<le> real N * B1 * Bs"
      using Z1 S ninf_nonneg[of e1] ninf_nonneg[of s] by (intro mult_mono) (simp_all add: mult_left_mono)
    finally have 2: "ninf (rd (e1 * s)) \<le> real N * B1 * Bs" .
    show ?thesis using 1 2 Z0 by linarith
  qed
  finally have nb: "ninf err \<le> E0" by linarith
  have "noisy (of_int q) sk (cc ct) m E0"
    unfolding noisy_def using pc dg nb by blast
  moreover have "ct_ok (cc ct)" by (simp add: ct_eq ck_encr_def ct_ok_def reduced_canon)
  moreover have "ints sk" using S by (simp add: sk ints_uminus)
  ultimately show ?thesis
    using mm E0_le ck_params by (simp add: ck_good_def cgood0_def ct_eq)
qed

subsection \<open>Decryption error\<close>

lemma cmod_Ints: "x \<in> \<int> \<Longrightarrow> Q \<in> \<int> \<Longrightarrow> cmod Q x \<in> \<int>"
  by (simp add: cmod_def)

lemma ints_dec: "ct_ok ct \<Longrightarrow> ints s \<Longrightarrow> ints (dec (of_int q) s ct)"
  using ints_phase[of ct s] by (simp add: dec_def ints_def cmod_Ints)

lemma degree_dec: "degree (dec (of_int q) s ct) < N"
proof -
  have "coeff (dec (of_int q) s ct) i = 0" if "N \<le> i" for i
    using that by (simp add: dec_def phase_def coeff_rd_ge)
  then show ?thesis using N_pos by (metis degree_le leD le_less_linear less_Suc_eq_le Suc_pred le_degree)
qed

lemma ck_good_small:
  assumes "ck_good pk sk ct m"
  shows "ck_small (ck_dec sk ct - m)"
proof -
  have g: "noisy (of_int q) sk (cc ct) m (ce ct)" "ct_ok (cc ct)" "ints sk" "ints m" "degree m < N"
    "ninf m \<le> cmu ct" "ce ct \<le> real_of_int Emax" "cmu ct + real_of_int Emax < real_of_int q / 2"
    using assms by (simp_all add: ck_good_def cgood0_def)
  have "ninf m + ce ct < real_of_int q / 2" using g by linarith
  then have "ninf (dec (of_int q) sk (cc ct) - m) \<le> ce ct"
    using dec_correct(2)[of "of_int q" sk "cc ct" m "ce ct"] ck_q_pos g by simp
  then show ?thesis
    using g ints_dec[OF g(2,3)] degree_dec
    by (simp add: ck_small_def ck_dec_def ints_diff degree_lt_diff)
qed

subsection \<open>The flooding instance\<close>

definition ck_beta :: real where
  "ck_beta = exp (- pi * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2) ^ N"

definition ck_delta :: real where
  "ck_delta = 2 * sqrt (1 - ck_beta\<^sup>2)"

lemma ck_beta_bounds: "0 \<le> ck_beta" "ck_beta \<le> 1"
  by (simp_all add: ck_beta_def power_le_one)

lemma ck_bc_smudge: "ck_small e \<Longrightarrow> ennreal ck_beta \<le> bc (map_spmf (\<lambda>u. e + u) (gpoly \<sigma>)) (gpoly \<sigma>)"
  unfolding ck_beta_def ck_small_def by (rule gpoly_bc[OF ck_sigma_pos]) auto

sublocale cf: noise_flooding ck_key_gen ck_enc ck_dec ck_eval pev ck_valid pvalid ck_eval_ok
  "gpoly \<sigma>" ck_small ck_delta ck_good
proof unfold_locales
  fix e assume "ck_small e"
  then show "sd_close ck_delta (map_spmf (\<lambda>u. e + u) (gpoly \<sigma>)) (gpoly \<sigma>)"
    unfolding ck_delta_def by (rule sd_close_bc[OF ck_bc_smudge ck_beta_bounds(1)])
next
  show "0 \<le> ck_delta" using ck_beta_bounds by (simp add: ck_delta_def power_le_one)
qed (auto intro: ck_good_enc ck_good_eval ck_good_small)

end

end
