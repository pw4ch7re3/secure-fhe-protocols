(*  Title:      GSW_Core.thy
    GSW-style multiplication for LWE ciphertexts, without evaluation keys.
    A ciphertext is an (n+1) x N matrix C over Z_q (N = (n+1) * l) with
    t^T C = m * t^T G + e (mod q), where t = (-s, 1) and G is the gadget matrix
    I_{n+1} (x) (1, 2, ..., 2^(l-1)). Addition adds matrices; multiplication is
    C1 * G^-1(C2) with binary decomposition G^-1. The noise grows to
    |m1| * E2 + N * E1, and the bounds are computed publicly from the circuit.
    No key material beyond the public key is used, so no circular-security
    assumption is involved.
*)

theory GSW_Core
  imports LWE_LP
begin

section \<open>Binary decomposition\<close>

lemma bits_sum:
  fixes x :: int
  assumes "0 \<le> x" "x < 2 ^ l"
  shows "(\<Sum>b<l. 2 ^ b * (x div 2 ^ b mod 2)) = x"
  using assms
proof (induction l arbitrary: x)
  case 0
  then show ?case by simp
next
  case (Suc l)
  have h: "0 \<le> x div 2" "x div 2 < 2 ^ l" using Suc.prems by simp_all
  have "(\<Sum>b<Suc l. 2 ^ b * (x div 2 ^ b mod 2))
        = x mod 2 + (\<Sum>b<l. 2 ^ Suc b * (x div 2 ^ Suc b mod 2))"
    by (subst sum.lessThan_Suc_shift) simp
  also have "(\<Sum>b<l. 2 ^ Suc b * (x div 2 ^ Suc b mod 2))
             = 2 * (\<Sum>b<l. 2 ^ b * (x div 2 div 2 ^ b mod 2))"
    by (simp add: sum_distrib_left zdiv_zmult2_eq mult.assoc)
  also have "\<dots> = 2 * (x div 2)" using Suc.IH[OF h] by simp
  finally show ?case by simp
qed

lemma bit_01: "(x :: int) div 2 ^ b mod 2 \<in> {0, 1}"
  by auto

lemma sum_blocks:
  fixes f :: "nat \<Rightarrow> 'a :: comm_monoid_add"
  shows "(\<Sum>j<K * l. f j) = (\<Sum>k<K. \<Sum>b<l. f (k * l + b))"
proof (induction K)
  case 0
  then show ?case by simp
next
  case (Suc K)
  have "(\<Sum>j<Suc K * l. f j) = (\<Sum>j<K * l. f j) + (\<Sum>j\<in>{K * l..<K * l + l}. f j)"
    by (simp add: add.commute sum.atLeastLessThan_concat[symmetric] lessThan_atLeast0
                  flip: sum.atLeastLessThan_concat)
  also have "(\<Sum>j\<in>{K * l..<K * l + l}. f j) = (\<Sum>b<l. f (K * l + b))"
    by (rule sum.reindex_bij_witness[of _ "\<lambda>j. K * l + j" "\<lambda>j. j - K * l"]) auto
  finally show ?case using Suc.IH by simp
qed

section \<open>The GSW algebra\<close>

locale gsw_core =
  fixes n l :: nat and q :: int
  assumes gq_pos: "0 < q" and q_bits: "q \<le> 2 ^ l" and l_pos: "0 < l"
begin

abbreviation nw :: nat where "nw \<equiv> Suc n * l"

definition tvec :: "vec \<Rightarrow> nat \<Rightarrow> int" where
  "tvec s i = (if i < n then - s i else 1)"

definition gad :: "mat" where
  "gad = (\<lambda>(i, j). if i = j div l then 2 ^ (j mod l) else 0)"

definition phase :: "vec \<Rightarrow> mat \<Rightarrow> nat \<Rightarrow> int" where
  "phase s C j = (\<Sum>i<Suc n. tvec s i * C (i, j))"

definition tG :: "vec \<Rightarrow> nat \<Rightarrow> int" where
  "tG s j = tvec s (j div l) * 2 ^ (j mod l)"

definition bits :: "mat \<Rightarrow> mat" where
  "bits C = (\<lambda>(k, j). (C (k div l, j) mod q) div 2 ^ (k mod l) mod 2)"

definition gadd :: "mat \<Rightarrow> mat \<Rightarrow> mat" where
  "gadd C1 C2 = (\<lambda>ij. (C1 ij + C2 ij) mod q)"

definition gmul :: "mat \<Rightarrow> mat \<Rightarrow> mat" where
  "gmul C1 C2 = (\<lambda>(i, j). (\<Sum>k<nw. C1 (i, k) * bits C2 (k, j)) mod q)"

lemma bits_01: "bits C (k, j) \<in> {0, 1}"
proof -
  have "y mod 2 = 0 \<or> y mod 2 = 1" for y :: int by presburger
  then show ?thesis by (simp add: bits_def)
qed

lemma abs_bits: "\<bar>bits C (k, j)\<bar> \<le> 1"
  using bits_01[of C k j] by auto

lemma gadget_bits:
  assumes i: "i < Suc n"
  shows "(\<Sum>k<nw. gad (i, k) * bits C (k, j)) = C (i, j) mod q"
proof -
  have "(\<Sum>k<nw. gad (i, k) * bits C (k, j))
        = (\<Sum>a<Suc n. \<Sum>b<l. gad (i, a * l + b) * bits C (a * l + b, j))"
    by (rule sum_blocks)
  also have "\<dots> = (\<Sum>a<Suc n. if a = i then (\<Sum>b<l. 2 ^ b * ((C (i, j) mod q) div 2 ^ b mod 2)) else 0)"
    using l_pos by (intro sum.cong refl) (auto simp add: gad_def bits_def intro!: sum.cong)
  also have "\<dots> = (\<Sum>b<l. 2 ^ b * ((C (i, j) mod q) div 2 ^ b mod 2))"
    using i by simp
  also have "\<dots> = C (i, j) mod q"
  proof (rule bits_sum)
    show "0 \<le> C (i, j) mod q" using gq_pos by simp
    show "C (i, j) mod q < 2 ^ l" using pos_mod_bound[OF gq_pos, of "C (i, j)"] q_bits by linarith
  qed
  finally show ?thesis .
qed

lemma phase_gad:
  assumes "j < nw"
  shows "phase s gad j = tG s j"
proof -
  have jl: "j div l < Suc n" using assms l_pos by (simp add: div_less_iff_less_mult mult.commute)
  have "phase s gad j = (\<Sum>i<Suc n. if i = j div l then tvec s i * 2 ^ (j mod l) else 0)"
    unfolding phase_def gad_def by (intro sum.cong) auto
  also have "\<dots> = tG s j" using jl by (simp add: tG_def)
  finally show ?thesis .
qed

lemma tG_bits:
  "[(\<Sum>k<nw. tG s k * bits C (k, j)) = phase s C j] (mod q)"
proof -
  have nwk: "k < nw \<Longrightarrow> tG s k = phase s gad k" for k by (simp add: phase_gad)
  have "(\<Sum>k<nw. tG s k * bits C (k, j)) = (\<Sum>k<nw. phase s gad k * bits C (k, j))"
    by (intro sum.cong) (simp_all add: nwk)
  also have "\<dots> = (\<Sum>k<nw. \<Sum>i<Suc n. tvec s i * (gad (i, k) * bits C (k, j)))"
    by (simp add: phase_def sum_distrib_right mult.assoc del: sum.lessThan_Suc)
  also have "\<dots> = (\<Sum>i<Suc n. \<Sum>k<nw. tvec s i * (gad (i, k) * bits C (k, j)))"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>i<Suc n. tvec s i * (\<Sum>k<nw. gad (i, k) * bits C (k, j)))"
    by (simp add: sum_distrib_left del: sum.lessThan_Suc)
  also have "\<dots> = (\<Sum>i<Suc n. tvec s i * (C (i, j) mod q))"
  proof (rule sum.cong[OF refl])
    fix i assume "i \<in> {..<Suc n}"
    then have "i < Suc n" by simp
    then show "tvec s i * (\<Sum>k<nw. gad (i, k) * bits C (k, j)) = tvec s i * (C (i, j) mod q)"
      by (simp only: gadget_bits)
  qed
  also have "[\<dots> = phase s C j] (mod q)"
    unfolding phase_def by (intro cong_sum cong_mult) (simp_all add: cong_mod_left)
  finally show ?thesis .
qed

lemma phase_gadd: "[phase s (gadd C1 C2) j = phase s C1 j + phase s C2 j] (mod q)"
proof -
  have "[phase s (gadd C1 C2) j = (\<Sum>i<Suc n. tvec s i * (C1 (i, j) + C2 (i, j)))] (mod q)"
    unfolding phase_def gadd_def by (intro cong_sum cong_mult) (simp_all add: cong_mod_left)
  also have "(\<Sum>i<Suc n. tvec s i * (C1 (i, j) + C2 (i, j))) = phase s C1 j + phase s C2 j"
    by (simp add: phase_def distrib_left sum.distrib)
  finally show ?thesis .
qed

lemma phase_gmul: "[phase s (gmul C1 C2) j = (\<Sum>k<nw. phase s C1 k * bits C2 (k, j))] (mod q)"
proof -
  have "[phase s (gmul C1 C2) j = (\<Sum>i<Suc n. tvec s i * (\<Sum>k<nw. C1 (i, k) * bits C2 (k, j)))] (mod q)"
    unfolding phase_def gmul_def by (intro cong_sum cong_mult) (simp_all add: cong_mod_left)
  also have "(\<Sum>i<Suc n. tvec s i * (\<Sum>k<nw. C1 (i, k) * bits C2 (k, j)))
             = (\<Sum>i<Suc n. \<Sum>k<nw. tvec s i * (C1 (i, k) * bits C2 (k, j)))"
    by (simp add: sum_distrib_left del: sum.lessThan_Suc)
  also have "\<dots> = (\<Sum>k<nw. \<Sum>i<Suc n. tvec s i * (C1 (i, k) * bits C2 (k, j)))"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>k<nw. phase s C1 k * bits C2 (k, j))"
    by (simp add: phase_def sum_distrib_right mult.assoc del: sum.lessThan_Suc)
  finally show ?thesis .
qed

subsection \<open>The noise invariant\<close>

definition ggood :: "vec \<Rightarrow> mat \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "ggood s C m E \<longleftrightarrow> (\<exists>e. (\<forall>j<nw. \<bar>e j\<bar> \<le> E \<and> [phase s C j = m * tG s j + e j] (mod q)))"

lemma ggood_E_nonneg:
  assumes "ggood s C m E" shows "0 \<le> E"
proof -
  obtain e where e: "\<forall>j<nw. \<bar>e j\<bar> \<le> E" using assms by (auto simp add: ggood_def)
  have "0 < nw" using l_pos by simp
  then have "\<bar>e 0\<bar> \<le> E" using e by blast
  then show ?thesis by linarith
qed

lemma ggood_add:
  assumes "ggood s C1 m1 E1" "ggood s C2 m2 E2"
  shows "ggood s (gadd C1 C2) (m1 + m2) (E1 + E2)"
proof -
  obtain e1 where e1: "\<forall>j<nw. \<bar>e1 j\<bar> \<le> E1 \<and> [phase s C1 j = m1 * tG s j + e1 j] (mod q)"
    using assms(1) by (auto simp add: ggood_def)
  obtain e2 where e2: "\<forall>j<nw. \<bar>e2 j\<bar> \<le> E2 \<and> [phase s C2 j = m2 * tG s j + e2 j] (mod q)"
    using assms(2) by (auto simp add: ggood_def)
  have "\<bar>e1 j + e2 j\<bar> \<le> E1 + E2 \<and> [phase s (gadd C1 C2) j = (m1 + m2) * tG s j + (e1 j + e2 j)] (mod q)"
    if j: "j < nw" for j
  proof
    have "\<bar>e1 j\<bar> \<le> E1" "\<bar>e2 j\<bar> \<le> E2" using e1 e2 j by blast+
    then show "\<bar>e1 j + e2 j\<bar> \<le> E1 + E2" using abs_triangle_ineq[of "e1 j" "e2 j"] by linarith
    have "[phase s (gadd C1 C2) j = phase s C1 j + phase s C2 j] (mod q)" by (rule phase_gadd)
    also have "[phase s C1 j + phase s C2 j = (m1 * tG s j + e1 j) + (m2 * tG s j + e2 j)] (mod q)"
    proof (rule cong_add)
      show "[phase s C1 j = m1 * tG s j + e1 j] (mod q)" using e1 j by blast
      show "[phase s C2 j = m2 * tG s j + e2 j] (mod q)" using e2 j by blast
    qed
    also have "(m1 * tG s j + e1 j) + (m2 * tG s j + e2 j) = (m1 + m2) * tG s j + (e1 j + e2 j)"
      by (simp add: algebra_simps)
    finally show "[phase s (gadd C1 C2) j = (m1 + m2) * tG s j + (e1 j + e2 j)] (mod q)" .
  qed
  then show ?thesis unfolding ggood_def by (intro exI[of _ "\<lambda>j. e1 j + e2 j"]) blast
qed

lemma ggood_mul:
  assumes g1: "ggood s C1 m1 E1" and g2: "ggood s C2 m2 E2" and mu: "\<bar>m1\<bar> \<le> U"
  shows "ggood s (gmul C1 C2) (m1 * m2) (U * E2 + int nw * E1)"
proof -
  obtain e1 where e1: "\<forall>j<nw. \<bar>e1 j\<bar> \<le> E1 \<and> [phase s C1 j = m1 * tG s j + e1 j] (mod q)"
    using g1 by (auto simp add: ggood_def)
  obtain e2 where e2: "\<forall>j<nw. \<bar>e2 j\<bar> \<le> E2 \<and> [phase s C2 j = m2 * tG s j + e2 j] (mod q)"
    using g2 by (auto simp add: ggood_def)
  have E2: "0 \<le> E2" by (rule ggood_E_nonneg[OF g2])
  define e where "e j = m1 * e2 j + (\<Sum>k<nw. e1 k * bits C2 (k, j))" for j
  have "\<bar>e j\<bar> \<le> U * E2 + int nw * E1 \<and> [phase s (gmul C1 C2) j = (m1 * m2) * tG s j + e j] (mod q)"
    if j: "j < nw" for j
  proof
    have a: "\<bar>m1 * e2 j\<bar> \<le> U * E2"
      unfolding abs_mult using mu e2 j E2 by (intro mult_mono) auto
    have "\<bar>\<Sum>k<nw. e1 k * bits C2 (k, j)\<bar> \<le> (\<Sum>k<nw. \<bar>e1 k * bits C2 (k, j)\<bar>)" by (rule sum_abs)
    also have "\<dots> \<le> (\<Sum>k<nw. E1)"
    proof (intro sum_mono)
      fix k assume "k \<in> {..<nw}"
      then have "\<bar>e1 k\<bar> \<le> E1" using e1 by simp
      moreover have "\<bar>e1 k\<bar> * \<bar>bits C2 (k, j)\<bar> \<le> \<bar>e1 k\<bar>"
        using abs_bits[of C2 k j] by (intro mult_left_le) simp_all
      ultimately show "\<bar>e1 k * bits C2 (k, j)\<bar> \<le> E1" by (simp add: abs_mult)
    qed
    finally have b: "\<bar>\<Sum>k<nw. e1 k * bits C2 (k, j)\<bar> \<le> int nw * E1" by simp
    show "\<bar>e j\<bar> \<le> U * E2 + int nw * E1"
      unfolding e_def using a b abs_triangle_ineq[of "m1 * e2 j" "\<Sum>k<nw. e1 k * bits C2 (k, j)"] by linarith
    have "[phase s (gmul C1 C2) j = (\<Sum>k<nw. phase s C1 k * bits C2 (k, j))] (mod q)" by (rule phase_gmul)
    also have "[(\<Sum>k<nw. phase s C1 k * bits C2 (k, j)) = (\<Sum>k<nw. (m1 * tG s k + e1 k) * bits C2 (k, j))] (mod q)"
      using e1 by (intro cong_sum cong_mult) auto
    also have "(\<Sum>k<nw. (m1 * tG s k + e1 k) * bits C2 (k, j))
               = m1 * (\<Sum>k<nw. tG s k * bits C2 (k, j)) + (\<Sum>k<nw. e1 k * bits C2 (k, j))"
      by (simp add: distrib_right sum.distrib sum_distrib_left mult.assoc)
    also have "[m1 * (\<Sum>k<nw. tG s k * bits C2 (k, j)) + (\<Sum>k<nw. e1 k * bits C2 (k, j))
                = m1 * phase s C2 j + (\<Sum>k<nw. e1 k * bits C2 (k, j))] (mod q)"
      by (rule cong_add[OF cong_mult[OF cong_refl tG_bits] cong_refl])
    also have "[m1 * phase s C2 j + (\<Sum>k<nw. e1 k * bits C2 (k, j))
                = m1 * (m2 * tG s j + e2 j) + (\<Sum>k<nw. e1 k * bits C2 (k, j))] (mod q)"
      using e2 j by (intro cong_add[OF cong_mult[OF cong_refl] cong_refl]) auto
    also have "m1 * (m2 * tG s j + e2 j) + (\<Sum>k<nw. e1 k * bits C2 (k, j)) = (m1 * m2) * tG s j + e j"
      by (simp add: e_def algebra_simps)
    finally show "[phase s (gmul C1 C2) j = (m1 * m2) * tG s j + e j] (mod q)" .
  qed
  then show ?thesis unfolding ggood_def by (intro exI[of _ e]) blast
qed

subsection \<open>Decryption\<close>

definition gcentered :: "int \<Rightarrow> int" where
  "gcentered x = (x + q div 2) mod q - q div 2"

lemma gcentered_cong:
  assumes "[x = y] (mod q)" "\<bar>y\<bar> < q div 2"
  shows "gcentered x = y"
proof -
  have "(x + q div 2) mod q = (y + q div 2) mod q"
    using assms(1) by (metis cong_add cong_def cong_refl)
  also have "(y + q div 2) mod q = y + q div 2"
    using assms(2) gq_pos by (intro mod_pos_pos_trivial) linarith+
  finally show ?thesis by (simp add: gcentered_def)
qed

text \<open>Decryption reads the column of the gadget entry 1 in the last row: there
  \<open>t^T G\<close> equals 1.\<close>

definition gdec :: "vec \<Rightarrow> mat \<Rightarrow> int" where
  "gdec s C = gcentered (phase s C (n * l))"

lemma tG_dec: "tG s (n * l) = 1"
  using l_pos by (simp add: tG_def tvec_def)

lemma gdec_good:
  assumes "ggood s C m E" "\<bar>m\<bar> + E < q div 2"
  shows "\<bar>gdec s C - m\<bar> \<le> E"
proof -
  obtain e where e: "\<forall>j<nw. \<bar>e j\<bar> \<le> E \<and> [phase s C j = m * tG s j + e j] (mod q)"
    using assms(1) by (auto simp add: ggood_def)
  have j: "n * l < nw" using l_pos by simp
  have ej: "\<bar>e (n * l)\<bar> \<le> E \<and> [phase s C (n * l) = m * tG s (n * l) + e (n * l)] (mod q)"
    using e j by blast
  then have c: "[phase s C (n * l) = m + e (n * l)] (mod q)" and eb: "\<bar>e (n * l)\<bar> \<le> E"
    by (simp_all add: tG_dec)
  have "\<bar>m + e (n * l)\<bar> < q div 2" using eb assms(2) by linarith
  then have "gdec s C = m + e (n * l)" unfolding gdec_def by (rule gcentered_cong[OF c])
  then show ?thesis using eb by simp
qed

section \<open>Arithmetic circuits with public noise tags\<close>

datatype acirc = AIn nat | AAdd acirc acirc | AMul acirc acirc

fun acev :: "acirc \<Rightarrow> int list \<Rightarrow> int" where
  "acev (AIn i) ms = ms ! i"
| "acev (AAdd a b) ms = acev a ms + acev b ms"
| "acev (AMul a b) ms = acev a ms * acev b ms"

fun inputs_lt :: "acirc \<Rightarrow> nat \<Rightarrow> bool" where
  "inputs_lt (AIn i) k \<longleftrightarrow> i < k"
| "inputs_lt (AAdd a b) k \<longleftrightarrow> inputs_lt a k \<and> inputs_lt b k"
| "inputs_lt (AMul a b) k \<longleftrightarrow> inputs_lt a k \<and> inputs_lt b k"

text \<open>A ciphertext carries its matrix, a public noise bound and a public plaintext bound.\<close>

datatype gsw_ct = GCt (gc_mat: mat) (gc_e: int) (gc_mu: int)

fun evalc :: "acirc \<Rightarrow> gsw_ct list \<Rightarrow> gsw_ct" where
  "evalc (AIn i) cts = cts ! i"
| "evalc (AAdd a b) cts = (let x = evalc a cts; y = evalc b cts in
     GCt (gadd (gc_mat x) (gc_mat y)) (gc_e x + gc_e y) (gc_mu x + gc_mu y))"
| "evalc (AMul a b) cts = (let x = evalc a cts; y = evalc b cts in
     GCt (gmul (gc_mat x) (gc_mat y)) (gc_mu x * gc_e y + int nw * gc_e x) (gc_mu x * gc_mu y))"

definition good_ct :: "vec \<Rightarrow> gsw_ct \<Rightarrow> int \<Rightarrow> bool" where
  "good_ct s ct m \<longleftrightarrow> \<bar>m\<bar> \<le> gc_mu ct \<and> ggood s (gc_mat ct) m (gc_e ct)"

theorem good_evalc:
  assumes "inputs_lt c (length cts)" "list_all2 (good_ct s) cts ms"
  shows "good_ct s (evalc c cts) (acev c ms)"
  using assms(1)
proof (induction c)
  case (AIn i)
  then show ?case using assms(2) by (simp add: list_all2_conv_all_nth)
next
  case (AAdd a b)
  then have ga: "good_ct s (evalc a cts) (acev a ms)" and gb: "good_ct s (evalc b cts) (acev b ms)" by simp_all
  have "\<bar>acev a ms + acev b ms\<bar> \<le> gc_mu (evalc a cts) + gc_mu (evalc b cts)"
    using ga gb abs_triangle_ineq[of "acev a ms" "acev b ms"] unfolding good_ct_def by linarith
  moreover have "ggood s (gadd (gc_mat (evalc a cts)) (gc_mat (evalc b cts))) (acev a ms + acev b ms)
                   (gc_e (evalc a cts) + gc_e (evalc b cts))"
    using ga gb unfolding good_ct_def by (intro ggood_add) simp_all
  ultimately show ?case by (simp add: good_ct_def Let_def)
next
  case (AMul a b)
  then have ga: "good_ct s (evalc a cts) (acev a ms)" and gb: "good_ct s (evalc b cts) (acev b ms)" by simp_all
  have mu: "\<bar>acev a ms * acev b ms\<bar> \<le> gc_mu (evalc a cts) * gc_mu (evalc b cts)"
    using ga gb unfolding good_ct_def abs_mult by (intro mult_mono) auto
  have "ggood s (gmul (gc_mat (evalc a cts)) (gc_mat (evalc b cts))) (acev a ms * acev b ms)
          (gc_mu (evalc a cts) * gc_e (evalc b cts) + int nw * gc_e (evalc a cts))"
    using ga gb by (intro ggood_mul) (simp_all add: good_ct_def)
  then show ?case using mu by (simp add: good_ct_def Let_def)
qed

end

end
