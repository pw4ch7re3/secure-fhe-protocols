(*  Title:      GSW_LP.thy
    A GSW-style scheme on Lindner-Peikert keys: each ciphertext column is an LP encryption
    of 0, and the plaintext is added on the gadget matrix. Homomorphic evaluation of
    arbitrary addition/multiplication circuits, with a public noise check, and the
    noise-flooding (Gaussian) instance of the IND-CPA-D framework.
*)

theory GSW_LP
  imports GSW_Core LWE_Gauss_BC
begin

lemma set_sequence_spmfD:
  assumes "ys \<in> set_spmf (sequence_spmf Ds)"
  shows "length ys = length Ds \<and> (\<forall>j<length Ds. ys ! j \<in> set_spmf (Ds ! j))"
  using assms
proof (induction Ds arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons D Ds)
  then obtain y ys' where "ys = y # ys'" "y \<in> set_spmf D" "ys' \<in> set_spmf (sequence_spmf Ds)"
    by auto
  then show ?case using Cons.IH by (auto simp add: nth_Cons split: nat.split)
qed

locale gsw_lp = lp_scheme n mdim q Bs Be Br B1 B2 M T S \<chi>s \<chi>e \<chi>r \<chi>1 \<chi>2 + gsw_core n l q
  for n mdim :: nat and q Bs Be Br B1 B2 M T S :: int and \<chi>s \<chi>e \<chi>r \<chi>1 :: "vec spmf"
    and \<chi>2 :: "int spmf" and l :: nat +
  fixes Emax :: int and \<sigma> :: real
  assumes E0_le: "int mdim * Br * Be + B2 + int n * B1 * Bs \<le> Emax"
    and gsw_params: "M + Emax < q div 2"
    and gsw_sigma_pos: "0 < \<sigma>"
begin

abbreviation (input) lpE :: int where
  "lpE \<equiv> int mdim * Br * Be + B2 + int n * B1 * Bs"

subsection \<open>Encryption, decryption and evaluation\<close>

definition colvec :: "lwe_ct \<Rightarrow> vec" where
  "colvec ct = restrict (\<lambda>i. if i < n then ct_u ct i else ct_v ct) {..<Suc n}"

definition col_dist :: "mat \<times> vec \<Rightarrow> vec spmf" where
  "col_dist pk = map_spmf (\<lambda>\<rho>. colvec (lp_encr pk 0 \<rho>)) lp_rand"

definition gmat_of :: "vec list \<Rightarrow> int \<Rightarrow> mat" where
  "gmat_of ys m = restrict (\<lambda>(i, j). ((ys ! j) i + m * gad (i, j)) mod q) ({..<Suc n} \<times> {..<nw})"

definition gsw_enc :: "mat \<times> vec \<Rightarrow> int \<Rightarrow> gsw_ct spmf" where
  "gsw_enc pk m = map_spmf (\<lambda>ys. GCt (gmat_of ys m) lpE M) (sequence_spmf (replicate nw (col_dist pk)))"

definition gsw_dec :: "vec \<Rightarrow> gsw_ct \<Rightarrow> int" where
  "gsw_dec s ct = gdec s (gc_mat ct)"

definition gsw_eval :: "mat \<times> vec \<Rightarrow> acirc \<Rightarrow> gsw_ct list \<Rightarrow> gsw_ct spmf" where
  "gsw_eval pk c cts = return_spmf (evalc c cts)"

definition gsw_valid_plain :: "int \<Rightarrow> bool" where
  "gsw_valid_plain m \<longleftrightarrow> \<bar>m\<bar> \<le> M"

definition gsw_eval_ok :: "mat \<times> vec \<Rightarrow> acirc \<Rightarrow> gsw_ct list \<Rightarrow> bool" where
  "gsw_eval_ok pk c cts \<longleftrightarrow> gc_e (evalc c cts) \<le> Emax \<and> gc_mu (evalc c cts) + Emax < q div 2"

definition gsw_small :: "int \<Rightarrow> bool" where
  "gsw_small e \<longleftrightarrow> \<bar>e\<bar> \<le> Emax"

definition gsw_good :: "mat \<times> vec \<Rightarrow> vec \<Rightarrow> gsw_ct \<Rightarrow> int \<Rightarrow> bool" where
  "gsw_good pk s ct m \<longleftrightarrow> good_ct s ct m \<and> gc_e ct \<le> Emax \<and> gc_mu ct + Emax < q div 2"

subsection \<open>Fresh ciphertexts satisfy the invariant\<close>

lemma phase_gmat_of:
  assumes j: "j < nw"
  shows "[phase s (gmat_of ys m) j = m * tG s j + ((ys ! j) n - (\<Sum>i<n. (ys ! j) i * s i))] (mod q)"
proof -
  have "[phase s (gmat_of ys m) j = (\<Sum>i<Suc n. tvec s i * ((ys ! j) i + m * gad (i, j)))] (mod q)"
    unfolding phase_def gmat_of_def using j by (intro cong_sum cong_mult) (simp_all add: cong_mod_left)
  also have "(\<Sum>i<Suc n. tvec s i * ((ys ! j) i + m * gad (i, j)))
             = (\<Sum>i<Suc n. tvec s i * (ys ! j) i) + m * phase s gad j"
    by (simp add: phase_def distrib_left sum.distrib sum_distrib_left mult_ac del: sum.lessThan_Suc)
  also have "(\<Sum>i<Suc n. tvec s i * (ys ! j) i) = (ys ! j) n - (\<Sum>i<n. (ys ! j) i * s i)"
    by (simp add: tvec_def sum_negf mult.commute)
  also have "phase s gad j = tG s j" using j by (rule phase_gad)
  finally show ?thesis by (simp add: add.commute)
qed

lemma col_good:
  assumes key: "(pk, s) \<in> set_spmf lp_key_gen" and y: "y \<in> set_spmf (col_dist pk)"
  shows "\<exists>e. \<bar>e\<bar> \<le> lpE \<and> [y n - (\<Sum>i<n. y i * s i) = e] (mod q)"
proof -
  obtain \<rho> where \<rho>: "\<rho> \<in> set_spmf lp_rand" and y_eq: "y = colvec (lp_encr pk 0 \<rho>)"
    using y by (auto simp add: col_dist_def)
  have "lp_encr pk 0 \<rho> \<in> set_spmf (lp_enc pk 0)" using \<rho> by (simp add: lp_enc_def)
  then have "lwe_good pk s (lp_encr pk 0 \<rho>) 0"
    using key by (intro lp_good_enc) (simp_all add: lwe_valid_plain_def lp_M_nonneg)
  then obtain e where e: "\<bar>e\<bar> \<le> ct_t (lp_encr pk 0 \<rho>) * lpE"
    and c: "[ct_v (lp_encr pk 0 \<rho>) - dot (ct_u (lp_encr pk 0 \<rho>)) s = 0 + e] (mod q)"
    by (auto simp add: lwe_good_def)
  have t1: "ct_t (lp_encr pk 0 \<rho>) = 1" by (cases \<rho>) (simp add: lp_encr_def)
  have "y n - (\<Sum>i<n. y i * s i) = ct_v (lp_encr pk 0 \<rho>) - dot (ct_u (lp_encr pk 0 \<rho>)) s"
    by (simp add: y_eq colvec_def dot_def del: sum.lessThan_Suc)
  then show ?thesis using e c t1 by auto
qed

lemma gsw_good_enc:
  assumes key: "(pk, s) \<in> set_spmf lp_key_gen" and m: "gsw_valid_plain m"
    and ct: "ct \<in> set_spmf (gsw_enc pk m)"
  shows "gsw_good pk s ct m"
proof -
  obtain ys where ys: "ys \<in> set_spmf (sequence_spmf (replicate nw (col_dist pk)))"
    and ct_eq: "ct = GCt (gmat_of ys m) lpE M"
    using ct by (auto simp add: gsw_enc_def)
  have ysj: "ys ! j \<in> set_spmf (col_dist pk)" if "j < nw" for j
    using set_sequence_spmfD[OF ys] that by simp
  have "\<forall>j<nw. \<exists>e. \<bar>e\<bar> \<le> lpE \<and> [(ys ! j) n - (\<Sum>i<n. (ys ! j) i * s i) = e] (mod q)"
    using col_good[OF key ysj] by blast
  then obtain e where e: "\<And>j. j < nw \<Longrightarrow> \<bar>e j\<bar> \<le> lpE \<and> [(ys ! j) n - (\<Sum>i<n. (ys ! j) i * s i) = e j] (mod q)"
    by metis
  have "\<bar>e j\<bar> \<le> lpE \<and> [phase s (gmat_of ys m) j = m * tG s j + e j] (mod q)" if j: "j < nw" for j
  proof
    show "\<bar>e j\<bar> \<le> lpE" using e[OF j] by blast
    have "[phase s (gmat_of ys m) j = m * tG s j + ((ys ! j) n - (\<Sum>i<n. (ys ! j) i * s i))] (mod q)"
      by (rule phase_gmat_of[OF j])
    also have "[m * tG s j + ((ys ! j) n - (\<Sum>i<n. (ys ! j) i * s i)) = m * tG s j + e j] (mod q)"
      using e[OF j] by (intro cong_add cong_refl) blast
    finally show "[phase s (gmat_of ys m) j = m * tG s j + e j] (mod q)" .
  qed
  then have "ggood s (gmat_of ys m) m lpE"
    unfolding ggood_def by (intro exI[of _ e]) blast
  then show ?thesis
    using m E0_le gsw_params by (simp add: ct_eq gsw_good_def good_ct_def gsw_valid_plain_def)
qed

lemma gsw_good_eval:
  assumes c: "inputs_lt c (length cts)" and ok: "gsw_eval_ok pk c cts"
    and g: "list_all2 (gsw_good pk s) cts ms" and ct: "ct \<in> set_spmf (gsw_eval pk c cts)"
  shows "gsw_good pk s ct (acev c ms)"
proof -
  have "list_all2 (good_ct s) cts ms"
    using g by (rule list_all2_mono) (simp add: gsw_good_def)
  then have "good_ct s (evalc c cts) (acev c ms)" by (rule good_evalc[OF c])
  then show ?thesis using ok ct by (simp add: gsw_eval_def gsw_good_def gsw_eval_ok_def)
qed

lemma gsw_good_small:
  assumes "gsw_good pk s ct m"
  shows "gsw_small (gsw_dec s ct - m)"
proof -
  have g: "ggood s (gc_mat ct) m (gc_e ct)" and mu: "\<bar>m\<bar> \<le> gc_mu ct"
    and b: "gc_e ct \<le> Emax" "gc_mu ct + Emax < q div 2"
    using assms by (simp_all add: gsw_good_def good_ct_def)
  have "\<bar>m\<bar> + gc_e ct < q div 2" using mu b by linarith
  then have "\<bar>gsw_dec s ct - m\<bar> \<le> gc_e ct" unfolding gsw_dec_def by (rule gdec_good[OF g])
  then show ?thesis using b by (simp add: gsw_small_def)
qed

subsection \<open>The noise-flooding instance\<close>

definition gsw_delta :: real where
  "gsw_delta = sqrt (exp (2 * pi * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2) - 1)"

sublocale gf: noise_flooding lp_key_gen gsw_enc gsw_dec gsw_eval acev gsw_valid_plain
  inputs_lt gsw_eval_ok "discrete_gaussian \<sigma>" gsw_small gsw_delta gsw_good
proof unfold_locales
  fix e assume "gsw_small e"
  then show "sd_close gsw_delta (map_spmf (\<lambda>u. e + u) (discrete_gaussian \<sigma>)) (discrete_gaussian \<sigma>)"
    unfolding gsw_delta_def gsw_small_def by (rule gaussian_smudging_bounded[OF gsw_sigma_pos])
qed (auto simp add: gsw_delta_def intro: gsw_good_enc gsw_good_eval gsw_good_small)

end

end
