(*  Title:      CKKS_Ring.thy
    The ring R = Z[X]/(X^N + 1) for the CKKS error analysis, with real coefficients so that
    rescaling and rounding residues live in the same type:
    * rd p, the representative of degree < N (negacyclic reduction), and its algebra;
    * the infinity norm ninf and the 1-norm norm1 on representatives, with
      ninf (rd (a * b)) <= ninf a * norm1 b <= N * ninf a * ninf b;
    * centred reduction modulo Q and the congruence pcong Q (difference is Q times a
      polynomial with integer coefficients).
*)

theory CKKS_Ring
  imports "HOL-Computational_Algebra.Polynomial"
begin

section \<open>Centred reduction modulo a real modulus\<close>

definition cmod :: "real \<Rightarrow> real \<Rightarrow> real" where
  "cmod Q x = x - Q * of_int (round (x / Q))"

lemma cmod_abs_le:
  assumes "0 < Q" shows "\<bar>cmod Q x\<bar> \<le> Q / 2"
proof -
  have "cmod Q x = Q * (x / Q - of_int (round (x / Q)))"
    using assms by (simp add: cmod_def algebra_simps)
  moreover have "\<bar>x / Q - of_int (round (x / Q))\<bar> \<le> 1/2"
    using of_int_round_abs_le[of "x / Q"] by (simp add: abs_minus_commute)
  ultimately show ?thesis
    using assms by (simp add: abs_mult)
qed

lemma round_add_of_int: "round (x + of_int k) = round x + k"
proof -
  have "x + of_int k + 1/2 = (x + 1/2) + of_int k" by simp
  then show ?thesis unfolding round_def by (simp only: floor_add_int[symmetric])
qed

lemma cmod_eq:
  assumes Q: "0 < Q" and xy: "x - y = of_int k * Q" and y: "\<bar>y\<bar> < Q / 2"
  shows "cmod Q x = y"
proof -
  have x: "x / Q = y / Q + of_int k" using xy Q by (simp add: field_simps)
  have "round (y / Q) = 0"
    using y Q by (intro round_unique') (simp add: abs_divide field_simps)
  then have "round (x / Q) = k" by (simp add: x round_add_of_int)
  then show ?thesis using xy by (simp add: cmod_def algebra_simps)
qed

lemma cmod_small: "0 < Q \<Longrightarrow> \<bar>x\<bar> < Q / 2 \<Longrightarrow> cmod Q x = x"
  by (rule cmod_eq[where k = 0]) simp_all

lemma cmod_0 [simp]: "cmod Q 0 = 0"
  by (simp add: cmod_def)

section \<open>Integer polynomials and congruence modulo \<open>Q\<close>\<close>

definition ints :: "real poly \<Rightarrow> bool" where
  "ints p \<longleftrightarrow> (\<forall>i. coeff p i \<in> \<int>)"

lemma ints_0 [simp]: "ints 0" and ints_1 [simp]: "ints 1"
  by (auto simp add: ints_def coeff_1)

lemma ints_add [intro]: "ints p \<Longrightarrow> ints q \<Longrightarrow> ints (p + q)"
  and ints_diff [intro]: "ints p \<Longrightarrow> ints q \<Longrightarrow> ints (p - q)"
  and ints_uminus [intro]: "ints p \<Longrightarrow> ints (- p)"
  by (auto simp add: ints_def)

lemma ints_smult [intro]: "c \<in> \<int> \<Longrightarrow> ints p \<Longrightarrow> ints (smult c p)"
  by (auto simp add: ints_def)

lemma ints_monom [intro]: "c \<in> \<int> \<Longrightarrow> ints (monom c n)"
  by (auto simp add: ints_def coeff_monom)

lemma ints_mult [intro]: "ints p \<Longrightarrow> ints q \<Longrightarrow> ints (p * q)"
  by (auto simp add: ints_def coeff_mult intro!: Ints_sum)

lemma ints_sum [intro]: "(\<And>i. i \<in> A \<Longrightarrow> ints (f i)) \<Longrightarrow> ints (\<Sum>i\<in>A. f i)"
  by (induction A rule: infinite_finite_induct) auto

definition pcong :: "real \<Rightarrow> real poly \<Rightarrow> real poly \<Rightarrow> bool" where
  "pcong Q p q \<longleftrightarrow> (\<exists>k. ints k \<and> p - q = smult Q k)"

lemma pcong_refl [simp, intro]: "pcong Q p p"
  by (auto simp add: pcong_def intro: exI[of _ 0])

lemma pcong_sym: "pcong Q p q \<Longrightarrow> pcong Q q p"
  unfolding pcong_def by (metis ints_uminus minus_diff_eq smult_minus_right)

lemma pcong_trans: "pcong Q p q \<Longrightarrow> pcong Q q r \<Longrightarrow> pcong Q p r"
  unfolding pcong_def
proof (elim exE conjE)
  fix k l assume "ints k" "p - q = smult Q k" "ints l" "q - r = smult Q l"
  then show "\<exists>k. ints k \<and> p - r = smult Q k"
    by (intro exI[of _ "k + l"]) (auto simp add: smult_add_right algebra_simps)
qed

lemma pcong_add: "pcong Q p q \<Longrightarrow> pcong Q p' q' \<Longrightarrow> pcong Q (p + p') (q + q')"
  unfolding pcong_def
proof (elim exE conjE)
  fix k l assume "ints k" "p - q = smult Q k" "ints l" "p' - q' = smult Q l"
  then show "\<exists>k. ints k \<and> p + p' - (q + q') = smult Q k"
    by (intro exI[of _ "k + l"]) (auto simp add: smult_add_right algebra_simps)
qed

lemma pcong_uminus: "pcong Q p q \<Longrightarrow> pcong Q (- p) (- q)"
  unfolding pcong_def by (metis ints_uminus minus_diff_minus smult_minus_right)

lemma pcong_diff: "pcong Q p q \<Longrightarrow> pcong Q p' q' \<Longrightarrow> pcong Q (p - p') (q - q')"
  using pcong_add[OF _ pcong_uminus, of Q p q p' q'] by simp

lemma pcong_mult_left: "ints a \<Longrightarrow> pcong Q p q \<Longrightarrow> pcong Q (a * p) (a * q)"
  unfolding pcong_def
proof (elim exE conjE)
  fix k assume "ints a" "ints k" "p - q = smult Q k"
  then show "\<exists>k. ints k \<and> a * p - a * q = smult Q k"
    by (intro exI[of _ "a * k"]) (auto simp add: right_diff_distrib[symmetric] mult_smult_right)
qed

lemma pcong_mult:
  assumes "pcong Q p q" "pcong Q p' q'" "ints q" "ints p'"
  shows "pcong Q (p * p') (q * q')"
proof -
  have "pcong Q (p' * p) (p' * q)" by (rule pcong_mult_left[OF assms(4,1)])
  moreover have "pcong Q (q * p') (q * q')" by (rule pcong_mult_left[OF assms(3,2)])
  ultimately show ?thesis by (auto simp add: mult.commute intro: pcong_trans)
qed

lemma pcong_smult_int: "c \<in> \<int> \<Longrightarrow> pcong Q p q \<Longrightarrow> pcong Q (smult c p) (smult c q)"
  using pcong_mult_left[of "[:c:]"] by (simp add: ints_def coeff_pCons split: nat.split)

lemma pcong_ints: "Q \<in> \<int> \<Longrightarrow> pcong Q p q \<Longrightarrow> ints p \<Longrightarrow> ints q"
  unfolding pcong_def
proof (elim exE conjE)
  fix k assume "Q \<in> \<int>" "ints p" "ints k" "p - q = smult Q k"
  then have "q = p - smult Q k" by simp
  then show "ints q" using \<open>Q \<in> \<int>\<close> \<open>ints p\<close> \<open>ints k\<close> by auto
qed

text \<open>Congruence modulo \<open>Q\<close> implies congruence modulo any divisor \<open>Q'\<close> of \<open>Q\<close>.\<close>

lemma pcong_divisor:
  assumes "pcong Q p q" "Q = Q' * d" "d \<in> \<int>"
  shows "pcong Q' p q"
proof -
  obtain k where k: "ints k" "p - q = smult Q k" using assms(1) by (auto simp add: pcong_def)
  have "p - q = smult Q' (smult d k)" using k(2) assms(2) by simp
  moreover have "ints (smult d k)" using k(1) assms(3) by auto
  ultimately show ?thesis by (auto simp add: pcong_def)
qed

section \<open>Coefficient-wise centred reduction and rounding\<close>

definition pcmod :: "real \<Rightarrow> real poly \<Rightarrow> real poly" where
  "pcmod Q p = map_poly (cmod Q) p"

lemma coeff_pcmod [simp]: "coeff (pcmod Q p) i = cmod Q (coeff p i)"
  by (simp add: pcmod_def coeff_map_poly)

definition pround :: "real poly \<Rightarrow> real poly" where
  "pround p = map_poly (\<lambda>x. of_int (round x)) p"

lemma coeff_pround [simp]: "coeff (pround p) i = of_int (round (coeff p i))"
  by (simp add: pround_def coeff_map_poly)

lemma ints_pround [simp, intro]: "ints (pround p)"
  by (simp add: ints_def)

lemma pcong_pcmod:
  assumes "0 < Q" shows "pcong Q (pcmod Q p) p"
  unfolding pcong_def
proof (intro exI conjI)
  show "ints (- pround (smult (1 / Q) p))" by auto
  show "pcmod Q p - p = smult Q (- pround (smult (1 / Q) p))"
    by (rule poly_eqI) (simp add: cmod_def algebra_simps)
qed

lemma pcmod_eq:
  assumes "0 < Q" "pcong Q p q" "\<And>i. \<bar>coeff q i\<bar> < Q / 2"
  shows "pcmod Q p = q"
proof (rule poly_eqI)
  fix i
  obtain k where k: "ints k" "p - q = smult Q k" using assms(2) by (auto simp add: pcong_def)
  obtain z where z: "coeff k i = of_int z" using k(1) by (auto simp add: ints_def elim: Ints_cases)
  have "coeff p i - coeff q i = of_int z * Q"
    using arg_cong[OF k(2), of "\<lambda>p. coeff p i"] z by simp
  then show "coeff (pcmod Q p) i = coeff q i"
    by (simp add: cmod_eq[OF assms(1) _ assms(3)])
qed

section \<open>The negacyclic ring\<close>

locale negacyclic =
  fixes N :: nat
  assumes N_pos: "0 < N"
begin

definition xn1 :: "real poly" where "xn1 = monom 1 N + 1"

lemma degree_xn1: "degree xn1 = N"
  using N_pos by (simp add: xn1_def degree_add_eq_left degree_monom_eq)

lemma xn1_dvd_pow: "xn1 dvd (monom 1 (N * k) - monom ((-1) ^ k) 0)"
proof (induction k)
  case 0 then show ?case by (simp add: monom_0 one_pCons)
next
  case (Suc k)
  have "monom 1 (N * Suc k) - monom ((-1) ^ Suc k) 0
        = monom 1 N * (monom 1 (N * k) - monom ((-1) ^ k) 0) + monom ((-1) ^ k) 0 * xn1"
    by (simp add: xn1_def mult_monom algebra_simps minus_monom add_monom)
  then show ?case using Suc.IH by simp
qed

lemma monom_reduce: "xn1 dvd (monom c i - monom (c * (-1) ^ (i div N)) (i mod N))"
proof -
  have "monom c i - monom (c * (-1) ^ (i div N)) (i mod N)
        = monom c (i mod N) * (monom 1 (N * (i div N)) - monom ((-1) ^ (i div N)) 0)"
    by (simp add: right_diff_distrib mult_monom mod_mult_div_eq)
  then show ?thesis using xn1_dvd_pow by simp
qed

definition rd :: "real poly \<Rightarrow> real poly" where
  "rd p = (\<Sum>i\<le>degree p. monom (coeff p i * (-1) ^ (i div N)) (i mod N))"

lemma rd_dvd: "xn1 dvd (p - rd p)"
proof -
  have "p - rd p = (\<Sum>i\<le>degree p. monom (coeff p i) i - monom (coeff p i * (-1) ^ (i div N)) (i mod N))"
    by (simp add: rd_def sum_subtractf poly_as_sum_of_monoms)
  then show ?thesis by (simp add: dvd_sum monom_reduce)
qed

lemma coeff_rd_ge: "N \<le> k \<Longrightarrow> coeff (rd p) k = 0"
  by (auto simp add: rd_def coeff_sum coeff_monom intro!: sum.neutral)
     (meson N_pos leD mod_less_divisor)

lemma degree_rd: "degree (rd p) < N"
proof -
  have "degree (rd p) \<le> N - 1"
    by (rule degree_le) (simp add: coeff_rd_ge)
  then show ?thesis using N_pos by simp
qed

lemma dvd_reduced_eq:
  assumes "degree p < N" "degree q < N" "xn1 dvd (p - q)"
  shows "p = q"
proof (rule ccontr)
  assume "p \<noteq> q"
  then have nz: "p - q \<noteq> 0" by simp
  obtain r where r: "p - q = xn1 * r" using assms(3) by (auto elim: dvdE)
  then have "r \<noteq> 0" using nz by auto
  moreover have "xn1 \<noteq> 0" using degree_xn1 N_pos by auto
  ultimately have "degree (p - q) = N + degree r" using r by (simp add: degree_mult_eq degree_xn1)
  moreover have "degree (p - q) < N"
    using degree_diff_le_max[of p q] assms(1,2) by simp
  ultimately show False by simp
qed

lemma rd_unique: "degree q < N \<Longrightarrow> xn1 dvd (p - q) \<Longrightarrow> rd p = q"
proof (rule dvd_reduced_eq[OF degree_rd])
  assume "degree q < N" "xn1 dvd (p - q)"
  then show "xn1 dvd (rd p - q)"
    using dvd_diff[OF \<open>xn1 dvd (p - q)\<close> rd_dvd[of p]] by simp
qed

lemma rd_id: "degree p < N \<Longrightarrow> rd p = p"
  by (rule rd_unique) simp_all

lemma rd_rd [simp]: "rd (rd p) = rd p"
  by (rule rd_id[OF degree_rd])

lemma rd_cong: "xn1 dvd (p - q) \<Longrightarrow> rd p = rd q"
  by (rule rd_unique[OF degree_rd]) (metis diff_add_cancel dvd_add rd_dvd add_diff_eq)

lemma rd_0 [simp]: "rd 0 = 0"
  by (simp add: rd_def)

lemma rd_add: "rd (p + q) = rd p + rd q"
proof (rule rd_unique)
  show "degree (rd p + rd q) < N"
    using degree_add_le_max[of "rd p" "rd q"] degree_rd[of p] degree_rd[of q] by linarith
  have "p + q - (rd p + rd q) = (p - rd p) + (q - rd q)" by simp
  then show "xn1 dvd (p + q - (rd p + rd q))" by (metis dvd_add rd_dvd)
qed

lemma rd_uminus: "rd (- p) = - rd p"
  using rd_add[of p "- p"] by (simp add: eq_neg_iff_add_eq_0)

lemma rd_diff: "rd (p - q) = rd p - rd q"
  using rd_add[of p "- q"] by (simp add: rd_uminus)

lemma rd_smult: "rd (smult c p) = smult c (rd p)"
proof (rule rd_unique)
  show "degree (smult c (rd p)) < N" using degree_rd[of p] by simp
  have "smult c p - smult c (rd p) = smult c (p - rd p)" by (simp add: smult_diff_right)
  then show "xn1 dvd (smult c p - smult c (rd p))"
    using rd_dvd[of p] by (simp add: dvd_smult)
qed

lemma rd_sum: "rd (\<Sum>i\<in>A. f i) = (\<Sum>i\<in>A. rd (f i))"
  by (induction A rule: infinite_finite_induct) (simp_all add: rd_add)

lemma rd_mult_left: "rd (rd p * q) = rd (p * q)"
  by (rule rd_cong) (metis dvd_mult2 rd_dvd left_diff_distrib dvd_minus_iff minus_diff_eq)

lemma rd_mult_right: "rd (p * rd q) = rd (p * q)"
  using rd_mult_left[of q p] by (simp add: mult.commute)

lemma rd_monom: "rd (monom c i) = monom (c * (-1) ^ (i div N)) (i mod N)"
proof (rule rd_unique)
  show "degree (monom (c * (-1) ^ (i div N)) (i mod N)) < N"
    using N_pos by (metis degree_monom_le le_less_trans mod_less_divisor)
qed (rule monom_reduce)

lemma rd_degree_lt: "degree p < N \<Longrightarrow> rd p = p"
  by (rule rd_id)

lemma ints_rd: "ints p \<Longrightarrow> ints (rd p)"
  unfolding rd_def ints_def
  by (auto simp add: coeff_sum coeff_monom intro!: Ints_sum)

lemma pcong_rd: "pcong Q p q \<Longrightarrow> pcong Q (rd p) (rd q)"
  unfolding pcong_def
proof (elim exE conjE)
  fix k assume "ints k" "p - q = smult Q k"
  then show "\<exists>k. ints k \<and> rd p - rd q = smult Q k"
    by (intro exI[of _ "rd k"]) (simp add: ints_rd rd_diff[symmetric] rd_smult)
qed

text \<open>A reduced polynomial is the sum of its first \<open>N\<close> monomials.\<close>

lemma reduced_as_sum: "degree p < N \<Longrightarrow> p = (\<Sum>j<N. monom (coeff p j) j)"
proof -
  assume "degree p < N"
  then have "degree p \<le> N - 1" by simp
  from poly_as_sum_of_monoms'[OF this] have "(\<Sum>j\<le>N - 1. monom (coeff p j) j) = p" .
  moreover have "{..N - 1} = {..<N}" using N_pos by auto
  ultimately show ?thesis by simp
qed

section \<open>Norms\<close>

definition ninf :: "real poly \<Rightarrow> real" where
  "ninf p = Max ((\<lambda>i. \<bar>coeff p i\<bar>) ` {..<N})"

definition norm1 :: "real poly \<Rightarrow> real" where
  "norm1 p = (\<Sum>i<N. \<bar>coeff p i\<bar>)"

lemma coeff_le_ninf: "i < N \<Longrightarrow> \<bar>coeff p i\<bar> \<le> ninf p"
  by (auto simp add: ninf_def intro: Max_ge)

lemma ninf_le: "(\<And>i. i < N \<Longrightarrow> \<bar>coeff p i\<bar> \<le> B) \<Longrightarrow> ninf p \<le> B"
  unfolding ninf_def using N_pos by (subst Max_le_iff) auto

lemma ninf_nonneg: "0 \<le> ninf p"
  using coeff_le_ninf[OF N_pos, of p] by simp

lemma norm1_nonneg: "0 \<le> norm1 p"
  by (simp add: norm1_def sum_nonneg)

lemma ninf_add: "ninf (p + q) \<le> ninf p + ninf q"
  by (rule ninf_le) (smt (verit) coeff_add coeff_le_ninf)

lemma ninf_uminus [simp]: "ninf (- p) = ninf p"
  by (simp add: ninf_def)

lemma ninf_diff: "ninf (p - q) \<le> ninf p + ninf q"
  using ninf_add[of p "- q"] by simp

lemma ninf_smult: "ninf (smult c p) = \<bar>c\<bar> * ninf p"
proof -
  have "ninf (smult c p) = Max ((\<lambda>x. \<bar>c\<bar> * x) ` ((\<lambda>i. \<bar>coeff p i\<bar>) ` {..<N}))"
    unfolding ninf_def by (simp add: abs_mult image_image)
  also have "\<dots> = \<bar>c\<bar> * Max ((\<lambda>i. \<bar>coeff p i\<bar>) ` {..<N})"
    using N_pos by (intro mono_Max_commute[symmetric]) (auto simp add: mono_def mult_left_mono)
  finally show ?thesis by (simp add: ninf_def)
qed

lemma norm1_le_ninf: "norm1 p \<le> real N * ninf p"
  using sum_mono[of "{..<N}" "\<lambda>i. \<bar>coeff p i\<bar>" "\<lambda>_. ninf p"] coeff_le_ninf
  by (simp add: norm1_def)

lemma ninf_le_norm1: "ninf p \<le> norm1 p"
proof (rule ninf_le)
  fix i assume "i < N"
  then show "\<bar>coeff p i\<bar> \<le> norm1 p"
    unfolding norm1_def by (intro member_le_sum) auto
qed

subsection \<open>The product bound\<close>

lemma mod_add_unique:
  assumes "j < N" "j' < N" "(j + l) mod N = (j' + l) mod N"
  shows "j = j'"
proof -
  have "int (j + l) mod int N = int (j' + l) mod int N"
    using assms(3) by (metis of_nat_mod)
  then have "int N dvd int j - int j'"
    by (simp add: mod_eq_dvd_iff)
  moreover have "\<bar>int j - int j'\<bar> < int N" using assms(1,2) by linarith
  ultimately have "int j - int j' = 0"
    using dvd_imp_le_int[of "int j - int j'" "int N"] by (cases "int j - int j' = 0") auto
  then show ?thesis by simp
qed

lemma sum_mod_hit_le:
  fixes A :: real
  assumes "0 \<le> A"
  shows "(\<Sum>j<N. if (j + l) mod N = k then A else 0) \<le> A"
proof -
  have "(\<Sum>j<N. if (j + l) mod N = k then A else 0) = real (card {j. j < N \<and> (j + l) mod N = k}) * A"
    by (simp add: sum.If_cases Int_def lessThan_def)
  moreover have "card {j. j < N \<and> (j + l) mod N = k} \<le> Suc 0"
  proof -
    have fin: "finite {j. j < N \<and> (j + l) mod N = k}" by simp
    have "\<forall>a \<in> {j. j < N \<and> (j + l) mod N = k}. \<forall>b \<in> {j. j < N \<and> (j + l) mod N = k}. a = b"
    proof (intro ballI)
      fix a b assume "a \<in> {j. j < N \<and> (j + l) mod N = k}" "b \<in> {j. j < N \<and> (j + l) mod N = k}"
      then show "a = b" by (intro mod_add_unique[of a b l]) auto
    qed
    then show ?thesis by (subst card_le_Suc0_iff_eq[OF fin])
  qed
  ultimately show ?thesis
    using assms mult_right_mono[of "real (card {j. j < N \<and> (j + l) mod N = k})" 1 A] by simp
qed

lemma rd_mult_expand:
  assumes "degree a < N" "degree b < N"
  shows "rd (a * b) = (\<Sum>j<N. \<Sum>l<N. monom (coeff a j * coeff b l * (-1) ^ ((j + l) div N)) ((j + l) mod N))"
proof -
  have "a * b = (\<Sum>j<N. \<Sum>l<N. monom (coeff a j * coeff b l) (j + l))"
    by (subst reduced_as_sum[OF assms(1)], subst reduced_as_sum[OF assms(2)])
       (simp add: sum_distrib_left sum_distrib_right mult_monom, rule sum.swap)
  then show ?thesis by (simp add: rd_sum rd_monom)
qed

theorem ninf_rd_mult:
  assumes "degree a < N" "degree b < N"
  shows "ninf (rd (a * b)) \<le> ninf a * norm1 b"
proof (rule ninf_le)
  fix k assume k: "k < N"
  let ?t = "\<lambda>j l. if (j + l) mod N = k then coeff a j * coeff b l * (-1) ^ ((j + l) div N) else 0"
  have c: "coeff (rd (a * b)) k = (\<Sum>j<N. \<Sum>l<N. ?t j l)"
    by (simp add: rd_mult_expand[OF assms] coeff_sum coeff_monom eq_commute[of k])
  have "\<bar>coeff (rd (a * b)) k\<bar> \<le> (\<Sum>j<N. \<Sum>l<N. \<bar>?t j l\<bar>)"
    unfolding c by (rule order_trans[OF sum_abs]) (intro sum_mono sum_abs)
  also have "\<dots> \<le> (\<Sum>j<N. \<Sum>l<N. if (j + l) mod N = k then ninf a * \<bar>coeff b l\<bar> else 0)"
    by (intro sum_mono) (auto simp add: abs_mult power_abs coeff_le_ninf mult_right_mono)
  also have "\<dots> = (\<Sum>l<N. \<bar>coeff b l\<bar> * (\<Sum>j<N. if (j + l) mod N = k then ninf a else 0))"
    by (subst sum.swap) (simp add: sum_distrib_left if_distrib mult.commute cong: if_cong)
  also have "\<dots> \<le> (\<Sum>l<N. \<bar>coeff b l\<bar> * ninf a)"
    by (intro sum_mono mult_left_mono sum_mod_hit_le ninf_nonneg) simp
  also have "\<dots> = ninf a * norm1 b"
    by (simp add: norm1_def sum_distrib_left mult.commute)
  finally show "\<bar>coeff (rd (a * b)) k\<bar> \<le> ninf a * norm1 b" .
qed

corollary ninf_rd_mult_N:
  assumes "degree a < N" "degree b < N"
  shows "ninf (rd (a * b)) \<le> real N * ninf a * ninf b"
  using ninf_rd_mult[OF assms] mult_left_mono[OF norm1_le_ninf[of b] ninf_nonneg[of a]]
  by (simp add: mult_ac)

end

end
