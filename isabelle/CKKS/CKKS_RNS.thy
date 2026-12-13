(*  Title:      CKKS_RNS.thy
    The RNS gadget decomposition of the reference paper's external product (Definition 6):
    for pairwise coprime moduli q_0, ..., q_{L-1} and a special modulus P, the digits
    d_i = [(Q_{L-1}/q_i)^{-1} a]_{q_i} satisfy, at level l,
      sum_{i<=l} (P Q_{L-1}/q_i) d_i = P a   (mod Q_l P)       (Chinese remainder theorem)
    with ||d_i||_inf <= q_i / 2.  This discharges the gadget hypothesis of Lemma 3, and under
    the paper's parameter condition (l+1) N max q_i <= P the key-switching noise is at most
    (B + h + 1) / 2, as Lemma 3 states.
*)

theory CKKS_RNS
  imports CKKS_Noise
begin

section \<open>Chinese remainder step on integers\<close>

locale rns_moduli =
  fixes L :: nat and q :: "nat \<Rightarrow> int"
  assumes q_pos: "\<And>i. i < L \<Longrightarrow> 0 < q i"
    and q_coprime: "\<And>i j. i < L \<Longrightarrow> j < L \<Longrightarrow> i \<noteq> j \<Longrightarrow> coprime (q i) (q j)"
begin

definition M :: "nat \<Rightarrow> int" where
  "M i = (\<Prod>j \<in> {..<L} - {i}. q j)"

lemma coprime_M: "i < L \<Longrightarrow> coprime (M i) (q i)"
  unfolding M_def by (rule prod_coprime_left) (auto intro: q_coprime)

lemma q_dvd_M: "i < L \<Longrightarrow> j < L \<Longrightarrow> i \<noteq> j \<Longrightarrow> q j dvd M i"
  unfolding M_def by (rule dvd_prodI) auto

definition inv :: "nat \<Rightarrow> int" where
  "inv i = (SOME u. \<exists>v. u * M i + v * q i = 1)"

lemma inv_dvd: assumes "i < L" shows "q i dvd inv i * M i - 1"
proof -
  have "\<exists>u v. u * M i + v * q i = 1"
    using bezout_int[of "M i" "q i"] coprime_M[OF assms] by (simp add: coprime_iff_gcd_eq_1)
  then have "\<exists>v. inv i * M i + v * q i = 1"
    unfolding inv_def by (rule someI_ex)
  then obtain v where "inv i * M i + v * q i = 1" by blast
  then have "inv i * M i - 1 = q i * (- v)" by (simp add: algebra_simps)
  then show ?thesis by simp
qed

lemma prod_dvd_of_all:
  assumes "l < L" "\<And>j. j \<le> l \<Longrightarrow> q j dvd z"
  shows "(\<Prod>j\<le>l. q j) dvd z"
  using assms
proof (induction l)
  case 0 then show ?case by simp
next
  case (Suc l)
  have "(\<Prod>j\<le>l. q j) dvd z" using Suc by simp
  moreover have "q (Suc l) dvd z" using Suc.prems by simp
  moreover have "coprime (\<Prod>j\<le>l. q j) (q (Suc l))"
    using Suc.prems(1) by (intro prod_coprime_left q_coprime) auto
  ultimately show ?case by (simp add: divides_mult)
qed

theorem crt_sum:
  assumes l: "l < L" and D: "\<And>i. i \<le> l \<Longrightarrow> q i dvd D i - inv i * x"
  shows "(\<Prod>i\<le>l. q i) dvd (\<Sum>i\<le>l. M i * D i) - x"
proof (rule prod_dvd_of_all[OF l])
  fix j assume j: "j \<le> l"
  have jL: "j < L" using j l by simp
  have "(\<Sum>i\<le>l. M i * D i) - x = (M j * (D j - inv j * x) + x * (inv j * M j - 1))
          + (\<Sum>i\<in>{..l} - {j}. M i * D i)"
    using j by (simp add: sum.remove[of "{..l}" j] algebra_simps)
  moreover have "q j dvd M j * (D j - inv j * x) + x * (inv j * M j - 1)"
    using D[OF j] inv_dvd[OF jL] by (simp add: dvd_add)
  moreover have "q j dvd (\<Sum>i\<in>{..l} - {j}. M i * D i)"
    using l jL by (intro dvd_sum dvd_mult2 q_dvd_M) auto
  ultimately show "q j dvd (\<Sum>i\<le>l. M i * D i) - x" by (simp add: dvd_add)
qed

end

section \<open>The decomposition on polynomials\<close>

lemma cmod_of_int:
  "cmod (of_int Q) (of_int x) = of_int (x - Q * round (of_int x / of_int Q :: real))"
  by (simp add: cmod_def)

locale rns = negacyclic + rns_moduli +
  fixes Psp qmax :: int
  assumes P_pos: "0 < Psp" and q_le: "\<And>i. i < L \<Longrightarrow> q i \<le> qmax"
begin

definition Ql :: "nat \<Rightarrow> real" where
  "Ql l = of_int (\<Prod>i\<le>l. q i)"

definition gad :: "nat \<Rightarrow> real list" where
  "gad l = map (\<lambda>i. of_int (Psp * M i)) [0..<Suc l]"

definition digits :: "nat \<Rightarrow> real poly \<Rightarrow> real poly list" where
  "digits l a = map (\<lambda>i. pcmod (of_int (q i)) (smult (of_int (inv i)) a)) [0..<Suc l]"

lemma degree_pcmod: "degree p < N \<Longrightarrow> degree (pcmod Q p) < N"
proof -
  assume "degree p < N"
  then have "degree (pcmod Q p) \<le> N - 1"
    by (intro degree_le) (auto simp add: coeff_eq_0)
  then show ?thesis using N_pos by linarith
qed

lemma ints_cmod: "x \<in> \<int> \<Longrightarrow> Q \<in> \<int> \<Longrightarrow> cmod Q x \<in> \<int>"
  by (auto simp add: cmod_def)

lemma digit_reduced:
  assumes "i < L" "reduced a"
  shows "reduced (pcmod (of_int (q i)) (smult (of_int (inv i)) a))"
  using assms by (auto simp add: reduced_def ints_def ints_cmod degree_pcmod degree_lt_smult)

lemma digit_norm1:
  assumes "i < L"
  shows "norm1 (pcmod (of_int (q i)) (smult (of_int (inv i)) a)) \<le> real N * of_int qmax / 2"
proof -
  have "norm1 (pcmod (of_int (q i)) (smult (of_int (inv i)) a)) \<le> (\<Sum>k<N. of_int qmax / 2)"
    unfolding norm1_def
  proof (rule sum_mono)
    fix k
    have "\<bar>cmod (of_int (q i)) (of_int (inv i) * coeff a k)\<bar> \<le> of_int (q i) / 2"
      using q_pos[OF assms] by (intro cmod_abs_le) simp
    also have "\<dots> \<le> of_int qmax / 2" using q_le[OF assms] by simp
    finally show "\<bar>coeff (pcmod (of_int (q i)) (smult (of_int (inv i)) a)) k\<bar> \<le> of_int qmax / 2"
      by simp
  qed
  then show ?thesis by simp
qed

theorem rns_gadget_ok:
  assumes l: "l < L" and a: "reduced a"
  shows "gadget_ok (Ql l) (of_int Psp) (gad l) (real N * of_int qmax / 2) a (digits l a)"
  unfolding gadget_ok_def
proof (intro conjI allI impI)
  show "length (digits l a) = length (gad l)" by (simp add: digits_def gad_def)
  fix i assume "i < length (gad l)"
  then have i: "i \<le> l" "i < L" using l by (simp_all add: gad_def)
  show "reduced (digits l a ! i)"
    using digit_reduced[OF i(2) a] i(1) by (simp add: digits_def nth_append del: upt_Suc)
  show "norm1 (digits l a ! i) \<le> real N * of_int qmax / 2"
    using digit_norm1[OF i(2)] i(1) by (simp add: digits_def del: upt_Suc)
next
  let ?S = "(\<Sum>i<length (gad l). smult (gad l ! i) (digits l a ! i))"
  let ?Q = "(\<Prod>i\<le>l. q i)"
  have Qpos: "0 < ?Q" using l by (intro prod_pos) (auto intro: q_pos)
  have ia: "\<And>k. coeff a k \<in> \<int>" using a by (simp add: reduced_def ints_def)
  define kp where "kp = smult (1 / (Ql l * of_int Psp)) (?S - smult (of_int Psp) a)"
  have kints: "ints kp"
    unfolding ints_def
  proof
    fix k
    obtain z where z: "coeff a k = of_int z" using ia[of k] by (auto elim: Ints_cases)
    define D where "D i = inv i * z - q i * round (of_int (inv i * z) / of_int (q i) :: real)" for i
    have Dc: "coeff (digits l a ! i) k = of_int (D i)" if "i \<le> l" for i
      using that by (simp add: digits_def z D_def cmod_def del: upt_Suc)
    have "?Q dvd (\<Sum>i\<le>l. M i * D i) - z"
      by (rule crt_sum[OF l]) (simp add: D_def)
    then obtain w where w: "(\<Sum>i\<le>l. M i * D i) - z = ?Q * w" by (auto elim: dvdE)
    have "coeff ?S k = (\<Sum>i<Suc l. gad l ! i * coeff (digits l a ! i) k)"
      by (simp add: coeff_sum gad_def del: upt_Suc)
    also have "\<dots> = (\<Sum>i\<le>l. of_int (Psp * M i) * of_int (D i))"
      unfolding lessThan_Suc_atMost
      by (rule sum.cong[OF refl]) (simp add: gad_def Dc del: upt_Suc)
    also have "\<dots> = of_int (Psp * (\<Sum>i\<le>l. M i * D i))"
      by (simp add: sum_distrib_left mult.assoc)
    finally have S: "coeff ?S k = of_int (Psp * (\<Sum>i\<le>l. M i * D i))" .
    define QQ where "QQ = (of_int ?Q :: real)"
    have QQn: "QQ \<noteq> 0" unfolding QQ_def using Qpos by (metis less_irrefl of_int_eq_0_iff)
    have Ql: "Ql l = QQ" by (simp add: Ql_def QQ_def)
    have w': "of_int (Psp * (\<Sum>i\<le>l. M i * D i)) = (of_int Psp * QQ * of_int w + of_int Psp * of_int z :: real)"
    proof -
      have "Psp * (\<Sum>i\<le>l. M i * D i) = Psp * ?Q * w + Psp * z" using w by (simp add: algebra_simps)
      then show ?thesis unfolding QQ_def by (metis of_int_add of_int_mult)
    qed
    have Pn: "(of_int Psp :: real) \<noteq> 0" using P_pos by simp
    have "coeff kp k = (coeff ?S k - of_int Psp * coeff a k) / (Ql l * of_int Psp)"
      by (simp add: kp_def divide_inverse mult.commute)
    also have "\<dots> = of_int w"
      unfolding S w' z Ql using QQn Pn by (simp add: field_simps)
    finally show "coeff kp k \<in> \<int>" by simp
  qed
  have Qn: "Ql l \<noteq> 0" unfolding Ql_def using Qpos by (metis less_irrefl of_int_eq_0_iff)
  have "?S - smult (of_int Psp) a = smult (Ql l * of_int Psp) kp"
    using Qn P_pos by (simp add: kp_def)
  then show "pcong (Ql l * of_int Psp) ?S (smult (of_int Psp) a)"
    using kints by (auto simp add: pcong_def)
qed

text \<open>Lemma 3's bound: under \<open>(l + 1) N q\<^sub>m\<^sub>a\<^sub>x \<le> P\<close> the key-switching noise is at most
  \<open>(B + h + 1) / 2\<close>.\<close>

lemma rns_ks_bound:
  assumes "real (Suc l) * real N * of_int qmax \<le> of_int Psp" "0 \<le> B"
  shows "real (length (gad l)) * (real N * of_int qmax / 2) * B / of_int Psp + (1 + h) / 2 \<le> (B + h + 1) / 2"
proof -
  have "real (Suc l) * (real N * of_int qmax / 2) * B / of_int Psp = (real (Suc l) * real N * of_int qmax) * B / (2 * of_int Psp)"
    by (simp add: field_simps)
  also have "\<dots> \<le> of_int Psp * B / (2 * of_int Psp)"
    using assms P_pos by (intro divide_right_mono mult_right_mono) auto
  also have "\<dots> = B / 2" using P_pos by simp
  finally show ?thesis by (simp add: gad_def add_divide_distrib)
qed

end

end
