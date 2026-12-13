(*  Title:      NTT.thy
    The algebra behind the proof of Theorem 11 (Appendix D.7): "R_p is isomorphic to Z_p^N via
    NTT, so the conditions of R'_CKKS translate directly to Eqs. (1)-(9)".
    * xn1_test: if X^N + 1 has N distinct roots W in the field, then a polynomial vanishes on W
      iff X^N + 1 divides it; hence an identity in R_p = F[X]/(X^N + 1) holds iff it holds at
      every NTT point (ntt_identity).  Only injectivity is needed for soundness.
    * lin_ntt: the linear relation with the matrix T = (w_j^l) (Eq. (4)) says the second
      vector is the NTT of the polynomial with the first vector as coefficients.
    * l2_is_l1: with ||s||_inf <= 1, sum s_i^2 is ||s||_1, and the field value [sum s_i^2]_p
      determines ||s||_1 when ||s||_1 and the bound h are below the characteristic.
*)

theory NTT
  imports PIOP_Batch
begin

locale ntt_roots =
  fixes W :: "'a::field set" and N :: nat
  assumes finW: "finite W" and card_W: "card W = N" and N_posW: "0 < N"
    and root: "w \<in> W \<Longrightarrow> w ^ N = -1"
begin

definition xn1 :: "'a poly" where "xn1 = monom 1 N + 1"

lemma poly_xn1: "poly xn1 x = x ^ N + 1"
  by (simp add: xn1_def poly_monom)

lemma xn1_root: "w \<in> W \<Longrightarrow> poly xn1 w = 0"
  by (simp add: poly_xn1 root)

lemma degree_prod_W: "degree (\<Prod>w\<in>W. [:- w, 1:]) = N"
  by (subst degree_prod_eq_sum_degree) (auto simp: card_W)

lemma xn1_prod: "xn1 = (\<Prod>w\<in>W. [:- w, 1:])"
proof (rule poly_eqI_degree_lead_coeff[where n = N and A = W])
  have "coeff (\<Prod>w\<in>W. [:- w, 1:]) N = lead_coeff (\<Prod>w\<in>W. [:- w, 1:])"
    by (simp add: degree_prod_W)
  also have "\<dots> = 1" by (simp add: lead_coeff_prod)
  finally show "coeff xn1 N = coeff (\<Prod>w\<in>W. [:- w, 1:]) N"
    using N_posW by (simp add: xn1_def coeff_monom)
  show "N \<le> card W" by (simp add: card_W)
  show "degree xn1 \<le> N"
    unfolding xn1_def by (rule degree_add_le) (simp_all add: degree_monom_le)
  show "degree (\<Prod>w\<in>W. [:- w, 1:]) \<le> N" by (simp add: degree_prod_W)
  fix z assume "z \<in> W"
  then show "poly xn1 z = poly (\<Prod>w\<in>W. [:- w, 1:]) z"
    by (simp add: xn1_root poly_prod_0[OF finW])
qed

lemma degree_xn1: "degree xn1 = N"
  by (simp add: xn1_prod degree_prod_W)

lemma xn1_nonzero: "xn1 \<noteq> 0"
  using degree_xn1 N_posW by auto

theorem xn1_test: "(\<forall>w\<in>W. poly f w = 0) \<longleftrightarrow> xn1 dvd f"
proof
  assume vanish: "\<forall>w\<in>W. poly f w = 0"
  define r where "r = f mod xn1"
  have f: "f = f div xn1 * xn1 + r" by (simp add: r_def)
  have rv: "poly r w = poly 0 w" if "w \<in> W" for w
    using vanish that f xn1_root[OF that]
    by (metis add_0 mult_zero_right poly_add poly_0 poly_mult)
  have "r = 0 \<or> degree r < N" using degree_mod_less[OF xn1_nonzero, of f] by (simp add: r_def degree_xn1)
  then have "r = 0"
  proof
    assume "degree r < N"
    then show "r = 0"
      by (intro poly_eqI_degree[of W r 0]) (use rv in \<open>simp_all add: card_W N_posW\<close>)
  qed
  then show "xn1 dvd f" by (simp add: r_def mod_eq_0_iff_dvd)
next
  assume "xn1 dvd f"
  then obtain q where "f = xn1 * q" by (auto elim: dvdE)
  then show "\<forall>w\<in>W. poly f w = 0" by (simp add: xn1_root)
qed

corollary eq_mod_xn1: "(\<forall>w\<in>W. poly f w = poly g w) \<longleftrightarrow> xn1 dvd (f - g)"
  using xn1_test[of "f - g"] by simp

text \<open>A reduced polynomial is determined by its NTT.\<close>

corollary ntt_inj:
  assumes "degree f < N" "degree g < N" "\<forall>w\<in>W. poly f w = poly g w"
  shows "f = g"
  by (rule poly_eqI_degree[of W f g]) (use assms in \<open>auto simp: card_W\<close>)

subsection \<open>An enumeration of the NTT points and the NTT matrix\<close>

definition ws :: "nat \<Rightarrow> 'a" where "ws = (SOME f. bij_betw f {..<N} W)"

lemma ws_bij: "bij_betw ws {..<N} W"
proof -
  obtain f where "bij_betw f {0..<card W} W" using ex_bij_betw_nat_finite[OF finW] by blast
  then have "\<exists>f. bij_betw f {..<N} W" by (auto simp: card_W atLeast0LessThan)
  then show ?thesis unfolding ws_def by (rule someI_ex)
qed

lemma all_W: "(\<forall>w\<in>W. P w) \<longleftrightarrow> (\<forall>j<N. P (ws j))"
proof -
  have W: "W = ws ` {..<N}" using ws_bij by (simp add: bij_betw_def)
  show ?thesis
  proof
    assume "\<forall>w\<in>W. P w"
    then show "\<forall>j<N. P (ws j)" using W by auto
  next
    assume a: "\<forall>j<N. P (ws j)"
    show "\<forall>w\<in>W. P w"
    proof
      fix w assume "w \<in> W"
      then obtain j where "j < N" "w = ws j" using W by auto
      then show "P w" using a by simp
    qed
  qed
qed

definition pv :: "(nat \<Rightarrow> 'a) \<Rightarrow> 'a poly" where
  "pv v = (\<Sum>m<N. monom (v m) m)"

lemma coeff_pv: "coeff (pv v) i = (if i < N then v i else 0)"
  by (simp add: pv_def coeff_sum coeff_monom)

lemma degree_pv: "degree (pv v) < N"
proof -
  have "degree (pv v) \<le> N - 1"
    by (rule degree_le) (auto simp: coeff_pv)
  then show ?thesis using N_posW by linarith
qed

lemma poly_lessW: "degree (f :: 'a poly) < N \<Longrightarrow> poly f x = (\<Sum>l<N. coeff f l * x ^ l)"
proof -
  assume d: "degree f < N"
  have "poly f x = (\<Sum>l\<le>degree f. coeff f l * x ^ l)" by (simp add: poly_altdef)
  also have "\<dots> = (\<Sum>l<N. coeff f l * x ^ l)"
    by (rule sum.mono_neutral_left) (use d in \<open>auto simp: coeff_eq_0\<close>)
  finally show ?thesis .
qed

definition Tntt :: "nat \<Rightarrow> nat \<Rightarrow> 'a" where "Tntt j l = ws j ^ l"

theorem lin_ntt:
  assumes "\<forall>j<N. (\<Sum>l<N. Tntt j l * v l) = u j"
  shows "\<forall>j<N. u j = poly (pv v) (ws j)"
proof (intro allI impI)
  fix j assume j: "j < N"
  have "poly (pv v) (ws j) = (\<Sum>l<N. coeff (pv v) l * ws j ^ l)" by (rule poly_lessW[OF degree_pv])
  also have "\<dots> = (\<Sum>l<N. Tntt j l * v l)" by (simp add: coeff_pv Tntt_def mult.commute)
  finally show "u j = poly (pv v) (ws j)" using assms j by simp
qed

subsection \<open>Translating the NTT-domain identities of Eqs. (5)-(9)\<close>

text \<open>The \<open>\<Pi>\<^sub>A\<^sub>C\<close> statements are pointwise identities between NTT vectors: public \<open>a\<^sub>0, a\<^sub>1\<close>,
  the secret's NTT \<open>x\<close>, a target NTT \<open>y\<close> scaled by a public constant \<open>c\<close> and an error NTT
  \<open>z\<close>.  Once \<open>x, y, z\<close> are known to be NTTs of \<open>s, t, e\<close>, they give the ring identity.\<close>

theorem ntt_identity:
  assumes "\<forall>j<N. poly a0 (ws j) + poly a1 (ws j) * poly s (ws j) = c * poly t (ws j) + poly e (ws j)"
  shows "xn1 dvd (a0 + a1 * s - smult c t - e)"
proof -
  have "\<forall>j<N. poly (a0 + a1 * s - smult c t - e) (ws j) = 0"
  proof (intro allI impI)
    fix j assume "j < N"
    then have eq: "poly a0 (ws j) + poly a1 (ws j) * poly s (ws j) = c * poly t (ws j) + poly e (ws j)"
      using assms by blast
    show "poly (a0 + a1 * s - smult c t - e) (ws j) = 0" by (simp add: eq)
  qed
  then have "\<forall>w\<in>W. poly (a0 + a1 * s - smult c t - e) w = 0"
    using all_W[of "\<lambda>w. poly (a0 + a1 * s - smult c t - e) w = 0"] by blast
  then show ?thesis by (simp only: xn1_test)
qed

text \<open>Squares (relinearisation key, \<open>X\<^sub>0\<^sup>2\<close> in Eq. (6)) are pointwise in the NTT domain.\<close>

lemma ntt_square: "poly (s * s) w = poly s w * poly s w"
  by simp

end

subsection \<open>The L2 statement of Eq. (1) proves the Hamming weight\<close>

text \<open>For \<open>s\<^sub>i \<in> {-1, 0, 1}\<close>, \<open>\<Sum> s\<^sub>i\<^sup>2 = ||s||\<^sub>1\<close> already over the integers.  Over the field,
  \<open>\<Pi>\<^sub>L\<^sub>2\<close> proves \<open>\<Sum> s\<^sub>i\<^sup>2 = x\<close> for an integer \<open>0 \<le> x \<le> h\<close>; this forces \<open>||s||\<^sub>1 = x \<le> h\<close>
  when \<open>N\<close> and \<open>h\<close> are below the characteristic (the paper says "equivalent" without the
  side condition).\<close>

lemma sq_ternary: "\<bar>z :: int\<bar> \<le> 1 \<Longrightarrow> z * z = \<bar>z\<bar>"
  by (cases "z = 0"; cases "z = 1"; cases "z = -1") auto

lemma of_nat_inj_below_CHAR:
  assumes "of_nat a = (of_nat b :: 'a::ring_1)" "a < CHAR('a)" "b < CHAR('a)"
  shows "a = b"
proof (rule ccontr)
  assume ne: "a \<noteq> b"
  show False
  proof (cases "a < b")
    case True
    then have "of_nat (b - a) = (0 :: 'a)" using assms(1) by (simp add: of_nat_diff)
    then have "CHAR('a) dvd b - a" by (simp add: of_nat_eq_0_iff_char_dvd)
    moreover have "0 < b - a" "b - a < CHAR('a)" using True assms(3) by auto
    ultimately show False using nat_dvd_not_less by blast
  next
    case False
    then have "b < a" using ne by simp
    then have "of_nat (a - b) = (0 :: 'a)" using assms(1) by (simp add: of_nat_diff)
    then have "CHAR('a) dvd a - b" by (simp add: of_nat_eq_0_iff_char_dvd)
    moreover have "0 < a - b" "a - b < CHAR('a)" using \<open>b < a\<close> assms(2) by auto
    ultimately show False using nat_dvd_not_less by blast
  qed
qed

theorem l2_is_l1:
  fixes s :: "nat \<Rightarrow> int"
  assumes tern: "\<And>i. i < n \<Longrightarrow> \<bar>s i\<bar> \<le> 1"
    and l2: "in_range h (\<Sum>i<n. (of_int (s i) :: 'a::ring_1) ^ 2)"
    and nC: "n < CHAR('a)" and hC: "h < CHAR('a)"
  shows "(\<Sum>i<n. \<bar>s i\<bar>) \<le> int h"
proof -
  obtain x :: int where x: "0 \<le> x" "x \<le> int h" "(\<Sum>i<n. (of_int (s i) :: 'a) ^ 2) = of_int x"
    using l2 by (auto simp: in_range_def)
  have "(\<Sum>i<n. (of_int (s i) :: 'a) ^ 2) = of_int (\<Sum>i<n. s i * s i)"
    by (simp add: power2_eq_square)
  also have "(\<Sum>i<n. s i * s i) = (\<Sum>i<n. \<bar>s i\<bar>)" by (rule sum.cong) (simp_all add: sq_ternary tern)
  finally have eq: "of_int (\<Sum>i<n. \<bar>s i\<bar>) = (of_int x :: 'a)" using x(3) by simp
  define a where "a = nat (\<Sum>i<n. \<bar>s i\<bar>)"
  have a: "int a = (\<Sum>i<n. \<bar>s i\<bar>)" unfolding a_def by (simp add: sum_nonneg)
  have "a \<le> n"
  proof -
    have "(\<Sum>i<n. \<bar>s i\<bar>) \<le> (\<Sum>i<n. 1)" by (rule sum_mono) (simp add: tern)
    then show ?thesis using a by simp
  qed
  have "of_nat a = (of_nat (nat x) :: 'a)" using eq a x(1) by (metis of_int_of_nat_eq int_nat_eq)
  then have "a = nat x" by (rule of_nat_inj_below_CHAR) (use \<open>a \<le> n\<close> nC x hC in auto)
  then show ?thesis using a x by simp
qed

end
