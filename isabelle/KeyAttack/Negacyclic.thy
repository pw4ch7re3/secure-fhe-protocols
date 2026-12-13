(*  Title:      Negacyclic.thy
    The ring R = Z[X]/(X^N + 1), represented by integer polynomials together with the
    canonical reduction "red" to the representative of degree below N.
    Coefficient bounds for products: |coeff (red (g r)) i| <= ||g||_1 ||r||_inf.
*)

theory Negacyclic
  imports "HOL-Computational_Algebra.Polynomial"
begin

locale negacyclic =
  fixes N :: nat
  assumes N: "0 < N"
begin

definition P :: "int poly" where
  "P = monom 1 N + 1"

text \<open>\<open>low p\<close>: \<open>p\<close> has no coefficient at index \<open>N\<close> or above.\<close>

definition low :: "int poly \<Rightarrow> bool" where
  "low p \<longleftrightarrow> (\<forall>i\<ge>N. coeff p i = 0)"

lemma low_0 [simp]: "low 0"
  by (simp add: low_def)

lemma low_add: "low p \<Longrightarrow> low q \<Longrightarrow> low (p + q)"
  by (simp add: low_def)

lemma low_diff: "low p \<Longrightarrow> low q \<Longrightarrow> low (p - q)"
  by (simp add: low_def)

lemma low_smult: "low p \<Longrightarrow> low (smult a p)"
  by (simp add: low_def)

lemma low_const [simp]: "low [:a:]"
  using N by (auto simp: low_def coeff_pCons split: nat.split)

lemma degree_P: "degree P = N"
proof -
  have "degree (monom (1::int) N + 1) = degree (monom (1::int) N)"
    using N by (intro degree_add_eq_left) (simp add: degree_monom_eq)
  then show ?thesis by (simp add: P_def degree_monom_eq)
qed

lemma P_nonzero: "P \<noteq> 0"
  using degree_P N by auto

lemma P_mult_low:
  assumes "low (P * w)"
  shows "w = 0"
proof (rule ccontr)
  assume w: "w \<noteq> 0"
  have "degree (P * w) = N + degree w"
    using P_nonzero w degree_P by (simp add: degree_mult_eq)
  moreover have "coeff (P * w) (degree (P * w)) \<noteq> 0"
    using P_nonzero w by (simp add: leading_coeff_0_iff)
  moreover have "coeff (P * w) (N + degree w) = 0"
    using assms by (simp add: low_def)
  ultimately show False by simp
qed

lemma decomp_unique:
  assumes "low r" "low r'" "r + P * u = r' + P * u'"
  shows "r = r'"
proof -
  have "P * (u - u') = r' - r"
    using assms(3) by (simp add: algebra_simps)
  then have "low (P * (u - u'))"
    using assms(1,2) by (simp add: low_diff)
  then have "u - u' = 0" by (rule P_mult_low)
  with assms(3) show "r = r'" by simp
qed

text \<open>One reduction step: \<open>a + X r\<close> for a low \<open>r\<close>.\<close>

lemma shift_step:
  assumes r: "low r"
  defines "t \<equiv> coeff r (N - 1)"
  defines "v \<equiv> r - monom t (N - 1)"
  shows "low (pCons (a - t) v)" and "pCons a r = pCons (a - t) v + P * [:t:]"
proof -
  show "low (pCons (a - t) v)"
    unfolding low_def
  proof (intro allI impI)
    fix i
    assume "N \<le> i"
    then obtain j where i: "i = Suc j" and j: "N - 1 \<le> j"
      using N by (cases i) auto
    have "coeff v j = 0"
    proof (cases "j = N - 1")
      case True
      then show ?thesis by (simp add: v_def t_def)
    next
      case False
      with j have "N \<le> j" by simp
      with r False show ?thesis by (auto simp: v_def low_def)
    qed
    then show "coeff (pCons (a - t) v) i = 0" by (simp add: i)
  qed
  show "pCons a r = pCons (a - t) v + P * [:t:]"
  proof (rule poly_eqI)
    fix i
    show "coeff (pCons a r) i = coeff (pCons (a - t) v + P * [:t:]) i"
    proof (cases i)
      case 0
      then show ?thesis using N by (simp add: P_def algebra_simps)
    next
      case (Suc j)
      have "coeff (P * [:t:]) (Suc j) = (if N = Suc j then t else 0)"
        using N by (simp add: P_def algebra_simps)
      moreover have "N = Suc j \<longleftrightarrow> N - 1 = j" using N by auto
      ultimately show ?thesis by (simp add: Suc v_def)
    qed
  qed
qed

lemma decomp_exists: "\<exists>r. low r \<and> (\<exists>u. c = r + P * u)"
proof (induction c)
  case 0
  have "low 0 \<and> (0::int poly) = 0 + P * 0" by simp
  then show ?case by blast
next
  case (pCons a c)
  then obtain r u where r: "low r" and c: "c = r + P * u" by blast
  define t where "t = coeff r (N - 1)"
  define v where "v = r - monom t (N - 1)"
  have l: "low (pCons (a - t) v)" and e: "pCons a r = pCons (a - t) v + P * [:t:]"
    using shift_step[OF r, of a] by (simp_all add: t_def v_def)
  have "pCons a c = pCons a r + pCons 0 (P * u)"
    by (simp add: c)
  also have "pCons 0 (P * u) = P * pCons 0 u" by simp
  finally have "pCons a c = pCons (a - t) v + P * ([:t:] + pCons 0 u)"
    by (simp add: e algebra_simps)
  with l show ?case by blast
qed

definition red :: "int poly \<Rightarrow> int poly" where
  "red c = (SOME r. low r \<and> (\<exists>u. c = r + P * u))"

lemma low_red [simp]: "low (red c)" and red_decomp: "\<exists>u. c = red c + P * u"
  using someI_ex[OF decomp_exists[of c]] unfolding red_def by auto

lemma red_eqI:
  assumes "low r" "c = r + P * u"
  shows "red c = r"
proof -
  obtain u' where "c = red c + P * u'" using red_decomp by blast
  with assms(2) have "red c + P * u' = r + P * u" by simp
  then show ?thesis by (rule decomp_unique[OF low_red assms(1)])
qed

lemma red_low: "low r \<Longrightarrow> red r = r"
  by (rule red_eqI[where u = 0]) simp_all

lemma red_0 [simp]: "red 0 = 0"
  by (simp add: red_low)

lemma red_add: "red (a + b) = red a + red b"
proof -
  obtain ua ub where ea: "a = red a + P * ua" and eb: "b = red b + P * ub"
    using red_decomp by blast
  have "a + b = (red a + P * ua) + (red b + P * ub)"
    using ea eb by presburger
  also have "\<dots> = (red a + red b) + P * (ua + ub)" by (simp add: algebra_simps)
  finally show ?thesis by (rule red_eqI[OF low_add[OF low_red low_red]])
qed

lemma red_smult: "red (smult z a) = smult z (red a)"
proof -
  obtain ua where ea: "a = red a + P * ua" using red_decomp by blast
  have "smult z a = smult z (red a + P * ua)" using ea by presburger
  also have "\<dots> = smult z (red a) + P * smult z ua" by (simp add: smult_add_right)
  finally show ?thesis by (rule red_eqI[OF low_smult[OF low_red]])
qed

lemma red_P_mult [simp]: "red (P * m) = 0"
  by (rule red_eqI[where u = m]) simp_all

lemma red_mult_right: "red (a * b) = red (a * red b)"
proof -
  obtain ub where eb: "b = red b + P * ub" using red_decomp by blast
  have "a * b = a * (red b + P * ub)" using eb by presburger
  also have "\<dots> = a * red b + P * (a * ub)" by (simp add: algebra_simps)
  finally show ?thesis by (simp only: red_add red_P_mult add_0_right)
qed

lemma red_shift_cong: "red (pCons 0 w) = red (pCons 0 (red w))"
proof -
  obtain u where ew: "w = red w + P * u" using red_decomp by blast
  have "pCons 0 w = pCons 0 (red w + P * u)" using ew by presburger
  also have "\<dots> = pCons 0 (red w) + P * pCons 0 u" by simp
  finally show ?thesis by (simp only: red_add red_P_mult add_0_right)
qed

lemma red_shift:
  assumes "low v"
  shows "red (pCons 0 v) = pCons (- coeff v (N - 1)) (v - monom (coeff v (N - 1)) (N - 1))"
  using shift_step[OF assms, of 0]
  by (intro red_eqI[where u = "[:coeff v (N - 1):]"]) simp_all

section \<open>Coefficient bounds\<close>

definition bnd :: "int \<Rightarrow> int poly \<Rightarrow> bool" where
  "bnd B p \<longleftrightarrow> (\<forall>i. \<bar>coeff p i\<bar> \<le> B)"

definition l1 :: "int poly \<Rightarrow> int" where
  "l1 g = (\<Sum>a\<leftarrow>coeffs g. \<bar>a\<bar>)"

lemma l1_0 [simp]: "l1 0 = 0"
  by (simp add: l1_def)

lemma l1_pCons: "a \<noteq> 0 \<or> g \<noteq> 0 \<Longrightarrow> l1 (pCons a g) = \<bar>a\<bar> + l1 g"
  by (auto simp: l1_def cCons_def)

lemma l1_1 [simp]: "l1 1 = 1"
  by (simp add: l1_def)

lemma l1_nonneg: "0 \<le> l1 g"
  unfolding l1_def by (rule sum_list_nonneg) auto

lemma bnd_nonneg:
  assumes "bnd B p"
  shows "0 \<le> B"
proof -
  have "\<bar>coeff p 0\<bar> \<le> B" using assms by (simp add: bnd_def)
  then show ?thesis by linarith
qed

lemma bnd_add:
  assumes "bnd A p" "bnd B q"
  shows "bnd (A + B) (p + q)"
  unfolding bnd_def
proof
  fix i
  have "\<bar>coeff p i\<bar> \<le> A" "\<bar>coeff q i\<bar> \<le> B" using assms by (simp_all add: bnd_def)
  then show "\<bar>coeff (p + q) i\<bar> \<le> A + B" by simp
qed

lemma bnd_smult: "bnd B p \<Longrightarrow> bnd (\<bar>a\<bar> * B) (smult a p)"
  unfolding bnd_def by (simp add: abs_mult mult_left_mono)

lemma bnd_0: "0 \<le> B \<Longrightarrow> bnd B 0"
  by (simp add: bnd_def)

lemma bnd_shift:
  assumes v: "low v" and b: "bnd B v"
  shows "bnd B (red (pCons 0 v))"
  unfolding bnd_def
proof
  fix i
  have B: "0 \<le> B" using b by (rule bnd_nonneg)
  show "\<bar>coeff (red (pCons 0 v)) i\<bar> \<le> B"
  proof (cases i)
    case 0
    then show ?thesis using b by (simp add: red_shift[OF v] bnd_def)
  next
    case (Suc j)
    then show ?thesis using b B by (simp add: red_shift[OF v] bnd_def)
  qed
qed

theorem red_mult_bnd:
  assumes r: "low r" and b: "bnd B r"
  shows "bnd (l1 g * B) (red (g * r))"
proof (induction g)
  case 0
  then show ?case using bnd_nonneg[OF b] by (simp add: bnd_0)
next
  case (pCons a g)
  have "red (pCons a g * r) = smult a r + red (pCons 0 (red (g * r)))"
    using r by (simp add: red_add red_low low_smult red_shift_cong[symmetric])
  moreover have "bnd (\<bar>a\<bar> * B + l1 g * B) (smult a r + red (pCons 0 (red (g * r))))"
    by (intro bnd_add bnd_smult b bnd_shift pCons.IH) simp
  ultimately show ?case
    using pCons.hyps by (simp add: l1_pCons algebra_simps)
qed

text \<open>Constants are congruent modulo \<open>(q, P)\<close> only if they are congruent modulo \<open>q\<close>.\<close>

lemma const_cong_dvd:
  assumes "[:a:] - [:b:] = [:q:] * t + P * u"
  shows "q dvd (a - b)"
proof -
  have "red ([:a:] - [:b:]) = [:a - b:]"
    by (simp add: red_low)
  moreover have "red ([:q:] * t + P * u) = smult q (red t)"
    by (simp add: red_add red_smult)
  ultimately have "[:a - b:] = smult q (red t)" using assms by simp
  then have "coeff [:a - b:] 0 = coeff (smult q (red t)) 0" by (simp only:)
  then have "a - b = q * coeff (red t) 0" by simp
  then show ?thesis by simp
qed

end

end
