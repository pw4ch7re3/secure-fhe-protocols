theory Univariate_Checks
  imports "HOL-Computational_Algebra.Polynomial"
begin

section \<open>Univariate sum check and zero test (paper Lemmas 1 and 2)\<close>

text \<open>The paper (after [BSCR+19]) states both lemmas for a multiplicative subgroup
  \<open>H \<subseteq> \<int>\<^sub>p\<^sup>\<times>\<close> of order \<open>N\<close> with vanishing polynomial \<open>z\<^sub>H = X\<^sup>N - 1\<close>.  We prove them over
  any field, assuming only that \<open>H\<close> is a finite set of non-zero elements closed under
  multiplication with \<open>card H = N > 0\<close>.  The facts the paper uses silently are derived:
  every \<open>h \<in> H\<close> satisfies \<open>h\<^sup>N = 1\<close>, \<open>z\<^sub>H = \<Prod>h\<in>H. (X - h)\<close>, and \<open>N\<close> is invertible in the
  field (so \<open>N\<^sup>-\<^sup>1 \<mu>\<close> in Lemma 1 makes sense).\<close>

locale mult_subgroup =
  fixes H :: "'a::field set" and N :: nat
  assumes fin: "finite H" and card_H: "card H = N" and N_pos: "0 < N"
    and nz: "0 \<notin> H" and mclosed: "\<lbrakk>g \<in> H; h \<in> H\<rbrakk> \<Longrightarrow> g * h \<in> H"
begin

lemma H_nonzero: "h \<in> H \<Longrightarrow> h \<noteq> 0"
  using nz by auto

lemma H_ne: "H \<noteq> {}"
  using card_H N_pos by auto

lemma inj_translate: "g \<in> H \<Longrightarrow> inj_on (\<lambda>h. g * h) H"
  using H_nonzero by (auto intro: inj_onI)

lemma translate: assumes g: "g \<in> H" shows "(\<lambda>h. g * h) ` H = H"
  by (rule endo_inj_surj[OF fin _ inj_translate[OF g]]) (use g mclosed in auto)

lemma prod_H_nonzero: "(\<Prod>h\<in>H. h) \<noteq> 0"
  using fin H_nonzero by (subst prod_zero_iff[OF fin]) auto

lemma pow_N: assumes g: "g \<in> H" shows "g ^ N = 1"
proof -
  have "(\<Prod>h\<in>H. h) = (\<Prod>h\<in>(\<lambda>h. g * h) ` H. h)" using translate[OF g] by simp
  also have "\<dots> = (\<Prod>h\<in>H. g * h)" by (simp add: prod.reindex[OF inj_translate[OF g]])
  also have "\<dots> = g ^ N * (\<Prod>h\<in>H. h)" by (simp add: prod.distrib card_H)
  finally have "(g ^ N - 1) * (\<Prod>h\<in>H. h) = 0" by (simp add: algebra_simps)
  then show ?thesis using prod_H_nonzero by simp
qed

definition zH :: "'a poly" where "zH = monom 1 N - 1"

lemma poly_zH: "poly zH x = x ^ N - 1"
  by (simp add: zH_def poly_monom)

lemma zH_root: "h \<in> H \<Longrightarrow> poly zH h = 0"
  by (simp add: poly_zH pow_N)

lemma degree_prod_H: "degree (\<Prod>h\<in>H. [:- h, 1:]) = N"
  by (subst degree_prod_eq_sum_degree) (auto simp: card_H)

lemma zH_prod: "zH = (\<Prod>h\<in>H. [:- h, 1:])"
proof (rule poly_eqI_degree_lead_coeff[where n = N and A = H])
  have "coeff (\<Prod>h\<in>H. [:- h, 1:]) N = lead_coeff (\<Prod>h\<in>H. [:- h, 1:])"
    by (simp add: degree_prod_H)
  also have "\<dots> = 1" by (simp add: lead_coeff_prod)
  finally show "coeff zH N = coeff (\<Prod>h\<in>H. [:- h, 1:]) N"
    using N_pos by (simp add: zH_def coeff_monom)
  show "N \<le> card H" by (simp add: card_H)
  show "degree zH \<le> N"
    unfolding zH_def by (rule order.trans[OF degree_diff_le_max]) (simp add: degree_monom_le)
  show "degree (\<Prod>h\<in>H. [:- h, 1:]) \<le> N" by (simp add: degree_prod_H)
  fix z assume "z \<in> H"
  then show "poly zH z = poly (\<Prod>h\<in>H. [:- h, 1:]) z"
    by (simp add: zH_root poly_prod_0[OF fin])
qed

lemma degree_zH: "degree zH = N"
  by (simp add: zH_prod degree_prod_H)

lemma zH_nonzero: "zH \<noteq> 0"
  using degree_zH N_pos by auto

subsection \<open>Lemma 2: univariate zero test\<close>

theorem zero_test: "(\<forall>h\<in>H. poly f h = 0) \<longleftrightarrow> zH dvd f"
proof
  assume vanish: "\<forall>h\<in>H. poly f h = 0"
  define r where "r = f mod zH"
  have f: "f = f div zH * zH + r" by (simp add: r_def)
  have rv: "poly r h = poly 0 h" if "h \<in> H" for h
    using vanish that f zH_root[OF that]
    by (metis add_0 mult_zero_right poly_add poly_0 poly_mult)
  have "r = 0 \<or> degree r < N" using degree_mod_less[OF zH_nonzero, of f] by (simp add: r_def degree_zH)
  then have "r = 0"
  proof
    assume "degree r < N"
    then show "r = 0"
      by (intro poly_eqI_degree[of H r 0]) (use rv in \<open>simp_all add: card_H N_pos\<close>)
  qed
  then show "zH dvd f" by (simp add: r_def mod_eq_0_iff_dvd)
next
  assume "zH dvd f"
  then obtain q where "f = zH * q" by (auto elim: dvdE)
  then show "\<forall>h\<in>H. poly f h = 0" by (simp add: zH_root)
qed

subsection \<open>Power sums over \<open>H\<close>\<close>

lemma pow_sum: "(\<Sum>h\<in>H. h ^ k) = (if N dvd k then of_nat N else 0)"
proof (cases "N dvd k")
  case True
  then obtain m where k: "k = N * m" by (auto elim: dvdE)
  have "(\<Sum>h\<in>H. h ^ k) = (\<Sum>h\<in>H. 1)"
    by (rule sum.cong) (simp_all add: k power_mult pow_N)
  then show ?thesis using True by (simp add: card_H)
next
  case False
  define S where "S = (\<Sum>h\<in>H. h ^ k)"
  have inv: "g ^ k * S = S" if g: "g \<in> H" for g
  proof -
    have "g ^ k * S = (\<Sum>h\<in>H. (g * h) ^ k)"
      by (simp add: S_def sum_distrib_left power_mult_distrib)
    also have "\<dots> = (\<Sum>h\<in>(\<lambda>h. g * h) ` H. h ^ k)"
      by (simp add: sum.reindex[OF inj_translate[OF g]])
    also have "\<dots> = S" by (simp add: translate[OF g] S_def)
    finally show ?thesis .
  qed
  have "S = 0"
  proof (rule ccontr)
    assume S: "S \<noteq> 0"
    define j where "j = k mod N"
    have j: "0 < j" "j < N"
      using False N_pos by (simp_all add: j_def) (metis dvd_eq_mod_eq_0 gr0I)
    have gj: "g ^ j = 1" if g: "g \<in> H" for g
    proof -
      have "g ^ k = 1" using inv[OF g] S by (metis mult_cancel_right1)
      moreover have "g ^ k = (g ^ N) ^ (k div N) * g ^ j"
        unfolding j_def power_mult[symmetric] power_add[symmetric] mult_div_mod_eq ..
      ultimately show ?thesis by (simp add: pow_N[OF g])
    qed
    define p :: "'a poly" where "p = monom 1 j - 1"
    have pdeg: "degree p \<le> j"
      unfolding p_def by (rule order.trans[OF degree_diff_le_max]) (simp add: degree_monom_le)
    have "coeff p j = 1" using j by (simp add: p_def coeff_monom)
    then have pnz: "p \<noteq> 0" by auto
    have "H \<subseteq> {x. poly p x = 0}" using gj by (auto simp: p_def poly_monom)
    then have "card H \<le> card {x. poly p x = 0}"
      by (rule card_mono[OF poly_roots_finite[OF pnz]])
    also have "\<dots> \<le> j" using poly_roots_degree[OF pnz] pdeg by simp
    finally show False using j card_H by simp
  qed
  then show ?thesis using False by (simp add: S_def)
qed

lemma poly_lessN:
  fixes g :: "'a poly"
  assumes "degree g < N" shows "poly g x = (\<Sum>i<N. coeff g i * x ^ i)"
proof -
  have "poly g x = (\<Sum>i\<le>degree g. coeff g i * x ^ i)" by (rule poly_altdef)
  also have "\<dots> = (\<Sum>i<N. coeff g i * x ^ i)"
    by (rule sum.mono_neutral_left) (use assms in \<open>auto simp: coeff_eq_0\<close>)
  finally show ?thesis .
qed

lemma sum_poly_small:
  fixes g :: "'a poly"
  assumes "degree g < N"
  shows "(\<Sum>h\<in>H. poly g h) = of_nat N * coeff g 0"
proof -
  have "(\<Sum>h\<in>H. poly g h) = (\<Sum>h\<in>H. \<Sum>i<N. coeff g i * h ^ i)"
    by (simp add: poly_lessN[OF assms])
  also have "\<dots> = (\<Sum>i<N. coeff g i * (\<Sum>h\<in>H. h ^ i))"
    by (subst sum.swap) (simp add: sum_distrib_left)
  also have "\<dots> = (\<Sum>i<N. if i = 0 then coeff g 0 * of_nat N else 0)"
  proof (rule sum.cong[OF refl])
    fix i assume "i \<in> {..<N}"
    then have "N dvd i \<longleftrightarrow> i = 0" using dvd_imp_le by fastforce
    then show "coeff g i * (\<Sum>h\<in>H. h ^ i) = (if i = 0 then coeff g 0 * of_nat N else 0)"
      by (simp add: pow_sum)
  qed
  also have "\<dots> = of_nat N * coeff g 0" using N_pos by (simp add: mult.commute)
  finally show ?thesis .
qed

subsection \<open>The characteristic does not divide \<open>N\<close>\<close>

lemma N_nonzero: "(of_nat N :: 'a) \<noteq> 0"
proof -
  obtain h0 where h0: "h0 \<in> H" using H_ne by auto
  have "poly (pderiv zH) h0 = of_nat N * h0 ^ (N - 1)"
    by (simp add: zH_def pderiv_diff pderiv_monom poly_monom)
  moreover have "poly (pderiv zH) h0 = (\<Sum>a\<in>H. \<Prod>h\<in>H - {a}. poly [:- h, 1:] h0)"
    by (simp add: zH_prod pderiv_prod poly_sum poly_prod pderiv_pCons)
  moreover have "\<dots> = (\<Prod>h\<in>H - {h0}. poly [:- h, 1:] h0)"
  proof -
    have "(\<Sum>a\<in>H - {h0}. \<Prod>h\<in>H - {a}. poly [:- h, 1:] h0) = 0"
    proof (rule sum.neutral, rule ballI)
      fix a assume "a \<in> H - {h0}"
      then have "h0 \<in> H - {a}" using h0 by auto
      then show "(\<Prod>h\<in>H - {a}. poly [:- h, 1:] h0) = 0"
        using fin by (subst prod_zero_iff) auto
    qed
    then show ?thesis by (simp add: sum.remove[OF fin h0])
  qed
  moreover have "(\<Prod>h\<in>H - {h0}. poly [:- h, 1:] h0) \<noteq> 0"
    using fin by (subst prod_zero_iff) auto
  ultimately show ?thesis by auto
qed

subsection \<open>Lemma 1: univariate sum check\<close>

text \<open>\<open>r\<close> ranges over polynomials of degree \<open>< N - 1\<close> (including \<open>0\<close>), written as
  vanishing coefficients from \<open>N - 1\<close> on; \<open>[:0, 1:]\<close> is \<open>X\<close>.\<close>

theorem sum_check:
  "(\<Sum>h\<in>H. poly f h) = \<mu> \<longleftrightarrow>
     (\<exists>q r. (\<forall>i\<ge>N - 1. coeff r i = 0) \<and> f = q * zH + r * [:0, 1:] + [:\<mu> / of_nat N:])"
proof
  assume sum: "(\<Sum>h\<in>H. poly f h) = \<mu>"
  define g where "g = f mod zH"
  have f: "f = f div zH * zH + g" by (simp add: g_def)
  have gdeg: "degree g < N"
    using degree_mod_less[OF zH_nonzero, of f] N_pos by (auto simp: g_def degree_zH)
  have "(\<Sum>h\<in>H. poly f h) = (\<Sum>h\<in>H. poly g h)"
    by (rule sum.cong[OF refl]) (subst f, simp add: zH_root)
  then have "of_nat N * coeff g 0 = \<mu>" using sum sum_poly_small[OF gdeg] by simp
  then have g0: "coeff g 0 = \<mu> / of_nat N" using N_nonzero by (simp add: field_simps)
  obtain a r where gr: "g = pCons a r" by (cases g)
  have a: "a = \<mu> / of_nat N" using g0 gr by simp
  have rc: "\<forall>i\<ge>N - 1. coeff r i = 0"
  proof (intro allI impI)
    fix i assume "N - 1 \<le> i"
    then have "degree g < Suc i" using gdeg by simp
    then show "coeff r i = 0" using coeff_eq_0[of g "Suc i"] gr by simp
  qed
  have "g = r * [:0, 1:] + [:\<mu> / of_nat N:]" using gr a by (simp add: mult_pCons_right)
  then show "\<exists>q r. (\<forall>i\<ge>N - 1. coeff r i = 0) \<and> f = q * zH + r * [:0, 1:] + [:\<mu> / of_nat N:]"
    using f rc by (metis add.assoc)
next
  assume "\<exists>q r. (\<forall>i\<ge>N - 1. coeff r i = 0) \<and> f = q * zH + r * [:0, 1:] + [:\<mu> / of_nat N:]"
  then obtain q r where rc: "\<forall>i\<ge>N - 1. coeff r i = 0"
    and f: "f = q * zH + r * [:0, 1:] + [:\<mu> / of_nat N:]" by blast
  define g where "g = r * [:0, 1:] + [:\<mu> / of_nat N:]"
  have gp: "g = pCons (\<mu> / of_nat N) r" by (simp add: g_def mult_pCons_right)
  have "degree g \<le> N - 1"
  proof (rule degree_le, intro allI impI)
    fix i assume "N - 1 < i"
    then obtain j where "i = Suc j" "N - 1 \<le> j" by (cases i) auto
    then show "coeff g i = 0" using rc by (simp add: gp)
  qed
  then have gdeg: "degree g < N" using N_pos by simp
  have "(\<Sum>h\<in>H. poly f h) = (\<Sum>h\<in>H. poly g h)"
    by (rule sum.cong[OF refl]) (simp add: f g_def zH_root)
  also have "\<dots> = of_nat N * coeff g 0" by (rule sum_poly_small[OF gdeg])
  also have "\<dots> = \<mu>" using N_nonzero by (simp add: gp)
  finally show "(\<Sum>h\<in>H. poly f h) = \<mu>" .
qed

end

end
