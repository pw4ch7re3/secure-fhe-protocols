(*  Title:      CKKS_Aut.thy
    Automorphisms X -> X^t of Z[X]/(X^N + 1) for odd t coprime to N (rotation t = 5^r,
    conjugation t = 2N - 1), their norm preservation, and the noise of homomorphic
    rotation/conjugation with key switching (Lemmas 6 and 7 of the reference paper).
*)

theory CKKS_Aut
  imports CKKS_Noise
begin

lemma pcompose_monom_power: "pcompose (monom (c :: real) n) q = smult c (q ^ n)"
proof -
  have "pcompose ([:0, 1:] ^ n) q = q ^ n"
    by (induction n) (simp_all add: pcompose_mult pcompose_pCons pcompose_1)
  then show ?thesis by (simp add: monom_altdef pcompose_smult)
qed

lemma pcompose_monom_monom: "pcompose (monom (c :: real) n) (monom 1 t) = monom c (t * n)"
  using pcompose_monom_power[of c n "monom 1 t"] by (simp add: monom_power smult_monom mult.commute)

lemma ints_pcompose: "ints p \<Longrightarrow> ints q \<Longrightarrow> ints (pcompose p q)"
proof (induction p rule: pCons_induct)
  case (pCons a p)
  have "coeff (pCons a p) 0 \<in> \<int>" "\<And>i. coeff (pCons a p) (Suc i) \<in> \<int>"
    using pCons.prems(1) by (simp_all only: ints_def)
  then have a: "a \<in> \<int>" and p: "ints p" by (simp_all add: ints_def)
  have "ints [:a:]" using a by (simp add: ints_def coeff_pCons split: nat.split)
  then show ?case using pCons.IH[OF p pCons.prems(2)] pCons.prems(2)
    by (simp add: pcompose_pCons ints_add ints_mult)
qed simp

context negacyclic
begin

definition aut :: "nat \<Rightarrow> real poly \<Rightarrow> real poly" where
  "aut t p = rd (pcompose p (monom 1 t))"

lemma degree_aut: "degree (aut t p) < N"
  by (simp add: aut_def degree_rd)

lemma xn1_dvd_compose:
  assumes "odd t"
  shows "xn1 dvd pcompose xn1 (monom 1 t)"
proof -
  have "pcompose xn1 (monom 1 t) = monom 1 (N * t) - monom ((-1) ^ t) 0"
    using assms by (simp add: xn1_def pcompose_add pcompose_monom_monom pcompose_1 mult.commute
                              monom_0 minus_monom[symmetric] one_pCons)
  then show ?thesis using xn1_dvd_pow[of t] by simp
qed

lemma aut_cong:
  assumes "odd t" "xn1 dvd (p - q)"
  shows "aut t p = aut t q"
proof -
  obtain r where "p - q = xn1 * r" using assms(2) by (auto elim: dvdE)
  then have "pcompose p (monom 1 t) - pcompose q (monom 1 t) = pcompose xn1 (monom 1 t) * pcompose r (monom 1 t)"
    by (metis pcompose_diff pcompose_mult)
  then have "xn1 dvd (pcompose p (monom 1 t) - pcompose q (monom 1 t))"
    using xn1_dvd_compose[OF assms(1)] by (metis dvd_mult2)
  then show ?thesis unfolding aut_def by (rule rd_cong)
qed

lemma aut_rd: "odd t \<Longrightarrow> aut t (rd p) = aut t p"
  by (rule aut_cong) (simp_all, metis dvd_minus_iff minus_diff_eq rd_dvd)

lemma aut_add: "aut t (p + q) = aut t p + aut t q"
  by (simp add: aut_def pcompose_add rd_add)

lemma aut_diff: "aut t (p - q) = aut t p - aut t q"
  by (simp add: aut_def pcompose_diff rd_diff)

lemma aut_smult: "aut t (smult c p) = smult c (aut t p)"
  by (simp add: aut_def pcompose_smult rd_smult)

lemma aut_mult: "aut t (p * q) = rd (aut t p * aut t q)"
  by (simp add: aut_def pcompose_mult rd_mult_left rd_mult_right)

lemma aut_sum: "aut t (\<Sum>i\<in>A. f i) = (\<Sum>i\<in>A. aut t (f i))"
  by (induction A rule: infinite_finite_induct) (simp_all add: aut_def pcompose_add rd_add)

lemma aut_monom: "aut t (monom c i) = monom (c * (-1) ^ ((t * i) div N)) ((t * i) mod N)"
  by (simp add: aut_def pcompose_monom_monom rd_monom)

lemma aut_expand:
  assumes "degree p < N"
  shows "aut t p = (\<Sum>i<N. monom (coeff p i * (-1) ^ ((t * i) div N)) ((t * i) mod N))"
  by (subst reduced_as_sum[OF assms]) (simp add: aut_sum aut_monom)

lemma ints_aut: "ints p \<Longrightarrow> ints (aut t p)"
proof -
  assume "ints p"
  then have "ints (pcompose p (monom 1 t))"
    by (rule ints_pcompose) (simp add: ints_monom)
  then show ?thesis unfolding aut_def by (rule ints_rd)
qed

lemma pcong_aut: "pcong Q p q \<Longrightarrow> pcong Q (aut t p) (aut t q)"
  unfolding pcong_def
proof (elim exE conjE)
  fix k assume k: "ints k" "p - q = smult Q k"
  show "\<exists>k. ints k \<and> aut t p - aut t q = smult Q k"
    by (intro exI[of _ "aut t k"]) (simp add: ints_aut k aut_diff[symmetric] aut_smult)
qed

subsection \<open>Norms\<close>

lemma mult_mod_unique:
  assumes "coprime t N" "i < N" "j < N" "(t * i) mod N = (t * j) mod N"
  shows "i = j"
proof -
  have "int (t * i) mod int N = int (t * j) mod int N"
    using assms(4) by (metis of_nat_mod)
  then have "int N dvd int t * (int i - int j)"
    by (simp add: mod_eq_dvd_iff right_diff_distrib)
  moreover have "coprime (int N) (int t)" using assms(1) by (simp add: coprime_commute)
  ultimately have "int N dvd int i - int j" using coprime_dvd_mult_right_iff by blast
  moreover have "\<bar>int i - int j\<bar> < int N" using assms(2,3) by linarith
  ultimately have "int i - int j = 0"
    using dvd_imp_le_int[of "int i - int j" "int N"] by (cases "int i - int j = 0") auto
  then show ?thesis by simp
qed

lemma coeff_aut:
  assumes "degree p < N" "k < N"
  shows "coeff (aut t p) k = (\<Sum>i<N. if (t * i) mod N = k then coeff p i * (-1) ^ ((t * i) div N) else 0)"
  by (simp add: aut_expand[OF assms(1)] coeff_sum coeff_monom eq_commute[of k])

lemma card_aut_hit:
  assumes "coprime t N"
  shows "card {i. i < N \<and> (t * i) mod N = k} \<le> Suc 0"
proof -
  have fin: "finite {i. i < N \<and> (t * i) mod N = k}" by simp
  have "\<forall>a \<in> {i. i < N \<and> (t * i) mod N = k}. \<forall>b \<in> {i. i < N \<and> (t * i) mod N = k}. a = b"
  proof (intro ballI)
    fix a b assume "a \<in> {i. i < N \<and> (t * i) mod N = k}" "b \<in> {i. i < N \<and> (t * i) mod N = k}"
    then have "a < N" "b < N" "(t * a) mod N = (t * b) mod N" by auto
    then show "a = b" by (rule mult_mod_unique[OF assms])
  qed
  then show ?thesis by (subst card_le_Suc0_iff_eq[OF fin])
qed

lemma abs_coeff_aut_le:
  assumes "degree p < N" "k < N"
  shows "\<bar>coeff (aut t p) k\<bar> \<le> (\<Sum>i<N. if (t * i) mod N = k then \<bar>coeff p i\<bar> else 0)"
  unfolding coeff_aut[OF assms]
  by (rule order_trans[OF sum_abs]) (auto intro: sum_mono simp add: abs_mult power_abs)

lemma ninf_aut:
  assumes "coprime t N" "degree p < N"
  shows "ninf (aut t p) \<le> ninf p"
proof (rule ninf_le)
  fix k assume k: "k < N"
  have "\<bar>coeff (aut t p) k\<bar> \<le> (\<Sum>i<N. if (t * i) mod N = k then ninf p else 0)"
    by (rule order_trans[OF abs_coeff_aut_le[OF assms(2) k]], rule sum_mono) (simp add: coeff_le_ninf)
  also have "\<dots> = real (card {i. i < N \<and> (t * i) mod N = k}) * ninf p"
    by (simp add: sum.If_cases Int_def lessThan_def)
  also have "\<dots> \<le> 1 * ninf p"
    using card_aut_hit[OF assms(1), of k] ninf_nonneg[of p] by (intro mult_right_mono) auto
  finally show "\<bar>coeff (aut t p) k\<bar> \<le> ninf p" by simp
qed

lemma norm1_aut:
  assumes "coprime t N" "degree p < N"
  shows "norm1 (aut t p) \<le> norm1 p"
proof -
  have "norm1 (aut t p) \<le> (\<Sum>k<N. \<Sum>i<N. if (t * i) mod N = k then \<bar>coeff p i\<bar> else 0)"
    unfolding norm1_def by (intro sum_mono abs_coeff_aut_le[OF assms(2)]) simp
  also have "\<dots> = (\<Sum>i<N. \<Sum>k<N. if (t * i) mod N = k then \<bar>coeff p i\<bar> else 0)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>i<N. \<bar>coeff p i\<bar>)"
  proof (rule sum.cong[OF refl])
    fix i assume "i \<in> {..<N}"
    have "(t * i) mod N < N" using N_pos by simp
    then show "(\<Sum>k<N. if (t * i) mod N = k then \<bar>coeff p i\<bar> else 0) = \<bar>coeff p i\<bar>"
      by (simp add: sum.delta)
  qed
  finally show ?thesis by (simp add: norm1_def)
qed

section \<open>Homomorphic automorphism (rotation and conjugation)\<close>

definition ct_aut :: "nat \<Rightarrow> real \<Rightarrow> (real poly \<Rightarrow> real poly list) \<Rightarrow> ct list \<Rightarrow> ct \<Rightarrow> ct" where
  "ct_aut t P decomp ks ct =
     (let f = ext_prod P (decomp (aut t (snd ct))) ks in (aut t (fst ct) + fst f, snd f))"

lemma ct_ok_aut: "ct_ok ct \<Longrightarrow> ct_ok (ct_aut t P decomp ks ct)"
  using ct_ok_ext_prod[of P "decomp (aut t (snd ct))" ks]
  by (auto simp add: ct_aut_def Let_def ct_ok_def reduced_def degree_aut ints_aut degree_lt_add)

theorem noisy_aut:
  assumes t: "odd t" "coprime t N"
    and Q: "Q \<in> \<int>" "0 < Q" and P: "0 < P"
    and s: "reduced s" "norm1 s \<le> h"
    and ct: "ct_ok ct" and n: "noisy Q s ct m E" and m: "degree m < N"
    and ks: "ksk_ok Q P s g (aut t s) B ks"
    and dc: "\<And>a. reduced a \<Longrightarrow> gadget_ok Q P g \<beta> a (decomp a)"
  shows "noisy Q s (ct_aut t P decomp ks ct) (aut t m) (E + (real (length g) * \<beta> * B / P + (1 + h) / 2))"
proof -
  obtain c0 c1 where c: "ct = (c0, c1)" by (cases ct)
  obtain e where e: "degree e < N" "ninf e \<le> E" "pcong Q (phase s ct) (m + e)"
    using n by (auto simp add: noisy_def)
  have si: "ints s" "degree s < N" using s(1) by (auto simp add: reduced_def)
  have c1r: "reduced (aut t c1)" by (simp add: reduced_def degree_aut ints_aut) (use ct in \<open>simp add: c ct_ok_def reduced_def ints_aut\<close>)
  define f where "f = ext_prod P (decomp (aut t c1)) ks"
  have kf: "noisy Q s f (rd (aut t c1 * aut t s)) (real (length g) * \<beta> * B / P + (1 + h) / 2)"
    unfolding f_def
    by (rule noisy_ext_prod[OF Q P s _ _ c1r ks dc[OF c1r]]) (simp_all add: degree_aut ints_aut si(1))
  then obtain ef where ef: "degree ef < N" "ninf ef \<le> real (length g) * \<beta> * B / P + (1 + h) / 2"
    "pcong Q (phase s f) (rd (aut t c1 * aut t s) + ef)"
    by (auto simp add: noisy_def)
  have ph: "phase s (ct_aut t P decomp ks ct) = aut t c0 + phase s f"
    by (simp add: phase_def ct_aut_def c Let_def f_def[symmetric] rd_add rd_id[OF degree_aut] algebra_simps)
  have hom: "aut t c0 + rd (aut t c1 * aut t s) = aut t (phase s ct)"
    by (simp add: phase_def c aut_rd[OF t(1)] aut_add aut_mult[symmetric])
  show ?thesis
    unfolding noisy_def
  proof (intro exI conjI)
    show "pcong Q (phase s (ct_aut t P decomp ks ct)) (aut t m + (aut t e + ef))"
    proof -
      have "pcong Q (aut t c0 + phase s f) (aut t c0 + (rd (aut t c1 * aut t s) + ef))"
        by (rule pcong_add[OF pcong_refl ef(3)])
      then have A1: "pcong Q (aut t c0 + phase s f) (aut t c0 + rd (aut t c1 * aut t s) + ef)"
        by (simp add: add.assoc)
      have "pcong Q (aut t c0 + rd (aut t c1 * aut t s)) (aut t m + aut t e)"
        unfolding hom aut_add[symmetric] by (rule pcong_aut[OF e(3)])
      then have A2: "pcong Q (aut t c0 + rd (aut t c1 * aut t s) + ef) (aut t m + aut t e + ef)"
        by (rule pcong_add[OF _ pcong_refl])
      show ?thesis unfolding ph using pcong_trans[OF A1 A2] by (simp add: add.assoc)
    qed
    show "degree (aut t e + ef) < N" by (intro degree_lt_add degree_aut ef(1))
    have "ninf (aut t e + ef) \<le> ninf (aut t e) + ninf ef" by (rule ninf_add)
    also have "\<dots> \<le> E + (real (length g) * \<beta> * B / P + (1 + h) / 2)"
      using ninf_aut[OF t(2) e(1)] e(2) ef(2) by linarith
    finally show "ninf (aut t e + ef) \<le> E + (real (length g) * \<beta> * B / P + (1 + h) / 2)" .
  qed
qed

end

end
