(*  Title:      CKKS_Scale.thy
    Theorem 10 of the reference paper (Appendix D.8): keys and ciphertexts that are
    well formed modulo the PIOP prime p, scaled by Q/p and rounded, are well formed modulo Q.
    * scale_phase: the phase of the scaled ciphertext is (Q/p) times the old phase plus a
      rounding term of infinity norm at most (1 + h)/2 when ||s||_1 <= h.
    * scale_key: a switching key for mu with gadget round(p/Q * g) becomes one for mu with
      gadget g; the error grows by (1 + h)/2 + ||mu||_inf / 2.
    * scale_ct: a ciphertext whose plaintext has ||m'||_inf <= round(p/Q * Delta) becomes one
      whose plaintext has ||m||_inf <= Delta, with error B + (h + 2)/2 (the paper: (h + 3)/2).
    * thm10_keys / thm10: the instances ek, rlk (mu = s^2), rtk, cjk (mu = aut t s), and the
      coeff-to-slot step.  The coeff-to-slot algorithm is not fixed by the paper ("depends on
      which algorithm is used"), so it is a locale parameter with its correctness contract.
    The bounds here are at least as good as the paper's: B' + (h+1)/2 for ek,
    B' + (2h+1)/2 <= B' + (h^2+h+1)/2 for rlk, B' + (h+2)/2 <= B' + (2h+1)/2 for rtk, cjk.
*)

theory CKKS_Scale
  imports CKKS_Aut
begin

context negacyclic
begin

section \<open>Scaling a ciphertext from modulus p to modulus Q\<close>

definition scale :: "real \<Rightarrow> real \<Rightarrow> ct \<Rightarrow> ct" where
  "scale Q p k = (pround (smult (Q / p) (fst k)), pround (smult (Q / p) (snd k)))"

lemma ct_ok_scale: "ct_ok k \<Longrightarrow> ct_ok (scale Q p k)"
  by (auto simp add: ct_ok_def reduced_def scale_def intro!: degree_pround degree_lt_smult)

lemma pcong_scale:
  assumes "pcong p X Y" "p \<noteq> 0"
  shows "pcong Q (smult (Q / p) X) (smult (Q / p) Y)"
proof -
  obtain k where k: "ints k" "X - Y = smult p k" using assms(1) by (auto simp add: pcong_def)
  have "smult (Q / p) X - smult (Q / p) Y = smult Q k"
    using arg_cong[OF k(2), of "smult (Q / p)"] assms(2) by (simp add: smult_diff_right[symmetric])
  then show ?thesis using k(1) by (auto simp add: pcong_def)
qed

lemma scale_phase:
  assumes k: "ct_ok k" and s: "degree s < N" "norm1 s \<le> h" and p: "p \<noteq> 0"
    and T: "pcong p (phase s k) T"
  shows "\<exists>r. degree r < N \<and> ninf r \<le> (1 + h) / 2 \<and>
             pcong Q (phase s (scale Q p k)) (smult (Q / p) T + r)"
proof -
  let ?c = "Q / p"
  obtain a b where ab: "k = (a, b)" by (cases k)
  have da: "degree a < N" and db: "degree b < N" using k by (auto simp add: ab ct_ok_def reduced_def)
  define r0 where "r0 = pround (smult ?c a) - smult ?c a"
  define r1 where "r1 = pround (smult ?c b) - smult ?c b"
  have d0: "degree r0 < N" unfolding r0_def
    by (intro degree_lt_diff degree_pround degree_lt_smult da)
  have d1: "degree r1 < N" unfolding r1_def
    by (intro degree_lt_diff degree_pround degree_lt_smult db)
  have n0: "ninf r0 \<le> 1 / 2"
  proof -
    have "ninf r0 = ninf (smult ?c a - pround (smult ?c a))"
      unfolding r0_def by (metis minus_diff_eq ninf_uminus)
    then show ?thesis using residue_ninf[of "smult ?c a"] by simp
  qed
  have n1: "ninf r1 \<le> 1 / 2"
  proof -
    have "ninf r1 = ninf (smult ?c b - pround (smult ?c b))"
      unfolding r1_def by (metis minus_diff_eq ninf_uminus)
    then show ?thesis using residue_ninf[of "smult ?c b"] by simp
  qed
  have ph: "phase s (scale Q p k) = smult ?c (phase s k) + (r0 + rd (r1 * s))"
  proof -
    have "fst (scale Q p k) + snd (scale Q p k) * s
          = smult ?c (a + b * s) + r0 + r1 * s"
      by (simp add: scale_def ab r0_def r1_def algebra_simps smult_add_right)
    then have "phase s (scale Q p k) = rd (smult ?c (a + b * s)) + rd r0 + rd (r1 * s)"
      by (simp add: phase_def rd_add)
    also have "\<dots> = smult ?c (phase s k) + (r0 + rd (r1 * s))"
      by (simp add: rd_smult rd_id[OF d0] phase_def ab)
    finally show ?thesis .
  qed
  have "pcong Q (smult ?c (phase s k)) (smult ?c T)" by (rule pcong_scale[OF T p])
  then have "pcong Q (smult ?c (phase s k) + (r0 + rd (r1 * s))) (smult ?c T + (r0 + rd (r1 * s)))"
    by (rule pcong_add) simp
  moreover have "degree (r0 + rd (r1 * s)) < N" by (intro degree_lt_add d0 degree_rd)
  moreover have "ninf (r0 + rd (r1 * s)) \<le> (1 + h) / 2"
    by (rule rounding_noise[OF d0 d1 n0 n1 s])
  ultimately show ?thesis unfolding ph by blast
qed

section \<open>Keys\<close>

lemma round_scale_gadget:
  assumes "0 < Q" "Q \<le> p"
  shows "\<bar>Q / p * of_int (round (p / Q * g)) - g\<bar> \<le> 1 / 2"
proof -
  have p0: "0 < p" using assms by linarith
  have "Q / p * of_int (round (p / Q * g)) - g = Q / p * (of_int (round (p / Q * g)) - p / Q * g)"
    using assms p0 by (simp add: field_simps)
  also have "\<bar>\<dots>\<bar> \<le> 1 * (1 / 2)"
    unfolding abs_mult
    using assms p0 of_int_round_abs_le[of "p / Q * g"]
    by (intro mult_mono) (auto simp: abs_minus_commute)
  finally show ?thesis by simp
qed

theorem scale_key:
  assumes k: "ct_ok k" and s: "degree s < N" "norm1 s \<le> h"
    and Q: "0 < Q" "Q \<le> p"
    and mu: "degree \<mu> < N"
    and e': "degree e' < N" "ninf e' \<le> B"
    and eq: "pcong p (phase s k) (smult (of_int (round (p / Q * g))) \<mu> + e')"
  shows "\<exists>e. degree e < N \<and> ninf e \<le> B + (1 + h) / 2 + ninf \<mu> / 2 \<and>
             pcong Q (phase s (scale Q p k)) (smult g \<mu> + e)"
proof -
  have p0: "p \<noteq> 0" using Q by linarith
  obtain r where r: "degree r < N" "ninf r \<le> (1 + h) / 2"
      "pcong Q (phase s (scale Q p k)) (smult (Q / p) (smult (of_int (round (p / Q * g))) \<mu> + e') + r)"
    using scale_phase[OF k s p0 eq] by blast
  define \<rho> where "\<rho> = Q / p * of_int (round (p / Q * g)) - g"
  have \<rho>: "\<bar>\<rho>\<bar> \<le> 1 / 2" unfolding \<rho>_def by (rule round_scale_gadget[OF Q])
  define e where "e = smult \<rho> \<mu> + smult (Q / p) e' + r"
  have split: "smult (Q / p) (smult (of_int (round (p / Q * g))) \<mu> + e') + r = smult g \<mu> + e"
    by (simp add: e_def \<rho>_def smult_add_right algebra_simps smult_add_left[symmetric] smult_diff_left)
  have "degree e < N" unfolding e_def by (intro degree_lt_add degree_lt_smult mu e' r)
  moreover have "ninf e \<le> B + (1 + h) / 2 + ninf \<mu> / 2"
  proof -
    have "ninf (smult \<rho> \<mu>) = \<bar>\<rho>\<bar> * ninf \<mu>" by (simp add: ninf_smult)
    also have "\<dots> \<le> 1 / 2 * ninf \<mu>" by (rule mult_right_mono[OF \<rho> ninf_nonneg])
    finally have "ninf (smult \<rho> \<mu>) \<le> ninf \<mu> / 2" by simp
    moreover have "ninf (smult (Q / p) e') \<le> B"
    proof -
      have "Q / p \<le> 1" "0 \<le> Q / p" using Q by auto
      then have "Q / p * ninf e' \<le> 1 * B" using e'(2) ninf_nonneg[of e']
        by (intro mult_mono) auto
      moreover have "ninf (smult (Q / p) e') = Q / p * ninf e'"
        using \<open>0 \<le> Q / p\<close> by (simp only: ninf_smult abs_of_nonneg)
      ultimately show ?thesis by linarith
    qed
    ultimately show ?thesis
      using r(2) ninf_add[of "smult \<rho> \<mu> + smult (Q / p) e'" r] ninf_add[of "smult \<rho> \<mu>" "smult (Q / p) e'"]
      unfolding e_def by linarith
  qed
  ultimately show ?thesis using r(3) unfolding split by blast
qed

lemma ninf_ternary_sq:
  assumes "degree s < N" "ninf s \<le> 1" "norm1 s \<le> h"
  shows "ninf (rd (s * s)) \<le> h"
proof -
  have "ninf (rd (s * s)) \<le> ninf s * norm1 s" by (rule ninf_rd_mult[OF assms(1,1)])
  also have "\<dots> \<le> 1 * h" using assms ninf_nonneg[of s] norm1_nonneg[of s] by (intro mult_mono) auto
  finally show ?thesis by simp
qed

section \<open>Ciphertexts\<close>

definition clip :: "real \<Rightarrow> real \<Rightarrow> real" where
  "clip D x = max (- D) (min D x)"

lemma clip_abs: "0 \<le> D \<Longrightarrow> \<bar>clip D x\<bar> \<le> D"
  by (simp add: clip_def)

lemma clip_err: "0 \<le> D \<Longrightarrow> \<bar>x\<bar> \<le> D + d \<Longrightarrow> 0 \<le> d \<Longrightarrow> \<bar>x - clip D x\<bar> \<le> d"
  by (auto simp add: clip_def)

theorem scale_ct:
  assumes k: "ct_ok k" and s: "degree s < N" "norm1 s \<le> h"
    and Q: "0 < Q" "Q \<le> p" and D: "0 \<le> \<Delta>"
    and m': "degree m' < N" "ninf m' \<le> of_int (round (p / Q * \<Delta>))"
    and e': "degree e' < N" "ninf e' \<le> B"
    and eq: "pcong p (phase s k) (m' + e')"
  shows "\<exists>m. degree m < N \<and> ninf m \<le> \<Delta> \<and> noisy Q s (scale Q p k) m (B + (h + 2) / 2)"
proof -
  have p0: "p \<noteq> 0" and pp: "0 < p" using Q by linarith+
  let ?c = "Q / p"
  have c01: "0 \<le> ?c" "?c \<le> 1" using Q pp by auto
  obtain r where r: "degree r < N" "ninf r \<le> (1 + h) / 2"
      "pcong Q (phase s (scale Q p k)) (smult ?c (m' + e') + r)"
    using scale_phase[OF k s p0 eq] by blast
  define m where "m = map_poly (clip \<Delta>) (smult ?c m')"
  have clip0: "clip \<Delta> 0 = 0" using D by (simp add: clip_def)
  have cm: "coeff m i = clip \<Delta> (coeff (smult ?c m') i)" for i
    by (simp add: m_def coeff_map_poly clip0)
  have dm: "degree m < N"
  proof -
    have "coeff m i = 0" if "N \<le> i" for i using that m' clip0
      by (simp add: cm coeff_eq_0)
    then have "degree m \<le> N - 1" by (intro degree_le allI impI) simp
    then show ?thesis using N_pos by linarith
  qed
  have bound_cm': "\<bar>coeff (smult ?c m') i\<bar> \<le> \<Delta> + 1 / 2" for i
  proof (cases "i < N")
    case True
    have "\<bar>coeff m' i\<bar> \<le> of_int (round (p / Q * \<Delta>))" using coeff_le_ninf[OF True, of m'] m'(2) by linarith
    also have "\<dots> \<le> p / Q * \<Delta> + 1 / 2" using of_int_round_abs_le[of "p / Q * \<Delta>"] by linarith
    finally have "?c * \<bar>coeff m' i\<bar> \<le> ?c * (p / Q * \<Delta> + 1 / 2)" using c01(1) by (rule mult_left_mono)
    also have "\<dots> = \<Delta> + ?c / 2" using Q pp by (simp add: field_simps)
    also have "\<dots> \<le> \<Delta> + 1 / 2" using c01 by simp
    finally have "?c * \<bar>coeff m' i\<bar> \<le> \<Delta> + 1 / 2" .
    moreover have "\<bar>coeff (smult ?c m') i\<bar> = ?c * \<bar>coeff m' i\<bar>"
      using c01(1) by (simp only: coeff_smult abs_mult abs_of_nonneg)
    ultimately show ?thesis by linarith
  next
    case False
    then show ?thesis using m'(1) D by (simp add: coeff_eq_0)
  qed
  have "ninf m \<le> \<Delta>" by (rule ninf_le) (simp add: cm clip_abs D)
  moreover have "noisy Q s (scale Q p k) m (B + (h + 2) / 2)"
    unfolding noisy_def
  proof (intro exI conjI)
    let ?e = "(smult ?c m' - m) + smult ?c e' + r"
    show "degree ?e < N" by (intro degree_lt_add degree_lt_diff degree_lt_smult m'(1) dm e'(1) r(1))
    have "ninf (smult ?c m' - m) \<le> 1 / 2"
    proof (rule ninf_le)
      fix i
      have "\<bar>coeff (smult ?c m') i - clip \<Delta> (coeff (smult ?c m') i)\<bar> \<le> 1 / 2"
        by (rule clip_err[OF D bound_cm']) simp
      then show "\<bar>coeff (smult ?c m' - m) i\<bar> \<le> 1 / 2" by (simp only: coeff_diff cm)
    qed
    moreover have "ninf (smult ?c e') \<le> B"
    proof -
      have "?c * ninf e' \<le> 1 * B" using e'(2) ninf_nonneg[of e'] c01 by (intro mult_mono) auto
      moreover have "ninf (smult ?c e') = ?c * ninf e'"
        using c01 by (simp only: ninf_smult abs_of_nonneg)
      ultimately show ?thesis by linarith
    qed
    moreover have "(h + 2) / 2 = 1 / 2 + (1 + h) / 2" by (simp add: field_simps)
    ultimately show "ninf ?e \<le> B + (h + 2) / 2"
      using r(2) ninf_add[of "smult ?c m' - m + smult ?c e'" r] ninf_add[of "smult ?c m' - m" "smult ?c e'"]
      by linarith
    show "pcong Q (phase s (scale Q p k)) (m + ?e)"
      using r(3) by (simp add: smult_add_right algebra_simps)
  qed
  ultimately show ?thesis using dm by blast
qed

section \<open>Theorem 10\<close>

text \<open>The relation \<open>R'\<^sub>C\<^sub>K\<^sub>S\<^sub>K\<close> on the key part: everything modulo \<open>p\<close>, gadgets rounded to
  \<open>\<lfloor>p/Q \<cdot> g\<rceil>\<close>.  A switching key here is one pair per gadget entry.\<close>

definition ksk_p :: "real \<Rightarrow> real \<Rightarrow> real poly \<Rightarrow> real list \<Rightarrow> real poly \<Rightarrow> real \<Rightarrow> ct list \<Rightarrow> bool" where
  "ksk_p p Q s g \<mu> B ks \<longleftrightarrow> length ks = length g \<and>
     (\<forall>i < length g. ct_ok (ks ! i) \<and>
        (\<exists>e. degree e < N \<and> ninf e \<le> B \<and>
             pcong p (phase s (ks ! i)) (smult (of_int (round (p / Q * (g ! i)))) \<mu> + e)))"

definition ksk_Q :: "real \<Rightarrow> real poly \<Rightarrow> real list \<Rightarrow> real poly \<Rightarrow> real \<Rightarrow> ct list \<Rightarrow> bool" where
  "ksk_Q Q s g \<mu> B ks \<longleftrightarrow> length ks = length g \<and>
     (\<forall>i < length g. ct_ok (ks ! i) \<and>
        (\<exists>e. degree e < N \<and> ninf e \<le> B \<and> pcong Q (phase s (ks ! i)) (smult (g ! i) \<mu> + e)))"

lemma ksk_Q_is_ksk_ok: "ksk_Q (Q * P) s g \<mu> B ks = ksk_ok Q P s g \<mu> B ks"
  by (simp add: ksk_Q_def ksk_ok_def)

lemma ksk_Q_mono: "ksk_Q Q s g \<mu> B ks \<Longrightarrow> B \<le> B' \<Longrightarrow> ksk_Q Q s g \<mu> B' ks"
  by (fastforce simp add: ksk_Q_def)

theorem scale_ksk:
  assumes "ksk_p p Q s g \<mu> B ks" "degree s < N" "norm1 s \<le> h" "0 < Q" "Q \<le> p" "degree \<mu> < N"
  shows "ksk_Q Q s g \<mu> (B + (1 + h) / 2 + ninf \<mu> / 2) (map (scale Q p) ks)"
  unfolding ksk_Q_def
proof (intro conjI allI impI)
  show "length (map (scale Q p) ks) = length g" using assms(1) by (simp add: ksk_p_def)
  fix i assume i: "i < length g"
  then have k: "ct_ok (ks ! i)" and il: "i < length ks" using assms(1) by (auto simp add: ksk_p_def)
  obtain e' where e': "degree e' < N" "ninf e' \<le> B"
      "pcong p (phase s (ks ! i)) (smult (of_int (round (p / Q * (g ! i)))) \<mu> + e')"
    using assms(1) i by (auto simp add: ksk_p_def)
  show "ct_ok (map (scale Q p) ks ! i)" using k il by (simp add: ct_ok_scale)
  show "\<exists>e. degree e < N \<and> ninf e \<le> B + (1 + h) / 2 + ninf \<mu> / 2 \<and>
          pcong Q (phase s (map (scale Q p) ks ! i)) (smult (g ! i) \<mu> + e)"
    using scale_key[OF k assms(2,3,4,5,6) e'] il by simp
qed

text \<open>The secret key: ternary (\<open>||s||\<^sub>\<infinity> \<le> 1\<close>) with Hamming weight at most \<open>h\<close>; the PIOP shows
  \<open>||s||\<^sub>1 \<le> h\<close>, which is what the bounds use.\<close>

definition sk_ok :: "real \<Rightarrow> real poly \<Rightarrow> bool" where
  "sk_ok h s \<longleftrightarrow> reduced s \<and> ninf s \<le> 1 \<and> norm1 s \<le> h"

theorem thm10_keys:
  assumes sk: "sk_ok h s" and Q: "0 < Q" "Q \<le> p"
    and ek: "ksk_p p Q s [1] 0 B' [ek]"
    and rlk: "ksk_p p Q s g (rd (s * s)) B' rlk"
    and rtk: "\<forall>t \<in> T. coprime t N \<and> ksk_p p Q s g (aut t s) B' (rtk t)"
  shows "ksk_Q Q s [1] 0 (B' + (h + 1) / 2) [scale Q p ek]"
    and "ksk_Q Q s g (rd (s * s)) (B' + (2 * h + 1) / 2) (map (scale Q p) rlk)"
    and "\<forall>t \<in> T. ksk_Q Q s g (aut t s) (B' + (h + 2) / 2) (map (scale Q p) (rtk t))"
proof -
  have s: "degree s < N" "ninf s \<le> 1" "norm1 s \<le> h" using sk by (auto simp add: sk_ok_def reduced_def)
  show "ksk_Q Q s [1] 0 (B' + (h + 1) / 2) [scale Q p ek]"
    using scale_ksk[OF ek s(1,3) Q] N_pos by (simp add: add_ac)
  show "ksk_Q Q s g (rd (s * s)) (B' + (2 * h + 1) / 2) (map (scale Q p) rlk)"
  proof (rule ksk_Q_mono[OF scale_ksk[OF rlk s(1,3) Q degree_rd]])
    show "B' + (1 + h) / 2 + ninf (rd (s * s)) / 2 \<le> B' + (2 * h + 1) / 2"
    proof -
      have "ninf (rd (s * s)) \<le> h" by (rule ninf_ternary_sq[OF s])
      then show ?thesis by (simp add: field_simps)
    qed
  qed
  show "\<forall>t \<in> T. ksk_Q Q s g (aut t s) (B' + (h + 2) / 2) (map (scale Q p) (rtk t))"
  proof
    fix t assume t: "t \<in> T"
    then have ct: "coprime t N" and kt: "ksk_p p Q s g (aut t s) B' (rtk t)" using rtk by auto
    show "ksk_Q Q s g (aut t s) (B' + (h + 2) / 2) (map (scale Q p) (rtk t))"
    proof (rule ksk_Q_mono[OF scale_ksk[OF kt s(1,3) Q degree_aut]])
      show "B' + (1 + h) / 2 + ninf (aut t s) / 2 \<le> B' + (h + 2) / 2"
      proof -
        have "ninf (aut t s) \<le> 1" using ninf_aut[OF ct s(1)] s(2) by linarith
        then show ?thesis by (simp add: field_simps)
      qed
    qed
  qed
qed

text \<open>These bounds are within the paper's (for \<open>h \<ge> 1\<close>).\<close>

lemma thm10_bounds_vs_paper:
  fixes h B' :: real
  assumes "1 \<le> h"
  shows "B' + (2 * h + 1) / 2 \<le> B' + (h * h + h + 1) / 2"
    and "B' + (h + 2) / 2 \<le> B' + (2 * h + 1) / 2"
proof -
  have "h \<le> h * h" using assms mult_right_mono[of 1 h h] by simp
  then show "B' + (2 * h + 1) / 2 \<le> B' + (h * h + h + 1) / 2" by simp
  show "B' + (h + 2) / 2 \<le> B' + (2 * h + 1) / 2" using assms by simp
qed

end

text \<open>Coeff-to-slot as a modeling parameter: an algorithm \<open>ctos\<close> with a correctness contract.
  Given keys within the bounds of \<open>thm10_keys\<close> and a ciphertext at level \<open>Q\<close> whose plaintext
  \<open>m\<close> has \<open>||m||\<^sub>\<infinity> \<le> \<Delta>\<close> and noise at most \<open>E\<close>, it returns two ciphertexts at level \<open>Q'\<close> whose
  plaintexts \<open>(m1, m2)\<close> satisfy \<open>post m m1 m2\<close> (in the paper: their slots are the coefficients
  of \<open>m\<close> divided by \<open>\<Delta>\<close>, hence \<open>m1, m2 \<in> X\<close>) with noise at most \<open>estim E\<close>.\<close>

locale ckks_ctos = negacyclic N for N +
  fixes ctos :: "ct \<Rightarrow> ct \<times> ct"
    and keys_wf :: "real poly \<Rightarrow> bool"
    and post :: "real poly \<Rightarrow> real poly \<Rightarrow> real poly \<Rightarrow> bool"
    and estim :: "real \<Rightarrow> real"
    and Q Q' \<Delta> :: real
  assumes ctos_correct:
    "\<lbrakk>keys_wf s; ct_ok ct; degree m < N; ninf m \<le> \<Delta>; noisy Q s ct m E\<rbrakk> \<Longrightarrow>
       \<exists>m1 m2. post m m1 m2 \<and> ct_ok (fst (ctos ct)) \<and> ct_ok (snd (ctos ct)) \<and>
         noisy Q' s (fst (ctos ct)) m1 (estim E) \<and> noisy Q' s (snd (ctos ct)) m2 (estim E)"
    and estim_mono: "E \<le> E' \<Longrightarrow> estim E \<le> estim E'"
begin

text \<open>Theorem 10, ciphertext part: every scaled input ciphertext, passed through coeff-to-slot,
  gives two ciphertexts in the language of \<open>R\<^sub>C\<^sub>K\<^sub>K\<^sub>S\<close> with error \<open>estim (B' + (h + 3)/2)\<close>.\<close>

theorem thm10_cts:
  assumes sk: "sk_ok h s" and kw: "keys_wf s"
    and Q: "0 < Q" "Q \<le> p" and D: "0 \<le> \<Delta>"
    and cts: "\<forall>i < n. ct_ok (ct' i) \<and> (\<exists>m' e'. degree m' < N \<and> ninf m' \<le> of_int (round (p / Q * \<Delta>)) \<and>
                 degree e' < N \<and> ninf e' \<le> B' \<and> pcong p (phase s (ct' i)) (m' + e'))"
  shows "\<forall>i < n. \<exists>m m1 m2. ninf m \<le> \<Delta> \<and> post m m1 m2 \<and>
           ct_ok (fst (ctos (scale Q p (ct' i)))) \<and> ct_ok (snd (ctos (scale Q p (ct' i)))) \<and>
           noisy Q' s (fst (ctos (scale Q p (ct' i)))) m1 (estim (B' + (h + 3) / 2)) \<and>
           noisy Q' s (snd (ctos (scale Q p (ct' i)))) m2 (estim (B' + (h + 3) / 2))"
proof (intro allI impI)
  fix i assume i: "i < n"
  have s: "degree s < N" "norm1 s \<le> h" using sk by (auto simp add: sk_ok_def reduced_def)
  obtain m' e' where k: "ct_ok (ct' i)" and me: "degree m' < N" "ninf m' \<le> of_int (round (p / Q * \<Delta>))"
      "degree e' < N" "ninf e' \<le> B'" "pcong p (phase s (ct' i)) (m' + e')"
    using cts i by blast
  obtain m where m: "degree m < N" "ninf m \<le> \<Delta>" "noisy Q s (scale Q p (ct' i)) m (B' + (h + 2) / 2)"
    using scale_ct[OF k s Q D me] by blast
  have "noisy Q s (scale Q p (ct' i)) m (B' + (h + 3) / 2)" using noisy_mono[OF m(3)] by simp
  from ctos_correct[OF kw ct_ok_scale[OF k] m(1,2) this]
  show "\<exists>m m1 m2. ninf m \<le> \<Delta> \<and> post m m1 m2 \<and>
           ct_ok (fst (ctos (scale Q p (ct' i)))) \<and> ct_ok (snd (ctos (scale Q p (ct' i)))) \<and>
           noisy Q' s (fst (ctos (scale Q p (ct' i)))) m1 (estim (B' + (h + 3) / 2)) \<and>
           noisy Q' s (snd (ctos (scale Q p (ct' i)))) m2 (estim (B' + (h + 3) / 2))"
    using m(2) by blast
qed

end

end
