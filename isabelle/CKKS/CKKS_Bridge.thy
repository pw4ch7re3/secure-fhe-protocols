(*  Title:      CKKS_Bridge.thy
    The bridge from the CKKS error library to the abstract ring R_{Q1} of the DPHE sender-privacy
    locale (DPHE/CKKS_Sender_Privacy.thy, locale ckks_dphe), for its hypotheses eval_correct
    and err_bound.
    * phi is any map from integer polynomials into a commutative ring that is additive,
      multiplicative, invariant under negacyclic reduction, and identifies polynomials that
      are congruent modulo the output modulus after multiplication by q1 (that is how R_{Q0}
      sits inside R_{Q1} = R_{q1 Q0}).
    * bridge_eval_correct: under the hypotheses of Theorem 2 (keys_ok, inputs noisy with
      plaintexts of norm <= Bm, which the relation R_CKKS enforces) and integral input
      plaintexts, the evaluated ciphertext (c0, c1) satisfies
        q1 * (phi c0 + phi c1 * phi s) = q1 * (phi (ev ms c) + phi err)
      for an integral err of degree < N with ||err||_inf <= snd (Estim c).
    * int_coeffs / bridge_err_list: err as an int list of length N with each |err_i| bounded,
      and phi err = phi of that list, so emb can be taken as phi of the polynomial of a list.
*)

theory CKKS_Bridge
  imports CKKS_Circuit
begin

context negacyclic
begin

definition int_coeffs :: "real poly \<Rightarrow> int list" where
  "int_coeffs p = map (\<lambda>i. round (coeff p i)) [0..<N]"

definition poly_of_ints :: "int list \<Rightarrow> real poly" where
  "poly_of_ints l = (\<Sum>i<length l. monom (of_int (l ! i)) i)"

lemma length_int_coeffs [simp]: "length (int_coeffs p) = N"
  by (simp add: int_coeffs_def)

lemma int_coeffs_bound:
  assumes "ints p" "ninf p \<le> E" "i < N"
  shows "\<bar>real_of_int (int_coeffs p ! i)\<bar> \<le> E"
proof -
  obtain z where z: "coeff p i = of_int z" using assms(1) by (auto simp: ints_def elim!: Ints_cases)
  have "int_coeffs p ! i = z" using assms(3) z by (simp add: int_coeffs_def)
  moreover have "\<bar>coeff p i\<bar> \<le> E" using coeff_le_ninf[OF assms(3), of p] assms(2) by linarith
  ultimately show ?thesis using z by simp
qed

lemma poly_of_int_coeffs:
  assumes "ints p" "degree p < N"
  shows "poly_of_ints (int_coeffs p) = p"
proof -
  have "poly_of_ints (int_coeffs p) = (\<Sum>i<N. monom (coeff p i) i)"
  proof (unfold poly_of_ints_def length_int_coeffs, rule sum.cong[OF refl])
    fix i assume "i \<in> {..<N}"
    then have "coeff p i \<in> \<int>" "i < N" using assms(1) by (auto simp: ints_def)
    then show "monom (of_int (int_coeffs p ! i)) i = monom (coeff p i) i"
      by (auto simp: int_coeffs_def elim!: Ints_cases)
  qed
  also have "\<dots> = p" by (rule reduced_as_sum[OF assms(2), symmetric])
  finally show ?thesis .
qed

end

locale ckks_bridge = ckks_eval +
  fixes phi :: "real poly \<Rightarrow> 'r :: comm_ring_1" and q1 :: 'r and lout :: nat
  assumes phi_add: "ints p \<Longrightarrow> ints q \<Longrightarrow> phi (p + q) = phi p + phi q"
    and phi_mult: "ints p \<Longrightarrow> ints q \<Longrightarrow> phi (p * q) = phi p * phi q"
    and phi_rd: "ints p \<Longrightarrow> phi (rd p) = phi p"
    and phi_cong: "pcong (Qs lout) p q \<Longrightarrow> ints p \<Longrightarrow> ints q \<Longrightarrow> q1 * phi p = q1 * phi q"
begin

lemma ints_diff': "ints p \<Longrightarrow> ints q \<Longrightarrow> ints (p - q)"
proof -
  assume "ints p" "ints q"
  then have "ints (p + smult (-1) q)" by (intro ints_add ints_smult) auto
  then show ?thesis by simp
qed

theorem bridge_eval_correct:
  assumes keys: keys_ok
    and inputs: "length cts = k" "length ms = k"
      "\<And>i. i < k \<Longrightarrow> ct_ok (cts ! i) \<and> noisy (Qs top) s (cts ! i) (ms ! i) Be
                       \<and> degree (ms ! i) < N \<and> ninf (ms ! i) \<le> Bm"
    and ims: "\<And>i. i < k \<Longrightarrow> ints (ms ! i)"
    and c: "wf k c" and lv: "lvl c = lout"
  shows "\<exists>err. ints err \<and> degree err < N \<and> ninf err \<le> snd (estim Bm Be c) \<and>
           q1 * (phi (fst (eval cts c)) + phi (snd (eval cts c)) * phi s) = q1 * (phi (ev ms c) + phi err)"
proof -
  have r: "ct_ok (eval cts c)" "noisy (Qs lout) s (eval cts c) (ev ms c) (snd (estim Bm Be c))"
      "degree (ev ms c) < N"
    using estim_correct[OF keys inputs c] lv by auto
  obtain e where e: "degree e < N" "ninf e \<le> snd (estim Bm Be c)" "pcong (Qs lout) (phase s (eval cts c)) (ev ms c + e)"
    using r(2) by (auto simp: noisy_def)
  have is_: "ints s" using s_ok by (simp add: reduced_def)
  have c01: "ints (fst (eval cts c))" "ints (snd (eval cts c))" using r(1) by (auto simp: ct_ok_def reduced_def)
  have iph: "ints (phase s (eval cts c))" by (rule ints_phase[OF r(1) is_])
  have iev: "ints (ev ms c)" by (rule ints_ev[OF ims c])
  have ime: "ints (ev ms c + e)" by (rule pcong_ints[OF Qs_int e(3) iph])
  have "ev ms c + e - ev ms c = e" by simp
  then have ie: "ints e" using ints_diff'[OF ime iev] by simp
  have "q1 * phi (phase s (eval cts c)) = q1 * phi (ev ms c + e)" by (rule phi_cong[OF e(3) iph ime])
  moreover have "phi (phase s (eval cts c)) = phi (fst (eval cts c)) + phi (snd (eval cts c)) * phi s"
  proof -
    have i2: "ints (snd (eval cts c) * s)" using c01(2) is_ by (rule ints_mult)
    have "phi (phase s (eval cts c)) = phi (fst (eval cts c) + snd (eval cts c) * s)"
      unfolding phase_def by (rule phi_rd) (use c01(1) i2 in auto)
    also have "\<dots> = phi (fst (eval cts c)) + phi (snd (eval cts c) * s)" by (rule phi_add[OF c01(1) i2])
    also have "phi (snd (eval cts c) * s) = phi (snd (eval cts c)) * phi s" by (rule phi_mult[OF c01(2) is_])
    finally show ?thesis .
  qed
  moreover have "phi (ev ms c + e) = phi (ev ms c) + phi e" by (rule phi_add[OF iev ie])
  ultimately show ?thesis using ie e(1,2) by auto
qed

corollary bridge_err_list:
  assumes "ints err" "degree err < N" "ninf err \<le> E"
  shows "length (int_coeffs err) = N \<and> (\<forall>i<N. \<bar>real_of_int (int_coeffs err ! i)\<bar> \<le> E)
         \<and> poly_of_ints (int_coeffs err) = err"
  using int_coeffs_bound[OF assms(1,3)] poly_of_int_coeffs[OF assms(1,2)] by simp

end

end
