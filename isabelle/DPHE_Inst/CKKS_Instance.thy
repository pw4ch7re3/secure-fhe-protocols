(*  Title:      CKKS_Instance.thy
    The hypotheses eval_correct, err_bound, emb_add and len_f of the repaired protocol
    (DPHE/CKKS_Sender_Privacy.thy, locale ckks_dphe) are proved for the concrete CKKS
    evaluation of FHE_CKKS (Theorem 2 = estim_correct, CKKS_Bridge.bridge_eval_correct).
    * The statement is (ek0, rlk, autk, cts); the witness is (s, e_ek, ms).
    * The relation R_CKKS asks: ek0 + s * a = e_ek in R_{Q1}, the bound predicate ok of the
      hint game on (e_ek, s), s reduced with ||s||_1 <= h, keys_ok for the statement's
      evaluation keys (Theorem 2's key hypothesis), k input ciphertexts that are noisy
      encryptions under s of integral plaintexts with ||m_i||_inf <= Bm.
    * Eval is CKKS circuit evaluation; f theta ms is the coefficient list of the exact
      plaintext result ev ms (C theta); err is the error term given by Theorem 2.
    * What remains as hypotheses is only about public parameters: phi is a ring map
      from integer polynomials (the bridge axioms), the moduli and Galois indices are
      admissible, and every circuit is well formed, ends at level lout and has error
      estimate at most tau.
*)

theory CKKS_Instance
  imports FHE_DPHE.CKKS_Sender_Privacy FHE_CKKS.CKKS_Bridge
begin

record ckks_st =
  st_ek0 :: "real poly"
  st_rlk :: "nat \<Rightarrow> ct list"
  st_autk :: "nat \<Rightarrow> nat \<Rightarrow> ct list"
  st_cts :: "ct list"

record ckks_wit =
  w_s :: "real poly"
  w_eek :: "real poly"
  w_ms :: "real poly list"

context negacyclic
begin

lemma poly_of_ints_add:
  assumes "length u = length v"
  shows "poly_of_ints (map2 (+) u v) = poly_of_ints u + poly_of_ints v"
proof -
  have "poly_of_ints (map2 (+) u v) = (\<Sum>i<length u. monom (of_int (u ! i)) i + monom (of_int (v ! i)) i)"
    unfolding poly_of_ints_def using assms
    by (intro sum.cong) (simp_all add: add_monom)
  then show ?thesis unfolding poly_of_ints_def using assms by (simp add: sum.distrib)
qed

lemma ints_poly_of_ints: "ints (poly_of_ints u)"
  unfolding poly_of_ints_def by (intro ints_sum ints_monom) simp

end

locale ckks_inst = negacyclic N
  for N :: nat +
  fixes top :: nat and qs :: "nat \<Rightarrow> real" and P :: real and h :: real
    and gs :: "nat \<Rightarrow> real list" and \<beta>s :: "nat \<Rightarrow> real"
    and decomp :: "nat \<Rightarrow> real poly \<Rightarrow> real poly list"
    and Brlk :: real and T :: "nat set" and Baut :: "nat \<Rightarrow> real"
    and phi :: "real poly \<Rightarrow> 'r :: {comm_ring_1, finite}" and q1 :: 'r and lout :: nat
    and k :: nat and Bm Be :: real and C :: "'\<theta> \<Rightarrow> circ"
    and \<tau> \<epsilon> :: real
    and chi0 chi1 chi2 chi3 :: "'r spmf" and ok :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes q_int: "\<And>i. qs i \<in> \<int>" and q_pos: "\<And>i. 0 < qs i" and P_pos: "0 < P"
    and T_ok: "\<And>t. t \<in> T \<Longrightarrow> odd t \<and> coprime t N"
    and phi_add: "ints p \<Longrightarrow> ints q \<Longrightarrow> phi (p + q) = phi p + phi q"
    and phi_mult: "ints p \<Longrightarrow> ints q \<Longrightarrow> phi (p * q) = phi p * phi q"
    and phi_rd: "ints p \<Longrightarrow> phi (rd p) = phi p"
    and phi_cong: "pcong (ckks_eval.Qs qs lout) p q \<Longrightarrow> ints p \<Longrightarrow> ints q \<Longrightarrow> q1 * phi p = q1 * phi q"
    and C_wf: "ckks_eval.wf N top T k (C \<theta>)"
    and C_lvl: "ckks_eval.lvl top (C \<theta>) = lout"
    and C_err: "snd (ckks_eval.estim N top qs P h gs \<beta>s Brlk Baut Bm Be (C \<theta>)) \<le> \<tau>"
    and \<tau>: "0 < \<tau>" and \<epsilon>: "0 < \<epsilon>"
    and lossless_chi: "lossless_spmf chi0" "lossless_spmf chi1" "lossless_spmf chi2" "lossless_spmf chi3"
begin

definition emb :: "int list \<Rightarrow> 'r" where "emb l = phi (poly_of_ints l)"

definition ev_out :: "'\<theta> \<Rightarrow> real poly list \<Rightarrow> real poly" where
  "ev_out \<theta> ms = ckks_eval.ev N top qs ms (C \<theta>)"

definition ct_out :: "'\<theta> \<Rightarrow> ckks_st \<Rightarrow> ct" where
  "ct_out \<theta> st = ckks_eval.eval N top qs P decomp (st_rlk st) (st_autk st) (st_cts st) (C \<theta>)"

definition eval :: "'\<theta> \<Rightarrow> ckks_st \<Rightarrow> 'r \<times> 'r" where
  "eval \<theta> st = (phi (fst (ct_out \<theta> st)), phi (snd (ct_out \<theta> st)))"

definition f :: "'\<theta> \<Rightarrow> real poly list \<Rightarrow> int list" where
  "f \<theta> ms = int_coeffs (ev_out \<theta> ms)"

definition E :: "'\<theta> \<Rightarrow> real" where
  "E \<theta> = snd (ckks_eval.estim N top qs P h gs \<beta>s Brlk Baut Bm Be (C \<theta>))"

definition rel :: "'r \<Rightarrow> ckks_st \<Rightarrow> ckks_wit \<Rightarrow> bool" where
  "rel a st w \<longleftrightarrow>
     phi (st_ek0 st) + phi (w_s w) * a = phi (w_eek w) \<and> ok (phi (w_eek w)) (phi (w_s w)) \<and>
     reduced (w_s w) \<and> norm1 (w_s w) \<le> h \<and>
     ckks_eval.keys_ok N top qs P (w_s w) gs \<beta>s decomp (st_rlk st) Brlk T (st_autk st) Baut \<and>
     length (st_cts st) = k \<and> length (w_ms w) = k \<and>
     (\<forall>i<k. ct_ok (st_cts st ! i) \<and> noisy (ckks_eval.Qs qs top) (w_s w) (st_cts st ! i) (w_ms w ! i) Be
            \<and> degree (w_ms w ! i) < N \<and> ninf (w_ms w ! i) \<le> Bm \<and> ints (w_ms w ! i))"

definition errp :: "'\<theta> \<Rightarrow> ckks_st \<Rightarrow> ckks_wit \<Rightarrow> real poly" where
  "errp \<theta> st w = (SOME e. ints e \<and> degree e < N \<and> ninf e \<le> E \<theta> \<and>
      q1 * (phi (fst (ct_out \<theta> st)) + phi (snd (ct_out \<theta> st)) * phi (w_s w)) = q1 * (phi (ev_out \<theta> (w_ms w)) + phi e))"

definition err :: "'\<theta> \<Rightarrow> ckks_st \<Rightarrow> ckks_wit \<Rightarrow> int list" where
  "err \<theta> st w = int_coeffs (errp \<theta> st w)"

lemma bridge:
  assumes "reduced s" "norm1 s \<le> h"
  shows "ckks_bridge N qs P s h T phi q1 lout"
proof (unfold_locales)
  show "qs i \<in> \<int>" "0 < qs i" for i by (fact q_int q_pos)+
  show "0 < P" by (fact P_pos)
  show "reduced s" "norm1 s \<le> h" by (fact assms)+
  show "odd t \<and> coprime t N" if "t \<in> T" for t by (rule T_ok[OF that])
  show "phi (p + q) = phi p + phi q" if "ints p" "ints q" for p q by (rule phi_add[OF that])
  show "phi (p * q) = phi p * phi q" if "ints p" "ints q" for p q by (rule phi_mult[OF that])
  show "phi (rd p) = phi p" if "ints p" for p by (rule phi_rd[OF that])
  show "q1 * phi p = q1 * phi q" if "pcong (ckks_eval.Qs qs lout) p q" "ints p" "ints q" for p q
    by (rule phi_cong[OF that])
qed

lemma rel_facts:
  assumes "rel a st w"
  shows "\<exists>e. ints e \<and> degree e < N \<and> ninf e \<le> E \<theta> \<and>
      q1 * (phi (fst (ct_out \<theta> st)) + phi (snd (ct_out \<theta> st)) * phi (w_s w)) = q1 * (phi (ev_out \<theta> (w_ms w)) + phi e)"
    and "ints (ev_out \<theta> (w_ms w))" "degree (ev_out \<theta> (w_ms w)) < N"
proof -
  have r: "reduced (w_s w)" "norm1 (w_s w) \<le> h" using assms by (simp_all add: rel_def)
  interpret b: ckks_bridge N top qs P "w_s w" h gs \<beta>s decomp "st_rlk st" Brlk T "st_autk st" Baut phi q1 lout
    by (rule bridge[OF r])
  have keys: b.keys_ok using assms by (simp add: rel_def)
  have len: "length (st_cts st) = k" "length (w_ms w) = k" using assms by (simp_all add: rel_def)
  have inp: "ct_ok (st_cts st ! i) \<and> noisy (b.Qs top) (w_s w) (st_cts st ! i) (w_ms w ! i) Be
                       \<and> degree (w_ms w ! i) < N \<and> ninf (w_ms w ! i) \<le> Bm" if "i < k" for i
    using assms that by (simp add: rel_def)
  have ims: "ints (w_ms w ! i)" if "i < k" for i using assms that by (simp add: rel_def)
  show "\<exists>e. ints e \<and> degree e < N \<and> ninf e \<le> E \<theta> \<and>
      q1 * (phi (fst (ct_out \<theta> st)) + phi (snd (ct_out \<theta> st)) * phi (w_s w)) = q1 * (phi (ev_out \<theta> (w_ms w)) + phi e)"
    unfolding ct_out_def ev_out_def E_def by (rule b.bridge_eval_correct[OF keys len inp ims C_wf C_lvl])
  show "ints (ev_out \<theta> (w_ms w))" unfolding ev_out_def by (rule b.ints_ev[OF ims C_wf])
  show "degree (ev_out \<theta> (w_ms w)) < N"
    unfolding ev_out_def using b.estim_correct[OF keys len inp C_wf] by simp
qed

lemma errp:
  assumes "rel a st w"
  shows "ints (errp \<theta> st w) \<and> degree (errp \<theta> st w) < N \<and> ninf (errp \<theta> st w) \<le> E \<theta> \<and>
      q1 * (phi (fst (ct_out \<theta> st)) + phi (snd (ct_out \<theta> st)) * phi (w_s w)) = q1 * (phi (ev_out \<theta> (w_ms w)) + phi (errp \<theta> st w))"
  unfolding errp_def by (rule someI_ex[OF rel_facts(1)[OF assms]])

lemma emb_add: "length u = N \<Longrightarrow> length v = N \<Longrightarrow> emb (map2 (+) u v) = emb u + emb v"
  unfolding emb_def by (simp add: poly_of_ints_add phi_add ints_poly_of_ints)

lemma len_f: "length (f \<theta> x) = N"
  by (simp add: f_def)

lemma err_bound: "rel a st w \<Longrightarrow> length (err \<theta> st w) = N \<and> linf (err \<theta> st w) \<le> \<tau>"
proof -
  assume r: "rel a st w"
  have e: "ints (errp \<theta> st w)" "ninf (errp \<theta> st w) \<le> E \<theta>" using errp[OF r] by auto
  have "\<bar>real_of_int x\<bar> \<le> \<tau>" if "x \<in> set (err \<theta> st w)" for x
  proof -
    obtain i where i: "i < N" "x = err \<theta> st w ! i" using \<open>x \<in> set _\<close> by (auto simp: err_def in_set_conv_nth)
    have "\<bar>real_of_int x\<bar> \<le> E \<theta>" unfolding i(2) err_def by (rule int_coeffs_bound[OF e i(1)])
    also have "E \<theta> \<le> \<tau>" unfolding E_def by (rule C_err)
    finally show ?thesis .
  qed
  then show ?thesis using \<tau> by (simp add: err_def linf_le_iff)
qed

lemma eval_correct: "rel a st w \<Longrightarrow>
    q1 * (fst (eval \<theta> st) + snd (eval \<theta> st) * phi (w_s w)) = q1 * emb (map2 (+) (f \<theta> (w_ms w)) (err \<theta> st w))"
proof -
  assume r: "rel a st w"
  have e: "ints (errp \<theta> st w)" "degree (errp \<theta> st w) < N"
    and eq: "q1 * (phi (fst (ct_out \<theta> st)) + phi (snd (ct_out \<theta> st)) * phi (w_s w)) = q1 * (phi (ev_out \<theta> (w_ms w)) + phi (errp \<theta> st w))"
    using errp[OF r] by auto
  have v: "ints (ev_out \<theta> (w_ms w))" "degree (ev_out \<theta> (w_ms w)) < N" using rel_facts(2,3)[OF r] .
  have "emb (map2 (+) (f \<theta> (w_ms w)) (err \<theta> st w)) = emb (f \<theta> (w_ms w)) + emb (err \<theta> st w)"
    by (rule emb_add) (simp_all add: f_def err_def)
  also have "\<dots> = phi (ev_out \<theta> (w_ms w)) + phi (errp \<theta> st w)"
    unfolding emb_def f_def err_def by (simp only: poly_of_int_coeffs[OF v] poly_of_int_coeffs[OF e])
  finally show ?thesis using eq by (simp add: eval_def)
qed

sublocale cd: ckks_dphe N \<tau> \<epsilon> q1 emb chi0 chi1 chi2 chi3 rel "\<lambda>st. phi (st_ek0 st)"
    "\<lambda>w. phi (w_s w)" "\<lambda>w. phi (w_eek w)" w_ms eval f err ok
proof (unfold_locales)
  show "0 < N" by (fact N_pos)
  show "0 < \<tau>" "0 < \<epsilon>" by (fact \<tau> \<epsilon>)+
  show "lossless_spmf chi0" "lossless_spmf chi1" "lossless_spmf chi2" "lossless_spmf chi3"
    by (fact lossless_chi)+
  show "phi (st_ek0 st) + phi (w_s w) * a = phi (w_eek w)" if "rel a st w" for a st w
    using that by (simp add: rel_def)
  show "length (f \<theta> x) = N" for \<theta> x by (rule len_f)
  show "length (err \<theta> st w) = N \<and> linf (err \<theta> st w) \<le> \<tau>" if "rel a st w" for a st w \<theta>
    by (rule err_bound[OF that])
  show "q1 * (fst (eval \<theta> st) + snd (eval \<theta> st) * phi (w_s w)) = q1 * emb (map2 (+) (f \<theta> (w_ms w)) (err \<theta> st w))"
    if "rel a st w" for a st w \<theta> by (rule eval_correct[OF that])
  show "emb (map2 (+) u v) = emb u + emb v" if "length u = N" "length v = N" for u v
    by (rule emb_add[OF that])
  show "ok (phi (w_eek w)) (phi (w_s w))" if "rel a st w" for a st w using that by (simp add: rel_def)
qed

text \<open>Sender privacy of the repaired protocol for concrete CKKS evaluation: the only
  remaining hypothesis on adversaries is the (bounded, adaptive) Hint-RLWE advantage.\<close>

theorem ckks_sender_private:
  "cd.dm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * cd.hint_adv (cd.red \<theta> Z D))"
  by (rule cd.sender_private_repaired)


end

end
