(*  Title:      CKKS_UC.thy
    The repaired CKKS protocol as a case of the general compiler, and its UC-style
    sender's privacy with a proof system in place of the ideal proof functionality.

    1. The locale ckks_dphe of FHE_DPHE (repaired protocol: ek1 from the reference
       string) satisfies the hypotheses of the locale compiler, and the
       re-randomisation advantage is exactly the adaptive Hint-RLWE advantage of the
       reduction red.
    2. With a setup key, an encryption of the witness and a proof checked by V
       (locale ckks_uc), sender's privacy holds for every adversary with a simulator
       fixed before the environment; the slack is
       e^eps * (Hint-RLWE advantage + soundness error).
    3. Theorem 9 of the paper for this protocol: the real executions for adjacent
       sender inputs are (2 + xi/tau) eps close.
*)

theory CKKS_UC
  imports UC_Adversaries FHE_DPHE.CKKS_Sender_Privacy
begin

context ckks_dphe
begin

text \<open>The output that the sender's answer carries: \<open>f + e\<^sub>E\<^sub>v\<^sub>a\<^sub>l + round(t)\<close>.\<close>

definition outm :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> int list spmf" where
  "outm \<theta> st w = lap_mech b (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))"

lemma lap_M_b: "lap_M N \<tau> \<epsilon> f \<theta> x = lap_mech b (f \<theta> x)"
  by (simp add: lap_M_def b_def)

lemma outm_close:
  assumes r: "rel a st w"
  shows "dp_close \<epsilon> 0 (outm \<theta> st w) (lap_M N \<tau> \<epsilon> f \<theta> (x_of w))"
    and "dp_close \<epsilon> 0 (lap_M N \<tau> \<epsilon> f \<theta> (x_of w)) (outm \<theta> st w)"
proof -
  let ?u = "map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)" and ?v = "f \<theta> (x_of w)"
  have le: "length (err \<theta> st w) = N" "linf (err \<theta> st w) \<le> \<tau>" using err_bound[OF r] by simp_all
  have lu: "length ?u = N" "length ?v = N" using le len_f by simp_all
  have d: "\<bar>real_of_int (?u ! i - ?v ! i)\<bar> \<le> \<tau>" "\<bar>real_of_int (?v ! i - ?u ! i)\<bar> \<le> \<tau>" if "i < N" for i
  proof -
    have "err \<theta> st w ! i \<in> set (err \<theta> st w)" using that le(1) by simp
    then have "\<bar>real_of_int (err \<theta> st w ! i)\<bar> \<le> \<tau>" using abs_le_linf le(2) by (meson order_trans)
    then show "\<bar>real_of_int (?u ! i - ?v ! i)\<bar> \<le> \<tau>" "\<bar>real_of_int (?v ! i - ?u ! i)\<bar> \<le> \<tau>"
      using that le(1) len_f by simp_all
  qed
  have l1: "l1_dist ?u ?v \<le> real N * \<tau>" "l1_dist ?v ?u \<le> real N * \<tau>"
    using l1_dist_le_linf[of ?u ?v \<tau>] l1_dist_le_linf[of ?v ?u \<tau>] lu d by simp_all
  have eb: "real N * \<tau> / b = \<epsilon>" using N \<tau> \<epsilon> by (simp add: b_def field_simps)
  have "l1_dist ?u ?v / b \<le> \<epsilon>" "l1_dist ?v ?u / b \<le> \<epsilon>"
    using l1 b_pos eb by (simp_all add: divide_right_mono[of _ _ b, THEN order_trans])
  then show "dp_close \<epsilon> 0 (outm \<theta> st w) (lap_M N \<tau> \<epsilon> f \<theta> (x_of w))"
    and "dp_close \<epsilon> 0 (lap_M N \<tau> \<epsilon> f \<theta> (x_of w)) (outm \<theta> st w)"
    unfolding outm_def lap_M_b
    using lap_mech_dp[OF b_pos, of ?u ?v] lap_mech_dp[OF b_pos, of ?v ?u] lu
    by (auto elim: dp_close_mono)
qed

end

sublocale ckks_dphe \<subseteq> gc: compiler unif rel x_of "lap_M N \<tau> \<epsilon> f" outm sender_out
  "\<lambda>a st w y. sim_out w y" \<epsilon>
proof
  show "0 \<le> \<epsilon>" using \<epsilon> by simp
  show "lossless_spmf (lap_M N \<tau> \<epsilon> f \<theta> x)" for \<theta> x by (simp add: lap_M_b)
  show "dp_close \<epsilon> 0 (outm \<theta> st w) (lap_M N \<tau> \<epsilon> f \<theta> (x_of w))" if "rel a st w" for a st w \<theta>
    using that by (rule outm_close(1))
  show "dp_close \<epsilon> 0 (lap_M N \<tau> \<epsilon> f \<theta> (x_of w)) (outm \<theta> st w)" if "rel a st w" for a st w \<theta>
    using that by (rule outm_close(2))
qed

context ckks_dphe
begin

lemma gc_real: "gc.real_exec \<theta> Z = real_exec \<theta> Z"
  by (simp add: gc.real_exec_def gc.real_tail_def real_exec_def split_def)

lemma gc_post: "gc.post Z = ideal_post Z"
  by (simp add: gc.post_def ideal_post_def)

lemma gc_hyb: "gc.hyb_exec \<theta> Z = hybrid_exec \<theta> Z"
proof -
  have t: "gc.hyb_tail \<theta> Z a r =
           (case r of (st, w, zs) \<Rightarrow> bind_spmf (lap_mech b (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)))
              (ideal_post Z (a, st, w, zs)))" for a r
  proof -
    obtain st w zs where r: "r = (st, w, zs)" by (cases r)
    show ?thesis
      by (simp add: r gc.hyb_tail_def gc_post outm_def ideal_post_def bind_spmf_const
          lossless_weight_spmfD)
  qed
  show ?thesis
    unfolding gc.hyb_exec_def hybrid_exec_def ideal_pre_def t
    by (simp add: split_def)
qed

text \<open>The re-randomisation advantage is the adaptive Hint-RLWE advantage.\<close>

lemma gc_rr_adv: "gc.rr_adv \<theta> Z D = hint_adv (red \<theta> Z D)"
  unfolding gc.rr_adv_def gc_real gc_hyb real_eq_game hybrid_eq_game hint_adv_def ..

text \<open>The repaired protocol in the model of the ideal proof functionality, obtained
  from the general compiler theorem.\<close>

theorem ckks_from_compiler:
  "gc.cm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * hint_adv (red \<theta> Z D))"
  using gc.compiler_sender_private unfolding gc_rr_adv .

end

section \<open>With a proof system\<close>

locale ckks_uc =
  ckks_dphe N \<tau> \<epsilon> q1 emb chi0 chi1 chi2 chi3 rel ek0_of sk_of eek_of x_of eval f err ok +
  trapdoor_ext Setup "spmf_of_set (UNIV :: 'r set)" Enc Dec rel V
  for N :: nat
    and \<tau> \<epsilon> :: real
    and q1 :: "'r :: {comm_ring_1, finite}"
    and emb :: "int list \<Rightarrow> 'r"
    and chi0 chi1 chi2 chi3 :: "'r spmf"
    and rel :: "'r \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and ek0_of :: "'st \<Rightarrow> 'r"
    and sk_of eek_of :: "'w \<Rightarrow> 'r"
    and x_of :: "'w \<Rightarrow> 'x"
    and eval :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'r \<times> 'r"
    and f :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> int list"
    and err :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> int list"
    and ok :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and Setup :: "('pk \<times> 'sk) spmf"
    and Enc :: "'pk \<Rightarrow> 'w \<Rightarrow> 'rnd \<Rightarrow> 'cw"
    and Dec :: "'sk \<Rightarrow> 'cw \<Rightarrow> 'w option"
    and V :: "'pk \<Rightarrow> 'r \<Rightarrow> 'st \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool"

sublocale ckks_uc \<subseteq> uc: uc_compiler "spmf_of_set (UNIV :: 'r set)" rel x_of "lap_M N \<tau> \<epsilon> f" outm sender_out
  "\<lambda>a st w y. sim_out w y" \<epsilon> Setup Enc Dec V
  apply (rule uc_compiler.intro)
    apply (rule gc.compiler_axioms[unfolded unif_def])
   apply (rule trapdoor_ext_axioms)
  apply unfold_locales
  apply simp
  done

context ckks_uc
begin

lemma uc_rr_adv: "uc.rr_adv \<theta> Z D = hint_adv (red \<theta> Z D)"
  using gc_rr_adv[of \<theta> Z D] unfolding unif_def .

text \<open>The slack in terms of the two assumptions: the adaptive Hint-RLWE advantage of
  an explicit reduction and the soundness error of the proof system.\<close>

lemma uc_slack_hint:
  "uc.uc_slack A Z \<theta> D
   = exp \<epsilon> * (hint_adv (red \<theta> (uc.to_env (uc.absorb A Z)) D) + sound_err (fst (uc.absorb A Z)))"
  by (simp add: uc.uc_slack_def uc_rr_adv)

theorem ckks_uc_sender_private:
  "dphe_model.sender_private (lap_M N \<tau> \<epsilon> f)
     (uc.real_uc :: '\<theta> \<Rightarrow> ('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv
                    \<Rightarrow> ('pk, 'r, 'zm, 'zs, 'am, 'o) genv \<Rightarrow> 'o spmf)
     (uc.sim_pre :: ('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv \<Rightarrow> _) uc.sim_post \<epsilon>
     (\<lambda>A Z \<theta> D. exp \<epsilon> * (hint_adv (red \<theta> (uc.to_env (uc.absorb A Z)) D)
                           + sound_err (fst (uc.absorb A Z))))"
  using uc.uc_sender_private_all[where ?'zm = 'zm and ?'as = 'as and ?'am = 'am and ?'zs = 'zs and ?'o = 'o]
  unfolding uc_slack_hint[abs_def] .

text \<open>Theorem 9 for this protocol.\<close>

theorem ckks_uc_dp_prediction:
  fixes A :: "('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv"
    and Z :: "('pk, 'r, 'zm, 'zs, 'am, 'o) genv"
  assumes st: "ro_stable adj N f \<xi>" and a: "adj \<theta> \<theta>'"
  shows "cdp_close ((2 + \<xi> / \<tau>) * \<epsilon>)
           (\<lambda>D. uc.uc_slack A Z \<theta> D + exp (\<epsilon> + \<xi> / \<tau> * \<epsilon>) * uc.uc_slack A Z \<theta>' D)
           (uc.real_uc \<theta> A Z) (uc.real_uc \<theta>' A Z)"
  by (rule thm9[OF st N \<tau> \<epsilon> uc.uc_sender_private_all a])

end

end
