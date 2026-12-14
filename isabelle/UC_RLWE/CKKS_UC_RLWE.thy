(*  Title:      CKKS_UC_RLWE.thy
    The UC-style sender's privacy of the repaired CKKS protocol with RLWE as its
    hardness assumption.

    FHE_KeyAttack.CKKS_UC states the slack with the adaptive Hint-RLWE advantage.
    FHE_DPHE_Inst.Hint_Instance (Theorem 1 of the paper, session FHE_HintRLWE) bounds
    that advantage, for Gaussian hint distributions, by an RLWE advantage plus a
    statistical term.  Together: for every adversary corrupting the receiver there is
    a simulator, fixed before the environment, with slack
      e^eps * (RLWE advantage + statistical term of Theorem 1 + soundness error).
*)

theory CKKS_UC_RLWE
  imports FHE_KeyAttack.CKKS_UC FHE_DPHE_Inst.Hint_Instance
begin

locale ckks_uc_rlwe =
  ckks_dphe_rlwe embz sig ss sf se sg Bs Be t lift ok N \<tau> \<epsilon> q1 emb rel ek0_of sk_of eek_of x_of eval f err +
  trapdoor_ext Setup "spmf_of_set (UNIV :: 'r set)" Enc Dec rel V
  for embz :: "('n::finite \<Rightarrow> int) \<Rightarrow> 'r::{comm_ring_1, finite}"
    and sig ss sf se sg Bs Be t :: real
    and lift :: "'r \<Rightarrow> nat \<Rightarrow> int" and ok :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and N :: nat
    and \<tau> \<epsilon> :: real
    and q1 :: 'r
    and emb :: "int list \<Rightarrow> 'r"
    and rel :: "'r \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and ek0_of :: "'st \<Rightarrow> 'r"
    and sk_of eek_of :: "'w \<Rightarrow> 'r"
    and x_of :: "'w \<Rightarrow> 'x"
    and eval :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'r \<times> 'r"
    and f :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> int list"
    and err :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> int list"
    and Setup :: "('pk \<times> 'sk) spmf"
    and Enc :: "'pk \<Rightarrow> 'w \<Rightarrow> 'rnd \<Rightarrow> 'cw"
    and Dec :: "'sk \<Rightarrow> 'cw \<Rightarrow> 'w option"
    and V :: "'pk \<Rightarrow> 'r \<Rightarrow> 'st \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool"
begin

sublocale cu: ckks_uc N \<tau> \<epsilon> q1 emb chi0 chi1 chi2 chi3 rel ek0_of sk_of eek_of x_of eval f err ok
  Setup Enc Dec V
  by (rule ckks_uc.intro[OF cd.ckks_dphe_axioms trapdoor_ext_axioms])

definition stat :: real where
  "stat = 1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n))"

definition rlwe_slack ::
  "('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv \<Rightarrow> ('pk, 'r, 'zm, 'zs, 'am, 'o) genv
   \<Rightarrow> '\<theta> \<Rightarrow> ('o \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "rlwe_slack A Z \<theta> D =
     exp \<epsilon> * (rlwe_adv (red (zadv (cd.red \<theta> (cu.uc.to_env (cu.uc.absorb A Z)) D))) + stat
              + sound_err (fst (cu.uc.absorb A Z)))"

lemma slack_le:
  fixes A :: "('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv"
    and Z :: "('pk, 'r, 'zm, 'zs, 'am, 'o) genv"
  shows "cu.uc.uc_slack A Z \<theta> D \<le> rlwe_slack A Z \<theta> D"
proof -
  have "cd.hint_adv (cd.red \<theta> (cu.uc.to_env (cu.uc.absorb A Z)) D)
        \<le> rlwe_adv (red (zadv (cd.red \<theta> (cu.uc.to_env (cu.uc.absorb A Z)) D))) + stat"
    unfolding hint_adv_eq stat_def by (rule thm1_ring)
  then show ?thesis
    unfolding cu.uc_slack_hint rlwe_slack_def
    by (intro mult_left_mono) simp_all
qed

theorem ckks_uc_sender_private_rlwe:
  "dphe_model.sender_private (lap_M N \<tau> \<epsilon> f)
     (cu.uc.real_uc :: '\<theta> \<Rightarrow> ('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv
                       \<Rightarrow> ('pk, 'r, 'zm, 'zs, 'am, 'o) genv \<Rightarrow> 'o spmf)
     (cu.uc.sim_pre :: ('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv \<Rightarrow> _) cu.uc.sim_post \<epsilon>
     rlwe_slack"
  unfolding dphe_model.sender_private_def
proof (intro allI)
  fix A :: "('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv"
  show "\<exists>S :: ('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv.
          \<forall>(Z :: ('pk, 'r, 'zm, 'zs, 'am, 'o) genv) \<theta>.
            cdp_close \<epsilon> (rlwe_slack A Z \<theta>) (cu.uc.real_uc \<theta> A Z)
              (dphe_model.ideal_exec (lap_M N \<tau> \<epsilon> f) cu.uc.sim_pre cu.uc.sim_post \<theta> S Z) \<and>
            cdp_close \<epsilon> (rlwe_slack A Z \<theta>)
              (dphe_model.ideal_exec (lap_M N \<tau> \<epsilon> f) cu.uc.sim_pre cu.uc.sim_post \<theta> S Z)
              (cu.uc.real_uc \<theta> A Z)"
  proof (rule exI[of _ A], intro allI conjI)
    fix Z :: "('pk, 'r, 'zm, 'zs, 'am, 'o) genv" and \<theta> :: '\<theta>
    show "cdp_close \<epsilon> (rlwe_slack A Z \<theta>) (cu.uc.real_uc \<theta> A Z)
            (dphe_model.ideal_exec (lap_M N \<tau> \<epsilon> f) cu.uc.sim_pre cu.uc.sim_post \<theta> A Z)"
      by (rule cdp_close_mono[OF cu.uc.uc_close(1) order_refl slack_le])
    show "cdp_close \<epsilon> (rlwe_slack A Z \<theta>)
            (dphe_model.ideal_exec (lap_M N \<tau> \<epsilon> f) cu.uc.sim_pre cu.uc.sim_post \<theta> A Z)
            (cu.uc.real_uc \<theta> A Z)"
      by (rule cdp_close_mono[OF cu.uc.uc_close(2) order_refl slack_le])
  qed
qed

text \<open>Theorem 9 of the paper for this protocol, from RLWE.\<close>

theorem ckks_uc_dp_prediction_rlwe:
  fixes A :: "('pk, 'r, 'zm, 'st, 'cw, 'pf, 'as, 'r \<times> 'r, 'am) uadv"
    and Z :: "('pk, 'r, 'zm, 'zs, 'am, 'o) genv"
  assumes st: "ro_stable adj N f \<xi>" and a: "adj \<theta> \<theta>'"
  shows "cdp_close ((2 + \<xi> / \<tau>) * \<epsilon>)
           (\<lambda>D. rlwe_slack A Z \<theta> D + exp (\<epsilon> + \<xi> / \<tau> * \<epsilon>) * rlwe_slack A Z \<theta>' D)
           (cu.uc.real_uc \<theta> A Z) (cu.uc.real_uc \<theta>' A Z)"
  by (rule thm9[OF st N \<tau> \<epsilon> ckks_uc_sender_private_rlwe a])

end

end
