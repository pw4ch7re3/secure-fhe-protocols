(*  Title:      UC_Adversaries.thy
    The UC-style theorem of UC_Style for every adversary.

    UC_Style states sender's privacy for the dummy adversary (the environment speaks
    for the corrupted receiver).  Here an arbitrary adversary A sits between the
    environment and the protocol: it gets the setup, the public value and the
    environment's message, sends the statement, the witness ciphertext and the proof,
    and turns the sender's answer into a message for the environment.  The simulator
    for A runs A inside the trapdoor simulator of UC_Style.  It is fixed before the
    environment.  No property of an execution model is assumed: the absorption of
    the adversary into the environment is proved as an equality of distributions
    (Theorem 6 of the paper), and the replacement of the ideal proof functionality
    by the proof system is UC_Style.real_zk_hybrid (Theorem 7 of the paper).
*)

theory UC_Adversaries
  imports UC_Style
begin

type_synonym ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv =
  "('pk \<Rightarrow> 'a \<Rightarrow> 'zm \<Rightarrow> ('st \<times> 'cw \<times> 'pf \<times> 'as) spmf) \<times> ('as \<Rightarrow> 'ct option \<Rightarrow> 'am spmf)"

type_synonym ('pk, 'a, 'zm, 'zs, 'am, 'o) genv =
  "('pk \<Rightarrow> 'a \<Rightarrow> ('zm \<times> 'zs) spmf) \<times> ('zs \<Rightarrow> 'am \<Rightarrow> 'o spmf)"

context uc_compiler
begin

text \<open>The real execution with adversary \<open>A\<close> and environment \<open>Z\<close>.\<close>

definition real_uc :: "'\<theta> \<Rightarrow> ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                       \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 'o) genv \<Rightarrow> 'o spmf" where
  "real_uc \<theta> A Z =
     bind_spmf Setup (\<lambda>(pk, sk). bind_spmf Src (\<lambda>a.
     bind_spmf (fst Z pk a) (\<lambda>(zm, zs).
     bind_spmf (fst A pk a zm) (\<lambda>(st, cw, pf, as).
     bind_spmf (if V pk a st cw pf then map_spmf Some (sender \<theta> a st) else return_spmf None) (\<lambda>c.
     bind_spmf (snd A as c) (snd Z zs))))))"

text \<open>The adversary absorbed into the environment.\<close>

definition absorb :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                      \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 'o) genv
                      \<Rightarrow> ('pk, 'a, 'st, 'cw, 'pf, 'as \<times> 'zs, 'ct, 'o) uenv" where
  "absorb A Z =
     ((\<lambda>pk a. bind_spmf (fst Z pk a) (\<lambda>(zm, zs).
         map_spmf (\<lambda>(st, cw, pf, as). (st, cw, pf, (as, zs))) (fst A pk a zm))),
      \<lambda>(as, zs) c. bind_spmf (snd A as c) (snd Z zs))"

lemma real_uc_absorb: "real_uc \<theta> A Z = real_zk \<theta> (absorb A Z)"
  unfolding real_uc_def real_zk_def exec_def g1_def absorb_def
  by (simp add: bind_map_spmf map_spmf_conv_bind_spmf o_def split_def if_distrib if_distribR
      cong: if_cong)

text \<open>The simulator for \<open>A\<close>: its run before and after the call of the functionality.\<close>

definition sim_pre :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                       \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 'o) genv
                       \<Rightarrow> ('x \<times> ('a \<times> 'st \<times> 'w \<times> bool \<times> ('as \<times> 'zs))) spmf" where
  "sim_pre A Z = upre (absorb A Z)"

definition sim_post :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                        \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 'o) genv
                        \<Rightarrow> 'a \<times> 'st \<times> 'w \<times> bool \<times> ('as \<times> 'zs) \<Rightarrow> 'y \<Rightarrow> 'o spmf" where
  "sim_post A Z = upost (absorb A Z)"

definition uc_slack :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                        \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 'o) genv \<Rightarrow> '\<theta> \<Rightarrow> ('o \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "uc_slack A Z \<theta> D = exp \<epsilon> * (rr_adv \<theta> (to_env (absorb A Z)) D + sound_err (fst (absorb A Z)))"

lemma uc_close:
  fixes A :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv"
    and Z :: "('pk, 'a, 'zm, 'zs, 'am, 'o) genv"
  shows "cdp_close \<epsilon> (uc_slack A Z \<theta>) (real_uc \<theta> A Z)
           (dphe_model.ideal_exec M sim_pre sim_post \<theta> A Z)"
    and "cdp_close \<epsilon> (uc_slack A Z \<theta>)
           (dphe_model.ideal_exec M sim_pre sim_post \<theta> A Z) (real_uc \<theta> A Z)"
proof -
  have id: "dphe_model.ideal_exec M sim_pre sim_post \<theta> A Z = um.ideal_exec \<theta> () (absorb A Z)"
    by (simp add: dphe_model.ideal_exec_def sim_pre_def sim_post_def)
  from uc_sender_private[unfolded um.sender_private_def, THEN spec[where x = "()"]]
  obtain S :: unit where S0:
    "\<forall>(Z' :: ('pk, 'a, 'st, 'cw, 'pf, 'as \<times> 'zs, 'ct, 'o) uenv) \<theta>'.
       cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rr_adv \<theta>' (to_env Z') D + sound_err (fst Z')))
         (real_zk \<theta>' Z') (um.ideal_exec \<theta>' S Z') \<and>
       cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rr_adv \<theta>' (to_env Z') D + sound_err (fst Z')))
         (um.ideal_exec \<theta>' S Z') (real_zk \<theta>' Z')" ..
  note S = S0[rule_format, THEN conjunct1, of \<theta> "absorb A Z"]
           S0[rule_format, THEN conjunct2, of \<theta> "absorb A Z"]
  have u: "S = ()" by simp
  show "cdp_close \<epsilon> (uc_slack A Z \<theta>) (real_uc \<theta> A Z)
           (dphe_model.ideal_exec M sim_pre sim_post \<theta> A Z)"
    unfolding id real_uc_absorb uc_slack_def using S(1) unfolding u .
  show "cdp_close \<epsilon> (uc_slack A Z \<theta>)
           (dphe_model.ideal_exec M sim_pre sim_post \<theta> A Z) (real_uc \<theta> A Z)"
    unfolding id real_uc_absorb uc_slack_def using S(2) unfolding u .
qed

text \<open>Definition 11 with its quantifiers: for every adversary there is a simulator
  such that for every environment and every \<open>\<theta>\<close> both directions hold.\<close>

theorem uc_sender_private_all:
  "dphe_model.sender_private M
     (real_uc :: '\<theta> \<Rightarrow> ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                 \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 'o) genv \<Rightarrow> 'o spmf)
     (sim_pre :: ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv \<Rightarrow> _) sim_post \<epsilon> uc_slack"
  unfolding dphe_model.sender_private_def
proof (intro allI)
  fix A :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv"
  show "\<exists>S :: ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv.
          \<forall>(Z :: ('pk, 'a, 'zm, 'zs, 'am, 'o) genv) \<theta>.
            cdp_close \<epsilon> (uc_slack A Z \<theta>) (real_uc \<theta> A Z)
              (dphe_model.ideal_exec M sim_pre sim_post \<theta> S Z) \<and>
            cdp_close \<epsilon> (uc_slack A Z \<theta>)
              (dphe_model.ideal_exec M sim_pre sim_post \<theta> S Z) (real_uc \<theta> A Z)"
  proof (rule exI[of _ A], intro allI conjI)
    fix Z :: "('pk, 'a, 'zm, 'zs, 'am, 'o) genv" and \<theta> :: '\<theta>
    show "cdp_close \<epsilon> (uc_slack A Z \<theta>) (real_uc \<theta> A Z)
            (dphe_model.ideal_exec M sim_pre sim_post \<theta> A Z)"
      by (rule uc_close(1))
    show "cdp_close \<epsilon> (uc_slack A Z \<theta>)
            (dphe_model.ideal_exec M sim_pre sim_post \<theta> A Z) (real_uc \<theta> A Z)"
      by (rule uc_close(2))
  qed
qed

end

end
