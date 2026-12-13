(*  Title:      CKKS_RLWE_Instance.thy
    Both instances together: Eval is concrete CKKS circuit evaluation (CKKS_Instance) and
    the hint distributions are discrete Gaussian images, so that Theorem 1
    (FHE_HintRLWE) replaces the Hint-RLWE assumption (Hint_Instance).  The sender-privacy
    bound of the repaired protocol then has RLWE as its only hardness assumption, and the
    remaining hypotheses are about public parameters only (ring_hint's Gaussian and
    embedding conditions, the bridge map phi, admissible moduli, Galois indices and circuits).
*)

theory CKKS_RLWE_Instance
  imports CKKS_Instance Hint_Instance
begin

locale ckks_rlwe_inst = ring_hint embz sig ss sf se sg Bs Be t lift ok + negacyclic N
  for embz :: "('n::finite \<Rightarrow> int) \<Rightarrow> 'r::{comm_ring_1, finite}"
    and sig ss sf se sg Bs Be t :: real
    and lift :: "'r \<Rightarrow> nat \<Rightarrow> int" and ok :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and N :: nat +
  fixes top :: nat and qs :: "nat \<Rightarrow> real" and P :: real and h :: real
    and gs :: "nat \<Rightarrow> real list" and \<beta>s :: "nat \<Rightarrow> real"
    and decomp :: "nat \<Rightarrow> real poly \<Rightarrow> real poly list"
    and Brlk :: real and T :: "nat set" and Baut :: "nat \<Rightarrow> real"
    and phi :: "real poly \<Rightarrow> 'r" and q1 :: 'r and lout :: nat
    and k :: nat and Bm Bin :: real and C :: "'\<theta> \<Rightarrow> circ"
    and \<tau> \<epsilon> :: real
  assumes q_int: "\<And>i. qs i \<in> \<int>" and q_pos: "\<And>i. 0 < qs i" and P_pos: "0 < P"
    and T_ok: "\<And>t. t \<in> T \<Longrightarrow> odd t \<and> coprime t N"
    and phi_add: "ints (x :: real poly) \<Longrightarrow> ints y \<Longrightarrow> phi (x + y) = phi x + phi y"
    and phi_mult: "ints x \<Longrightarrow> ints y \<Longrightarrow> phi (x * y) = phi x * phi y"
    and phi_rd: "ints x \<Longrightarrow> phi (rd x) = phi x"
    and phi_cong: "pcong (ckks_eval.Qs qs lout) x y \<Longrightarrow> ints x \<Longrightarrow> ints y \<Longrightarrow> q1 * phi x = q1 * phi y"
    and C_wf: "ckks_eval.wf N top T k (C \<theta>)"
    and C_lvl: "ckks_eval.lvl top (C \<theta>) = lout"
    and C_err: "snd (ckks_eval.estim N top qs P h gs \<beta>s Brlk Baut Bm Bin (C \<theta>)) \<le> \<tau>"
    and \<tau>: "0 < \<tau>" and \<epsilon>: "0 < \<epsilon>"
begin

sublocale ci: ckks_inst N top qs P h gs \<beta>s decomp Brlk T Baut phi q1 lout k Bm Bin C \<tau> \<epsilon>
  chi0 chi1 chi2 chi3 ok
proof (unfold_locales)
  show "qs i \<in> \<int>" "0 < qs i" for i by (fact q_int q_pos)+
  show "0 < P" by (fact P_pos)
  show "odd t \<and> coprime t N" if "t \<in> T" for t by (rule T_ok[OF that])
  show "phi (x + y) = phi x + phi y" if "ints x" "ints y" for x y by (rule phi_add[OF that])
  show "phi (x * y) = phi x * phi y" if "ints x" "ints y" for x y by (rule phi_mult[OF that])
  show "phi (rd x) = phi x" if "ints x" for x by (rule phi_rd[OF that])
  show "q1 * phi x = q1 * phi y" if "pcong (ckks_eval.Qs qs lout) x y" "ints x" "ints y" for x y
    by (rule phi_cong[OF that])
  show "ckks_eval.wf N top T k (C \<theta>)" for \<theta> by (rule C_wf)
  show "ckks_eval.lvl top (C \<theta>) = lout" for \<theta> by (rule C_lvl)
  show "snd (ckks_eval.estim N top qs P h gs \<beta>s Brlk Baut Bm Bin (C \<theta>)) \<le> \<tau>" for \<theta> by (rule C_err)
  show "0 < \<tau>" "0 < \<epsilon>" by (fact \<tau> \<epsilon>)+
  show "lossless_spmf chi0" "lossless_spmf chi1" "lossless_spmf chi2" "lossless_spmf chi3"
    by (simp_all add: chi0_def chi1_def chi2_def chi3_def)
qed

lemma hint_adv_eq: "ci.cd.hint_adv A = rhint_adv A"
  unfolding ci.cd.hint_adv_def rhint_adv_def ci.cd.hint_game_def rhint_game_def ci.cd.clamp_def clamp_def ci.cd.unif_def
  by (rule refl)

text \<open>Sender privacy of the repaired protocol with concrete CKKS evaluation, from RLWE alone:
  for every environment the simulator is the dummy one, and the slack is \<open>e^\<epsilon>\<close> times the
  RLWE advantage of an explicit reduction plus the statistical term of Theorem 1.\<close>

theorem ckks_sender_private_rlwe:
  "ci.cd.dm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * (rlwe_adv (red (zadv (ci.cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))))"
  unfolding ci.cd.dm.sender_private_def
proof (intro allI exI[where x = "()"] conjI)
  fix Z \<theta>
  have le: "exp \<epsilon> * ci.cd.hint_adv (ci.cd.red \<theta> Z D) \<le> exp \<epsilon> * (rlwe_adv (red (zadv (ci.cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n))))" for D
    unfolding hint_adv_eq by (rule mult_left_mono[OF thm1_ring]) simp
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rlwe_adv (red (zadv (ci.cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))))
          (ci.cd.real_exec \<theta> Z) (ci.cd.dm.ideal_exec \<theta> () Z)"
    by (rule cdp_close_mono[OF ci.cd.repaired_close(1) order_refl le])
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rlwe_adv (red (zadv (ci.cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))))
          (ci.cd.dm.ideal_exec \<theta> () Z) (ci.cd.real_exec \<theta> Z)"
    by (rule cdp_close_mono[OF ci.cd.repaired_close(2) order_refl le])
qed

end

end
