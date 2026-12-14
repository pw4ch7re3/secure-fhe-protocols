(*  Title:      General_Compiler.thy
    F2: the DPHE compiler as a scheme-independent theorem.

    Interface.
      Src       source of the public value that the security proof needs to be random
                (not chosen by the receiver, see General_Impossibility);
      rel       the relation checked on the receiver's statement and witness;
      sender    the sender's answer;
      M         the ideal mechanism, out the mechanism applied to the value that the
                answer really carries (function value plus evaluation error);
      sim       the simulated answer for a given output.
    Hypotheses.
      mech      for statements in the relation, out and M are (eps, 0)-close in both
                directions (error bound + DP mechanism);
      the re-randomisation advantage rr_adv: how well the environment tells the real
      answer from the simulated answer on the real output.  For CKKS this is bounded
      by an adaptive Hint-RLWE advantage (session FHE_DPHE).
    Conclusion.  Sender's privacy (Definition 11, dummy adversary, witness given to the
    relation check) with slack e^eps * rr_adv.
*)

theory General_Compiler
  imports FHE_DPHE.DPHE_Definition
begin

type_synonym ('a, 'st, 'w, 'zs, 'ct, 'o) cenv =
  "('a \<Rightarrow> ('st \<times> 'w \<times> 'zs) spmf) \<times> ('zs \<Rightarrow> 'ct option \<Rightarrow> 'o spmf)"

locale compiler =
  fixes Src :: "'a spmf"
    and rel :: "'a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and x_of :: "'w \<Rightarrow> 'x"
    and M :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> 'y spmf"
    and out :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> 'y spmf"
    and sender :: "'\<theta> \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'ct spmf"
    and sim :: "'a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> 'y \<Rightarrow> 'ct spmf"
    and \<epsilon> :: real
  assumes eps: "0 \<le> \<epsilon>"
    and lossless_M: "lossless_spmf (M \<theta> x)"
    and mech: "rel a st w \<Longrightarrow> dp_close \<epsilon> 0 (out \<theta> st w) (M \<theta> (x_of w))"
    and mech': "rel a st w \<Longrightarrow> dp_close \<epsilon> 0 (M \<theta> (x_of w)) (out \<theta> st w)"
begin

definition real_tail :: "'\<theta> \<Rightarrow> ('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> 'a \<Rightarrow> 'st \<times> 'w \<times> 'zs \<Rightarrow> 'o spmf" where
  "real_tail \<theta> Z a = (\<lambda>(st, w, zs).
     if rel a st w then bind_spmf (sender \<theta> a st) (\<lambda>ct. snd Z zs (Some ct)) else snd Z zs None)"

definition post :: "('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> 'a \<times> 'st \<times> 'w \<times> 'zs \<Rightarrow> 'y \<Rightarrow> 'o spmf" where
  "post Z = (\<lambda>(a, st, w, zs) y.
     if rel a st w then bind_spmf (sim a st w y) (\<lambda>ct. snd Z zs (Some ct)) else snd Z zs None)"

definition real_exec :: "'\<theta> \<Rightarrow> ('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> 'o spmf" where
  "real_exec \<theta> Z = bind_spmf Src (\<lambda>a. bind_spmf (fst Z a) (real_tail \<theta> Z a))"

definition hyb_tail :: "'\<theta> \<Rightarrow> ('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> 'a \<Rightarrow> 'st \<times> 'w \<times> 'zs \<Rightarrow> 'o spmf" where
  "hyb_tail \<theta> Z a = (\<lambda>(st, w, zs).
     if rel a st w then bind_spmf (out \<theta> st w) (post Z (a, st, w, zs)) else snd Z zs None)"

text \<open>The hybrid: the simulated answer on the real output.\<close>

definition hyb_exec :: "'\<theta> \<Rightarrow> ('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> 'o spmf" where
  "hyb_exec \<theta> Z = bind_spmf Src (\<lambda>a. bind_spmf (fst Z a) (hyb_tail \<theta> Z a))"

definition pre :: "('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> ('x \<times> ('a \<times> 'st \<times> 'w \<times> 'zs)) spmf" where
  "pre Z = bind_spmf Src (\<lambda>a. bind_spmf (fst Z a) (\<lambda>(st, w, zs). return_spmf (x_of w, (a, st, w, zs))))"

sublocale cm: dphe_model "\<lambda>_ _. True" M "\<lambda>\<theta> (_ :: unit) Z. real_exec \<theta> Z"
  "\<lambda>(_ :: unit) Z. pre Z" "\<lambda>(_ :: unit) Z. post Z" .

definition ideal_tail :: "'\<theta> \<Rightarrow> ('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> 'a \<Rightarrow> 'st \<times> 'w \<times> 'zs \<Rightarrow> 'o spmf" where
  "ideal_tail \<theta> Z a = (\<lambda>(st, w, zs). bind_spmf (M \<theta> (x_of w)) (post Z (a, st, w, zs)))"

lemma ideal_exec_tail:
  "cm.ideal_exec \<theta> () Z = bind_spmf Src (\<lambda>a. bind_spmf (fst Z a) (ideal_tail \<theta> Z a))"
  by (simp add: dphe_model.ideal_exec_def pre_def ideal_tail_def split_def)

text \<open>The advantage in the re-randomisation game.\<close>

definition rr_adv :: "'\<theta> \<Rightarrow> ('a, 'st, 'w, 'zs, 'ct, 'o) cenv \<Rightarrow> ('o \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "rr_adv \<theta> Z D = \<bar>accept (real_exec \<theta> Z) D - accept (hyb_exec \<theta> Z) D\<bar>"

lemma real_hyb:
  "cdp_close 0 (rr_adv \<theta> Z) (real_exec \<theta> Z) (hyb_exec \<theta> Z)"
  "cdp_close 0 (rr_adv \<theta> Z) (hyb_exec \<theta> Z) (real_exec \<theta> Z)"
proof -
  have a: "x \<le> exp 0 * y + \<bar>x - y\<bar>" "y \<le> exp 0 * x + \<bar>x - y\<bar>" for x y :: real by simp_all
  show "cdp_close 0 (rr_adv \<theta> Z) (real_exec \<theta> Z) (hyb_exec \<theta> Z)"
    unfolding cdp_close_def rr_adv_def by (intro allI a(1))
  show "cdp_close 0 (rr_adv \<theta> Z) (hyb_exec \<theta> Z) (real_exec \<theta> Z)"
    unfolding cdp_close_def rr_adv_def by (intro allI a(2))
qed

lemma tails:
  "dp_close \<epsilon> 0 (hyb_tail \<theta> Z a r) (ideal_tail \<theta> Z a r)"
  "dp_close \<epsilon> 0 (ideal_tail \<theta> Z a r) (hyb_tail \<theta> Z a r)"
proof -
  obtain st w zs where r: "r = (st, w, zs)" by (cases r)
  show "dp_close \<epsilon> 0 (hyb_tail \<theta> Z a r) (ideal_tail \<theta> Z a r)"
  proof (cases "rel a st w")
    case True
    then show ?thesis
      unfolding r hyb_tail_def ideal_tail_def using dp_close_bind[OF mech[OF True]] by simp
  next
    case False
    then have "ideal_tail \<theta> Z a r = snd Z zs None"
      using lossless_M by (simp add: r ideal_tail_def post_def bind_spmf_const lossless_weight_spmfD)
    moreover have "hyb_tail \<theta> Z a r = snd Z zs None" using False by (simp add: r hyb_tail_def)
    ultimately show ?thesis using eps by (simp add: dp_close_refl)
  qed
  show "dp_close \<epsilon> 0 (ideal_tail \<theta> Z a r) (hyb_tail \<theta> Z a r)"
  proof (cases "rel a st w")
    case True
    then show ?thesis
      unfolding r hyb_tail_def ideal_tail_def using dp_close_bind[OF mech'[OF True]] by simp
  next
    case False
    then have "ideal_tail \<theta> Z a r = snd Z zs None"
      using lossless_M by (simp add: r ideal_tail_def post_def bind_spmf_const lossless_weight_spmfD)
    moreover have "hyb_tail \<theta> Z a r = snd Z zs None" using False by (simp add: r hyb_tail_def)
    ultimately show ?thesis using eps by (simp add: dp_close_refl)
  qed
qed

lemma hyb_ideal:
  "dp_close \<epsilon> 0 (hyb_exec \<theta> Z) (cm.ideal_exec \<theta> () Z)"
  "dp_close \<epsilon> 0 (cm.ideal_exec \<theta> () Z) (hyb_exec \<theta> Z)"
  unfolding hyb_exec_def ideal_exec_tail
  by (intro dp_close_bind_cont tails order_refl)+

theorem compiler_close:
  "cdp_close \<epsilon> (rr_adv \<theta> Z) (real_exec \<theta> Z) (cm.ideal_exec \<theta> () Z)"
  "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * rr_adv \<theta> Z D) (cm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
proof -
  have "cdp_close (0 + \<epsilon>) (\<lambda>D. rr_adv \<theta> Z D + exp 0 * 0) (real_exec \<theta> Z) (cm.ideal_exec \<theta> () Z)"
    by (rule cdp_close_trans[OF real_hyb(1)]) (simp add: cdp_close_const_iff hyb_ideal(1))
  then show "cdp_close \<epsilon> (rr_adv \<theta> Z) (real_exec \<theta> Z) (cm.ideal_exec \<theta> () Z)" by simp
  have "cdp_close (\<epsilon> + 0) (\<lambda>D. 0 + exp \<epsilon> * rr_adv \<theta> Z D) (cm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
    by (rule cdp_close_trans[OF _ real_hyb(2)]) (simp add: cdp_close_const_iff hyb_ideal(2))
  then show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * rr_adv \<theta> Z D) (cm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)" by simp
qed

theorem compiler_sender_private:
  "cm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * rr_adv \<theta> Z D)"
  unfolding cm.sender_private_def
proof (intro allI exI[where x = "()"] conjI)
  fix Z :: "('a, 'st, 'w, 'zs, 'ct, 'o) cenv" and \<theta> :: '\<theta>
  have "rr_adv \<theta> Z D \<le> exp \<epsilon> * rr_adv \<theta> Z D" for D
  proof -
    have "0 \<le> rr_adv \<theta> Z D" by (simp add: rr_adv_def)
    moreover have "1 \<le> exp \<epsilon>" using eps by simp
    ultimately show ?thesis by (simp add: mult_le_cancel_right1)
  qed
  then show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * rr_adv \<theta> Z D) (real_exec \<theta> Z) (cm.ideal_exec \<theta> () Z)"
    by (rule cdp_close_mono[OF compiler_close(1) order_refl])
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * rr_adv \<theta> Z D) (cm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
    by (rule compiler_close(2))
qed

text \<open>With a bound on the re-randomisation advantage (a reduction to a hardness game).\<close>

corollary compiler_sender_private_bound:
  assumes "\<And>\<theta> (Z :: ('a, 'st, 'w, 'zs, 'ct, 'o) cenv) D. rr_adv \<theta> Z D \<le> g Z \<theta> D"
  shows "cm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * g Z \<theta> D)"
  unfolding cm.sender_private_def
proof (intro allI exI[where x = "()"] conjI)
  fix Z :: "('a, 'st, 'w, 'zs, 'ct, 'o) cenv" and \<theta> :: '\<theta>
  have le: "exp \<epsilon> * rr_adv \<theta> Z D \<le> exp \<epsilon> * g Z \<theta> D" for D
    by (rule mult_left_mono[OF assms]) simp
  have le1: "rr_adv \<theta> Z D \<le> exp \<epsilon> * g Z \<theta> D" for D
  proof -
    have "0 \<le> rr_adv \<theta> Z D" by (simp add: rr_adv_def)
    moreover have "1 \<le> exp \<epsilon>" using eps by simp
    ultimately have "rr_adv \<theta> Z D \<le> exp \<epsilon> * rr_adv \<theta> Z D" by (simp add: mult_le_cancel_right1)
    then show ?thesis using le[of D] by linarith
  qed
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * g Z \<theta> D) (real_exec \<theta> Z) (cm.ideal_exec \<theta> () Z)"
    by (rule cdp_close_mono[OF compiler_close(1) order_refl le1])
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * g Z \<theta> D) (cm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
    by (rule cdp_close_mono[OF compiler_close(2) order_refl le])
qed

end

end
