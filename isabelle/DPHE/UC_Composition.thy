(*  Title:      UC_Composition.thy
    Theorems 6 (completeness of the dummy adversary) and 7 (subprotocol
    composition) of the reference paper, for sender's privacy with the concrete
    closeness notion.  As in the paper, the properties of the UC execution model
    that the proofs use are hypotheses: (6) an adversary can be absorbed into the
    environment, and a simulator for the dummy adversary composed with the
    adversary is a simulator; (7) the universal composition theorem for the
    subprotocol.  For the repaired CKKS protocol these hypotheses are discharged in
    CKKS_Sender_Privacy (Theorem 6 instance).
*)

theory UC_Composition
  imports DPHE_Definition
begin

lemma cdp_close_0_slack_nonneg:
  assumes "cdp_close 0 u p q" "cdp_close 0 u q p"
  shows "0 \<le> u D"
proof -
  have "accept p D \<le> accept q D + u D" "accept q D \<le> accept p D + u D"
    using assms by (simp_all add: cdp_close_def)
  then show ?thesis by linarith
qed

lemma slack_le1:
  fixes x y a e :: real
  assumes "0 \<le> x" "0 \<le> y"
  shows "x + exp 0 * a + exp (0 + e) * y \<le> a + (1 + exp e) * (x + y)"
proof -
  have "0 \<le> exp e * x" using assms(1) by simp
  then show ?thesis using assms by (simp only: exp_zero add_0_left mult_1 distrib_left distrib_right; linarith?)
qed

lemma slack_le2:
  fixes x y a e :: real
  assumes "0 \<le> x" "0 \<le> y"
  shows "y + exp 0 * a + exp (0 + e) * x \<le> a + (1 + exp e) * (x + y)"
proof -
  have "0 \<le> exp e * y" using assms(2) by simp
  then show ?thesis using assms by (simp only: exp_zero add_0_left mult_1 distrib_left distrib_right; linarith?)
qed

lemma slack_le3:
  fixes u a e :: real
  assumes "0 \<le> u"
  shows "u + exp 0 * a \<le> a + (1 + exp e) * u" and "a + exp e * u \<le> a + (1 + exp e) * u"
proof -
  have "0 \<le> exp e * u" using assms by simp
  then show "u + exp 0 * a \<le> a + (1 + exp e) * u" using assms by (simp add: distrib_right)
  show "a + exp e * u \<le> a + (1 + exp e) * u" using assms by (simp add: distrib_right)
qed

context dphe_model
begin

section \<open>Theorem 6: completeness of the dummy adversary\<close>

theorem dummy_adversary_complete:
  fixes Astar :: 'adv and Sstar :: 'sim
    and comp_env :: "'adv \<Rightarrow> 'env \<Rightarrow> 'env" and comp_sim :: "'sim \<Rightarrow> 'adv \<Rightarrow> 'sim"
  assumes absorb_real:
      "\<And>A Z \<theta>. cdp_close 0 (a1 A Z \<theta>) (real_exec \<theta> A Z) (real_exec \<theta> Astar (comp_env A Z))"
      "\<And>A Z \<theta>. cdp_close 0 (a1 A Z \<theta>) (real_exec \<theta> Astar (comp_env A Z)) (real_exec \<theta> A Z)"
    and absorb_ideal:
      "\<And>A Z \<theta>. cdp_close 0 (a2 A Z \<theta>) (ideal_exec \<theta> (comp_sim Sstar A) Z) (ideal_exec \<theta> Sstar (comp_env A Z))"
      "\<And>A Z \<theta>. cdp_close 0 (a2 A Z \<theta>) (ideal_exec \<theta> Sstar (comp_env A Z)) (ideal_exec \<theta> (comp_sim Sstar A) Z)"
    and dummy:
      "\<And>Z \<theta>. cdp_close \<epsilon> (adv Z \<theta>) (real_exec \<theta> Astar Z) (ideal_exec \<theta> Sstar Z)"
      "\<And>Z \<theta>. cdp_close \<epsilon> (adv Z \<theta>) (ideal_exec \<theta> Sstar Z) (real_exec \<theta> Astar Z)"
  shows "sender_private \<epsilon>
           (\<lambda>A Z \<theta> D. adv (comp_env A Z) \<theta> D + (1 + exp \<epsilon>) * (a1 A Z \<theta> D + a2 A Z \<theta> D))"
  unfolding sender_private_def
proof (intro allI)
  fix A
  show "\<exists>S. \<forall>Z \<theta>.
     cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D + (1 + exp \<epsilon>) * (a1 A Z \<theta> D + a2 A Z \<theta> D)) (real_exec \<theta> A Z) (ideal_exec \<theta> S Z) \<and>
     cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D + (1 + exp \<epsilon>) * (a1 A Z \<theta> D + a2 A Z \<theta> D)) (ideal_exec \<theta> S Z) (real_exec \<theta> A Z)"
  proof (intro exI[where x = "comp_sim Sstar A"] allI conjI)
  fix Z \<theta>
  have n1: "0 \<le> a1 A Z \<theta> D" and n2: "0 \<le> a2 A Z \<theta> D" for D
    by (rule cdp_close_0_slack_nonneg[OF absorb_real(1,2)], rule cdp_close_0_slack_nonneg[OF absorb_ideal(1,2)])
  have "cdp_close (0 + \<epsilon> + 0) (\<lambda>D. (a1 A Z \<theta> D + exp 0 * adv (comp_env A Z) \<theta> D) + exp (0 + \<epsilon>) * a2 A Z \<theta> D)
          (real_exec \<theta> A Z) (ideal_exec \<theta> (comp_sim Sstar A) Z)"
    by (rule cdp_close_trans[OF cdp_close_trans[OF absorb_real(1) dummy(1)] absorb_ideal(2)])
  then show "cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D + (1 + exp \<epsilon>) * (a1 A Z \<theta> D + a2 A Z \<theta> D))
               (real_exec \<theta> A Z) (ideal_exec \<theta> (comp_sim Sstar A) Z)"
    by (rule cdp_close_mono) (simp, rule slack_le1[OF n1 n2])
  have "cdp_close (0 + \<epsilon> + 0) (\<lambda>D. (a2 A Z \<theta> D + exp 0 * adv (comp_env A Z) \<theta> D) + exp (0 + \<epsilon>) * a1 A Z \<theta> D)
          (ideal_exec \<theta> (comp_sim Sstar A) Z) (real_exec \<theta> A Z)"
    by (rule cdp_close_trans[OF cdp_close_trans[OF absorb_ideal(1) dummy(2)] absorb_real(2)])
  then show "cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D + (1 + exp \<epsilon>) * (a1 A Z \<theta> D + a2 A Z \<theta> D))
               (ideal_exec \<theta> (comp_sim Sstar A) Z) (real_exec \<theta> A Z)"
    by (rule cdp_close_mono) (simp, rule slack_le2[OF n1 n2])
  qed
qed

text \<open>In the UC model the two absorption steps are exact; then the slack is unchanged.\<close>

corollary dummy_adversary_complete_exact:
  fixes Astar :: 'adv and Sstar :: 'sim
    and comp_env :: "'adv \<Rightarrow> 'env \<Rightarrow> 'env" and comp_sim :: "'sim \<Rightarrow> 'adv \<Rightarrow> 'sim"
  assumes "\<And>A Z \<theta>. real_exec \<theta> A Z = real_exec \<theta> Astar (comp_env A Z)"
    and "\<And>A Z \<theta>. ideal_exec \<theta> (comp_sim Sstar A) Z = ideal_exec \<theta> Sstar (comp_env A Z)"
    and "\<And>Z \<theta>. cdp_close \<epsilon> (adv Z \<theta>) (real_exec \<theta> Astar Z) (ideal_exec \<theta> Sstar Z)"
    and "\<And>Z \<theta>. cdp_close \<epsilon> (adv Z \<theta>) (ideal_exec \<theta> Sstar Z) (real_exec \<theta> Astar Z)"
  shows "sender_private \<epsilon> (\<lambda>A Z \<theta> D. adv (comp_env A Z) \<theta> D)"
  unfolding sender_private_def
proof (intro allI)
  fix A
  show "\<exists>S. \<forall>Z \<theta>.
     cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D) (real_exec \<theta> A Z) (ideal_exec \<theta> S Z) \<and>
     cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D) (ideal_exec \<theta> S Z) (real_exec \<theta> A Z)"
  proof (intro exI[where x = "comp_sim Sstar A"] allI conjI)
    fix Z \<theta>
    show "cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D) (real_exec \<theta> A Z) (ideal_exec \<theta> (comp_sim Sstar A) Z)"
      unfolding assms(1)[of \<theta> A Z] assms(2)[of \<theta> A Z] by (rule assms(3))
    show "cdp_close \<epsilon> (\<lambda>D. adv (comp_env A Z) \<theta> D) (ideal_exec \<theta> (comp_sim Sstar A) Z) (real_exec \<theta> A Z)"
      unfolding assms(1)[of \<theta> A Z] assms(2)[of \<theta> A Z] by (rule assms(4))
  qed
qed

end

section \<open>Theorem 7: subprotocol composition\<close>

text \<open>
  Two protocols with the same ideal functionality: \<open>real1\<close> uses the subprotocol \<open>\<Pi>'\<close>,
  \<open>real2\<close> the ideal functionality \<open>F'\<close>.  The universal composition theorem for \<open>\<Pi>'\<close>
  provides, for every adversary \<open>A\<close>, an adversary \<open>emul A\<close> in the hybrid model with
  indistinguishable executions (slack \<open>u\<close>); this is the hypothesis \<open>uc\<close>.
\<close>

theorem subprotocol_composition:
  fixes real1 :: "'\<theta> \<Rightarrow> 'adv1 \<Rightarrow> 'env \<Rightarrow> 'out spmf" and real2 :: "'\<theta> \<Rightarrow> 'adv2 \<Rightarrow> 'env \<Rightarrow> 'out spmf"
  assumes uc: "\<And>A Z \<theta>. cdp_close 0 (u A Z \<theta>) (real1 \<theta> A Z) (real2 \<theta> (emul A) Z)"
              "\<And>A Z \<theta>. cdp_close 0 (u A Z \<theta>) (real2 \<theta> (emul A) Z) (real1 \<theta> A Z)"
    and hyb: "dphe_model.sender_private M real2 ideal_pre ideal_post \<epsilon> adv2"
  shows "dphe_model.sender_private M real1 ideal_pre ideal_post \<epsilon>
           (\<lambda>A Z \<theta> D. adv2 (emul A) Z \<theta> D + (1 + exp \<epsilon>) * u A Z \<theta> D)"
  unfolding dphe_model.sender_private_def
proof (intro allI)
  fix A
  let ?I = "\<lambda>S Z \<theta>. dphe_model.ideal_exec M ideal_pre ideal_post \<theta> S Z"
  from hyb[unfolded dphe_model.sender_private_def, THEN spec[where x = "emul A"]]
  obtain S where S0: "\<forall>Z \<theta>. cdp_close \<epsilon> (adv2 (emul A) Z \<theta>) (real2 \<theta> (emul A) Z) (?I S Z \<theta>) \<and>
                            cdp_close \<epsilon> (adv2 (emul A) Z \<theta>) (?I S Z \<theta>) (real2 \<theta> (emul A) Z)" ..
  note S = S0[rule_format, THEN conjunct1] S0[rule_format, THEN conjunct2]
  show "\<exists>S. \<forall>Z \<theta>.
          cdp_close \<epsilon> (\<lambda>D. adv2 (emul A) Z \<theta> D + (1 + exp \<epsilon>) * u A Z \<theta> D) (real1 \<theta> A Z) (dphe_model.ideal_exec M ideal_pre ideal_post \<theta> S Z) \<and>
          cdp_close \<epsilon> (\<lambda>D. adv2 (emul A) Z \<theta> D + (1 + exp \<epsilon>) * u A Z \<theta> D) (dphe_model.ideal_exec M ideal_pre ideal_post \<theta> S Z) (real1 \<theta> A Z)"
  proof (intro exI[where x = S] allI conjI)
    fix Z \<theta>
    have n: "0 \<le> u A Z \<theta> D" for D by (rule cdp_close_0_slack_nonneg[OF uc(1,2)])
    have "cdp_close (0 + \<epsilon>) (\<lambda>D. u A Z \<theta> D + exp 0 * adv2 (emul A) Z \<theta> D) (real1 \<theta> A Z) (dphe_model.ideal_exec M ideal_pre ideal_post \<theta> S Z)"
      by (rule cdp_close_trans[OF uc(1) S(1)])
    then show "cdp_close \<epsilon> (\<lambda>D. adv2 (emul A) Z \<theta> D + (1 + exp \<epsilon>) * u A Z \<theta> D) (real1 \<theta> A Z) (dphe_model.ideal_exec M ideal_pre ideal_post \<theta> S Z)"
      by (rule cdp_close_mono) (simp, rule slack_le3(1)[OF n])
    have "cdp_close (\<epsilon> + 0) (\<lambda>D. adv2 (emul A) Z \<theta> D + exp \<epsilon> * u A Z \<theta> D) (dphe_model.ideal_exec M ideal_pre ideal_post \<theta> S Z) (real1 \<theta> A Z)"
      by (rule cdp_close_trans[OF S(2) uc(2)])
    then show "cdp_close \<epsilon> (\<lambda>D. adv2 (emul A) Z \<theta> D + (1 + exp \<epsilon>) * u A Z \<theta> D) (dphe_model.ideal_exec M ideal_pre ideal_post \<theta> S Z) (real1 \<theta> A Z)"
      by (rule cdp_close_mono) (simp, rule slack_le3(2)[OF n])
  qed
qed

end
