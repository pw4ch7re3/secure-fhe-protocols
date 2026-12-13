(*  Title:      Leak_Attack.thy
    From a leaking sender message to the failure of every privacy notion.
    If some test on the sender's message accepts with probability at least 1 - delta
    under theta and at most delta under theta', then
      - the stand-alone distinguishing game SP-IND is lost for every epsilon (V4),
      - no simulator achieves Definition 11 of the reference paper (V3),
      - the real execution is not a DP prediction (V5, the paper's Theorem 9).
    Everything here is independent of the encryption scheme.
*)

theory Leak_Attack
  imports FHE_DPHE.DPHE_Definition
begin

section \<open>The stand-alone game SP-IND\<close>

text \<open>
  The malicious receiver fixes its statement, the sender answers with input \<open>\<theta>\<close> or \<open>\<theta>'\<close>,
  and the receiver runs a test \<open>D\<close> on the answer.  With \<open>p\<close>, \<open>q\<close> the two answer
  distributions, the receiver's advantage against an \<open>\<epsilon>\<close>-bound is
  \<open>Pr[D(p) = 1] - e\<^sup>\<epsilon> Pr[D(q) = 1]\<close>.  No simulator occurs in this game.
\<close>

definition spind_adv :: "real \<Rightarrow> 'a spmf \<Rightarrow> 'a spmf \<Rightarrow> ('a \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "spind_adv \<epsilon> p q D = accept p D - exp \<epsilon> * accept q D"

lemma cdp_close_iff_spind: "cdp_close \<epsilon> a p q \<longleftrightarrow> (\<forall>D. spind_adv \<epsilon> p q D \<le> a D)"
  by (auto simp: cdp_close_def spind_adv_def algebra_simps)

text \<open>Simulation-based sender privacy implies SP-IND security (this is Theorem 5 read as
  a statement about the game).\<close>

theorem (in dphe_model) sender_private_imp_spind:
  assumes sp: "sender_private \<epsilon>1 adv"
    and Mdp: "dp_prediction \<epsilon>2 advM"
    and Mbnd: "\<And>x D. advM x D \<le> \<delta>M" and dM: "0 \<le> \<delta>M"
    and a: "adj \<theta> \<theta>'"
  shows "spind_adv (2 * \<epsilon>1 + \<epsilon>2) (real_exec \<theta> A Z) (real_exec \<theta>' A Z) D
         \<le> adv A Z \<theta> D + exp \<epsilon>1 * \<delta>M + exp (\<epsilon>1 + \<epsilon>2) * adv A Z \<theta>' D"
  using composition_CDP_DPHE[OF sp Mdp Mbnd dM a, of A Z]
  by (simp add: cdp_close_iff_spind)

section \<open>A leaking message loses SP-IND\<close>

theorem leak_spind_adv:
  assumes hit: "1 - \<delta> \<le> prob p E" and miss: "prob q E \<le> \<delta>"
  shows "1 - (1 + exp \<epsilon>) * \<delta> \<le> spind_adv \<epsilon> p q (\<lambda>x. return_spmf (x \<in> E))"
proof -
  have m: "exp \<epsilon> * prob q E \<le> exp \<epsilon> * \<delta>"
    using miss by (intro mult_left_mono) simp_all
  have e: "(1 + exp \<epsilon>) * \<delta> = \<delta> + exp \<epsilon> * \<delta>"
    by (simp add: algebra_simps)
  show ?thesis
    unfolding spind_adv_def accept_event e using hit m by linarith
qed

corollary leak_not_cdp_close:
  assumes hit: "1 - \<delta> \<le> prob p E" and miss: "prob q E \<le> \<delta>"
    and close: "cdp_close \<epsilon> a p q"
  shows "1 - (1 + exp \<epsilon>) * \<delta> \<le> a (\<lambda>x. return_spmf (x \<in> E))"
  using leak_spind_adv[OF hit miss, of \<epsilon>] close
  by (auto simp: cdp_close_iff_spind intro: order_trans)

text \<open>In the statistical form: the two answers are not \<open>(\<epsilon>, \<delta>')\<close>-close for any
  \<open>\<delta>' < 1 - (1 + e\<^sup>\<epsilon>) \<delta>\<close>.\<close>

corollary leak_not_dp_close:
  assumes hit: "1 - \<delta> \<le> prob p E" and miss: "prob q E \<le> \<delta>"
    and small: "\<delta>' < 1 - (1 + exp \<epsilon>) * \<delta>"
  shows "\<not> dp_close \<epsilon> \<delta>' p q"
proof
  assume "dp_close \<epsilon> \<delta>' p q"
  then have "cdp_close \<epsilon> (\<lambda>_. \<delta>') p q" by (simp add: cdp_close_const_iff)
  from leak_not_cdp_close[OF hit miss this] small show False by simp
qed

section \<open>A leaking message admits no simulator\<close>

text \<open>
  Definition 11 of the reference paper, for an arbitrary protocol: if the real execution
  for one adversary and environment leaks as above, then every simulator has large slack
  on the leaking test for \<open>\<theta>\<close> or for \<open>\<theta>'\<close>.  The ideal mechanism \<open>M\<close> only needs to be
  \<open>\<epsilon>\<^sub>M\<close>-DP for this pair of sender inputs.
\<close>

theorem (in dphe_model) leak_no_simulator:
  assumes sp: "sender_private \<epsilon> adv"
    and Mdp: "\<And>x. dp_close \<epsilon>M 0 (M \<theta> x) (M \<theta>' x)"
    and hit: "1 - \<delta> \<le> prob (real_exec \<theta> A Z) E"
    and miss: "prob (real_exec \<theta>' A Z) E \<le> \<delta>"
  defines "D \<equiv> (\<lambda>x. return_spmf (x \<in> E))"
  shows "1 - (1 + exp (2 * \<epsilon> + \<epsilon>M)) * \<delta> \<le> adv A Z \<theta> D + exp (\<epsilon> + \<epsilon>M) * adv A Z \<theta>' D"
proof -
  obtain S where S: "\<And>Z \<theta>. cdp_close \<epsilon> (adv A Z \<theta>) (real_exec \<theta> A Z) (ideal_exec \<theta> S Z)"
                    "\<And>Z \<theta>. cdp_close \<epsilon> (adv A Z \<theta>) (ideal_exec \<theta> S Z) (real_exec \<theta> A Z)"
    using sp unfolding sender_private_def by blast
  have M': "cdp_close \<epsilon>M (\<lambda>_. 0) (M \<theta> x) (M \<theta>' x)" for x
    using Mdp[of x] by (simp add: cdp_close_const_iff)
  have "cdp_close (2 * \<epsilon> + \<epsilon>M)
      (\<lambda>D. adv A Z \<theta> D + exp \<epsilon> * 0 + exp (\<epsilon> + \<epsilon>M) * adv A Z \<theta>' D)
      (real_exec \<theta> A Z) (real_exec \<theta>' A Z)"
    by (rule real_exec_cdp_close[OF S(1) S(2) M', where BM = "\<lambda>_. 0"]) simp_all
  from leak_not_cdp_close[OF hit miss this] show ?thesis by (simp add: D_def)
qed

text \<open>Theorem 9 of the reference paper claims that the real execution is an
  \<open>\<epsilon>'\<close>-DP prediction.  A leaking message refutes this for every \<open>\<epsilon>'\<close>.\<close>

theorem (in dphe_model) leak_not_dp_prediction:
  assumes hit: "1 - \<delta> \<le> prob (real_exec \<theta> A Z) E"
    and miss: "prob (real_exec \<theta>' A Z) E \<le> \<delta>"
    and small: "\<delta>' < 1 - (1 + exp \<epsilon>') * \<delta>"
  shows "\<not> dp_close \<epsilon>' \<delta>' (real_exec \<theta> A Z) (real_exec \<theta>' A Z)"
  by (rule leak_not_dp_close[OF hit miss small])

end
