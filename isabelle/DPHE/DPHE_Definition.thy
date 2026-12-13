(*  Title:      DPHE_Definition.thy
    Definitions 10 and 11 (DP prediction, differentially private homomorphic
    evaluation) and Theorem 5 (composition of CDP and DPHE) of
    Hwang, Min, Seo, Song: On the Security and Privacy of CKKS-based Homomorphic
    Evaluation Protocols (ASIACRYPT 2025, ePrint 2025/382), in concrete form.
*)

theory DPHE_Definition
  imports DP_Closeness
begin

section \<open>Execution model\<close>

text \<open>
  The paper's sender privacy compares, for every adversary \<open>A\<close> corrupting the receiver
  and every environment \<open>Z\<close>, the real execution \<open>EXEC[\<Pi>\<^sub>\<theta>, A, Z]\<close> with the ideal execution
  \<open>EXEC[F\<^sub>\<theta>, S, Z]\<close> (Fig. 6).  The functionality \<open>F\<^sub>\<theta>\<close> takes one input \<open>x\<close> from the
  receiver and returns \<open>y \<leftarrow> M(\<theta>, x)\<close>; nothing else in the ideal world depends on \<open>\<theta>\<close>.
  Hence every ideal execution has the shape
  \<open>(x, st) \<leftarrow> pre S Z; y \<leftarrow> M \<theta> x; post S Z st y\<close>,
  where \<open>pre\<close> is the joint run of \<open>Z\<close> and \<open>S\<close> up to the call to \<open>F\<^sub>\<theta>\<close> and \<open>post\<close> the run
  after it (with all their state in \<open>st\<close>).  We take the real execution, \<open>pre\<close> and \<open>post\<close> as
  parameters; a concrete protocol (e.g. \<open>\<Pi>\<^sub>C\<^sub>K\<^sub>K\<^sub>S\<close> of Fig. 7) instantiates them.

  Probabilistic polynomial-time distinguishers and negligible functions are replaced by
  concrete slack functions of the distinguisher, see \<open>cdp_close\<close>.
\<close>

locale dphe_model =
  fixes adj :: "'\<theta> \<Rightarrow> '\<theta> \<Rightarrow> bool"
    and M :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> 'y spmf"
    and real_exec :: "'\<theta> \<Rightarrow> 'adv \<Rightarrow> 'env \<Rightarrow> 'out spmf"
    and ideal_pre :: "'sim \<Rightarrow> 'env \<Rightarrow> ('x \<times> 'st) spmf"
    and ideal_post :: "'sim \<Rightarrow> 'env \<Rightarrow> 'st \<Rightarrow> 'y \<Rightarrow> 'out spmf"
begin

definition ideal_exec :: "'\<theta> \<Rightarrow> 'sim \<Rightarrow> 'env \<Rightarrow> 'out spmf" where
  "ideal_exec \<theta> S Z = bind_spmf (ideal_pre S Z) (\<lambda>(x, st). bind_spmf (M \<theta> x) (ideal_post S Z st))"

section \<open>Definition 10: DP prediction\<close>

text \<open>\<open>M\<close> is an \<open>\<epsilon>\<close>-DP prediction algorithm if, for every receiver input \<open>x\<close>, \<open>M(\<theta>, x)\<close> is
  \<open>\<epsilon>\<close>-CDP with respect to \<open>\<theta>\<close>.  The slack \<open>advM x\<close> may depend on \<open>x\<close> and on the
  distinguisher.\<close>

definition dp_prediction :: "real \<Rightarrow> ('x \<Rightarrow> ('y \<Rightarrow> bool spmf) \<Rightarrow> real) \<Rightarrow> bool" where
  "dp_prediction \<epsilon> advM \<longleftrightarrow>
     (\<forall>\<theta> \<theta>' x. adj \<theta> \<theta>' \<longrightarrow> cdp_close \<epsilon> (advM x) (M \<theta> x) (M \<theta>' x))"

text \<open>The statistical special case (constant slack, every distinguisher).\<close>

lemma dp_prediction_const_iff:
  "dp_prediction \<epsilon> (\<lambda>_ _. \<delta>) \<longleftrightarrow> (\<forall>\<theta> \<theta>' x. adj \<theta> \<theta>' \<longrightarrow> dp_close \<epsilon> \<delta> (M \<theta> x) (M \<theta>' x))"
  by (simp add: dp_prediction_def cdp_close_const_iff)

section \<open>Definition 11: sender's privacy\<close>

text \<open>
  For every adversary \<open>A\<close> that only manipulates the receiver there is a simulator \<open>S\<close>
  such that for every environment \<open>Z\<close> and every \<open>\<theta>\<close> both directions hold.  The order of
  quantifiers is the paper's: \<open>S\<close> may depend on \<open>A\<close> but not on \<open>Z\<close> or \<open>\<theta>\<close>; the slack
  may depend on \<open>A\<close>, \<open>Z\<close>, \<open>\<theta>\<close> and the distinguisher.
\<close>

definition sender_private :: "real \<Rightarrow> ('adv \<Rightarrow> 'env \<Rightarrow> '\<theta> \<Rightarrow> ('out \<Rightarrow> bool spmf) \<Rightarrow> real) \<Rightarrow> bool" where
  "sender_private \<epsilon> adv \<longleftrightarrow>
     (\<forall>A. \<exists>S. \<forall>Z \<theta>.
        cdp_close \<epsilon> (adv A Z \<theta>) (real_exec \<theta> A Z) (ideal_exec \<theta> S Z) \<and>
        cdp_close \<epsilon> (adv A Z \<theta>) (ideal_exec \<theta> S Z) (real_exec \<theta> A Z))"

section \<open>Theorem 5: composition of CDP and DPHE\<close>

text \<open>Only \<open>M\<close> depends on \<open>\<theta>\<close> in the ideal world, so the ideal execution inherits the
  DP prediction guarantee of \<open>M\<close>.\<close>

lemma ideal_exec_cdp_close:
  assumes Mdp: "\<And>x. cdp_close \<epsilon>2 (advM x) (M \<theta> x) (M \<theta>' x)"
    and bnd: "\<And>x st D. (x, st) \<in> set_spmf (ideal_pre S Z) \<Longrightarrow>
                advM x (\<lambda>y. bind_spmf (ideal_post S Z st y) D) \<le> BM D"
    and BM: "\<And>D. 0 \<le> BM D"
  shows "cdp_close \<epsilon>2 BM (ideal_exec \<theta> S Z) (ideal_exec \<theta>' S Z)"
  unfolding ideal_exec_def
proof (rule cdp_close_bind_cont[where a = "\<lambda>(x, st) D. advM x (\<lambda>y. bind_spmf (ideal_post S Z st y) D)"])
  fix xst
  assume "xst \<in> set_spmf (ideal_pre S Z)"
  obtain x st where xst: "xst = (x, st)" by (cases xst)
  show "cdp_close \<epsilon>2 ((\<lambda>(x, st) D. advM x (\<lambda>y. bind_spmf (ideal_post S Z st y) D)) xst)
          ((\<lambda>(x, st). bind_spmf (M \<theta> x) (ideal_post S Z st)) xst)
          ((\<lambda>(x, st). bind_spmf (M \<theta>' x) (ideal_post S Z st)) xst)"
    unfolding xst using cdp_close_bind[OF Mdp[of x], of "ideal_post S Z st"] by simp
next
  fix xst D
  assume "xst \<in> set_spmf (ideal_pre S Z)"
  then show "(\<lambda>(x, st) D. advM x (\<lambda>y. bind_spmf (ideal_post S Z st y) D)) xst D \<le> BM D"
    by (cases xst) (simp add: bnd)
qed (rule BM)

text \<open>Theorem 5 for one simulator: the real executions for adjacent \<open>\<theta>, \<theta>'\<close> are
  \<open>(2\<epsilon>\<^sub>1 + \<epsilon>\<^sub>2)\<close>-close, with the slack collected along the chain
  \<open>real \<theta> \<rightarrow> ideal \<theta> \<rightarrow> ideal \<theta>' \<rightarrow> real \<theta>'\<close>.\<close>

theorem real_exec_cdp_close:
  assumes ri: "cdp_close \<epsilon>1 a1 (real_exec \<theta> A Z) (ideal_exec \<theta> S Z)"
    and ir: "cdp_close \<epsilon>1 a2 (ideal_exec \<theta>' S Z) (real_exec \<theta>' A Z)"
    and Mdp: "\<And>x. cdp_close \<epsilon>2 (advM x) (M \<theta> x) (M \<theta>' x)"
    and bnd: "\<And>x st D. (x, st) \<in> set_spmf (ideal_pre S Z) \<Longrightarrow>
                advM x (\<lambda>y. bind_spmf (ideal_post S Z st y) D) \<le> BM D"
    and BM: "\<And>D. 0 \<le> BM D"
  shows "cdp_close (2 * \<epsilon>1 + \<epsilon>2) (\<lambda>D. a1 D + exp \<epsilon>1 * BM D + exp (\<epsilon>1 + \<epsilon>2) * a2 D)
           (real_exec \<theta> A Z) (real_exec \<theta>' A Z)"
proof -
  have ii: "cdp_close \<epsilon>2 BM (ideal_exec \<theta> S Z) (ideal_exec \<theta>' S Z)"
    by (rule ideal_exec_cdp_close[OF Mdp bnd BM])
  have "cdp_close (\<epsilon>1 + (\<epsilon>2 + \<epsilon>1)) (\<lambda>D. a1 D + exp \<epsilon>1 * (BM D + exp \<epsilon>2 * a2 D))
          (real_exec \<theta> A Z) (real_exec \<theta>' A Z)"
    by (rule cdp_close_trans[OF ri cdp_close_trans[OF ii ir]])
  then show ?thesis
    by (rule cdp_close_mono) (simp_all add: algebra_simps exp_add)
qed

text \<open>
  Theorem 5 as stated in the paper: if \<open>\<Pi>\<close> has \<open>\<epsilon>\<^sub>1\<close>-sender privacy and \<open>M\<close> is an
  \<open>\<epsilon>\<^sub>2\<close>-DP prediction, then for every adversary and environment the real execution is a
  \<open>(2\<epsilon>\<^sub>1 + \<epsilon>\<^sub>2)\<close>-DP prediction with respect to \<open>\<theta>\<close>.  The slack of \<open>M\<close> must be bounded
  uniformly (\<open>\<delta>\<^sub>M\<close>), because the reduction to \<open>M\<close> runs the environment and the
  simulator; for the Laplace mechanism \<open>\<delta>\<^sub>M = 0\<close>.
\<close>

theorem composition_CDP_DPHE:
  assumes sp: "sender_private \<epsilon>1 adv"
    and Mdp: "dp_prediction \<epsilon>2 advM"
    and Mbnd: "\<And>x D. advM x D \<le> \<delta>M" and dM: "0 \<le> \<delta>M"
    and a: "adj \<theta> \<theta>'"
  shows "cdp_close (2 * \<epsilon>1 + \<epsilon>2)
           (\<lambda>D. adv A Z \<theta> D + exp \<epsilon>1 * \<delta>M + exp (\<epsilon>1 + \<epsilon>2) * adv A Z \<theta>' D)
           (real_exec \<theta> A Z) (real_exec \<theta>' A Z)"
proof -
  obtain S where S: "\<And>Z \<theta>. cdp_close \<epsilon>1 (adv A Z \<theta>) (real_exec \<theta> A Z) (ideal_exec \<theta> S Z)"
                    "\<And>Z \<theta>. cdp_close \<epsilon>1 (adv A Z \<theta>) (ideal_exec \<theta> S Z) (real_exec \<theta> A Z)"
    using sp unfolding sender_private_def by blast
  show ?thesis
    by (rule real_exec_cdp_close[OF S(1) S(2), where BM = "\<lambda>_. \<delta>M" and advM = advM])
       (use Mdp a Mbnd dM in \<open>auto simp: dp_prediction_def\<close>)
qed

text \<open>The statistical instance with constant slacks.\<close>

corollary composition_CDP_DPHE_statistical:
  assumes sp: "sender_private \<epsilon>1 (\<lambda>_ _ _ _. \<delta>1)"
    and Mdp: "\<And>\<theta> \<theta>' x. adj \<theta> \<theta>' \<Longrightarrow> dp_close \<epsilon>2 \<delta>M (M \<theta> x) (M \<theta>' x)"
    and a: "adj \<theta> \<theta>'"
  shows "dp_close (2 * \<epsilon>1 + \<epsilon>2) (\<delta>1 + exp \<epsilon>1 * \<delta>M + exp (\<epsilon>1 + \<epsilon>2) * \<delta>1)
           (real_exec \<theta> A Z) (real_exec \<theta>' A Z)"
proof -
  have dM: "0 \<le> \<delta>M"
    using Mdp[OF a, of undefined] by (rule dp_close_nonneg)
  have "dp_prediction \<epsilon>2 (\<lambda>_ _. \<delta>M)"
    using Mdp by (simp add: dp_prediction_const_iff)
  from composition_CDP_DPHE[OF sp this _ dM a, of A Z]
  show ?thesis by (simp add: cdp_close_const_iff)
qed

section \<open>Usefulness and receiver's privacy (the other two parts of Definition 11)\<close>

text \<open>
  Usefulness: the honest receiver output \<open>out \<theta> x\<close> is \<open>\<eta>\<close>-close to \<open>f(\<theta>, x)\<close> except with
  probability \<open>\<delta>\<close>, for a distance \<open>dst\<close> (the paper uses the sup norm).
  Receiver's privacy: the honest sender's views for any two receiver inputs are
  indistinguishable, with slack \<open>advR\<close>.
\<close>

definition useful ::
  "('\<theta> \<Rightarrow> 'x \<Rightarrow> 'y spmf) \<Rightarrow> ('y \<Rightarrow> 'y \<Rightarrow> real) \<Rightarrow> ('\<theta> \<Rightarrow> 'x \<Rightarrow> 'y) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "useful out dst f \<eta> \<delta> \<longleftrightarrow> (\<forall>\<theta> x. prob (out \<theta> x) {y. \<eta> < dst y (f \<theta> x)} \<le> \<delta>)"

definition receiver_private ::
  "('x \<Rightarrow> '\<theta> \<Rightarrow> 'v spmf) \<Rightarrow> ('x \<Rightarrow> 'x \<Rightarrow> '\<theta> \<Rightarrow> ('v \<Rightarrow> bool spmf) \<Rightarrow> real) \<Rightarrow> bool" where
  "receiver_private view advR \<longleftrightarrow>
     (\<forall>\<theta> x x'. cdp_close 0 (advR x x' \<theta>) (view x \<theta>) (view x' \<theta>))"

definition dphe ::
  "real \<Rightarrow> ('adv \<Rightarrow> 'env \<Rightarrow> '\<theta> \<Rightarrow> ('out \<Rightarrow> bool spmf) \<Rightarrow> real) \<Rightarrow>
   ('\<theta> \<Rightarrow> 'x \<Rightarrow> 'y spmf) \<Rightarrow> ('y \<Rightarrow> 'y \<Rightarrow> real) \<Rightarrow> ('\<theta> \<Rightarrow> 'x \<Rightarrow> 'y) \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
   ('x \<Rightarrow> '\<theta> \<Rightarrow> 'v spmf) \<Rightarrow> ('x \<Rightarrow> 'x \<Rightarrow> '\<theta> \<Rightarrow> ('v \<Rightarrow> bool spmf) \<Rightarrow> real) \<Rightarrow> bool" where
  "dphe \<epsilon> adv out dst f \<eta> \<delta> view advR \<longleftrightarrow>
     useful out dst f \<eta> \<delta> \<and> receiver_private view advR \<and> sender_private \<epsilon> adv"

end

end
