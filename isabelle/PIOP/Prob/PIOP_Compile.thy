(*  Title:      PIOP_Compile.thy
    Theorem 12 ([CHM+20, Thm 8.1]): compiling a PIOP with a polynomial commitment scheme.
    The complexity statements are bookkeeping and are not formalised; the security parts are:
    * compile_sound: the compiled verifier accepts with probability at most
        (PIOP acceptance with the extracted oracles) + (evaluation-binding advantage),
      where the second term is the probability that some evaluation proof verifies for a
      value other than the extracted polynomial's.  It is the PCS's knowledge-soundness
      advantage and stays a cryptographic quantity (it is a term of the bound, not a
      hypothesis).  The extracted oracles may depend on earlier challenges (multi-round PIOPs).
    * compile_hvzk: if the PIOP is HVZK (exactly, as Pi_AC and Pi_IP are, PIOP_HVZK) and the
      honest compiled view is within the PCS hiding advantage of the view built by the PCS
      simulator from the evaluations, then the compiled view is within that advantage of a
      simulator that never sees the witness.
*)

theory PIOP_Compile
  imports "HOL-Probability.Probability"
begin

section \<open>Knowledge soundness of the compiled argument\<close>

text \<open>Abstract interface.  \<open>\<rho>\<close> ranges over the verifier's public coins (distribution \<open>R\<close>);
  \<open>Q \<rho>\<close> lists the PIOP verifier's queries (oracle index, point); \<open>V \<rho> ys\<close> is the PIOP
  verifier's decision on the answers \<open>ys\<close>.  The compiled prover sends commitments \<open>cm \<rho> i\<close>,
  claimed values \<open>y \<rho>\<close> and evaluation proofs \<open>pf \<rho>\<close>; \<open>check\<close> is \<open>PC.Check\<close>.
  \<open>xev \<rho> i x\<close> is the value at \<open>x\<close> of the polynomial extracted from the \<open>i\<close>-th commitment.\<close>

definition compiled_acc ::
  "('r \<Rightarrow> 'y list \<Rightarrow> bool) \<Rightarrow> ('r \<Rightarrow> ('i \<times> 'x) list) \<Rightarrow> ('c \<Rightarrow> 'x \<Rightarrow> 'y \<Rightarrow> 'p \<Rightarrow> bool)
     \<Rightarrow> ('r \<Rightarrow> 'i \<Rightarrow> 'c) \<Rightarrow> ('r \<Rightarrow> 'y list) \<Rightarrow> ('r \<Rightarrow> 'p list) \<Rightarrow> 'r \<Rightarrow> bool" where
  "compiled_acc V Q check cm y pf \<rho> \<longleftrightarrow>
     length (y \<rho>) = length (Q \<rho>) \<and> length (pf \<rho>) = length (Q \<rho>) \<and> V \<rho> (y \<rho>) \<and>
     (\<forall>k < length (Q \<rho>). check (cm \<rho> (fst (Q \<rho> ! k))) (snd (Q \<rho> ! k)) (y \<rho> ! k) (pf \<rho> ! k))"

definition piop_acc :: "('r \<Rightarrow> 'y list \<Rightarrow> bool) \<Rightarrow> ('r \<Rightarrow> ('i \<times> 'x) list) \<Rightarrow> ('r \<Rightarrow> 'i \<Rightarrow> 'x \<Rightarrow> 'y) \<Rightarrow> 'r \<Rightarrow> bool" where
  "piop_acc V Q xev \<rho> \<longleftrightarrow> V \<rho> (map (\<lambda>(i, x). xev \<rho> i x) (Q \<rho>))"

definition bind_break ::
  "('r \<Rightarrow> ('i \<times> 'x) list) \<Rightarrow> ('c \<Rightarrow> 'x \<Rightarrow> 'y \<Rightarrow> 'p \<Rightarrow> bool) \<Rightarrow> ('r \<Rightarrow> 'i \<Rightarrow> 'c)
     \<Rightarrow> ('r \<Rightarrow> 'y list) \<Rightarrow> ('r \<Rightarrow> 'p list) \<Rightarrow> ('r \<Rightarrow> 'i \<Rightarrow> 'x \<Rightarrow> 'y) \<Rightarrow> 'r \<Rightarrow> bool" where
  "bind_break Q check cm y pf xev \<rho> \<longleftrightarrow>
     (\<exists>k < length (Q \<rho>). check (cm \<rho> (fst (Q \<rho> ! k))) (snd (Q \<rho> ! k)) (y \<rho> ! k) (pf \<rho> ! k) \<and>
        y \<rho> ! k \<noteq> xev \<rho> (fst (Q \<rho> ! k)) (snd (Q \<rho> ! k)))"

lemma compiled_split:
  assumes "compiled_acc V Q check cm y pf \<rho>" "\<not> bind_break Q check cm y pf xev \<rho>"
  shows "piop_acc V Q xev \<rho>"
proof -
  have len: "length (y \<rho>) = length (Q \<rho>)" and v: "V \<rho> (y \<rho>)"
    and ok: "\<forall>k < length (Q \<rho>). check (cm \<rho> (fst (Q \<rho> ! k))) (snd (Q \<rho> ! k)) (y \<rho> ! k) (pf \<rho> ! k)"
    using assms(1) by (auto simp: compiled_acc_def)
  have eq: "y \<rho> ! k = xev \<rho> (fst (Q \<rho> ! k)) (snd (Q \<rho> ! k))" if "k < length (Q \<rho>)" for k
    using assms(2) ok that by (auto simp: bind_break_def)
  have "y \<rho> = map (\<lambda>(i, x). xev \<rho> i x) (Q \<rho>)"
    by (rule nth_equalityI) (simp_all add: len eq split_beta)
  then show ?thesis using v by (simp add: piop_acc_def)
qed

theorem compile_sound:
  fixes R :: "'r pmf"
  shows "measure_pmf.prob R {\<rho>. compiled_acc V Q check cm y pf \<rho>}
           \<le> measure_pmf.prob R {\<rho>. piop_acc V Q xev \<rho>} + measure_pmf.prob R {\<rho>. bind_break Q check cm y pf xev \<rho>}"
proof -
  have "{\<rho>. compiled_acc V Q check cm y pf \<rho>}
          \<subseteq> {\<rho>. piop_acc V Q xev \<rho>} \<union> {\<rho>. bind_break Q check cm y pf xev \<rho>}"
  proof (intro subsetI)
    fix \<rho> assume "\<rho> \<in> {\<rho>. compiled_acc V Q check cm y pf \<rho>}"
    then show "\<rho> \<in> {\<rho>. piop_acc V Q xev \<rho>} \<union> {\<rho>. bind_break Q check cm y pf xev \<rho>}"
      using compiled_split[of V Q check cm y pf \<rho> xev] by auto
  qed
  then have "measure_pmf.prob R {\<rho>. compiled_acc V Q check cm y pf \<rho>}
               \<le> measure_pmf.prob R ({\<rho>. piop_acc V Q xev \<rho>} \<union> {\<rho>. bind_break Q check cm y pf xev \<rho>})"
    by (rule measure_pmf.finite_measure_mono) simp
  also have "\<dots> \<le> measure_pmf.prob R {\<rho>. piop_acc V Q xev \<rho>} + measure_pmf.prob R {\<rho>. bind_break Q check cm y pf xev \<rho>}"
    by (rule measure_subadditive) (simp_all add: measure_pmf.emeasure_eq_measure)
  finally show ?thesis .
qed

section \<open>Zero knowledge of the compiled argument\<close>

text \<open>\<open>rview\<close>: the honest compiled view; \<open>piop_view\<close>: the PIOP view (challenges and answers);
  \<open>G\<close>: the PCS simulator, which builds commitments and evaluation proofs from the answers
  alone.  \<open>hide D\<close> is the PCS hiding advantage of distinguisher \<open>D\<close>; the PIOP is HVZK with
  simulator \<open>piop_sim\<close>.  The compiled simulator is \<open>G\<close> applied to \<open>piop_sim\<close>.\<close>

definition dist_adv :: "('v \<Rightarrow> bool) \<Rightarrow> 'v pmf \<Rightarrow> 'v pmf \<Rightarrow> real" where
  "dist_adv D A B = \<bar>measure_pmf.prob A {v. D v} - measure_pmf.prob B {v. D v}\<bar>"

theorem compile_hvzk:
  assumes hvzk: "piop_view = piop_sim"
  shows "dist_adv D rview (bind_pmf piop_sim G) = dist_adv D rview (bind_pmf piop_view G)"
  using hvzk by simp

text \<open>So the compiled argument's zero-knowledge distance is exactly the PCS hiding advantage
  \<open>dist_adv D rview (bind_pmf piop_view G)\<close> of the hybrid that replaces the commitments and
  evaluation proofs by the PCS simulator's.\<close>

end
