(*  Title:      Bounded_Hint.thy
    Adaptive Hint-RLWE with norm-bounded hint coefficients.

    In the repaired protocol (ek1 taken from a uniform reference string) the sender's
    privacy reduces to a Hint-RLWE game in which the adversary sees the uniform element
    a and then chooses the hint coefficients (c_s, c_e).  That game is only a sensible
    hardness assumption if the coefficients are short: with large coefficients the
    hints c_s r0 + r1 and c_e r3 + r2 reveal r0 and r3.

    This theory shows that a reduction whose coefficients are short whenever the
    receiver's statement passes the relation, and which ignores its challenge
    otherwise, can be replaced by an adversary whose coefficients are always short,
    without changing the game.  So the explicit assumption can be the bounded game.
*)

theory Bounded_Hint
  imports FHE_Base.Prob_Distance
begin

locale hint_rlwe =
  fixes chi0 chi1 chi2 chi3 :: "'r :: {comm_ring_1, finite} spmf"
begin

definition unif :: "'r spmf" where "unif = spmf_of_set UNIV"

text \<open>An adversary is a pair: the first stage sees \<open>a\<close> and outputs \<open>((c\<^sub>s, c\<^sub>e), state)\<close>; the
  second stage sees the state, the challenge and the two hints.\<close>

type_synonym ('a, 's) hint_adversary =
  "('a \<Rightarrow> (('a \<times> 'a) \<times> 's) spmf) \<times> ('s \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool spmf)"

definition hint_body :: "bool \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> bool spmf) \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 's \<Rightarrow> bool spmf" where
  "hint_body rl A2 a cs ce s = do {
     r0 \<leftarrow> chi0; r1 \<leftarrow> chi1; r2 \<leftarrow> chi2; r3 \<leftarrow> chi3; u \<leftarrow> unif;
     A2 s (if rl then r0 * a + r3 else u) (cs * r0 + r1) (ce * r3 + r2) }"

definition hint_cont :: "bool \<Rightarrow> ('s \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> bool spmf) \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r) \<times> 's \<Rightarrow> bool spmf" where
  "hint_cont rl A2 a x = hint_body rl A2 a (fst (fst x)) (snd (fst x)) (snd x)"

definition hint_game :: "bool \<Rightarrow> ('r, 's) hint_adversary \<Rightarrow> bool spmf" where
  "hint_game rl \<A> = bind_spmf unif (\<lambda>a. bind_spmf (fst \<A> a) (hint_cont rl (snd \<A>) a))"

definition hint_adv :: "('r, 's) hint_adversary \<Rightarrow> real" where
  "hint_adv \<A> = \<bar>spmf (hint_game True \<A>) True - spmf (hint_game False \<A>) True\<bar>"

text \<open>The adversary's coefficients always satisfy \<open>ok\<close> (in the application: norm bounds).\<close>

definition admissible :: "('r \<Rightarrow> 'r \<Rightarrow> bool) \<Rightarrow> ('r, 's) hint_adversary \<Rightarrow> bool" where
  "admissible ok \<A> \<longleftrightarrow> (\<forall>a x. x \<in> set_spmf (fst \<A> a) \<longrightarrow> ok (fst (fst x)) (snd (fst x)))"

definition clamp :: "('r \<Rightarrow> 'r \<Rightarrow> bool) \<Rightarrow> ('r \<times> 'r) \<times> 's \<Rightarrow> ('r \<times> 'r) \<times> 's" where
  "clamp ok x = (if ok (fst (fst x)) (snd (fst x)) then x else ((0, 0), snd x))"

definition guard :: "('r \<Rightarrow> 'r \<Rightarrow> bool) \<Rightarrow> ('r, 's) hint_adversary \<Rightarrow> ('r, 's) hint_adversary" where
  "guard ok \<A> = (\<lambda>a. map_spmf (clamp ok) (fst \<A> a), snd \<A>)"

lemma admissible_guard:
  assumes "ok 0 0"
  shows "admissible ok (guard ok \<A>)"
  using assms by (auto simp: admissible_def guard_def clamp_def)

text \<open>If the second stage ignores its inputs whenever the coefficients are not \<open>ok\<close>,
  clamping the coefficients does not change the game.\<close>

lemma hint_game_guard:
  assumes ign: "\<And>a x. x \<in> set_spmf (fst \<A> a) \<Longrightarrow> \<not> ok (fst (fst x)) (snd (fst x))
                  \<Longrightarrow> \<exists>c. \<forall>v h1 h2. snd \<A> (snd x) v h1 h2 = c"
  shows "hint_game rl (guard ok \<A>) = hint_game rl \<A>"
proof -
  have k: "hint_cont rl (snd \<A>) a (clamp ok x) = hint_cont rl (snd \<A>) a x"
    if x: "x \<in> set_spmf (fst \<A> a)" for a x
  proof (cases "ok (fst (fst x)) (snd (fst x))")
    case True
    then show ?thesis by (simp add: clamp_def)
  next
    case False
    obtain c where c: "\<And>v h1 h2. snd \<A> (snd x) v h1 h2 = c"
      using ign[OF x False] by blast
    show ?thesis
      using False by (simp add: clamp_def hint_cont_def hint_body_def c)
  qed
  have "hint_game rl (guard ok \<A>)
        = bind_spmf unif (\<lambda>a. bind_spmf (fst \<A> a) (\<lambda>x. hint_cont rl (snd \<A>) a (clamp ok x)))"
    by (simp add: hint_game_def guard_def bind_map_spmf o_def)
  also have "\<dots> = bind_spmf unif (\<lambda>a. bind_spmf (fst \<A> a) (\<lambda>x. hint_cont rl (snd \<A>) a x))"
    by (intro bind_spmf_cong refl k)
  finally show ?thesis by (simp add: hint_game_def)
qed

theorem bounded_hint_suffices:
  fixes \<A> :: "('r, 's) hint_adversary"
  assumes ok0: "ok 0 0"
    and ign: "\<And>a x. x \<in> set_spmf (fst \<A> a) \<Longrightarrow> \<not> ok (fst (fst x)) (snd (fst x))
                  \<Longrightarrow> \<exists>c. \<forall>v h1 h2. snd \<A> (snd x) v h1 h2 = c"
  shows "\<exists>\<B> :: ('r, 's) hint_adversary. admissible ok \<B> \<and> hint_adv \<B> = hint_adv \<A>"
proof -
  have 1: "admissible ok (guard ok \<A>)" using ok0 by (rule admissible_guard)
  have g: "hint_game rl (guard ok \<A>) = hint_game rl \<A>" for rl
    by (rule hint_game_guard) (rule ign)
  have 2: "hint_adv (guard ok \<A>) = hint_adv \<A>"
    by (simp add: hint_adv_def g)
  from 1 2 show ?thesis by blast
qed

text \<open>
  The shape of the reduction in the proof of sender's privacy: the first stage runs the
  receiver on \<open>a\<close>, obtaining statement, witness and state, and outputs coefficients
  computed from the witness; the second stage uses the challenge only if the relation
  holds.  If the relation implies the bounds, the reduction can be taken admissible.
\<close>

definition rel_adversary ::
  "('r \<Rightarrow> ('st \<times> 'w \<times> 'z) spmf) \<Rightarrow> ('w \<Rightarrow> 'r) \<Rightarrow> ('w \<Rightarrow> 'r) \<Rightarrow> ('r \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool)
   \<Rightarrow> ('r \<times> 'st \<times> 'w \<times> 'z \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> bool spmf) \<Rightarrow> ('r \<times> 'st \<times> 'w \<times> 'z \<Rightarrow> bool spmf)
   \<Rightarrow> ('r, 'r \<times> 'st \<times> 'w \<times> 'z) hint_adversary" where
  "rel_adversary Z1 cs_of ce_of rel G H =
    (\<lambda>a. bind_spmf (Z1 a) (\<lambda>(st, w, z). return_spmf ((cs_of w, ce_of w), (a, st, w, z))),
     \<lambda>s v h1 h2. if rel (fst s) (fst (snd s)) (fst (snd (snd s))) then G s v h1 h2 else H s)"

theorem rel_adversary_bounded:
  assumes ok0: "ok 0 0"
    and bnd: "\<And>a st w. rel a st w \<Longrightarrow> ok (cs_of w) (ce_of w)"
  shows "admissible ok (guard ok (rel_adversary Z1 cs_of ce_of rel G H))"
    and "hint_adv (guard ok (rel_adversary Z1 cs_of ce_of rel G H))
         = hint_adv (rel_adversary Z1 cs_of ce_of rel G H)"
proof -
  let ?A = "rel_adversary Z1 cs_of ce_of rel G H"
  have ign: "\<exists>c. \<forall>v h1 h2. snd ?A (snd x) v h1 h2 = c"
    if x: "x \<in> set_spmf (fst ?A a)" and nok: "\<not> ok (fst (fst x)) (snd (fst x))" for a x
  proof -
    from x obtain st w z where e: "x = ((cs_of w, ce_of w), (a, st, w, z))"
      by (auto simp: rel_adversary_def)
    have "\<not> rel a st w" using nok bnd[of a st w] by (auto simp: e)
    then have "\<forall>v h1 h2. snd ?A (snd x) v h1 h2 = H (snd x)"
      by (simp add: rel_adversary_def e)
    then show ?thesis by blast
  qed
  show "admissible ok (guard ok ?A)" using ok0 by (rule admissible_guard)
  have g: "hint_game rl (guard ok ?A) = hint_game rl ?A" for rl
    by (rule hint_game_guard) (erule (1) ign)
  show "hint_adv (guard ok ?A) = hint_adv ?A"
    by (simp add: hint_adv_def g)
qed

end

end
