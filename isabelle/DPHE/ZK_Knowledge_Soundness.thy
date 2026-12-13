(*  Title:      ZK_Knowledge_Soundness.thy
    The repaired CKKS protocol with a concrete argument of knowledge in place of the
    ideal functionality F_ZKAoK: the receiver sends a statement and a proof, the
    sender checks the proof with a verifier V and answers only if it accepts.
    Knowledge soundness is concrete, in the form of witness-extended emulation:
    an extractor Ext, given the receiver's whole first stage (so it may rewind it),
    outputs the same view together with a witness, and the probability that V
    accepts without a valid extracted witness is at most kappa.  Sender privacy then
    holds with the extra slack kappa.  Because the simulator uses Ext on the
    environment's first stage, it depends on the environment: the result is a
    stand-alone sender-privacy statement, not the paper's UC-style Definition 11
    (where the simulator is fixed before the environment).
*)

theory ZK_Knowledge_Soundness
  imports CKKS_Sender_Privacy
begin

section \<open>Identical until bad\<close>

lemma accept_bind_bad:
  assumes eq: "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> bad x \<Longrightarrow> f x = g x"
  shows "accept (bind_spmf p f) D \<le> accept (bind_spmf p g) D + prob p {x. bad x}"
proof -
  have int: "integrable (measure_spmf p) (\<lambda>x. accept (h x) D)" for h :: "'a \<Rightarrow> 'b spmf"
    by (rule measure_spmf.integrable_const_bound[where B = 1]) (simp_all add: accept_nonneg accept_le_1)
  have ii: "integrable (measure_spmf p) (indicator {x. bad x} :: 'a \<Rightarrow> real)"
    by (rule measure_spmf.integrable_const_bound[where B = 1]) (auto split: split_indicator)
  have "accept (bind_spmf p f) D = (\<integral> x. accept (f x) D \<partial>measure_spmf p)"
    by (rule accept_bind)
  also have "\<dots> \<le> (\<integral> x. accept (g x) D + indicator {x. bad x} x \<partial>measure_spmf p)"
  proof (rule integral_mono_AE)
    show "integrable (measure_spmf p) (\<lambda>x. accept (f x) D)" by (rule int)
    show "integrable (measure_spmf p) (\<lambda>x. accept (g x) D + indicator {x. bad x} x)"
      using int[of g] ii by (rule Bochner_Integration.integrable_add)
    show "AE x in measure_spmf p. accept (f x) D \<le> accept (g x) D + indicator {x. bad x} x"
      unfolding AE_measure_spmf_iff
    proof
      fix x assume x: "x \<in> set_spmf p"
      show "accept (f x) D \<le> accept (g x) D + indicator {x. bad x} x"
      proof (cases "bad x")
        case True
        then show ?thesis using accept_le_1[of "f x" D] accept_nonneg[of "g x" D] by simp
      next
        case False
        then show ?thesis using eq[OF x] by simp
      qed
    qed
  qed
  also have "\<dots> = (\<integral> x. accept (g x) D \<partial>measure_spmf p) + prob p {x. bad x}"
    using int[of g] ii by (simp add: Bochner_Integration.integral_add measure_spmf.emeasure_finite)
  also have "(\<integral> x. accept (g x) D \<partial>measure_spmf p) = accept (bind_spmf p g) D"
    by (rule accept_bind[symmetric])
  finally show ?thesis .
qed

lemma cdp_close_bad:
  assumes eq: "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> bad x \<Longrightarrow> f x = g x"
    and k: "prob p {x. bad x} \<le> \<kappa>"
  shows "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p f) (bind_spmf p g)"
    and "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p g) (bind_spmf p f)"
proof -
  show "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p f) (bind_spmf p g)"
    unfolding cdp_close_def exp_zero mult_1
  proof
    fix D
    show "accept (bind_spmf p f) D \<le> accept (bind_spmf p g) D + \<kappa>"
    proof -
      have "accept (bind_spmf p f) D \<le> accept (bind_spmf p g) D + prob p {x. bad x}"
        by (rule accept_bind_bad) (fact eq)
      then show ?thesis using k by linarith
    qed
  qed
  have eq': "g x = f x" if "x \<in> set_spmf p" "\<not> bad x" for x using eq[OF that] by simp
  show "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p g) (bind_spmf p f)"
    unfolding cdp_close_def exp_zero mult_1
  proof
    fix D
    show "accept (bind_spmf p g) D \<le> accept (bind_spmf p f) D + \<kappa>"
    proof -
      have "accept (bind_spmf p g) D \<le> accept (bind_spmf p f) D + prob p {x. bad x}"
        by (rule accept_bind_bad) (fact eq')
      then show ?thesis using k by linarith
    qed
  qed
qed

section \<open>Concrete knowledge soundness\<close>

text \<open>
  \<open>Z1\<close> is the receiver's first stage: on the reference string it outputs a statement, a
  proof and its state.  The extractor gets \<open>Z1\<close> itself (it may rewind it) and must
  reproduce its output distribution exactly, adding a witness (witness-extended emulation);
  \<open>\<kappa>\<close> bounds the probability, over a uniform reference string, that the verifier accepts
  while the extracted witness is missing or invalid.
\<close>

definition valid_wit :: "('a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'w option \<Rightarrow> bool" where
  "valid_wit R a st wo \<longleftrightarrow> (case wo of Some w \<Rightarrow> R a st w | None \<Rightarrow> False)"

definition knowledge_sound ::
  "('a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'st \<Rightarrow> 'pf \<Rightarrow> bool)
   \<Rightarrow> ('a \<Rightarrow> ('st \<times> 'pf \<times> 'zs) spmf) \<Rightarrow> ('a \<Rightarrow> ('st \<times> 'pf \<times> 'zs \<times> 'w option) spmf) \<Rightarrow> real \<Rightarrow> bool" where
  "knowledge_sound R V Z1 E \<kappa> \<longleftrightarrow>
     (\<forall>a. map_spmf (\<lambda>(st, pf, zs, wo). (st, pf, zs)) (E a) = Z1 a) \<and>
     prob (bind_spmf (spmf_of_set UNIV) (\<lambda>a. map_spmf (Pair a) (E a)))
          {(a, st, pf, zs, wo). V a st pf \<and> \<not> valid_wit R a st wo} \<le> \<kappa>"

lemma knowledge_sound_trivial: "knowledge_sound R V Z1 (\<lambda>a. map_spmf (\<lambda>(st, pf, zs). (st, pf, zs, None)) (Z1 a)) 1"
  unfolding knowledge_sound_def
  by (simp add: spmf.map_comp o_def split_def measure_spmf.subprob_measure_le_1)

text \<open>The trivial extractor shows that the hypothesis below is a property of the proof
  system \<open>V\<close> only through the size of \<open>\<kappa>\<close>; with \<open>\<kappa> = 1\<close> it always holds.\<close>

locale ckks_dphe_zk = ckks_dphe N \<tau> \<epsilon> q1 emb chi0 chi1 chi2 chi3 rel ek0_of sk_of eek_of x_of eval f err ok
  for N \<tau> \<epsilon> q1 emb chi0 chi1 chi2 chi3
    and rel :: "'r :: {comm_ring_1, finite} \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and ek0_of sk_of eek_of x_of
    and eval :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'r \<times> 'r"
    and f :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> int list" and err ok +
  fixes V :: "'r \<Rightarrow> 'st \<Rightarrow> 'pf \<Rightarrow> bool"
    and Ext :: "('r \<Rightarrow> ('st \<times> 'pf \<times> 'zs) spmf) \<Rightarrow> 'r \<Rightarrow> ('st \<times> 'pf \<times> 'zs \<times> 'w option) spmf"
    and \<kappa> :: "('r \<Rightarrow> ('st \<times> 'pf \<times> 'zs) spmf) \<Rightarrow> real"
  assumes ks: "\<And>Z1. knowledge_sound rel V Z1 (Ext Z1) (\<kappa> Z1)"
begin

lemma ext_view: "map_spmf (\<lambda>(st, pf, zs, wo). (st, pf, zs)) (Ext Z1 a) = Z1 a"
  using ks[of Z1] unfolding knowledge_sound_def by simp

lemma \<kappa>_nonneg: "0 \<le> \<kappa> Z1"
  using ks[of Z1] unfolding knowledge_sound_def by (elim conjE) (rule order_trans[OF measure_nonneg])

section \<open>The protocol with a verified proof\<close>

type_synonym ('a, 'b, 'c, 'd, 'out) zenv =
  "('a \<Rightarrow> ('b \<times> 'c \<times> 'd) spmf) \<times> ('d \<Rightarrow> ('a \<times> 'a) option \<Rightarrow> 'out spmf)"

definition real_zk :: "'\<theta> \<Rightarrow> ('r, 'st, 'pf, 'zs, 'out) zenv \<Rightarrow> 'out spmf" where
  "real_zk \<theta> Z = do {
     a \<leftarrow> unif;
     (st, pf, zs) \<leftarrow> fst Z a;
     if V a st pf then bind_spmf (sender_out \<theta> a st) (\<lambda>ct. snd Z zs (Some ct))
     else snd Z zs None }"

definition wsel :: "'w option \<Rightarrow> 'w" where
  "wsel wo = (case wo of Some w \<Rightarrow> w | None \<Rightarrow> undefined)"

text \<open>The environment of the \<open>F\<^sub>Z\<^sub>K\<^sub>A\<^sub>o\<^sub>K\<close>-hybrid world that runs \<open>Z\<close> together with the
  extractor; it forwards the sender's answer only if the proof verified.\<close>

definition to_env :: "('r, 'st, 'pf, 'zs, 'out) zenv \<Rightarrow> ('r, 'st, 'w, 'zs \<times> bool, 'out) env" where
  "to_env Z =
    (\<lambda>a. map_spmf (\<lambda>(st, pf, zs, wo). (st, wsel wo, (zs, V a st pf))) (Ext (fst Z) a),
     \<lambda>(zs, acc) c. if acc then snd Z zs c else snd Z zs None)"

definition X :: "('r, 'st, 'pf, 'zs, 'out) zenv \<Rightarrow> ('r \<times> 'st \<times> 'pf \<times> 'zs \<times> 'w option) spmf" where
  "X Z = bind_spmf unif (\<lambda>a. map_spmf (Pair a) (Ext (fst Z) a))"

definition g1 :: "'\<theta> \<Rightarrow> ('r, 'st, 'pf, 'zs, 'out) zenv \<Rightarrow> 'r \<times> 'st \<times> 'pf \<times> 'zs \<times> 'w option \<Rightarrow> 'out spmf" where
  "g1 \<theta> Z = (\<lambda>(a, st, pf, zs, wo).
     if V a st pf then bind_spmf (sender_out \<theta> a st) (\<lambda>ct. snd Z zs (Some ct)) else snd Z zs None)"

definition g2 :: "'\<theta> \<Rightarrow> ('r, 'st, 'pf, 'zs, 'out) zenv \<Rightarrow> 'r \<times> 'st \<times> 'pf \<times> 'zs \<times> 'w option \<Rightarrow> 'out spmf" where
  "g2 \<theta> Z = (\<lambda>(a, st, pf, zs, wo).
     if rel a st (wsel wo)
     then bind_spmf (sender_out \<theta> a st) (\<lambda>ct. if V a st pf then snd Z zs (Some ct) else snd Z zs None)
     else (if V a st pf then snd Z zs None else snd Z zs None))"

lemma real_zk_X: "real_zk \<theta> Z = bind_spmf (X Z) (g1 \<theta> Z)"
proof -
  have "real_zk \<theta> Z = bind_spmf unif (\<lambda>a.
          bind_spmf (map_spmf (\<lambda>(st, pf, zs, wo). (st, pf, zs)) (Ext (fst Z) a))
            (\<lambda>(st, pf, zs). if V a st pf then bind_spmf (sender_out \<theta> a st) (\<lambda>ct. snd Z zs (Some ct))
                             else snd Z zs None))"
    unfolding real_zk_def ext_view ..
  also have "\<dots> = bind_spmf (X Z) (g1 \<theta> Z)"
    unfolding X_def g1_def by (simp add: bind_map_spmf bind_spmf_assoc o_def split_def cong: if_cong)
  finally show ?thesis .
qed

lemma real_exec_X: "real_exec \<theta> (to_env Z) = bind_spmf (X Z) (g2 \<theta> Z)"
  unfolding real_exec_def to_env_def X_def g2_def
  by (simp add: bind_map_spmf bind_spmf_assoc o_def split_def cong: if_cong)

lemma g1_g2:
  assumes "\<not> (V a st pf \<and> \<not> valid_wit rel a st wo)"
  shows "g1 \<theta> Z (a, st, pf, zs, wo) = g2 \<theta> Z (a, st, pf, zs, wo)"
proof (cases "V a st pf")
  case True
  then have "rel a st (wsel wo)"
    using assms by (cases wo) (simp_all add: valid_wit_def wsel_def)
  then show ?thesis using True by (simp add: g1_def g2_def)
next
  case False
  then show ?thesis
    by (simp add: g1_def g2_def bind_spmf_const lossless_weight_spmfD)
qed

theorem real_zk_hybrid:
  shows "cdp_close 0 (\<lambda>_. \<kappa> (fst Z)) (real_zk \<theta> Z) (real_exec \<theta> (to_env Z))"
    and "cdp_close 0 (\<lambda>_. \<kappa> (fst Z)) (real_exec \<theta> (to_env Z)) (real_zk \<theta> Z)"
proof -
  let ?bad = "\<lambda>(a, st, pf, zs, wo). V a st pf \<and> \<not> valid_wit rel a st wo"
  have eq: "g1 \<theta> Z x = g2 \<theta> Z x" if "x \<in> set_spmf (X Z)" "\<not> ?bad x" for x
  proof -
    obtain a st pf zs wo where x: "x = (a, st, pf, zs, wo)" using prod_cases5 by blast
    show ?thesis unfolding x by (rule g1_g2) (use that(2) in \<open>simp add: x\<close>)
  qed
  have k: "prob (X Z) {x. ?bad x} \<le> \<kappa> (fst Z)"
    using ks[of "fst Z"] unfolding knowledge_sound_def X_def unif_def
    by (simp add: case_prod_unfold)
  show "cdp_close 0 (\<lambda>_. \<kappa> (fst Z)) (real_zk \<theta> Z) (real_exec \<theta> (to_env Z))"
    unfolding real_zk_X real_exec_X by (rule cdp_close_bad(1)[OF eq k])
  show "cdp_close 0 (\<lambda>_. \<kappa> (fst Z)) (real_exec \<theta> (to_env Z)) (real_zk \<theta> Z)"
    unfolding real_zk_X real_exec_X by (rule cdp_close_bad(2)[OF eq k])
qed

section \<open>Sender's privacy with a concrete argument of knowledge\<close>

text \<open>The simulator is the extractor followed by the simulator of the hybrid world.
  It runs \<open>Ext\<close> on the environment's first stage, so it depends on the environment:
  this is stand-alone sender privacy (for each environment a simulator), weaker than the
  UC-style Definition 11 of the paper.\<close>

sublocale zm: dphe_model "\<lambda>_ _. True" "lap_M N \<tau> \<epsilon> f" "\<lambda>\<theta> (_ :: unit) Z. real_zk \<theta> Z"
  "\<lambda>(_ :: unit) Z. ideal_pre (to_env Z)" "\<lambda>(_ :: unit) Z. ideal_post (to_env Z)" .

lemma zm_ideal: "zm.ideal_exec \<theta> () Z = dm.ideal_exec \<theta> () (to_env Z)"
  by (simp add: zm.ideal_exec_def dm.ideal_exec_def)

theorem sender_private_zk:
  "zm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * (hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z)))"
  unfolding zm.sender_private_def
proof (intro allI exI[where x = "()"] conjI)
  fix Z :: "('r, 'st, 'pf, 'zs, 'out) zenv" and \<theta> :: '\<theta>
  have e1: "1 \<le> exp \<epsilon>" using \<epsilon> by simp
  have h0: "0 \<le> hint_adv A" for A :: "('r, 's) hint_adversary" by (simp add: hint_adv_def)
  have k0: "0 \<le> \<kappa> (fst Z)" by (rule \<kappa>_nonneg)
  have "cdp_close (0 + \<epsilon>) (\<lambda>D. \<kappa> (fst Z) + exp 0 * hint_adv (red \<theta> (to_env Z) D))
          (real_zk \<theta> Z) (dm.ideal_exec \<theta> () (to_env Z))"
    by (rule cdp_close_trans[OF real_zk_hybrid(1) sender_privacy_dummy(1)])
  then show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z)))
               (real_zk \<theta> Z) (zm.ideal_exec \<theta> () Z)"
    unfolding zm_ideal
  proof (rule cdp_close_mono)
    fix D
    have "hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z) \<le> exp \<epsilon> * (hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z))"
    proof -
      have "1 * (hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z)) \<le> exp \<epsilon> * (hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z))"
        using e1 h0[of "red \<theta> (to_env Z) D"] k0 by (intro mult_right_mono) simp_all
      then show ?thesis by simp
    qed
    then show "\<kappa> (fst Z) + exp 0 * hint_adv (red \<theta> (to_env Z) D)
                 \<le> exp \<epsilon> * (hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z))"
      by simp
  qed simp
  have "cdp_close (\<epsilon> + 0) (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> (to_env Z) D) + exp \<epsilon> * \<kappa> (fst Z))
          (dm.ideal_exec \<theta> () (to_env Z)) (real_zk \<theta> Z)"
    by (rule cdp_close_trans[OF sender_privacy_dummy(2) real_zk_hybrid(2)])
  then show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (hint_adv (red \<theta> (to_env Z) D) + \<kappa> (fst Z)))
               (zm.ideal_exec \<theta> () Z) (real_zk \<theta> Z)"
    unfolding zm_ideal by (simp add: distrib_left)
qed

end

end
