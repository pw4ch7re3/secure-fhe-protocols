(*  Title:      Witness_Extraction.thy
    S4: what kind of extraction the repaired sender-privacy theorem needs.

    knowledge_sound below is the hypothesis used for the protocol with a concrete argument
    of knowledge: an extractor that may depend on the whole first stage of the receiver,
    reproduces its view exactly and outputs a witness, except with probability kappa
    (witness-extended emulation).

    1. A rewinding extractor is enough for it: for a three-move public-coin argument with
       special soundness, the extractor that re-runs the response stage on the other
       challenges has knowledge error 1 / (number of challenges).
    2. An extractor that sees only the statement and the proof, with no trapdoor, cannot
       be used: whoever sees the proof then computes a valid witness.
*)

theory Witness_Extraction
  imports FHE_Base.Prob_Hybrid
begin

section \<open>Witness-extended emulation\<close>

definition valid_wit :: "('a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'w option \<Rightarrow> bool" where
  "valid_wit R a st wo \<longleftrightarrow> (case wo of Some w \<Rightarrow> R a st w | None \<Rightarrow> False)"

definition knowledge_sound ::
  "('a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 'st \<Rightarrow> 'pf \<Rightarrow> bool)
   \<Rightarrow> ('a \<Rightarrow> ('st \<times> 'pf \<times> 'zs) spmf) \<Rightarrow> ('a \<Rightarrow> ('st \<times> 'pf \<times> 'zs \<times> 'w option) spmf) \<Rightarrow> real \<Rightarrow> bool" where
  "knowledge_sound R V Z1 E \<kappa> \<longleftrightarrow>
     (\<forall>a. map_spmf (\<lambda>(st, pf, zs, wo). (st, pf, zs)) (E a) = Z1 a) \<and>
     prob (bind_spmf (spmf_of_set UNIV) (\<lambda>a. map_spmf (Pair a) (E a)))
          {(a, st, pf, zs, wo). V a st pf \<and> \<not> valid_wit R a st wo} \<le> \<kappa>"

lemma prob_bind_le:
  assumes le: "\<And>x. x \<in> set_spmf p \<Longrightarrow> prob (f x) A \<le> c" and c: "0 \<le> c"
  shows "prob (bind_spmf p f) A \<le> c"
proof -
  have "emeasure (measure_spmf (bind_spmf p f)) A
        = (\<integral>\<^sup>+ x. emeasure (measure_spmf (f x)) A \<partial>measure_spmf p)"
    by (rule emeasure_bind_spmf)
  also have "\<dots> \<le> (\<integral>\<^sup>+ x. ennreal c \<partial>measure_spmf p)"
    by (rule nn_integral_mono_AE)
       (use le c in \<open>auto simp: AE_measure_spmf_iff measure_spmf.emeasure_eq_measure ennreal_le_iff\<close>)
  also have "\<dots> = ennreal c * emeasure (measure_spmf p) (space (measure_spmf p))"
    by simp
  also have "\<dots> \<le> ennreal c * 1"
    by (intro mult_left_mono) (simp_all add: measure_spmf.subprob_emeasure_le_1)
  finally show ?thesis
    using c by (simp add: measure_spmf.emeasure_eq_measure ennreal_le_iff)
qed

section \<open>Rewinding extraction for a special-sound three-move argument\<close>

text \<open>
  The prover's first stage \<open>A1\<close> outputs the statement, the commitment and its state (which
  holds its remaining coins); the response stage \<open>A2\<close> answers a challenge.  The proof is
  the transcript.
\<close>

lemma bad_card:
  fixes Acc :: "'ch :: finite set"
  shows "card {ch. ch \<in> Acc \<and> (\<forall>c. c \<noteq> ch \<longrightarrow> c \<notin> Acc)} \<le> 1"
proof -
  define T where "T = {ch. ch \<in> Acc \<and> (\<forall>c. c \<noteq> ch \<longrightarrow> c \<notin> Acc)}"
  have mem: "y \<in> Acc \<and> (\<forall>c. c \<noteq> y \<longrightarrow> c \<notin> Acc)" if "y \<in> T" for y
    using that unfolding T_def by (rule CollectD)
  have "card T \<le> 1"
  proof (cases "T = {}")
    case True
    have "card T = 0" unfolding True by (rule card.empty)
    then show ?thesis by linarith
  next
    case False
    then obtain x where x: "x \<in> T" by blast
    have "T \<subseteq> {x}"
    proof
      fix y assume "y \<in> T"
      then have "y \<in> Acc" using mem by blast
      moreover have "\<forall>c. c \<noteq> x \<longrightarrow> c \<notin> Acc" using mem[OF x] by blast
      ultimately have "y = x" by blast
      then show "y \<in> {x}" by (simp only: singleton_iff)
    qed
    moreover have "finite {x}" by (rule finite.intros)+
    ultimately have "card T \<le> card {x}" by (rule card_mono[rotated])
    moreover have "card {x} = 1" by (simp only: card.empty card.insert finite.intros empty_iff not_False_eq_True)
    ultimately show ?thesis by linarith
  qed
  then show ?thesis unfolding T_def .
qed

locale special_sound =
  fixes R :: "'a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and V :: "'a \<Rightarrow> 'st \<Rightarrow> 'cm \<times> ('ch :: finite) \<times> 'rs \<Rightarrow> bool"
    and W :: "'a \<Rightarrow> 'st \<Rightarrow> 'cm \<Rightarrow> 'ch \<Rightarrow> 'rs \<Rightarrow> 'ch \<Rightarrow> 'rs \<Rightarrow> 'w"
  assumes ss: "c \<noteq> c' \<Longrightarrow> V a st (cm, c, rs) \<Longrightarrow> V a st (cm, c', rs')
               \<Longrightarrow> R a st (W a st cm c rs c' rs')"
begin

definition run :: "('a \<Rightarrow> ('st \<times> 'cm \<times> 's1) spmf) \<Rightarrow> ('s1 \<Rightarrow> 'ch \<Rightarrow> 'rs \<times> 'zs)
                   \<Rightarrow> 'a \<Rightarrow> ('st \<times> ('cm \<times> 'ch \<times> 'rs) \<times> 'zs) spmf" where
  "run A1 A2 a = bind_spmf (A1 a) (\<lambda>(st, cm, s1).
     map_spmf (\<lambda>ch. (st, (cm, ch, fst (A2 s1 ch)), snd (A2 s1 ch))) (spmf_of_set UNIV))"

definition wit :: "('s1 \<Rightarrow> 'ch \<Rightarrow> 'rs \<times> 'zs) \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'cm \<Rightarrow> 's1 \<Rightarrow> 'ch \<Rightarrow> 'w option" where
  "wit A2 a st cm s1 ch =
     (if V a st (cm, ch, fst (A2 s1 ch)) \<and> (\<exists>c. c \<noteq> ch \<and> V a st (cm, c, fst (A2 s1 c)))
      then Some (W a st cm ch (fst (A2 s1 ch))
                   (SOME c. c \<noteq> ch \<and> V a st (cm, c, fst (A2 s1 c)))
                   (fst (A2 s1 (SOME c. c \<noteq> ch \<and> V a st (cm, c, fst (A2 s1 c))))))
      else None)"

definition tr :: "('s1 \<Rightarrow> 'ch \<Rightarrow> 'rs \<times> 'zs) \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'cm \<Rightarrow> 's1 \<Rightarrow> 'ch
                  \<Rightarrow> 'st \<times> ('cm \<times> 'ch \<times> 'rs) \<times> 'zs \<times> 'w option" where
  "tr A2 a st cm s1 ch = (st, (cm, ch, fst (A2 s1 ch)), snd (A2 s1 ch), wit A2 a st cm s1 ch)"

definition ext_step :: "('s1 \<Rightarrow> 'ch \<Rightarrow> 'rs \<times> 'zs) \<Rightarrow> 'a \<Rightarrow> 'st \<times> 'cm \<times> 's1
                        \<Rightarrow> ('st \<times> ('cm \<times> 'ch \<times> 'rs) \<times> 'zs \<times> 'w option) spmf" where
  "ext_step A2 a x = (case x of (st, cm, s1) \<Rightarrow> map_spmf (tr A2 a st cm s1) (spmf_of_set UNIV))"

text \<open>The extractor: run the prover once; if the transcript verifies, rewind the response
  stage to the other challenges.\<close>

definition ext :: "('a \<Rightarrow> ('st \<times> 'cm \<times> 's1) spmf) \<Rightarrow> ('s1 \<Rightarrow> 'ch \<Rightarrow> 'rs \<times> 'zs)
                   \<Rightarrow> 'a \<Rightarrow> ('st \<times> ('cm \<times> 'ch \<times> 'rs) \<times> 'zs \<times> 'w option) spmf" where
  "ext A1 A2 a = bind_spmf (A1 a) (ext_step A2 a)"

lemma wit_valid:
  assumes v: "V a st (cm, ch, fst (A2 s1 ch))"
    and o: "c \<noteq> ch" "V a st (cm, c, fst (A2 s1 c))"
  shows "valid_wit R a st (wit A2 a st cm s1 ch)"
proof -
  let ?P = "\<lambda>c. c \<noteq> ch \<and> V a st (cm, c, fst (A2 s1 c))"
  have ex: "\<exists>c. ?P c" using o by blast
  then have s: "?P (SOME c. ?P c)" by (rule someI_ex)
  have "R a st (W a st cm ch (fst (A2 s1 ch)) (SOME c. ?P c) (fst (A2 s1 (SOME c. ?P c))))"
  proof (rule ss)
    show "ch \<noteq> (SOME c. ?P c)" using s[THEN conjunct1] by (rule not_sym)
    show "V a st (cm, ch, fst (A2 s1 ch))" by (rule v)
    show "V a st (cm, SOME c. ?P c, fst (A2 s1 (SOME c. ?P c)))" using s by blast
  qed
  then show ?thesis using v ex by (simp add: wit_def valid_wit_def)
qed

lemma ext_view: "map_spmf (\<lambda>(st, pf, zs, wo). (st, pf, zs)) (ext A1 A2 a) = run A1 A2 a"
  unfolding ext_def run_def map_spmf_bind_spmf o_def
  by (rule bind_spmf_cong[OF refl]) (auto simp: ext_step_def tr_def spmf.map_comp o_def)

theorem rewinding_knowledge_sound:
  fixes A1 :: "'a \<Rightarrow> ('st \<times> 'cm \<times> 's1) spmf" and A2 :: "'s1 \<Rightarrow> 'ch \<Rightarrow> 'rs \<times> 'zs"
  shows "knowledge_sound R V (run A1 A2) (ext A1 A2) (1 / real CARD('ch))"
  unfolding knowledge_sound_def
proof (intro conjI allI)
  fix a show "map_spmf (\<lambda>(st, pf, zs, wo). (st, pf, zs)) (ext A1 A2 a) = run A1 A2 a"
    by (rule ext_view)
next
  let ?B = "{(a, st, pf, zs, wo). V a st pf \<and> \<not> valid_wit R a st wo}"
  show "prob (bind_spmf (spmf_of_set UNIV) (\<lambda>a. map_spmf (Pair a) (ext A1 A2 a))) ?B
        \<le> 1 / real CARD('ch)"
  proof (rule prob_bind_le)
    fix a :: 'a
    have "prob (ext A1 A2 a) (Pair a -` ?B) \<le> 1 / real CARD('ch)"
      unfolding ext_def
    proof (rule prob_bind_le)
      fix x :: "'st \<times> 'cm \<times> 's1"
      obtain st cm s1 where x: "x = (st, cm, s1)" by (cases x)
      let ?T = "{ch. ch \<in> {ch. V a st (cm, ch, fst (A2 s1 ch))}
                   \<and> (\<forall>c. c \<noteq> ch \<longrightarrow> c \<notin> {ch. V a st (cm, ch, fst (A2 s1 ch))})}"
      have sub: "tr A2 a st cm s1 -` (Pair a -` ?B) \<subseteq> ?T"
      proof
        fix ch assume "ch \<in> tr A2 a st cm s1 -` (Pair a -` ?B)"
        then have v: "V a st (cm, ch, fst (A2 s1 ch))"
          and nv: "\<not> valid_wit R a st (wit A2 a st cm s1 ch)"
          by (auto simp: tr_def)
        have "\<not> V a st (cm, c, fst (A2 s1 c))" if "c \<noteq> ch" for c
        proof
          assume vc: "V a st (cm, c, fst (A2 s1 c))"
          have "valid_wit R a st (wit A2 a st cm s1 ch)" using v that vc by (rule wit_valid)
          with nv show False by blast
        qed
        then show "ch \<in> ?T" using v by simp
      qed
      have "prob (ext_step A2 a x) (Pair a -` ?B)
            = prob (spmf_of_set UNIV) (tr A2 a st cm s1 -` (Pair a -` ?B))"
        by (simp add: x ext_step_def measure_map_spmf)
      also have "\<dots> \<le> prob (spmf_of_set (UNIV :: 'ch set)) ?T"
        by (rule measure_spmf.finite_measure_mono[OF sub]) simp
      also have "\<dots> = real (card ?T) / real CARD('ch)"
        by (simp add: measure_spmf_of_set)
      also have "\<dots> \<le> 1 / real CARD('ch)"
        by (rule divide_right_mono) (use bad_card[of "{ch. V a st (cm, ch, fst (A2 s1 ch))}"] in simp_all)
      finally show "prob (ext_step A2 a x) (Pair a -` ?B) \<le> 1 / real CARD('ch)" .
    qed simp
    then show "prob (map_spmf (Pair a) (ext A1 A2 a)) ?B \<le> 1 / real CARD('ch)"
      by (simp add: measure_map_spmf)
  qed simp
qed

end

section \<open>Extraction from the transcript alone gives the witness to the verifier\<close>

text \<open>
  An extractor that does not depend on the prover and has no trapdoor is a function \<open>X\<close> of
  the reference string, the statement and the proof.  If it has knowledge error \<open>\<kappa>\<close> for a
  prover \<open>Z1\<close>, then it outputs a valid witness whenever the verifier accepts, except with
  probability \<open>\<kappa>\<close>.  For the honest receiver this means that the sender, who can run \<open>X\<close>,
  learns a witness.  So an extractor that works for every environment needs a trapdoor
  in the reference string or the random oracle.
\<close>

definition transcript_ext :: "('a \<Rightarrow> 'st \<Rightarrow> 'pf \<Rightarrow> 'w option) \<Rightarrow> ('a \<Rightarrow> ('st \<times> 'pf \<times> 'zs) spmf)
                              \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'pf \<times> 'zs \<times> 'w option) spmf" where
  "transcript_ext X Z1 a = map_spmf (\<lambda>(st, pf, zs). (st, pf, zs, X a st pf)) (Z1 a)"

definition view :: "('a \<Rightarrow> ('st \<times> 'pf \<times> 'zs) spmf) \<Rightarrow> ('a \<times> 'st \<times> 'pf \<times> 'zs) spmf" where
  "view Z1 = bind_spmf (spmf_of_set UNIV) (\<lambda>a. map_spmf (Pair a) (Z1 a))"

theorem transcript_extractor_leaks:
  assumes ks: "knowledge_sound R V Z1 (transcript_ext X Z1) \<kappa>"
  shows "prob (view Z1) {(a, st, pf, zs). V a st pf} - \<kappa>
         \<le> prob (view Z1) {(a, st, pf, zs). valid_wit R a st (X a st pf)}"
proof -
  let ?g = "\<lambda>(a, st, pf, zs). (a, st, pf, zs, X a st pf)"
  let ?B = "{(a, st, pf, zs, wo). V a st pf \<and> \<not> valid_wit R a st wo}"
  let ?Bad = "{(a, st, pf, zs). V a st pf \<and> \<not> valid_wit R a st (X a st pf)}"
  let ?Val = "{(a, st, pf, zs). valid_wit R a st (X a st pf)}"
  let ?Acc = "{(a, st, pf, zs). V a st pf}"
  have eq: "bind_spmf (spmf_of_set UNIV) (\<lambda>a. map_spmf (Pair a) (transcript_ext X Z1 a))
            = map_spmf ?g (view Z1)"
    by (simp add: view_def transcript_ext_def map_spmf_bind_spmf o_def spmf.map_comp split_def)
  have pre: "?g -` ?B = ?Bad" by auto
  have "prob (map_spmf ?g (view Z1)) ?B \<le> \<kappa>"
    using ks unfolding knowledge_sound_def eq by (rule conjunct2)
  then have "prob (view Z1) (?g -` ?B) \<le> \<kappa>" by (simp only: measure_map_spmf)
  then have bad: "prob (view Z1) ?Bad \<le> \<kappa>" unfolding pre .
  have "prob (view Z1) ?Acc \<le> prob (view Z1) (?Val \<union> ?Bad)"
    by (rule measure_spmf.finite_measure_mono) auto
  also have "\<dots> \<le> prob (view Z1) ?Val + prob (view Z1) ?Bad"
    by (rule measure_Un_le) simp_all
  finally show ?thesis using bad by linarith
qed

end
