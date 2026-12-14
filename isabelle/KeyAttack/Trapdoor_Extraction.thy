(*  Title:      Trapdoor_Extraction.thy
    S4/S6: an extractor that does not depend on the environment.

    Setup outputs a public key and a trapdoor.  The prover adds to its statement an
    encryption ct of its witness under the public key and proves, with a proof system
    that is only assumed sound, that ct encrypts a witness.  The extractor decrypts ct
    with the trapdoor.  It is a fixed function of the trapdoor and the transcript, so it
    is the same for every prover, and its knowledge error is at most the soundness error.
    (Witness_Extraction.transcript_extractor_leaks does not apply: the verifier has no trapdoor.)
*)

theory Trapdoor_Extraction
  imports Witness_Extraction Attack_Prob
begin

locale trapdoor_ext =
  fixes Setup :: "('pk \<times> 'sk) spmf"
    and Src :: "'a spmf"
    and Enc :: "'pk \<Rightarrow> 'w \<Rightarrow> 'r \<Rightarrow> 'ct"
    and Dec :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'w option"
    and R :: "'a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and V :: "'pk \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'ct \<Rightarrow> 'pf \<Rightarrow> bool"
  assumes correct: "(pk, sk) \<in> set_spmf Setup \<Longrightarrow> Dec sk (Enc pk w r) = Some w"
begin

text \<open>The language of the extended statement.\<close>

definition in_lang :: "'pk \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'ct \<Rightarrow> bool" where
  "in_lang pk a st ct \<longleftrightarrow> (\<exists>w r. R a st w \<and> ct = Enc pk w r)"

definition exec :: "('pk \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'ct \<times> 'pf \<times> 'zs) spmf)
                    \<Rightarrow> ('pk \<times> 'sk \<times> 'a \<times> 'st \<times> 'ct \<times> 'pf \<times> 'zs) spmf" where
  "exec Z1 = bind_spmf Setup (\<lambda>(pk, sk). bind_spmf Src (\<lambda>a.
               map_spmf (\<lambda>(st, ct, pf, zs). (pk, sk, a, st, ct, pf, zs)) (Z1 pk a)))"

lemma exec_setup:
  assumes "(pk, sk, a, st, ct, pf, zs) \<in> set_spmf (exec Z1)"
  shows "(pk, sk) \<in> set_spmf Setup"
  using assms by (auto simp: exec_def)

lemma dec_valid:
  assumes "(pk, sk) \<in> set_spmf Setup" and "in_lang pk a st ct"
  shows "valid_wit R a st (Dec sk ct)"
proof -
  from assms(2) obtain w r where w: "R a st w" and ct: "ct = Enc pk w r"
    unfolding in_lang_def by blast
  have "Dec sk ct = Some w" unfolding ct by (rule correct[OF assms(1)])
  then show ?thesis using w by (simp add: valid_wit_def)
qed

text \<open>Soundness error of the proof system against \<open>Z1\<close>, and the failure probability of
  the fixed extractor \<open>Dec sk ct\<close> against the same \<open>Z1\<close>.\<close>

definition sound_err :: "('pk \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'ct \<times> 'pf \<times> 'zs) spmf) \<Rightarrow> real" where
  "sound_err Z1 = prob (exec Z1)
     {(pk, sk, a, st, ct, pf, zs). V pk a st ct pf \<and> \<not> in_lang pk a st ct}"

definition ext_err :: "('pk \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'ct \<times> 'pf \<times> 'zs) spmf) \<Rightarrow> real" where
  "ext_err Z1 = prob (exec Z1)
     {(pk, sk, a, st, ct, pf, zs). V pk a st ct pf \<and> \<not> valid_wit R a st (Dec sk ct)}"

theorem trapdoor_extractor:
  fixes Z1 :: "'pk \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'ct \<times> 'pf \<times> 'zs) spmf"
  shows "ext_err Z1 \<le> sound_err Z1"
  unfolding ext_err_def sound_err_def
proof (rule prob_mono_support)
  fix x :: "'pk \<times> 'sk \<times> 'a \<times> 'st \<times> 'ct \<times> 'pf \<times> 'zs"
  assume x: "x \<in> set_spmf (exec Z1)"
    and bad: "x \<in> {(pk, sk, a, st, ct, pf, zs). V pk a st ct pf \<and> \<not> valid_wit R a st (Dec sk ct)}"
  obtain pk sk a st ct pf zs where xe: "x = (pk, sk, a, st, ct, pf, zs)" by (cases x)
  have s: "(pk, sk) \<in> set_spmf Setup" using x unfolding xe by (rule exec_setup)
  have v: "V pk a st ct pf" and nv: "\<not> valid_wit R a st (Dec sk ct)"
    using bad unfolding xe by simp_all
  have "\<not> in_lang pk a st ct" using dec_valid[OF s] nv by blast
  then show "x \<in> {(pk, sk, a, st, ct, pf, zs). V pk a st ct pf \<and> \<not> in_lang pk a st ct}"
    unfolding xe using v by simp
qed

text \<open>The same extractor for all provers: a uniform bound on the soundness error gives
  a uniform bound on the extraction error.\<close>

corollary trapdoor_extractor_uniform:
  assumes "\<And>Z1 :: 'pk \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'ct \<times> 'pf \<times> 'zs) spmf. sound_err Z1 \<le> \<sigma>"
  shows "ext_err (Z1 :: 'pk \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'ct \<times> 'pf \<times> 'zs) spmf) \<le> \<sigma>"
  using trapdoor_extractor[of Z1] assms[of Z1] by linarith

end

end
