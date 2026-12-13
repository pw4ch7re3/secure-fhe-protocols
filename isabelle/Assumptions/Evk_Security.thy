(*  Title:      Evk_Security.thy
    Evaluation-key (circular / KDM) security as an explicit advantage term.

    A scheme with evaluation keys is split into a base scheme (key generation and encryption
    without evaluation keys) and an evaluation-key generator that may depend on the secret key.
    The circular-security assumption is the advantage evk_adv of distinguishing real evaluation
    keys from simulated ones that are sampled from the public key alone.  It is never assumed to
    be small: it appears as a term in the bound, next to the IND-CPA advantage of the base scheme.
*)

theory Evk_Security
  imports Game_Based_Crypto.IND_CPA_PK_Single
begin

locale evk_scheme =
  fixes key_gen :: "('pk \<times> 'sk) spmf"
    and evk_gen :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'evk spmf"
    and evk_sim :: "'pk \<Rightarrow> 'evk spmf"
    and enc :: "'pk \<Rightarrow> 'm \<Rightarrow> 'ct spmf"
    and dec :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'm option"
    and valid_plains :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes lossless_key_gen [simp]: "lossless_spmf key_gen"
    and lossless_evk_gen [simp]: "\<And>pk sk. lossless_spmf (evk_gen pk sk)"
    and lossless_evk_sim [simp]: "\<And>pk. lossless_spmf (evk_sim pk)"
begin

text \<open>Key generation that publishes the real evaluation keys, and its simulated counterpart.\<close>

definition key_gen_evk :: "(('pk \<times> 'evk) \<times> 'sk) spmf" where
  "key_gen_evk = do {
     (pk, sk) \<leftarrow> key_gen;
     evk \<leftarrow> evk_gen pk sk;
     return_spmf ((pk, evk), sk) }"

definition key_gen_sim :: "(('pk \<times> 'evk) \<times> 'sk) spmf" where
  "key_gen_sim = do {
     (pk, sk) \<leftarrow> key_gen;
     evk \<leftarrow> evk_sim pk;
     return_spmf ((pk, evk), sk) }"

sublocale full: ind_cpa key_gen_evk "\<lambda>pe. enc (fst pe)" dec valid_plains .
sublocale simk: ind_cpa key_gen_sim "\<lambda>pe. enc (fst pe)" dec valid_plains .
sublocale base: ind_cpa key_gen enc dec valid_plains .

subsection \<open>The evaluation-key game\<close>

text \<open>
  The distinguisher gets the public key and either the real evaluation keys (\<open>b = True\<close>) or
  simulated ones (\<open>b = False\<close>).  For a single-key RLWE scheme the real keys encrypt
  \<open>s\<^sup>2\<close> and \<open>\<phi>(s)\<close> under \<open>s\<close>, and \<open>evk_sim\<close> samples uniform ring elements.
\<close>

definition evk_game :: "('pk \<Rightarrow> 'evk \<Rightarrow> bool spmf) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "evk_game D b = do {
     (pk, sk) \<leftarrow> key_gen;
     evk \<leftarrow> (if b then evk_gen pk sk else evk_sim pk);
     D pk evk }"

definition evk_adv :: "('pk \<Rightarrow> 'evk \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "evk_adv D = \<bar>spmf (evk_game D True) True - spmf (evk_game D False) True\<bar>"

lemma evk_adv_nonneg: "0 \<le> evk_adv D"
  by (simp add: evk_adv_def)

text \<open>No assumption is needed when the evaluation keys do not depend on the secret key
  (for instance a linear-only scheme, where \<open>'evk\<close> is \<open>unit\<close>).\<close>

lemma evk_adv_eq_0:
  assumes "\<And>pk sk. (pk, sk) \<in> set_spmf key_gen \<Longrightarrow> evk_gen pk sk = evk_sim pk"
  shows "evk_adv D = 0"
proof -
  have "evk_game D True = evk_game D False"
    unfolding evk_game_def by (rule bind_spmf_cong) (auto simp add: assms)
  then show ?thesis by (simp add: evk_adv_def)
qed

subsection \<open>Reductions\<close>

text \<open>The distinguisher that runs the rest of the IND-CPA game itself.\<close>

fun red :: "('pk \<times> 'evk, 'm, 'ct, 'state) full.adversary \<Rightarrow> 'pk \<Rightarrow> 'evk \<Rightarrow> bool spmf" where
  "red (\<A>1, \<A>2) pk evk = TRY do {
     ((m0, m1), \<sigma>) \<leftarrow> \<A>1 (pk, evk);
     _ :: unit \<leftarrow> assert_spmf (valid_plains m0 m1);
     b \<leftarrow> coin_spmf;
     cipher \<leftarrow> enc pk (if b then m0 else m1);
     b' \<leftarrow> \<A>2 cipher \<sigma>;
     return_spmf (b = b') } ELSE coin_spmf"

text \<open>The base-scheme adversary that samples simulated evaluation keys itself.\<close>

fun strip :: "('pk \<times> 'evk, 'm, 'ct, 'state) full.adversary \<Rightarrow> ('pk, 'm, 'ct, 'state) base.adversary" where
  "strip (\<A>1, \<A>2) = (\<lambda>pk. do { evk \<leftarrow> evk_sim pk; \<A>1 (pk, evk) }, \<A>2)"

lemma full_ind_cpa: "full.ind_cpa \<A> = evk_game (red \<A>) True"
  by (cases \<A>)
    (simp add: full.ind_cpa.simps key_gen_evk_def evk_game_def split_def
      try_spmf_bind_spmf_lossless)

lemma simk_ind_cpa: "simk.ind_cpa \<A> = evk_game (red \<A>) False"
  by (cases \<A>)
    (simp add: simk.ind_cpa.simps key_gen_sim_def evk_game_def split_def
      try_spmf_bind_spmf_lossless)

lemma simk_ind_cpa_base: "simk.ind_cpa \<A> = base.ind_cpa (strip \<A>)"
  by (cases \<A>) (simp add: simk.ind_cpa.simps base.ind_cpa.simps key_gen_sim_def split_def)

lemma lossless_strip: "full.lossless \<A> \<Longrightarrow> base.lossless (strip \<A>)"
  by (cases \<A>) (simp add: full.lossless_def base.lossless_def)

text \<open>IND-CPA with evaluation keys follows from IND-CPA without them and evaluation-key
  security.  Both terms stay in the bound.\<close>

theorem ind_cpa_with_evk:
  "full.advantage \<A> \<le> evk_adv (red \<A>) + base.advantage (strip \<A>)"
proof -
  have "full.advantage \<A> \<le> \<bar>spmf (full.ind_cpa \<A>) True - spmf (simk.ind_cpa \<A>) True\<bar>
      + \<bar>spmf (simk.ind_cpa \<A>) True - 1 / 2\<bar>"
    unfolding full.advantage_def by linarith
  then show ?thesis
    by (simp add: full_ind_cpa simk_ind_cpa evk_adv_def base.advantage_def flip: simk_ind_cpa_base)
qed

corollary ind_cpa_without_circular_assumption:
  assumes "\<And>pk sk. (pk, sk) \<in> set_spmf key_gen \<Longrightarrow> evk_gen pk sk = evk_sim pk"
  shows "full.advantage \<A> \<le> base.advantage (strip \<A>)"
  using ind_cpa_with_evk[of \<A>] by (simp add: evk_adv_eq_0[OF assms])

end

end
