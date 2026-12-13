(*  Title:      Evk_Security_SK.thy
    Evaluation-key (circular) security for secret-key encryption, as in the receiver of
    Hwang--Min--Seo--Song (Enc_sk), and its split into independent components
    (for instance relinearisation key and rotation keys).

    The adversary gets the public part and an encryption oracle Enc_sk.  The circular-security
    assumption is the advantage evk_adv_sk of a distinguisher that gets the same oracle and has
    to tell real evaluation keys from simulated ones.  It stays a term in the bound.
*)

theory Evk_Security_SK
  imports Game_Based_Crypto.IND_CPA_PK_Single
begin

type_synonym ('pub, 'm, 'ct, 'st) sk_adversary =
  "('pub \<Rightarrow> (('m \<times> 'm) \<times> 'st, 'm, 'ct) gpv) \<times> ('ct \<Rightarrow> 'st \<Rightarrow> (bool, 'm, 'ct) gpv)"

locale evk_sk_scheme =
  fixes key_gen :: "('pk \<times> 'sk) spmf"
    and evk_gen :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'evk spmf"
    and evk_sim :: "'pk \<Rightarrow> 'evk spmf"
    and enc :: "'sk \<Rightarrow> 'm \<Rightarrow> 'ct spmf"
    and valid_plain :: "'m \<Rightarrow> bool"
begin

definition enc_oracle :: "'sk \<Rightarrow> unit \<Rightarrow> 'm \<Rightarrow> ('ct \<times> unit) spmf" where
  "enc_oracle sk \<sigma> m = map_spmf (\<lambda>c. (c, ())) (enc sk m)"

subsection \<open>Secret-key IND-CPA with an encryption oracle\<close>

text \<open>The challenge ciphertext is obtained by one more oracle query; this is the AFP game
  \<open>IND_CPA.ind_cpa\<close> with a public part \<open>pub\<close> given to the adversary.\<close>

definition body :: "('pub, 'm, 'ct, 'st) sk_adversary \<Rightarrow> bool \<Rightarrow> 'pub \<Rightarrow> (bool, 'm, 'ct) gpv" where
  "body \<A> b pub = do {
     ((m0, m1), \<sigma>) \<leftarrow> fst \<A> pub;
     if valid_plain m0 \<and> valid_plain m1 then do {
       c \<leftarrow> Pause (if b then m0 else m1) Done;
       snd \<A> c \<sigma> }
     else lift_spmf coin_spmf }"

definition sk_cpa :: "('pub \<times> 'sk) spmf \<Rightarrow> ('pub, 'm, 'ct, 'st) sk_adversary \<Rightarrow> bool spmf" where
  "sk_cpa kg \<A> = do {
     (pub, sk) \<leftarrow> kg;
     b \<leftarrow> coin_spmf;
     (g, _) \<leftarrow> exec_gpv (enc_oracle sk) (body \<A> b pub) ();
     return_spmf (g = b) }"

definition sk_adv :: "('pub \<times> 'sk) spmf \<Rightarrow> ('pub, 'm, 'ct, 'st) sk_adversary \<Rightarrow> real" where
  "sk_adv kg \<A> = \<bar>spmf (sk_cpa kg \<A>) True - 1 / 2\<bar>"

definition key_gen_evk :: "(('pk \<times> 'evk) \<times> 'sk) spmf" where
  "key_gen_evk = do { (pk, sk) \<leftarrow> key_gen; evk \<leftarrow> evk_gen pk sk; return_spmf ((pk, evk), sk) }"

definition key_gen_sim :: "(('pk \<times> 'evk) \<times> 'sk) spmf" where
  "key_gen_sim = do { (pk, sk) \<leftarrow> key_gen; evk \<leftarrow> evk_sim pk; return_spmf ((pk, evk), sk) }"

subsection \<open>The evaluation-key game with an encryption oracle\<close>

definition evk_game_sk :: "('pk \<Rightarrow> 'evk \<Rightarrow> (bool, 'm, 'ct) gpv) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "evk_game_sk D b = do {
     (pk, sk) \<leftarrow> key_gen;
     evk \<leftarrow> (if b then evk_gen pk sk else evk_sim pk);
     (r, _) \<leftarrow> exec_gpv (enc_oracle sk) (D pk evk) ();
     return_spmf r }"

definition evk_adv_sk :: "('pk \<Rightarrow> 'evk \<Rightarrow> (bool, 'm, 'ct) gpv) \<Rightarrow> real" where
  "evk_adv_sk D = \<bar>spmf (evk_game_sk D True) True - spmf (evk_game_sk D False) True\<bar>"

lemma evk_adv_sk_nonneg: "0 \<le> evk_adv_sk D"
  by (simp add: evk_adv_sk_def)

lemma evk_adv_sk_eq_0:
  assumes "\<And>pk sk. (pk, sk) \<in> set_spmf key_gen \<Longrightarrow> evk_gen pk sk = evk_sim pk"
  shows "evk_adv_sk D = 0"
proof -
  have "evk_game_sk D True = evk_game_sk D False"
    unfolding evk_game_sk_def by (rule bind_spmf_cong) (auto simp add: assms)
  then show ?thesis by (simp add: evk_adv_sk_def)
qed

subsection \<open>Reductions\<close>

definition red_sk :: "('pk \<times> 'evk, 'm, 'ct, 'st) sk_adversary \<Rightarrow> 'pk \<Rightarrow> 'evk \<Rightarrow> (bool, 'm, 'ct) gpv" where
  "red_sk \<A> pk evk = do {
     b \<leftarrow> lift_spmf coin_spmf;
     g \<leftarrow> body \<A> b (pk, evk);
     Done (g = b) }"

definition strip_sk :: "('pk \<times> 'evk, 'm, 'ct, 'st) sk_adversary \<Rightarrow> ('pk, 'm, 'ct, 'st) sk_adversary" where
  "strip_sk \<A> = ((\<lambda>pk. do { evk \<leftarrow> lift_spmf (evk_sim pk); fst \<A> (pk, evk) }), snd \<A>)"

lemma exec_red_sk:
  "exec_gpv (enc_oracle sk) (red_sk \<A> pk evk) () =
   do { b \<leftarrow> coin_spmf; (g, s) \<leftarrow> exec_gpv (enc_oracle sk) (body \<A> b (pk, evk)) (); return_spmf (g = b, s) }"
  by (simp add: red_sk_def exec_gpv_bind map_spmf_conv_bind_spmf split_def)

lemma body_strip_sk:
  "body (strip_sk \<A>) b pk = do { evk \<leftarrow> lift_spmf (evk_sim pk); body \<A> b (pk, evk) }"
  by (simp add: body_def strip_sk_def split_def bind_gpv_assoc cong: if_cong)

lemma sk_cpa_full: "sk_cpa key_gen_evk \<A> = evk_game_sk (red_sk \<A>) True"
  by (simp add: sk_cpa_def evk_game_sk_def key_gen_evk_def exec_red_sk split_def)

lemma sk_cpa_sim: "sk_cpa key_gen_sim \<A> = evk_game_sk (red_sk \<A>) False"
  by (simp add: sk_cpa_def evk_game_sk_def key_gen_sim_def exec_red_sk split_def)

lemma sk_cpa_sim_strip: "sk_cpa key_gen_sim \<A> = sk_cpa key_gen (strip_sk \<A>)"
proof -
  have "sk_cpa key_gen (strip_sk \<A>) = do {
      (pk, sk) \<leftarrow> key_gen; b \<leftarrow> coin_spmf; evk \<leftarrow> evk_sim pk;
      (g, _) \<leftarrow> exec_gpv (enc_oracle sk) (body \<A> b (pk, evk)) ();
      return_spmf (g = b) }"
    by (simp add: sk_cpa_def body_strip_sk exec_gpv_bind exec_gpv_lift_spmf
        map_spmf_conv_bind_spmf split_def)
  also have "\<dots> = do {
      (pk, sk) \<leftarrow> key_gen; evk \<leftarrow> evk_sim pk; b \<leftarrow> coin_spmf;
      (g, _) \<leftarrow> exec_gpv (enc_oracle sk) (body \<A> b (pk, evk)) ();
      return_spmf (g = b) }"
    by (rule bind_spmf_cong[OF refl], clarsimp, rule bind_commute_spmf)
  also have "\<dots> = sk_cpa key_gen_sim \<A>"
    by (simp add: sk_cpa_def key_gen_sim_def split_def)
  finally show ?thesis by simp
qed

theorem sk_ind_cpa_with_evk:
  "sk_adv key_gen_evk \<A> \<le> evk_adv_sk (red_sk \<A>) + sk_adv key_gen (strip_sk \<A>)"
proof -
  have "sk_adv key_gen_evk \<A> \<le> \<bar>spmf (sk_cpa key_gen_evk \<A>) True - spmf (sk_cpa key_gen_sim \<A>) True\<bar>
      + \<bar>spmf (sk_cpa key_gen_sim \<A>) True - 1 / 2\<bar>"
    unfolding sk_adv_def by linarith
  then show ?thesis
    by (simp add: sk_cpa_full sk_cpa_sim evk_adv_sk_def sk_adv_def flip: sk_cpa_sim_strip)
qed

corollary sk_ind_cpa_without_circular_assumption:
  assumes "\<And>pk sk. (pk, sk) \<in> set_spmf key_gen \<Longrightarrow> evk_gen pk sk = evk_sim pk"
  shows "sk_adv key_gen_evk \<A> \<le> sk_adv key_gen (strip_sk \<A>)"
  using sk_ind_cpa_with_evk[of \<A>] by (simp add: evk_adv_sk_eq_0[OF assms])

end

subsection \<open>Splitting the evaluation keys into two components\<close>

text \<open>
  With evaluation keys \<open>(e1, e2)\<close>, for instance rotation keys \<open>e1\<close> and a relinearisation key
  \<open>e2\<close>, the assumption splits into two: \<open>e1\<close> alone is circular secure, and \<open>e2\<close> is circular secure
  even when the real \<open>e1\<close> is public.  This lets a theorem name which kind of key (Galois,
  quadratic, cycle) it relies on.
\<close>

locale evk_sk_split =
  fixes key_gen :: "('pk \<times> 'sk) spmf"
    and g1 :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'e1 spmf" and s1 :: "'pk \<Rightarrow> 'e1 spmf"
    and g2 :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'e2 spmf" and s2 :: "'pk \<Rightarrow> 'e2 spmf"
    and enc :: "'sk \<Rightarrow> 'm \<Rightarrow> 'ct spmf"
    and valid_plain :: "'m \<Rightarrow> bool"
begin

sublocale both: evk_sk_scheme key_gen "\<lambda>pk sk. pair_spmf (g1 pk sk) (g2 pk sk)"
  "\<lambda>pk. pair_spmf (s1 pk) (s2 pk)" enc valid_plain .

sublocale c1: evk_sk_scheme key_gen g1 s1 enc valid_plain .

sublocale c2: evk_sk_scheme c1.key_gen_evk "\<lambda>pe sk. g2 (fst pe) sk" "\<lambda>pe. s2 (fst pe)"
  enc valid_plain .

definition D1 :: "('pk \<Rightarrow> 'e1 \<times> 'e2 \<Rightarrow> (bool, 'm, 'ct) gpv) \<Rightarrow> 'pk \<Rightarrow> 'e1 \<Rightarrow> (bool, 'm, 'ct) gpv" where
  "D1 D pk e1 = do { e2 \<leftarrow> lift_spmf (s2 pk); D pk (e1, e2) }"

definition D2 :: "('pk \<Rightarrow> 'e1 \<times> 'e2 \<Rightarrow> (bool, 'm, 'ct) gpv) \<Rightarrow> 'pk \<times> 'e1 \<Rightarrow> 'e2 \<Rightarrow> (bool, 'm, 'ct) gpv" where
  "D2 D pe e2 = D (fst pe) (snd pe, e2)"

lemma hybrid0: "both.evk_game_sk D True = c2.evk_game_sk (D2 D) True"
  by (unfold both.evk_game_sk_def c2.evk_game_sk_def, unfold c1.key_gen_evk_def D2_def)
    (simp add: pair_spmf_alt_def split_def)

lemma hybrid1: "c2.evk_game_sk (D2 D) False = c1.evk_game_sk (D1 D) True"
  by (unfold c1.evk_game_sk_def c2.evk_game_sk_def, unfold c1.key_gen_evk_def D1_def D2_def)
    (simp add: exec_gpv_bind split_def)

lemma hybrid2: "c1.evk_game_sk (D1 D) False = both.evk_game_sk D False"
  unfolding both.evk_game_sk_def c1.evk_game_sk_def D1_def
  by (simp add: pair_spmf_alt_def exec_gpv_bind split_def)

theorem evk_adv_sk_split:
  "both.evk_adv_sk D \<le> c1.evk_adv_sk (D1 D) + c2.evk_adv_sk (D2 D)"
  unfolding both.evk_adv_sk_def c1.evk_adv_sk_def c2.evk_adv_sk_def
  by (simp add: hybrid0 flip: hybrid2 hybrid1)

corollary sk_ind_cpa_with_split_evk:
  "both.sk_adv both.key_gen_evk \<A> \<le>
     c1.evk_adv_sk (D1 (both.red_sk \<A>)) + c2.evk_adv_sk (D2 (both.red_sk \<A>))
     + both.sk_adv key_gen (both.strip_sk \<A>)"
  using both.sk_ind_cpa_with_evk[of \<A>] evk_adv_sk_split[of "both.red_sk \<A>"] by linarith

end

end
