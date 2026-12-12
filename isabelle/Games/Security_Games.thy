(*  Title:      Security_Games.thy
    IND-CPA, IND-CPA-D (Li--Micciancio), KR-D, circuit privacy and DPHE
    (Hwang--Min--Seo--Song) for the abstract scheme of FHE_Interface.
*)

theory Security_Games
  imports FHE_Base.Protocol_Syntax Game_Based_Crypto.IND_CPA_PK_Single
begin

section \<open>Security games\<close>

text \<open>Query, answer and adversary types of the IND-CPA-D and KR-D games.\<close>

datatype ('m, 'c) cpad_query = Q_Enc 'm 'm | Q_Eval 'c "nat list" | Q_Dec nat
datatype ('m, 'ct) cpad_answer = A_Ct 'ct | A_Plain 'm | A_Bot

type_synonym ('pk, 'sk, 'ct, 'm) cpad_state = "'pk \<times> 'sk \<times> bool \<times> ('ct \<times> 'm \<times> 'm) list"

type_synonym ('pk, 'm, 'c, 'ct) cpad_adversary =
  "'pk \<Rightarrow> (bool, ('m, 'c) cpad_query, ('m, 'ct) cpad_answer) gpv"

type_synonym ('pk, 'sk, 'm, 'c, 'ct) krd_adversary =
  "'pk \<Rightarrow> ('sk, ('m, 'c) cpad_query, ('m, 'ct) cpad_answer) gpv"


context fhe
begin

subsection \<open>IND-CPA\<close>

text \<open>We reuse the IND-CPA game of the AFP entry Game_Based_Crypto unchanged.\<close>

sublocale cpa: ind_cpa key_gen enc "\<lambda>sk ct. Some (dec sk ct)"
  "\<lambda>m0 m1. valid_plain m0 \<and> valid_plain m1" .

subsection \<open>IND-CPA-D (adaptive, Li--Micciancio)\<close>

text \<open>
  The adversary talks to a stateful oracle with three kinds of queries.
  \<^item> \<open>Q_Enc m0 m1\<close>: encrypt \<open>m\<^sub>b\<close>; the record \<open>(ct, m0, m1)\<close> is stored.
  \<^item> \<open>Q_Eval c is\<close>: evaluate \<open>c\<close> on the stored ciphertexts at positions \<open>is\<close>; the record
    stores the ideal results \<open>ev c\<close> on both plaintext worlds.
  \<^item> \<open>Q_Dec i\<close>: decrypt record \<open>i\<close>, only if both worlds agree on its ideal plaintext.
  Invalid plaintexts abort the game (then \<open>TRY \<dots> ELSE\<close> returns a fair coin, as in the
  AFP IND-CPA game), invalid evaluation and decryption queries are answered with \<open>A_Bot\<close>.
\<close>


fun cpad_oracle :: "('pk, 'sk, 'ct, 'm) cpad_state \<Rightarrow> ('m, 'c) cpad_query
                    \<Rightarrow> (('m, 'ct) cpad_answer \<times> ('pk, 'sk, 'ct, 'm) cpad_state) spmf" where
  "cpad_oracle (pk, sk, b, L) (Q_Enc m0 m1) = do {
     _ :: unit \<leftarrow> assert_spmf (valid_plain m0 \<and> valid_plain m1);
     ct \<leftarrow> enc pk (if b then m0 else m1);
     return_spmf (A_Ct ct, (pk, sk, b, L @ [(ct, m0, m1)])) }"
| "cpad_oracle (pk, sk, b, L) (Q_Eval c is) =
     (if (\<forall>i\<in>set is. i < length L) \<and> valid_circ c (length is) then do {
        ct \<leftarrow> eval pk c (map (\<lambda>i. fst (L ! i)) is);
        return_spmf (A_Ct ct, (pk, sk, b, L @ [(ct, ev c (map (\<lambda>i. fst (snd (L ! i))) is),
                                                    ev c (map (\<lambda>i. snd (snd (L ! i))) is))])) }
      else return_spmf (A_Bot, (pk, sk, b, L)))"
| "cpad_oracle (pk, sk, b, L) (Q_Dec i) =
     (if i < length L \<and> fst (snd (L ! i)) = snd (snd (L ! i))
      then return_spmf (A_Plain (dec sk (fst (L ! i))), (pk, sk, b, L))
      else return_spmf (A_Bot, (pk, sk, b, L)))"


definition ind_cpa_d :: "('pk, 'm, 'c, 'ct) cpad_adversary \<Rightarrow> bool spmf" where
  "ind_cpa_d \<A> = TRY do {
     (pk, sk) \<leftarrow> key_gen;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv cpad_oracle (\<A> pk) (pk, sk, b, []);
     return_spmf (b = b') } ELSE coin_spmf"

definition cpad_advantage :: "('pk, 'm, 'c, 'ct) cpad_adversary \<Rightarrow> real" where
  "cpad_advantage \<A> = \<bar>spmf (ind_cpa_d \<A>) True - 1/2\<bar>"

subsection \<open>KR-D: key recovery with decryption oracle\<close>

text \<open>Same oracle with the challenge bit fixed; the adversary wins by outputting the
  secret key.  Querying \<open>Q_Enc m m\<close> gives unrestricted decryption of honest results.\<close>


definition kr_d :: "('pk, 'sk, 'm, 'c, 'ct) krd_adversary \<Rightarrow> bool spmf" where
  "kr_d \<A> = TRY do {
     (pk, sk) \<leftarrow> key_gen;
     (sk', _) \<leftarrow> exec_gpv cpad_oracle (\<A> pk) (pk, sk, True, []);
     return_spmf (sk' = sk) } ELSE return_spmf False"

definition krd_advantage :: "('pk, 'sk, 'm, 'c, 'ct) krd_adversary \<Rightarrow> real" where
  "krd_advantage \<A> = spmf (kr_d \<A>) True"

subsection \<open>IND-CPA-D implies IND-CPA\<close>

text \<open>Every IND-CPA adversary becomes an IND-CPA-D adversary that makes a single
  encryption query, with exactly the same success probability.\<close>

definition lift_cpa :: "('pk \<Rightarrow> (('m \<times> 'm) \<times> '\<sigma>) spmf) \<times> ('ct \<Rightarrow> '\<sigma> \<Rightarrow> bool spmf) \<Rightarrow> ('pk, 'm, 'c, 'ct) cpad_adversary" where
  "lift_cpa \<A> pk = do {
     ((m0, m1), \<sigma>) \<leftarrow> lift_spmf (fst \<A> pk);
     r \<leftarrow> Pause (Q_Enc m0 m1) Done;
     (case r of A_Ct ct \<Rightarrow> lift_spmf (snd \<A> ct \<sigma>) | _ \<Rightarrow> Fail) }"

lemma ind_cpa_d_lift_cpa_body:
  "do {
     (pk, sk) \<leftarrow> key_gen;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv cpad_oracle (lift_cpa (A1, A2) pk) (pk, sk, b, []);
     return_spmf (b = b') }
   = do {
     (pk, sk) \<leftarrow> key_gen;
     ((m0, m1), \<sigma>) \<leftarrow> A1 pk;
     _ :: unit \<leftarrow> assert_spmf (valid_plain m0 \<and> valid_plain m1);
     b \<leftarrow> coin_spmf;
     cipher \<leftarrow> enc pk (if b then m0 else m1);
     b' \<leftarrow> A2 cipher \<sigma>;
     return_spmf (b = b') }"
  unfolding lift_cpa_def
  apply (simp add: exec_gpv_bind)
  apply (rule bind_spmf_cong[OF refl])
  apply (clarsimp split: prod.split)
  apply (subst bind_commute_spmf[where p = coin_spmf])
  apply (rule bind_spmf_cong[OF refl])
  apply (clarsimp split: prod.split)
  apply (subst bind_commute_spmf[where p = coin_spmf])
  apply (simp add: bind_spmf_assoc)
  done

lemma ind_cpa_d_lift_cpa: "ind_cpa_d (lift_cpa \<A>) = cpa.ind_cpa \<A>"
proof -
  obtain A1 A2 where A: "\<A> = (A1, A2)" by (cases \<A>)
  show ?thesis
    unfolding A ind_cpa_d_def cpa.ind_cpa.simps ind_cpa_d_lift_cpa_body ..
qed

corollary cpad_advantage_lift_cpa: "cpad_advantage (lift_cpa \<A>) = cpa.advantage \<A>"
  by (simp add: cpad_advantage_def cpa.advantage_def ind_cpa_d_lift_cpa)

subsection \<open>Circuit privacy\<close>

text \<open>
  Statistical circuit privacy against a semi-honest receiver (P2): for honestly generated
  keys and ciphertexts, the evaluated ciphertext is \<open>\<epsilon>\<close>-close to a simulation from the
  public key and the ideal output alone.
\<close>

definition circuit_private :: "real \<Rightarrow> ('pk \<Rightarrow> 'm \<Rightarrow> 'ct spmf) \<Rightarrow> bool" where
  "circuit_private \<epsilon> Sim \<longleftrightarrow>
     (\<forall>pk sk c ms cts. (pk, sk) \<in> set_spmf key_gen \<longrightarrow> admissible c ms \<longrightarrow>
        cts \<in> set_spmf (enc_list pk ms) \<longrightarrow>
        sd_close \<epsilon> (eval pk c cts) (Sim pk (ev c ms)))"

text \<open>
  Malicious receiver (A4): the statement holds for every public key and ciphertext list
  that satisfy a well-formedness relation \<open>wf_rel\<close> (the relation the ZKAoK proves), with the
  input extracted by \<open>ext\<close>.
\<close>

definition circuit_private_mal ::
  "('pk \<Rightarrow> 'ct list \<Rightarrow> bool) \<Rightarrow> ('pk \<Rightarrow> 'ct list \<Rightarrow> 'm list) \<Rightarrow> real \<Rightarrow> ('pk \<Rightarrow> 'm \<Rightarrow> 'ct spmf) \<Rightarrow> bool" where
  "circuit_private_mal wf_rel ext \<epsilon> Sim \<longleftrightarrow>
     (\<forall>pk c cts. wf_rel pk cts \<longrightarrow> admissible c (ext pk cts) \<longrightarrow>
        sd_close \<epsilon> (eval pk c cts) (Sim pk (ev c (ext pk cts))))"

subsection \<open>DPHE: differentially private homomorphic evaluation\<close>

text \<open>
  The server's private circuit is protected by differential privacy instead of
  statistical indistinguishability.  The neighbouring relation \<open>adj ms c c'\<close> between
  circuits may depend on the receiver's input \<open>ms\<close> (the reference paper bounds the
  distance between the two ideal outputs).  The receiver's view consists of its own key,
  input and ciphertexts, which are fixed, and the returned ciphertext, whose
  distribution must be \<open>(\<epsilon>, \<delta>)\<close>-DP.
\<close>

definition dphe :: "('m list \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "dphe adj \<epsilon> \<delta> \<longleftrightarrow>
     (\<forall>pk sk ms cts c c'. (pk, sk) \<in> set_spmf key_gen \<longrightarrow> admissible c ms \<longrightarrow>
        admissible c' ms \<longrightarrow> cts \<in> set_spmf (enc_list pk ms) \<longrightarrow> adj ms c c' \<longrightarrow>
        dp_close \<epsilon> \<delta> (eval pk c cts) (eval pk c' cts))"

definition dphe_mal ::
  "('pk \<Rightarrow> 'ct list \<Rightarrow> bool) \<Rightarrow> ('pk \<Rightarrow> 'ct list \<Rightarrow> 'm list)
   \<Rightarrow> ('m list \<Rightarrow> 'c \<Rightarrow> 'c \<Rightarrow> bool) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "dphe_mal wf_rel ext adj \<epsilon> \<delta> \<longleftrightarrow>
     (\<forall>pk cts c c'. wf_rel pk cts \<longrightarrow> admissible c (ext pk cts) \<longrightarrow> admissible c' (ext pk cts) \<longrightarrow>
        adj (ext pk cts) c c' \<longrightarrow> dp_close \<epsilon> \<delta> (eval pk c cts) (eval pk c' cts))"

text \<open>DPHE is closed under the receiver's post-processing, in particular decryption.\<close>

lemma dphe_dec:
  assumes "dphe adj \<epsilon> \<delta>" "(pk, sk) \<in> set_spmf key_gen" "admissible c ms" "admissible c' ms"
    "cts \<in> set_spmf (enc_list pk ms)" "adj ms c c'"
  shows "dp_close \<epsilon> \<delta> (map_spmf (dec sk) (eval pk c cts)) (map_spmf (dec sk) (eval pk c' cts))"
  by (intro dp_close_map assms(1)[unfolded dphe_def, rule_format, OF assms(2-6)])

subsection \<open>Relations between the definitions\<close>

text \<open>
  First relation: statistical circuit privacy implies DPHE with \<open>\<epsilon> = 0\<close> and
  \<open>\<delta> = 2\<epsilon>\<^sub>c\<^sub>p\<close> for every neighbouring relation that preserves the ideal output.
\<close>

theorem circuit_private_imp_dphe:
  assumes cp: "circuit_private \<epsilon> Sim"
    and adj_out: "\<And>ms c c'. adj ms c c' \<Longrightarrow> ev c ms = ev c' ms"
  shows "dphe adj 0 (2 * \<epsilon>)"
  unfolding dphe_def
proof (intro allI impI)
  fix pk sk ms cts c c'
  assume key: "(pk, sk) \<in> set_spmf key_gen" and adm: "admissible c ms" "admissible c' ms"
    and cts: "cts \<in> set_spmf (enc_list pk ms)" and a: "adj ms c c'"
  have 1: "sd_close \<epsilon> (eval pk c cts) (Sim pk (ev c ms))"
    by (rule cp[unfolded circuit_private_def, rule_format, OF key adm(1) cts])
  have 2: "sd_close \<epsilon> (Sim pk (ev c ms)) (eval pk c' cts)"
  proof -
    have "sd_close \<epsilon> (eval pk c' cts) (Sim pk (ev c' ms))"
      by (rule cp[unfolded circuit_private_def, rule_format, OF key adm(2) cts])
    then show ?thesis unfolding adj_out[OF a] by (rule sd_close_sym)
  qed
  have "sd_close (\<epsilon> + \<epsilon>) (eval pk c cts) (eval pk c' cts)"
    by (rule sd_close_trans[OF 1 2])
  then show "dp_close 0 (2 * \<epsilon>) (eval pk c cts) (eval pk c' cts)"
    unfolding mult_2 by (rule sd_close_imp_dp_close)
qed

text \<open>The same holds against malicious receivers, for the same \<open>wf_rel\<close> and \<open>ext\<close>.\<close>

theorem circuit_private_mal_imp_dphe_mal:
  assumes cp: "circuit_private_mal wf_rel ext \<epsilon> Sim"
    and adj_out: "\<And>ms c c'. adj ms c c' \<Longrightarrow> ev c ms = ev c' ms"
  shows "dphe_mal wf_rel ext adj 0 (2 * \<epsilon>)"
  unfolding dphe_mal_def
proof (intro allI impI)
  fix pk cts c c'
  assume w: "wf_rel pk cts" and adm: "admissible c (ext pk cts)" "admissible c' (ext pk cts)"
    and a: "adj (ext pk cts) c c'"
  have 1: "sd_close \<epsilon> (eval pk c cts) (Sim pk (ev c (ext pk cts)))"
    by (rule cp[unfolded circuit_private_mal_def, rule_format, OF w adm(1)])
  have 2: "sd_close \<epsilon> (Sim pk (ev c (ext pk cts))) (eval pk c' cts)"
  proof -
    have "sd_close \<epsilon> (eval pk c' cts) (Sim pk (ev c' (ext pk cts)))"
      by (rule cp[unfolded circuit_private_mal_def, rule_format, OF w adm(2)])
    then show ?thesis unfolding adj_out[OF a] by (rule sd_close_sym)
  qed
  have "sd_close (\<epsilon> + \<epsilon>) (eval pk c cts) (eval pk c' cts)"
    by (rule sd_close_trans[OF 1 2])
  then show "dp_close 0 (2 * \<epsilon>) (eval pk c cts) (eval pk c' cts)"
    unfolding mult_2 by (rule sd_close_imp_dp_close)
qed

end

end
