(*  Title:      FHE_Interface.thy
    Abstract (homomorphic) encryption scheme with the three abstract properties of the
    stage-1 taxonomy: exact correctness with failure probability delta, approximate
    correctness with error bound B, and error simulatability.
*)

theory FHE_Interface
  imports Prob_Distance
begin

section \<open>Abstract FHE schemes\<close>

text \<open>
  An FHE scheme is given by
  \<^item> \<open>key_gen\<close>: key generation; the public key also carries the evaluation keys,
  \<^item> \<open>enc\<close>: probabilistic encryption,
  \<^item> \<open>dec\<close>: deterministic decryption (total: a decryption failure is modelled as a
    wrong plaintext, which is what an attacker observes in the exact-scheme attacks),
  \<^item> \<open>eval\<close>: probabilistic homomorphic evaluation of a circuit on a list of ciphertexts
    (randomness covers noise flooding, sanitisation and DPHE noise),
  \<^item> \<open>ev\<close>: the ideal plaintext semantics of circuits,
  \<^item> \<open>valid_plain\<close> and \<open>valid_circ c n\<close>: admissible plaintexts, and admissible circuits of
    arity \<open>n\<close> (depth/noise budget conditions live here).
\<close>

locale fhe =
  fixes key_gen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'm \<Rightarrow> 'ct spmf"
    and dec :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'm"
    and eval :: "'pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> 'ct spmf"
    and ev :: "'c \<Rightarrow> 'm list \<Rightarrow> 'm"
    and valid_plain :: "'m \<Rightarrow> bool"
    and valid_circ :: "'c \<Rightarrow> nat \<Rightarrow> bool"
begin

definition enc_list :: "'pk \<Rightarrow> 'm list \<Rightarrow> 'ct list spmf" where
  "enc_list pk ms = sequence_spmf (map (enc pk) ms)"

definition admissible :: "'c \<Rightarrow> 'm list \<Rightarrow> bool" where
  "admissible c ms \<longleftrightarrow> valid_circ c (length ms) \<and> list_all valid_plain ms"

text \<open>The honest evaluation experiment: returns the decrypted result and the ideal result.\<close>

definition eval_dec_exp :: "'c \<Rightarrow> 'm list \<Rightarrow> ('m \<times> 'm) spmf" where
  "eval_dec_exp c ms = do {
     (pk, sk) \<leftarrow> key_gen;
     cts \<leftarrow> enc_list pk ms;
     ct \<leftarrow> eval pk c cts;
     return_spmf (dec sk ct, ev c ms) }"

subsection \<open>Exact correctness with decryption failure \<open>\<delta>\<close>\<close>

definition exact_correct :: "real \<Rightarrow> bool" where
  "exact_correct \<delta> \<longleftrightarrow>
     (\<forall>c ms. admissible c ms \<longrightarrow> prob (eval_dec_exp c ms) {(m, m'). m \<noteq> m'} \<le> \<delta>)"

text \<open>Perfect correctness for every key pair and every honestly produced ciphertext.\<close>

definition perfectly_correct :: bool where
  "perfectly_correct \<longleftrightarrow>
     (\<forall>pk sk c ms cts ct. (pk, sk) \<in> set_spmf key_gen \<longrightarrow> admissible c ms \<longrightarrow>
        cts \<in> set_spmf (enc_list pk ms) \<longrightarrow> ct \<in> set_spmf (eval pk c cts) \<longrightarrow>
        dec sk ct = ev c ms)"

lemma perfectly_correct_imp_exact_correct:
  assumes "perfectly_correct"
  shows "exact_correct 0"
  unfolding exact_correct_def
proof safe
  fix c ms
  assume adm: "admissible c ms"
  have "prob (eval_dec_exp c ms) {(m, m'). m \<noteq> m'} = 0"
    unfolding measure_spmf_zero_iff
    using assms adm
    by (auto simp add: perfectly_correct_def eval_dec_exp_def split_def)
  then show "prob (eval_dec_exp c ms) {(m, m'). m \<noteq> m'} \<le> 0" by simp
qed

subsection \<open>Approximate correctness with error bound \<open>B\<close>\<close>

text \<open>
  Approximate schemes (CKKS) come with a distance on plaintexts.  The bound \<open>B\<close> is stated
  together with a failure probability \<open>\<delta>\<close>, since CKKS error bounds hold with
  overwhelming (not certain) probability.
\<close>

definition approx_correct :: "('m \<Rightarrow> 'm \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "approx_correct d B \<delta> \<longleftrightarrow>
     (\<forall>c ms. admissible c ms \<longrightarrow> prob (eval_dec_exp c ms) {(m, m'). B < d m m'} \<le> \<delta>)"

lemma exact_correct_imp_approx_correct:
  assumes "exact_correct \<delta>" "\<And>m. d m m = 0" "0 \<le> B"
  shows "approx_correct d B \<delta>"
  unfolding approx_correct_def
proof safe
  fix c ms
  assume adm: "admissible c ms"
  have "prob (eval_dec_exp c ms) {(m, m'). B < d m m'}
        \<le> prob (eval_dec_exp c ms) {(m, m'). m \<noteq> m'}"
    using assms(2,3) by (intro measure_spmf.finite_measure_mono) auto
  also have "\<dots> \<le> \<delta>" using assms(1) adm by (simp add: exact_correct_def)
  finally show "prob (eval_dec_exp c ms) {(m, m'). B < d m m'} \<le> \<delta>" .
qed

subsection \<open>Error simulatability\<close>

text \<open>
  The decryption of an honestly evaluated ciphertext can be simulated, up to statistical
  distance \<open>\<epsilon>\<close>, from public data and the ideal result alone: the simulator sees the public
  key, the circuit, the input ciphertexts, the output ciphertext and \<open>ev c ms\<close>, but not
  the secret key.  This is the property that noise flooding, sanitisation and DPHE noise
  are designed to provide; it is the per-query core of IND-CPA-D security.
\<close>

definition real_dec_view :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'c \<Rightarrow> 'm list \<Rightarrow> ('ct list \<times> 'ct \<times> 'm) spmf" where
  "real_dec_view pk sk c ms = do {
     cts \<leftarrow> enc_list pk ms;
     ct \<leftarrow> eval pk c cts;
     return_spmf (cts, ct, dec sk ct) }"

definition sim_dec_view ::
  "('pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> 'm spmf) \<Rightarrow> 'pk \<Rightarrow> 'c \<Rightarrow> 'm list
   \<Rightarrow> ('ct list \<times> 'ct \<times> 'm) spmf" where
  "sim_dec_view Sim pk c ms = do {
     cts \<leftarrow> enc_list pk ms;
     ct \<leftarrow> eval pk c cts;
     m \<leftarrow> Sim pk c cts ct (ev c ms);
     return_spmf (cts, ct, m) }"

definition error_simulatable :: "real \<Rightarrow> ('pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> 'm spmf) \<Rightarrow> bool" where
  "error_simulatable \<epsilon> Sim \<longleftrightarrow>
     (\<forall>pk sk c ms. (pk, sk) \<in> set_spmf key_gen \<longrightarrow> admissible c ms \<longrightarrow>
        sd_close \<epsilon> (real_dec_view pk sk c ms) (sim_dec_view Sim pk c ms))"

text \<open>A perfectly correct scheme is perfectly error simulatable: output the ideal value.\<close>

lemma perfectly_correct_imp_error_simulatable:
  assumes "perfectly_correct"
  shows "error_simulatable 0 (\<lambda>_ _ _ _ m. return_spmf m)"
  unfolding error_simulatable_def
proof safe
  fix pk sk c ms
  assume key: "(pk, sk) \<in> set_spmf key_gen" and adm: "admissible c ms"
  have "real_dec_view pk sk c ms = sim_dec_view (\<lambda>_ _ _ _ m. return_spmf m) pk c ms"
    unfolding real_dec_view_def sim_dec_view_def
    using assms key adm
    by (auto simp add: perfectly_correct_def intro!: bind_spmf_cong)
  then show "sd_close 0 (real_dec_view pk sk c ms) (sim_dec_view (\<lambda>_ _ _ _ m. return_spmf m) pk c ms)"
    by (simp add: sd_close_refl)
qed

end

subsection \<open>Threshold and multi-key extensions (for protocol variants P5 and P6)\<close>

text \<open>
  Threshold FHE: one public key, the secret key is shared among \<open>n\<close> parties; partial
  decryptions are combined.  Multi-key FHE: every party has its own key pair; evaluation
  takes all public keys.
\<close>

locale threshold_fhe =
  fixes th_key_gen :: "nat \<Rightarrow> ('pk \<times> 'sk list) spmf"
    and th_enc :: "'pk \<Rightarrow> 'm \<Rightarrow> 'ct spmf"
    and th_eval :: "'pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> 'ct spmf"
    and part_dec :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'sh spmf"
    and combine :: "'sh list \<Rightarrow> 'm"
    and th_ev :: "'c \<Rightarrow> 'm list \<Rightarrow> 'm"

locale multikey_fhe =
  fixes mk_key_gen :: "('pk \<times> 'sk) spmf"
    and mk_enc :: "'pk \<Rightarrow> 'm \<Rightarrow> 'ct spmf"
    and mk_eval :: "'pk list \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> 'ct spmf"
    and mk_part_dec :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'sh spmf"
    and mk_combine :: "'sh list \<Rightarrow> 'm"
    and mk_ev :: "'c \<Rightarrow> 'm list \<Rightarrow> 'm"

end
