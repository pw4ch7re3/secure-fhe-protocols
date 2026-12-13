(*  Title:      Protocol_Syntax.thy
    One message-flow model for the protocol variants P1-P7 of the stage-1 taxonomy.
*)

theory Protocol_Syntax
  imports FHE_Interface
begin

section \<open>Message-flow model\<close>

text \<open>
  An honest execution of any variant produces a transcript: the list of messages
  (sender, receiver, payload) in the order they are sent, together with the parties'
  local outputs.  A party's view is its own input together with the messages addressed
  to it; security definitions quantify over views.  Every variant below is an spmf that
  returns the transcript and the outputs, so they all live in one model.
\<close>

datatype role = Client | Server | Receiver | Party nat

datatype ('pk, 'ct, 'm, 'c, 'sh) msg =
    M_pk 'pk                      \<comment> \<open>public (and evaluation) key\<close>
  | M_pks "'pk list"              \<comment> \<open>all public keys (multi-key)\<close>
  | M_cts "'ct list"              \<comment> \<open>input ciphertexts\<close>
  | M_ct 'ct                      \<comment> \<open>evaluated ciphertext\<close>
  | M_plain 'm                    \<comment> \<open>decryption feedback\<close>
  | M_circ 'c                     \<comment> \<open>public circuit description\<close>
  | M_share 'sh                   \<comment> \<open>partial decryption share\<close>

type_synonym ('pk, 'ct, 'm, 'c, 'sh) transcript = "(role \<times> role \<times> ('pk, 'ct, 'm, 'c, 'sh) msg) list"

definition view_of :: "role \<Rightarrow> ('pk, 'ct, 'm, 'c, 'sh) transcript \<Rightarrow> ('pk, 'ct, 'm, 'c, 'sh) msg list" where
  "view_of r tr = map (\<lambda>(_, _, x). x) (filter (\<lambda>(_, r', _). r' = r) tr)"

definition views_of :: "role set \<Rightarrow> ('pk, 'ct, 'm, 'c, 'sh) transcript \<Rightarrow> ('pk, 'ct, 'm, 'c, 'sh) transcript" where
  "views_of C tr = filter (\<lambda>(s, r, _). s \<in> C \<or> r \<in> C) tr"

lemma view_of_append [simp]: "view_of r (xs @ ys) = view_of r xs @ view_of r ys"
  by (simp add: view_of_def)

text \<open>Steps of a client-aided program (variant P4, see below).\<close>

datatype ('c, 'm) step = Hom 'c "nat list" | Aid "'m \<Rightarrow> 'm" nat

text \<open>Instances P1--P4 use one FHE scheme.\<close>

context fhe
begin

subsection \<open>P1: fire-and-forget outsourcing\<close>

text \<open>Client holds the key, sends ciphertexts; the server evaluates a public circuit and
  returns one ciphertext; nothing is fed back to the server.\<close>

definition P1 :: "'m list \<Rightarrow> 'c \<Rightarrow> (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf" where
  "P1 ms c = do {
     (pk, sk) \<leftarrow> key_gen;
     cts \<leftarrow> enc_list pk ms;
     ct \<leftarrow> eval pk c cts;
     return_spmf ([(Client, Server, M_pk pk), (Client, Server, M_cts cts),
                   (Client, Server, M_circ c), (Server, Client, M_ct ct)], dec sk ct) }"

lemma P1_output: "map_spmf (\<lambda>(tr, out). (out, ev c ms)) (P1 ms c) = eval_dec_exp c ms"
  by (simp add: P1_def eval_dec_exp_def map_spmf_conv_bind_spmf split_def)

lemma P1_correct:
  assumes "exact_correct \<delta>" "admissible c ms"
  shows "prob (P1 ms c :: (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf) {(tr, out). out \<noteq> ev c ms} \<le> \<delta>"
proof -
  have "prob (P1 ms c :: (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf) {(tr, out). out \<noteq> ev c ms}
        = prob (map_spmf (\<lambda>(tr, out). (out, ev c ms))
                 (P1 ms c :: (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf)) {(m, m'). m \<noteq> m'}"
    by (simp add: measure_map_spmf vimage_def split_def)
  also have "\<dots> \<le> \<delta>" using assms by (simp add: P1_output exact_correct_def)
  finally show ?thesis .
qed

subsection \<open>P2: sender--receiver evaluation with a private server function\<close>

text \<open>The receiver owns the key and the input; the server (sender) owns the private
  circuit \<open>c\<close>, which is never sent.  The receiver's view is the returned ciphertext.\<close>

definition P2 :: "'m list \<Rightarrow> 'c \<Rightarrow> (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf" where
  "P2 ms c = do {
     (pk, sk) \<leftarrow> key_gen;
     cts \<leftarrow> enc_list pk ms;
     ct \<leftarrow> eval pk c cts;
     return_spmf ([(Receiver, Server, M_pk pk), (Receiver, Server, M_cts cts),
                   (Server, Receiver, M_ct ct)], dec sk ct) }"

subsection \<open>P3: outsourcing with decryption feedback\<close>

text \<open>The server evaluates a sequence of circuits on the client's ciphertexts; after each
  round the client decrypts and returns \<open>g\<close> of the result to the server
  (\<open>g = id\<close> is the full IND-CPA-D setting).  The adaptive version of this variant is
  the IND-CPA-D game in \<open>Security_Games\<close>.\<close>

primrec P3_rounds ::
  "('m \<Rightarrow> 'm) \<Rightarrow> 'pk \<Rightarrow> 'sk \<Rightarrow> 'ct list \<Rightarrow> 'c list \<Rightarrow> ('pk, 'ct, 'm, 'c, 'sh) transcript spmf" where
  "P3_rounds g pk sk cts [] = return_spmf []"
| "P3_rounds g pk sk cts (c # cs) = do {
     ct \<leftarrow> eval pk c cts;
     tr \<leftarrow> P3_rounds g pk sk cts cs;
     return_spmf ((Server, Client, M_ct ct) # (Client, Server, M_plain (g (dec sk ct))) # tr) }"

definition P3 :: "('m \<Rightarrow> 'm) \<Rightarrow> 'm list \<Rightarrow> 'c list \<Rightarrow> ('pk, 'ct, 'm, 'c, 'sh) transcript spmf" where
  "P3 g ms cs = do {
     (pk, sk) \<leftarrow> key_gen;
     cts \<leftarrow> enc_list pk ms;
     tr \<leftarrow> P3_rounds g pk sk cts cs;
     return_spmf ([(Client, Server, M_pk pk), (Client, Server, M_cts cts)] @ tr) }"

subsection \<open>P4: interactive, client-aided evaluation\<close>

text \<open>A program is a list of steps over a growing list of ciphertexts: the server either
  evaluates a circuit on selected positions, or asks the client to refresh position
  \<open>i\<close> through a plaintext function \<open>h\<close> (decrypt, apply \<open>h\<close>, re-encrypt), as in
  client-aided bootstrapping or non-linear layers.\<close>

primrec P4_run ::
  "'pk \<Rightarrow> 'sk \<Rightarrow> ('c, 'm) step list \<Rightarrow> 'ct list
   \<Rightarrow> ('ct list \<times> ('pk, 'ct, 'm, 'c, 'sh) transcript) spmf" where
  "P4_run pk sk [] cts = return_spmf (cts, [])"
| "P4_run pk sk (s # ss) cts = (case s of
     Hom c is \<Rightarrow> do {
       ct \<leftarrow> eval pk c (map ((!) cts) is);
       (cts', tr) \<leftarrow> P4_run pk sk ss (cts @ [ct]);
       return_spmf (cts', tr) }
   | Aid h i \<Rightarrow> do {
       ct \<leftarrow> enc pk (h (dec sk (cts ! i)));
       (cts', tr) \<leftarrow> P4_run pk sk ss (cts @ [ct]);
       return_spmf (cts', (Server, Client, M_ct (cts ! i)) # (Client, Server, M_ct ct) # tr) })"

definition P4 :: "'m list \<Rightarrow> ('c, 'm) step list \<Rightarrow> (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf" where
  "P4 ms prog = do {
     (pk, sk) \<leftarrow> key_gen;
     cts \<leftarrow> enc_list pk ms;
     (cts', tr) \<leftarrow> P4_run pk sk prog cts;
     return_spmf ([(Client, Server, M_pk pk), (Client, Server, M_cts cts)] @ tr
                  @ [(Server, Client, M_ct (last cts'))], dec sk (last cts')) }"

end

subsection \<open>P5: threshold FHE\<close>

context threshold_fhe
begin

text \<open>Party \<open>i < n\<close> contributes input \<open>ms ! i\<close>; the server evaluates \<open>c\<close>; every party
  broadcasts a partial decryption share; anyone combines.\<close>

definition P5 :: "nat \<Rightarrow> 'm list \<Rightarrow> 'c \<Rightarrow> (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf" where
  "P5 n ms c = do {
     (pk, sks) \<leftarrow> th_key_gen n;
     cts \<leftarrow> sequence_spmf (map (th_enc pk) ms);
     ct \<leftarrow> th_eval pk c cts;
     shs \<leftarrow> sequence_spmf (map (\<lambda>sk. part_dec sk ct) sks);
     return_spmf (
        [(Party i, Server, M_cts [cts ! i]). i \<leftarrow> [0..<length cts]]
      @ [(Server, Party i, M_ct ct). i \<leftarrow> [0..<n]]
      @ concat [[(Party i, Party j, M_share (shs ! i)). j \<leftarrow> [0..<n]]. i \<leftarrow> [0..<length shs]],
      combine shs) }"

end

subsection \<open>P6: multi-key FHE\<close>

context multikey_fhe
begin

definition P6 :: "'m list \<Rightarrow> 'c \<Rightarrow> (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'm) spmf" where
  "P6 ms c = do {
     keys \<leftarrow> sequence_spmf (map (\<lambda>_. mk_key_gen) ms);
     cts \<leftarrow> sequence_spmf (map2 (\<lambda>(pk, _) m. mk_enc pk m) keys ms);
     ct \<leftarrow> mk_eval (map fst keys) c cts;
     shs \<leftarrow> sequence_spmf (map (\<lambda>(_, sk). mk_part_dec sk ct) keys);
     let n = length keys;
     return_spmf (
        [(Party i, Server, M_pk (fst (keys ! i))). i \<leftarrow> [0..<n]]
      @ [(Party i, Server, M_cts [cts ! i]). i \<leftarrow> [0..<length cts]]
      @ [(Server, Party i, M_ct ct). i \<leftarrow> [0..<n]]
      @ concat [[(Party i, Party j, M_share (shs ! i)). j \<leftarrow> [0..<n]]. i \<leftarrow> [0..<length shs]],
      mk_combine shs) }"

end

subsection \<open>P7: scheme switching\<close>

text \<open>Two schemes and a switching procedure from the first to the second; the switching
  key is produced by the client from both secret keys and published.  Payloads of the
  two schemes are tagged with \<open>Inl\<close>/\<open>Inr\<close>.\<close>

locale scheme_switch =
  S1: fhe key_gen1 enc1 dec1 eval1 ev1 valid_plain1 valid_circ1 +
  S2: fhe key_gen2 enc2 dec2 eval2 ev2 valid_plain2 valid_circ2
  for key_gen1 :: "('pk1 \<times> 'sk1) spmf" and enc1 :: "'pk1 \<Rightarrow> 'm1 \<Rightarrow> 'ct1 spmf"
  and dec1 :: "'sk1 \<Rightarrow> 'ct1 \<Rightarrow> 'm1" and eval1 :: "'pk1 \<Rightarrow> 'c1 \<Rightarrow> 'ct1 list \<Rightarrow> 'ct1 spmf"
  and ev1 :: "'c1 \<Rightarrow> 'm1 list \<Rightarrow> 'm1" and valid_plain1 and valid_circ1
  and key_gen2 :: "('pk2 \<times> 'sk2) spmf" and enc2 :: "'pk2 \<Rightarrow> 'm2 \<Rightarrow> 'ct2 spmf"
  and dec2 :: "'sk2 \<Rightarrow> 'ct2 \<Rightarrow> 'm2" and eval2 :: "'pk2 \<Rightarrow> 'c2 \<Rightarrow> 'ct2 list \<Rightarrow> 'ct2 spmf"
  and ev2 :: "'c2 \<Rightarrow> 'm2 list \<Rightarrow> 'm2" and valid_plain2 and valid_circ2 +
  fixes swk_gen :: "'sk1 \<Rightarrow> 'pk2 \<Rightarrow> 'sk2 \<Rightarrow> 'swk spmf"
    and switch :: "'swk \<Rightarrow> 'ct1 \<Rightarrow> 'ct2 spmf"
    and conv :: "'m1 \<Rightarrow> 'm2"   \<comment> \<open>plaintext encoding change performed by switching\<close>
begin

definition P7 :: "'m1 list \<Rightarrow> 'c1 \<Rightarrow> 'c2
   \<Rightarrow> ((('pk1 \<times> 'swk) + 'pk2, 'ct1 + 'ct2, 'm2, 'c1 + 'c2, unit) transcript \<times> 'm2) spmf" where
  "P7 ms c1 c2 = do {
     (pk1, sk1) \<leftarrow> key_gen1;
     (pk2, sk2) \<leftarrow> key_gen2;
     swk \<leftarrow> swk_gen sk1 pk2 sk2;
     cts \<leftarrow> S1.enc_list pk1 ms;
     ct1 \<leftarrow> eval1 pk1 c1 cts;
     ct2 \<leftarrow> switch swk ct1;
     ct \<leftarrow> eval2 pk2 c2 [ct2];
     return_spmf ([(Client, Server, M_pk (Inl (pk1, swk))), (Client, Server, M_pk (Inr pk2)),
                   (Client, Server, M_cts (map Inl cts)), (Server, Client, M_ct (Inr ct))],
                  dec2 sk2 ct) }"

text \<open>Ideal result of P7.\<close>

definition P7_ideal :: "'m1 list \<Rightarrow> 'c1 \<Rightarrow> 'c2 \<Rightarrow> 'm2" where
  "P7_ideal ms c1 c2 = ev2 c2 [conv (ev1 c1 ms)]"

end

subsection \<open>Simulation-based security for semi-honest corruptions\<close>

text \<open>
  Generic definition over the message-flow model: an execution \<open>exec x\<close> on joint input
  \<open>x\<close> returns transcript and output; the ideal functionality \<open>F\<close> returns the output.
  The corrupted set \<open>C\<close> is simulated from its inputs \<open>leak x\<close> and the output, jointly
  with the output (so that randomised functionalities are handled correctly).
\<close>

definition semi_honest_secure ::
  "real \<Rightarrow> role set \<Rightarrow> ('x \<Rightarrow> (('pk, 'ct, 'm, 'c, 'sh) transcript \<times> 'o) spmf)
   \<Rightarrow> ('x \<Rightarrow> 'o spmf) \<Rightarrow> ('x \<Rightarrow> 'l) \<Rightarrow> ('l \<Rightarrow> 'o \<Rightarrow> ('pk, 'ct, 'm, 'c, 'sh) transcript spmf) \<Rightarrow> bool" where
  "semi_honest_secure \<epsilon> C exec F leak Sim \<longleftrightarrow>
     (\<forall>x. sd_close \<epsilon>
            (map_spmf (\<lambda>(tr, out). (views_of C tr, out)) (exec x))
            (do { out \<leftarrow> F x; v \<leftarrow> Sim (leak x) out; return_spmf (v, out) }))"

end
