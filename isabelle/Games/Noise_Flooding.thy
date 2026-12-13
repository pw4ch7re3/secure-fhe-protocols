(*  Title:      Noise_Flooding.thy
    IND-CPA-D with noise-flooded decryption: the decryption oracle can be replaced by one
    that answers "ideal value + fresh noise" without the secret key, at a cost of
    q * delta for q queries, when the noise smudges every admissible decryption error.
*)

theory Noise_Flooding
  imports Security_Games FHE_Base.Prob_Hybrid FHE_Base.Smudging
begin

section \<open>IND-CPA-D with a parametric decryption answer\<close>

context fhe
begin

text \<open>
  Same oracle as \<open>cpad_oracle\<close>, except that (i) an allowed decryption query on record
  \<open>(ct, m, m)\<close> is answered by sampling from \<open>D sk ct m\<close>, and (ii) evaluation also
  requires a public admissibility check \<open>ok pk c cts\<close> (for instance a remaining noise
  budget or level, computed from public ciphertext data).  With \<open>ok\<close> always true and
  \<open>D sk ct m = return_spmf (dec sk ct)\<close> this is the plain IND-CPA-D oracle.
\<close>

fun cpadD_oracle :: "('pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> bool) \<Rightarrow> ('sk \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> 'm spmf)
     \<Rightarrow> ('pk, 'sk, 'ct, 'm) cpad_state \<Rightarrow> ('m, 'c) cpad_query
     \<Rightarrow> (('m, 'ct) cpad_answer \<times> ('pk, 'sk, 'ct, 'm) cpad_state) spmf" where
  "cpadD_oracle ok D (pk, sk, b, L) (Q_Enc m0 m1) = cpad_oracle (pk, sk, b, L) (Q_Enc m0 m1)"
| "cpadD_oracle ok D (pk, sk, b, L) (Q_Eval c is) =
     (if (\<forall>i\<in>set is. i < length L) \<and> valid_circ c (length is) \<and> ok pk c (map (\<lambda>i. fst (L ! i)) is)
      then do {
        ct \<leftarrow> eval pk c (map (\<lambda>i. fst (L ! i)) is);
        return_spmf (A_Ct ct, (pk, sk, b, L @ [(ct, ev c (map (\<lambda>i. fst (snd (L ! i))) is),
                                                    ev c (map (\<lambda>i. snd (snd (L ! i))) is))])) }
      else return_spmf (A_Bot, (pk, sk, b, L)))"
| "cpadD_oracle ok D (pk, sk, b, L) (Q_Dec i) =
     (if i < length L \<and> fst (snd (L ! i)) = snd (snd (L ! i))
      then map_spmf (\<lambda>m. (A_Plain m, (pk, sk, b, L))) (D sk (fst (L ! i)) (fst (snd (L ! i))))
      else return_spmf (A_Bot, (pk, sk, b, L)))"

lemma cpadD_oracle_plain:
  "cpadD_oracle (\<lambda>_ _ _. True) (\<lambda>sk ct m. return_spmf (dec sk ct)) s q = cpad_oracle s q"
  by (cases s; cases q) simp_all

definition cpadD_game :: "('pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> bool) \<Rightarrow> ('sk \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> 'm spmf)
     \<Rightarrow> ('pk, 'm, 'c, 'ct) cpad_adversary \<Rightarrow> bool spmf" where
  "cpadD_game ok D \<A> = do {
     (pk, sk) \<leftarrow> key_gen;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv (cpadD_oracle ok D) (\<A> pk) (pk, sk, b, []);
     return_spmf (b = b') }"

text \<open>Closeness of executions lifts to closeness of the games.\<close>

lemma cpadD_game_sd_close:
  assumes "\<And>pk sk b. (pk, sk) \<in> set_spmf key_gen \<Longrightarrow>
             sd_close \<epsilon> (exec_gpv (cpadD_oracle ok D1) (\<A> pk) (pk, sk, b, []))
                         (exec_gpv (cpadD_oracle ok D2) (\<A> pk) (pk, sk, b, []))"
    and "0 \<le> \<epsilon>"
  shows "sd_close \<epsilon> (cpadD_game ok D1 \<A>) (cpadD_game ok D2 \<A>)"
  unfolding cpadD_game_def
proof (rule sd_close_bind_cont[OF _ assms(2)])
  fix k assume k: "k \<in> set_spmf key_gen"
  obtain pk sk where [simp]: "k = (pk, sk)" by (cases k)
  show "sd_close \<epsilon> ((\<lambda>(pk, sk). coin_spmf \<bind> (\<lambda>b. exec_gpv (cpadD_oracle ok D1) (\<A> pk) (pk, sk, b, []) \<bind>
                         (\<lambda>(b', _). return_spmf (b = b')))) k)
                    ((\<lambda>(pk, sk). coin_spmf \<bind> (\<lambda>b. exec_gpv (cpadD_oracle ok D2) (\<A> pk) (pk, sk, b, []) \<bind>
                         (\<lambda>(b', _). return_spmf (b = b')))) k)"
    using k assms by (auto intro!: sd_close_bind_cont sd_close_bind)
qed

end

section \<open>Noise flooding\<close>

text \<open>
  Assumptions, all on the abstract scheme:
  \<^item> \<open>noise\<close> is the flooding distribution and \<open>small\<close> the set of admissible errors; every
    admissible error is smudged up to \<open>\<delta>\<close> (for uniform noise this is
    \<open>smudging_uniform\<close>);
  \<^item> \<open>good pk sk ct m\<close> is an invariant on honestly produced ciphertexts: fresh encryptions
    are good, evaluation of a valid circuit on good inputs is good with respect to the ideal
    result, and a good ciphertext decrypts to its ideal value up to an admissible error.
    (For a leveled scheme, \<open>valid_circ\<close> must restrict circuits so that this holds.)
\<close>

locale noise_flooding = fhe key_gen enc dec eval ev valid_plain valid_circ
  for key_gen :: "('pk \<times> 'sk) spmf"
    and enc :: "'pk \<Rightarrow> 'm :: ab_group_add \<Rightarrow> 'ct spmf"
    and dec :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'm"
    and eval :: "'pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> 'ct spmf"
    and ev :: "'c \<Rightarrow> 'm list \<Rightarrow> 'm"
    and valid_plain valid_circ +
  fixes eval_ok :: "'pk \<Rightarrow> 'c \<Rightarrow> 'ct list \<Rightarrow> bool"
    and noise :: "'m spmf"
    and small :: "'m \<Rightarrow> bool"
    and \<delta> :: real
    and good :: "'pk \<Rightarrow> 'sk \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> bool"
  assumes smudge: "small e \<Longrightarrow> sd_close \<delta> (map_spmf (\<lambda>u. e + u) noise) noise"
    and delta_nonneg: "0 \<le> \<delta>"
    and good_enc: "\<lbrakk> (pk, sk) \<in> set_spmf key_gen; valid_plain m; ct \<in> set_spmf (enc pk m) \<rbrakk>
                   \<Longrightarrow> good pk sk ct m"
    and good_eval: "\<lbrakk> (pk, sk) \<in> set_spmf key_gen; valid_circ c (length cts); eval_ok pk c cts;
                     list_all2 (good pk sk) cts ms; ct \<in> set_spmf (eval pk c cts) \<rbrakk>
                    \<Longrightarrow> good pk sk ct (ev c ms)"
    and good_small: "good pk sk ct m \<Longrightarrow> small (dec sk ct - m)"
begin

definition D_flood :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> 'm spmf" where
  "D_flood sk ct m = map_spmf (\<lambda>u. dec sk ct + u) noise"

definition D_guard :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> 'm spmf" where
  "D_guard sk ct m = map_spmf (\<lambda>u. (if small (dec sk ct - m) then m else dec sk ct) + u) noise"

text \<open>The simulated decryption: uses only the ideal value, never the secret key.\<close>

definition D_sim :: "'sk \<Rightarrow> 'ct \<Rightarrow> 'm \<Rightarrow> 'm spmf" where
  "D_sim sk ct m = map_spmf (\<lambda>u. m + u) noise"

subsection \<open>Hop 1: flooded decryption to guarded decryption, \<open>\<delta>\<close> per query\<close>

lemma D_flood_guard: "sd_close \<delta> (D_flood sk ct m) (D_guard sk ct m)"
proof (cases "small (dec sk ct - m)")
  case True
  have "D_flood sk ct m = map_spmf (\<lambda>v. m + v) (map_spmf (\<lambda>u. (dec sk ct - m) + u) noise)"
    by (simp add: D_flood_def spmf.map_comp o_def algebra_simps)
  moreover have "D_guard sk ct m = map_spmf (\<lambda>v. m + v) noise"
    using True by (simp add: D_guard_def)
  ultimately show ?thesis
    using smudge[OF True] by (simp add: sd_close_map)
next
  case False
  then show ?thesis by (simp add: D_flood_def D_guard_def sd_close_refl delta_nonneg)
qed

lemma oracle_flood_guard:
  "sd_close \<delta> (cpadD_oracle eval_ok D_flood s q) (cpadD_oracle eval_ok D_guard s q)"
proof (cases s)
  case (fields pk sk b L)
  then show ?thesis
    by (cases q) (auto simp add: sd_close_refl delta_nonneg D_flood_guard intro: sd_close_map)
qed

theorem flood_to_guard:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - spmf (cpadD_game eval_ok D_guard \<A>) True\<bar> \<le> real q * \<delta>"
proof -
  have "sd_close (real q * \<delta>) (cpadD_game eval_ok D_flood \<A>) (cpadD_game eval_ok D_guard \<A>)"
    by (rule cpadD_game_sd_close)
       (simp_all add: exec_gpv_sd_close[OF oracle_flood_guard delta_nonneg bound] delta_nonneg)
  then show ?thesis by (rule sd_close_spmf)
qed

subsection \<open>Hop 2: guarded decryption equals simulated decryption on reachable states\<close>

definition cinv :: "('pk, 'sk, 'ct, 'm) cpad_state set" where
  "cinv = {(pk, sk, b, L). (pk, sk) \<in> set_spmf key_gen \<and>
            (\<forall>r \<in> set L. good pk sk (fst r) (if b then fst (snd r) else snd (snd r)))}"

lemma cinv_preserved:
  assumes "s \<in> cinv" "(a, s') \<in> set_spmf (cpadD_oracle eval_ok D_guard s q)"
  shows "s' \<in> cinv"
proof -
  obtain pk sk b L where s: "s = (pk, sk, b, L)" by (cases s)
  have key: "(pk, sk) \<in> set_spmf key_gen"
    and gL: "\<And>r. r \<in> set L \<Longrightarrow> good pk sk (fst r) (if b then fst (snd r) else snd (snd r))"
    using assms(1) by (auto simp add: cinv_def s)
  show ?thesis
  proof (cases q)
    case (Q_Enc m0 m1)
    from assms(2) obtain ct where v: "valid_plain m0" "valid_plain m1"
      and ct: "ct \<in> set_spmf (enc pk (if b then m0 else m1))"
      and s': "s' = (pk, sk, b, L @ [(ct, m0, m1)])"
      by (auto simp add: s Q_Enc bind_UNION split: if_split_asm)
    have "good pk sk ct (if b then m0 else m1)"
      using v by (intro good_enc[OF key _ ct]) simp
    then show ?thesis
      using key gL by (auto simp add: s' cinv_def)
  next
    case (Q_Eval c "is")
    show ?thesis
    proof (cases "(\<forall>i\<in>set is. i < length L) \<and> valid_circ c (length is) \<and> eval_ok pk c (map (\<lambda>i. fst (L ! i)) is)")
      case True
      let ?mb = "\<lambda>r. if b then fst (snd r) else snd (snd r)"
      have all2: "list_all2 (good pk sk) (map (\<lambda>i. fst (L ! i)) is) (map (\<lambda>i. ?mb (L ! i)) is)"
        using True gL by (auto simp add: list_all2_conv_all_nth)
      have "good pk sk ct (ev c (map (\<lambda>i. ?mb (L ! i)) is))"
        if "ct \<in> set_spmf (eval pk c (map (\<lambda>i. fst (L ! i)) is))" for ct
        using good_eval[OF key _ _ all2 that] True by simp
      moreover have "ev c (map (\<lambda>i. ?mb (L ! i)) is)
            = (if b then ev c (map (\<lambda>i. fst (snd (L ! i))) is) else ev c (map (\<lambda>i. snd (snd (L ! i))) is))"
        by (cases b) simp_all
      moreover from assms(2) True obtain ct where
          ct: "ct \<in> set_spmf (eval pk c (map (\<lambda>i. fst (L ! i)) is))"
        and s': "s' = (pk, sk, b, L @ [(ct, ev c (map (\<lambda>i. fst (snd (L ! i))) is),
                                        ev c (map (\<lambda>i. snd (snd (L ! i))) is))])"
        by (auto simp add: s Q_Eval)
      ultimately show ?thesis
        using key gL by (auto simp add: s' cinv_def)
    next
      case False
      have "s' = s" using assms(2) by (simp add: s Q_Eval False)
      then show ?thesis using assms(1) by simp
    qed
  next
    case (Q_Dec i)
    then show ?thesis using assms by (auto simp add: s split: if_split_asm)
  qed
qed

lemma oracle_guard_sim:
  assumes "s \<in> cinv"
  shows "cpadD_oracle eval_ok D_guard s q = cpadD_oracle eval_ok D_sim s q"
proof -
  obtain pk sk b L where s: "s = (pk, sk, b, L)" by (cases s)
  have gL: "\<And>r. r \<in> set L \<Longrightarrow> good pk sk (fst r) (if b then fst (snd r) else snd (snd r))"
    using assms by (auto simp add: cinv_def s)
  show ?thesis
  proof (cases q)
    case (Q_Dec i)
    show ?thesis
    proof (cases "i < length L \<and> fst (snd (L ! i)) = snd (snd (L ! i))")
      case True
      then have "good pk sk (fst (L ! i)) (snd (snd (L ! i)))"
        using gL[of "L ! i"] by (cases b) auto
      then have sm: "small (dec sk (fst (L ! i)) - snd (snd (L ! i)))" by (rule good_small)
      have "D_guard sk (fst (L ! i)) (snd (snd (L ! i))) = D_sim sk (fst (L ! i)) (snd (snd (L ! i)))"
        using sm by (simp add: D_guard_def D_sim_def)
      then show ?thesis using True Q_Dec by (simp add: s)
    next
      case False
      then show ?thesis using Q_Dec by (auto simp add: s)
    qed
  qed (simp_all add: s)
qed

theorem guard_to_sim:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "cpadD_game eval_ok D_guard \<A> = cpadD_game eval_ok D_sim \<A>"
proof -
  have "sd_close 0 (cpadD_game eval_ok D_guard \<A>) (cpadD_game eval_ok D_sim \<A>)"
  proof (rule cpadD_game_sd_close)
    fix pk sk b assume key: "(pk, sk) \<in> set_spmf key_gen"
    have "exec_gpv (cpadD_oracle eval_ok D_guard) (\<A> pk) (pk, sk, b, [])
          = exec_gpv (cpadD_oracle eval_ok D_sim) (\<A> pk) (pk, sk, b, [])"
      by (rule exec_gpv_eq_inv[where I = cinv, OF oracle_guard_sim cinv_preserved bound])
         (simp_all add: cinv_def key)
    then show "sd_close 0 (exec_gpv (cpadD_oracle eval_ok D_guard) (\<A> pk) (pk, sk, b, []))
                          (exec_gpv (cpadD_oracle eval_ok D_sim) (\<A> pk) (pk, sk, b, []))"
      by (simp add: sd_close_refl)
  qed simp
  then show ?thesis
    by (intro spmf_eqI) (use sd_close_spmf in fastforce)
qed

subsection \<open>Main theorem\<close>

text \<open>
  With noise flooding, the IND-CPA-D game is within \<open>q \<delta>\<close> of a game whose
  decryption oracle never touches the secret key: it answers the ideal value plus fresh
  noise.  That game only uses the public key, so IND-CPA-D security reduces to
  (multi-challenge) IND-CPA security of the scheme.
\<close>

theorem flood_to_sim:
  assumes "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - spmf (cpadD_game eval_ok D_sim \<A>) True\<bar> \<le> real q * \<delta>"
  using flood_to_guard[OF assms] guard_to_sim[OF assms] by simp

end

subsection \<open>Instance: uniform flooding on integer plaintexts\<close>

text \<open>For integer-valued plaintexts, errors bounded by \<open>B\<close> and noise \<open>U[-S, S]\<close>,
  the per-query loss is \<open>B / (2S + 1)\<close>.\<close>

lemma smudge_uniform_bounded:
  assumes "0 \<le> S" "\<bar>e\<bar> \<le> B"
  shows "sd_close (real_of_int B / real_of_int (2 * S + 1)) (map_spmf (\<lambda>u. e + u) (uniform_noise S)) (uniform_noise S)"
proof (rule sd_close_mono[OF smudging_uniform[OF assms(1)]])
  show "real_of_int \<bar>e\<bar> / real_of_int (2 * S + 1) \<le> real_of_int B / real_of_int (2 * S + 1)"
    using assms by (intro divide_right_mono) simp_all
qed

end
