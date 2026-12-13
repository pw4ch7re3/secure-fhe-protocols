(*  Title:      RLWE_Receiver.thy
    Secret-key RLWE encryption with a public encryption key (the receiver's ek of
    Hwang--Min--Seo--Song, Sec. 3.3, without evaluation keys) is IND-CPA under RLWE.
    This discharges the base term of Evk_Security_SK for that scheme: what is left in
    the bound is the RLWE advantage and the evaluation-key (circular) advantage.
*)

theory RLWE_Receiver
  imports Evk_Security_SK CryptHOL.GPV_Bisim
begin

locale rlwe_sk =
  fixes chi_s :: "'r :: {comm_ring_1, finite} spmf"
    and chi_e :: "'r spmf"
    and valid_plain :: "'r \<Rightarrow> bool"
  assumes lossless_chi_s [simp]: "lossless_spmf chi_s"
    and lossless_chi_e [simp]: "lossless_spmf chi_e"
begin

abbreviation U :: "'r spmf" where "U \<equiv> spmf_of_set UNIV"

text \<open>One RLWE sample \<open>(-a s + e, a)\<close>, with \<open>a\<close> uniform and \<open>e \<leftarrow> \<chi>\<^sub>e\<close>.\<close>

definition sample :: "'r \<Rightarrow> ('r \<times> 'r) spmf" where
  "sample s = do { a \<leftarrow> U; e \<leftarrow> chi_e; return_spmf (- (a * s) + e, a) }"

definition key_gen :: "(('r \<times> 'r) \<times> 'r) spmf" where
  "key_gen = do { s \<leftarrow> chi_s; ek \<leftarrow> sample s; return_spmf (ek, s) }"

definition enc :: "'r \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r) spmf" where
  "enc s m = map_spmf (\<lambda>(c0, c1). (c0 + m, c1)) (sample s)"

text \<open>This is the paper's \<open>Enc\<^sub>s\<^sub>k(m) = (-a s + m + e, a)\<close>.\<close>

lemma enc_paper: "enc s m = do { a \<leftarrow> U; e \<leftarrow> chi_e; return_spmf (- (a * s) + m + e, a) }"
  by (simp add: enc_def sample_def map_spmf_conv_bind_spmf algebra_simps)

sublocale sk: evk_sk_scheme key_gen "\<lambda>_ _. return_spmf ()" "\<lambda>_. return_spmf ()" enc valid_plain .

subsection \<open>The (decision, multi-sample) RLWE game\<close>

definition rlwe_oracle :: "'r \<Rightarrow> bool \<Rightarrow> unit \<Rightarrow> unit \<Rightarrow> (('r \<times> 'r) \<times> unit) spmf" where
  "rlwe_oracle s rw \<sigma> q = map_spmf (\<lambda>x. (x, ())) (if rw then sample s else pair_spmf U U)"

definition rlwe_game :: "(bool, unit, 'r \<times> 'r) gpv \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "rlwe_game D rw = do {
     s \<leftarrow> chi_s;
     (r, _) \<leftarrow> exec_gpv (rlwe_oracle s rw) D ();
     return_spmf r }"

definition rlwe_adv :: "(bool, unit, 'r \<times> 'r) gpv \<Rightarrow> real" where
  "rlwe_adv D = \<bar>spmf (rlwe_game D True) True - spmf (rlwe_game D False) True\<bar>"

subsection \<open>Reduction\<close>

definition transl :: "unit \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> unit, unit, 'r \<times> 'r) gpv" where
  "transl \<sigma> m = do { c \<leftarrow> Pause () Done; Done ((fst c + m, snd c), ()) }"

definition rlwe_red :: "('r \<times> 'r, 'r, 'r \<times> 'r, 'st) sk_adversary \<Rightarrow> (bool, unit, 'r \<times> 'r) gpv" where
  "rlwe_red \<A> = do {
     ek \<leftarrow> Pause () Done;
     b \<leftarrow> lift_spmf coin_spmf;
     gs \<leftarrow> inline transl (sk.body \<A> b ek) ();
     Done (fst gs = b) }"

lemma lossless_pair_U [simp]: "lossless_spmf (pair_spmf U U)"
  by (simp add: pair_spmf_of_set)

lemma spmf_coin_half: "spmf coin_spmf b = 1 / 2"
  by (simp add: spmf_of_set)

lemma exec_gpv_if: "exec_gpv c (if P then x else y) s = (if P then exec_gpv c x s else exec_gpv c y s)"
  by simp

lemma shift_uniform: "map_spmf (\<lambda>x. x + m) U = U"
proof -
  have "inj (\<lambda>x::'r. x + m)" by (rule injI) simp
  moreover have "range (\<lambda>x::'r. x + m) = UNIV"
    by (metis (no_types) diff_add_cancel rangeI surj_def)
  ultimately show ?thesis by simp
qed

lemma shift_pair_uniform: "map_spmf (\<lambda>c. (fst c + m, snd c)) (pair_spmf U U) = pair_spmf U U"
proof -
  have "map_spmf (\<lambda>c. (fst c + m, snd c)) (pair_spmf U U) =
        pair_spmf (map_spmf (\<lambda>x. x + m) U) U"
    by (simp add: pair_spmf_alt_def map_spmf_conv_bind_spmf)
  then show ?thesis by (simp only: shift_uniform)
qed

definition ideal_oracle :: "bool \<Rightarrow> 'r \<Rightarrow> unit \<Rightarrow> 'r \<Rightarrow> (('r \<times> 'r) \<times> unit) spmf" where
  "ideal_oracle rw s \<sigma> m = map_spmf (\<lambda>x. (x, ())) (if rw then enc s m else pair_spmf U U)"

lemma exec_transl_eq:
  "exec_gpv (rlwe_oracle s rw) (transl \<sigma> m) () =
   map_spmf (\<lambda>c. (((fst c + m, snd c), ()), ())) (if rw then sample s else pair_spmf U U)"
  by (simp add: transl_def rlwe_oracle_def exec_gpv_bind map_spmf_conv_bind_spmf split_def)

lemma exec_transl:
  "map_spmf (\<lambda>((x, _), _). x) (exec_gpv (rlwe_oracle s rw) (transl \<sigma> m) ()) =
   map_spmf fst (ideal_oracle rw s () m)"
  by (cases rw)
    (simp_all add: exec_transl_eq ideal_oracle_def enc_def spmf.map_comp o_def split_def
      shift_pair_uniform)

lemma exec_inline_transl:
  "map_spmf (\<lambda>((x, _), _). x) (exec_gpv (rlwe_oracle s rw) (inline transl gpv ()) ()) =
   map_spmf fst (exec_gpv (ideal_oracle rw s) gpv ())"
proof -
  let ?c = "\<lambda>(s', s0) y. map_spmf (\<lambda>((x, s'), s0). (x, s', s0)) (exec_gpv (rlwe_oracle s rw) (transl s' y) s0)"
  have "rel_spmf (\<lambda>(a, _) (b, _). a = b) (exec_gpv ?c gpv ((), ())) (exec_gpv (ideal_oracle rw s) gpv ())"
  proof (rule exec_gpv_oracle_bisim[where X="\<lambda>_ _. True"])
    fix s1 :: "unit \<times> unit" and s2 :: unit and x
    have "rel_spmf (=) (map_spmf (\<lambda>((y, _), _). y) (exec_gpv (rlwe_oracle s rw) (transl () x) ()))
                       (map_spmf fst (ideal_oracle rw s () x))"
      by (simp add: exec_transl spmf_rel_eq)
    then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> True) (?c s1 x) (ideal_oracle rw s s2 x)"
      by (cases s1) (simp add: spmf_rel_map split_def)
  qed auto
  then have "rel_spmf (=) (map_spmf fst (exec_gpv ?c gpv ((), ()))) (map_spmf fst (exec_gpv (ideal_oracle rw s) gpv ()))"
    by (simp add: spmf_rel_map split_def)
  then show ?thesis
    by (simp add: exec_gpv_inline spmf_rel_eq spmf.map_comp o_def split_def)
qed

lemma rlwe_game_red:
  "rlwe_game (rlwe_red \<A>) rw = do {
     s \<leftarrow> chi_s;
     ek \<leftarrow> (if rw then sample s else pair_spmf U U);
     b \<leftarrow> coin_spmf;
     (g, _) \<leftarrow> exec_gpv (ideal_oracle rw s) (sk.body \<A> b ek) ();
     return_spmf (g = b) }"
proof -
  have "\<And>s b ek. exec_gpv (rlwe_oracle s rw) (inline transl (sk.body \<A> b ek) ()) () \<bind>
          (\<lambda>p. return_spmf (fst (fst p) = b)) =
        exec_gpv (ideal_oracle rw s) (sk.body \<A> b ek) () \<bind> (\<lambda>p. return_spmf (fst p = b))"
  proof -
    fix s b ek
    have "map_spmf (\<lambda>x. x = b) (map_spmf (\<lambda>((x, _), _). x) (exec_gpv (rlwe_oracle s rw) (inline transl (sk.body \<A> b ek) ()) ())) =
          map_spmf (\<lambda>x. x = b) (map_spmf fst (exec_gpv (ideal_oracle rw s) (sk.body \<A> b ek) ()))"
      by (simp only: exec_inline_transl)
    then show "?thesis s b ek"
      by (simp add: spmf.map_comp o_def split_def map_spmf_conv_bind_spmf)
  qed
  then show ?thesis
    by (simp add: rlwe_game_def rlwe_red_def rlwe_oracle_def exec_gpv_bind split_def
        map_spmf_conv_bind_spmf)
qed

lemma ideal_oracle_True: "ideal_oracle True s = sk.enc_oracle s"
  by (simp add: fun_eq_iff ideal_oracle_def sk.enc_oracle_def)

lemma real_game: "rlwe_game (rlwe_red \<A>) True = sk.sk_cpa key_gen \<A>"
  by (simp add: rlwe_game_red ideal_oracle_True sk.sk_cpa_def key_gen_def split_def)

definition sk_lossless :: "('pub, 'm, 'ct, 'st) sk_adversary \<Rightarrow> bool" where
  "sk_lossless \<A> \<longleftrightarrow> (\<forall>pub. lossless_gpv \<I>_full (fst \<A> pub)) \<and> (\<forall>c \<sigma>. lossless_gpv \<I>_full (snd \<A> c \<sigma>))"

lemma ideal_body_indep:
  "exec_gpv (ideal_oracle False s) (sk.body \<A> b ek) () = exec_gpv (ideal_oracle False s) (sk.body \<A> True ek) ()"
  by (simp add: sk.body_def ideal_oracle_def exec_gpv_bind exec_gpv_if split_def cong: if_cong)

lemma lossless_body: "sk_lossless \<A> \<Longrightarrow> lossless_gpv \<I>_full (sk.body \<A> b pub)"
  by (auto simp add: sk.body_def sk_lossless_def split_def)

lemma ideal_game:
  assumes "sk_lossless \<A>"
  shows "rlwe_game (rlwe_red \<A>) False = coin_spmf"
proof -
  have inner: "do { b \<leftarrow> coin_spmf; (g, _) \<leftarrow> exec_gpv (ideal_oracle False s) (sk.body \<A> b ek) ();
                    return_spmf (g = b) } = coin_spmf" for s ek
  proof -
    define X where "X = exec_gpv (ideal_oracle False s) (sk.body \<A> True ek) ()"
    have indep: "\<And>b. exec_gpv (ideal_oracle False s) (sk.body \<A> b ek) () = X"
      unfolding X_def by (rule ideal_body_indep)
    have llX: "lossless_spmf X"
      unfolding X_def
      by (rule lossless_exec_gpv[OF lossless_body[OF assms]]) (simp_all add: ideal_oracle_def)
    have "do { b \<leftarrow> coin_spmf; (g, _) \<leftarrow> exec_gpv (ideal_oracle False s) (sk.body \<A> b ek) ();
               return_spmf (g = b) } = do { b \<leftarrow> coin_spmf; gs \<leftarrow> X; return_spmf (fst gs = b) }"
      by (simp only: indep split_def)
    also have "\<dots> = do { gs \<leftarrow> X; b \<leftarrow> coin_spmf; return_spmf (fst gs = b) }"
      by (rule bind_commute_spmf)
    also have "\<dots> = coin_spmf"
      by (simp add: bind_coin_spmf_eq_const bind_spmf_const lossless_weight_spmfD[OF llX])
    finally show ?thesis .
  qed
  show ?thesis
    by (simp add: rlwe_game_red inner bind_spmf_const lossless_weight_spmfD)
qed

theorem sk_cpa_from_rlwe:
  assumes "sk_lossless \<A>"
  shows "sk.sk_adv key_gen \<A> = rlwe_adv (rlwe_red \<A>)"
  by (simp add: sk.sk_adv_def rlwe_adv_def real_game ideal_game[OF assms] spmf_coin_half)

end

end
