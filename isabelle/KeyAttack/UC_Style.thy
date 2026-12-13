(*  Title:      UC_Style.thy
    Sender's privacy with a simulator that is fixed before the environment.

    General_Compiler gives the relation check the witness directly.  Here the receiver
    sends a statement, an encryption cw of its witness under the setup key and a proof;
    the sender checks the proof with V.  The simulator generates the setup with its
    trapdoor, runs the environment once, decrypts cw and continues as the simulator of
    General_Compiler.  It calls the two stages of the environment once each and is the
    same procedure for every environment (the order of quantifiers of Definition 11).
    The slack is e^eps * (re-randomisation advantage + soundness error of the proof).
*)

theory UC_Style
  imports General_Compiler Trapdoor_Extraction
begin

text \<open>Identical until bad (as in \<open>FHE_DPHE.ZK_Knowledge_Soundness\<close>).\<close>

lemma accept_bind_until_bad:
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

lemma cdp_close_until_bad:
  assumes eq: "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> bad x \<Longrightarrow> f x = g x"
    and k: "prob p {x. bad x} \<le> \<kappa>"
  shows "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p f) (bind_spmf p g)"
    and "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p g) (bind_spmf p f)"
proof -
  have a: "accept (bind_spmf p f) D \<le> exp 0 * accept (bind_spmf p g) D + \<kappa>" for D
    using accept_bind_until_bad[of p bad f g D, OF eq] k by simp
  have eq': "\<And>x. x \<in> set_spmf p \<Longrightarrow> \<not> bad x \<Longrightarrow> g x = f x" using eq by simp
  have b: "accept (bind_spmf p g) D \<le> exp 0 * accept (bind_spmf p f) D + \<kappa>" for D
    using accept_bind_until_bad[of p bad g f D, OF eq'] k by simp
  show "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p f) (bind_spmf p g)"
    unfolding cdp_close_def by (intro allI a)
  show "cdp_close 0 (\<lambda>_. \<kappa>) (bind_spmf p g) (bind_spmf p f)"
    unfolding cdp_close_def by (intro allI b)
qed

type_synonym ('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv =
  "('pk \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'cw \<times> 'pf \<times> 'zs) spmf) \<times> ('zs \<Rightarrow> 'ct option \<Rightarrow> 'o spmf)"

locale uc_compiler =
  compiler Src rel x_of M out sender sim \<epsilon> +
  trapdoor_ext Setup Src Enc Dec rel V
  for Src :: "'a spmf"
    and rel :: "'a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and x_of :: "'w \<Rightarrow> 'x"
    and M :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> 'y spmf"
    and out :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> 'y spmf"
    and sender :: "'\<theta> \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'ct spmf"
    and sim :: "'a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> 'y \<Rightarrow> 'ct spmf"
    and \<epsilon> :: real
    and Setup :: "('pk \<times> 'sk) spmf"
    and Enc :: "'pk \<Rightarrow> 'w \<Rightarrow> 'r \<Rightarrow> 'cw"
    and Dec :: "'sk \<Rightarrow> 'cw \<Rightarrow> 'w option"
    and V :: "'pk \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool" +
  assumes lossless_sender: "lossless_spmf (sender \<theta> a st)"
begin

definition wsel :: "'w option \<Rightarrow> 'w" where
  "wsel wo = (case wo of Some w \<Rightarrow> w | None \<Rightarrow> undefined)"

lemma valid_wit_wsel: "valid_wit rel a st wo \<Longrightarrow> rel a st (wsel wo)"
  by (cases wo) (simp_all add: valid_wit_def wsel_def)

text \<open>The protocol with a verified proof.\<close>

definition g1 :: "'\<theta> \<Rightarrow> ('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv
                  \<Rightarrow> 'pk \<times> 'sk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf \<times> 'zs \<Rightarrow> 'o spmf" where
  "g1 \<theta> Z = (\<lambda>(pk, sk, a, st, cw, pf, zs).
     if V pk a st cw pf then bind_spmf (sender \<theta> a st) (\<lambda>ct. snd Z zs (Some ct)) else snd Z zs None)"

definition real_zk :: "'\<theta> \<Rightarrow> ('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv \<Rightarrow> 'o spmf" where
  "real_zk \<theta> Z = bind_spmf (exec (fst Z)) (g1 \<theta> Z)"

text \<open>The simulator.  \<open>upre\<close> is its run up to the call of the functionality: it draws
  the setup with the trapdoor, runs the first stage of the environment and decrypts.
  \<open>upost\<close> answers with the simulated message if the proof verified and the decrypted
  witness is in the relation.\<close>

definition upre :: "('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv
                    \<Rightarrow> ('x \<times> ('a \<times> 'st \<times> 'w \<times> bool \<times> 'zs)) spmf" where
  "upre Z = map_spmf (\<lambda>(pk, sk, a, st, cw, pf, zs).
              (x_of (wsel (Dec sk cw)), (a, st, wsel (Dec sk cw), V pk a st cw pf, zs))) (exec (fst Z))"

definition upost :: "('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv
                     \<Rightarrow> 'a \<times> 'st \<times> 'w \<times> bool \<times> 'zs \<Rightarrow> 'y \<Rightarrow> 'o spmf" where
  "upost Z = (\<lambda>(a, st, w, acc, zs) y.
     if rel a st w then bind_spmf (sim a st w y) (\<lambda>ct. if acc then snd Z zs (Some ct) else snd Z zs None)
     else snd Z zs None)"

sublocale um: dphe_model "\<lambda>_ _. True" M "\<lambda>\<theta> (_ :: unit) Z. real_zk \<theta> Z"
  "\<lambda>(_ :: unit) Z. upre Z" "\<lambda>(_ :: unit) Z. upost Z" .

text \<open>The environment of the witness-giving model that runs \<open>Z\<close> and the decryption.\<close>

definition to_env :: "('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv \<Rightarrow> ('a, 'st, 'w, 'zs \<times> bool, 'ct, 'o) cenv" where
  "to_env Z =
     ((\<lambda>a. bind_spmf Setup (\<lambda>(pk, sk). map_spmf (\<lambda>(st, cw, pf, zs).
             (st, wsel (Dec sk cw), (zs, V pk a st cw pf))) (fst Z pk a))),
      \<lambda>(zs, acc) c. if acc then snd Z zs c else snd Z zs None)"

definition g2 :: "'\<theta> \<Rightarrow> ('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv
                  \<Rightarrow> 'pk \<times> 'sk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf \<times> 'zs \<Rightarrow> 'o spmf" where
  "g2 \<theta> Z = (\<lambda>(pk, sk, a, st, cw, pf, zs).
     real_tail \<theta> (to_env Z) a (st, wsel (Dec sk cw), (zs, V pk a st cw pf)))"

lemma real_exec_to_env: "real_exec \<theta> (to_env Z) = bind_spmf (exec (fst Z)) (g2 \<theta> Z)"
proof -
  have "real_exec \<theta> (to_env Z)
        = bind_spmf Src (\<lambda>a. bind_spmf Setup (\<lambda>ks. bind_spmf (fst Z (fst ks) a) (\<lambda>r.
            g2 \<theta> Z (fst ks, snd ks, a, r))))"
    by (simp add: real_exec_def to_env_def g2_def bind_map_spmf o_def split_def)
  also have "\<dots> = bind_spmf Setup (\<lambda>ks. bind_spmf Src (\<lambda>a. bind_spmf (fst Z (fst ks) a) (\<lambda>r.
            g2 \<theta> Z (fst ks, snd ks, a, r))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (exec (fst Z)) (g2 \<theta> Z)"
    by (simp add: exec_def bind_map_spmf o_def split_def)
  finally show ?thesis .
qed

lemma g1_g2:
  assumes "\<not> (V pk a st cw pf \<and> \<not> rel a st (wsel (Dec sk cw)))"
  shows "g1 \<theta> Z (pk, sk, a, st, cw, pf, zs) = g2 \<theta> Z (pk, sk, a, st, cw, pf, zs)"
  using assms lossless_sender
  by (auto simp: g1_def g2_def real_tail_def to_env_def bind_spmf_const lossless_weight_spmfD)

lemma bad_le:
  "prob (exec (fst Z)) {x. case x of (pk, sk, a, st, cw, pf, zs) \<Rightarrow>
      V pk a st cw pf \<and> \<not> rel a st (wsel (Dec sk cw))} \<le> sound_err (fst Z)"
proof -
  have "prob (exec (fst Z)) {x. case x of (pk, sk, a, st, cw, pf, zs) \<Rightarrow>
      V pk a st cw pf \<and> \<not> rel a st (wsel (Dec sk cw))} \<le> ext_err (fst Z)"
    unfolding ext_err_def
    by (rule measure_spmf.finite_measure_mono) (auto dest: valid_wit_wsel)
  also have "\<dots> \<le> sound_err (fst Z)" by (rule trapdoor_extractor)
  finally show ?thesis .
qed

lemma real_zk_hybrid:
  "cdp_close 0 (\<lambda>_. sound_err (fst Z)) (real_zk \<theta> Z) (real_exec \<theta> (to_env Z))"
  "cdp_close 0 (\<lambda>_. sound_err (fst Z)) (real_exec \<theta> (to_env Z)) (real_zk \<theta> Z)"
proof -
  let ?bad = "\<lambda>x. case x of (pk, sk, a, st, cw, pf, zs) \<Rightarrow>
      V pk a st cw pf \<and> \<not> rel a st (wsel (Dec sk cw))"
  have eq: "g1 \<theta> Z x = g2 \<theta> Z x" if "x \<in> set_spmf (exec (fst Z))" "\<not> ?bad x" for x
  proof -
    obtain pk sk a st cw pf zs where x: "x = (pk, sk, a, st, cw, pf, zs)" by (cases x)
    have "\<not> (V pk a st cw pf \<and> \<not> rel a st (wsel (Dec sk cw)))"
      using that(2) unfolding x by simp
    then show ?thesis unfolding x by (rule g1_g2)
  qed
  show "cdp_close 0 (\<lambda>_. sound_err (fst Z)) (real_zk \<theta> Z) (real_exec \<theta> (to_env Z))"
    unfolding real_zk_def real_exec_to_env
    by (rule cdp_close_until_bad(1)[where bad = ?bad, OF eq bad_le])
  show "cdp_close 0 (\<lambda>_. sound_err (fst Z)) (real_exec \<theta> (to_env Z)) (real_zk \<theta> Z)"
    unfolding real_zk_def real_exec_to_env
    by (rule cdp_close_until_bad(2)[where bad = ?bad, OF eq bad_le])
qed

lemma ideal_to_env: "cm.ideal_exec \<theta> () (to_env Z) = um.ideal_exec \<theta> () Z"
proof -
  let ?h = "\<lambda>ks a r. bind_spmf (M \<theta> (x_of (wsel (Dec (snd ks) (fst (snd r))))))
              (upost Z (a, fst r, wsel (Dec (snd ks) (fst (snd r))),
                        V (fst ks) a (fst r) (fst (snd r)) (fst (snd (snd r))), snd (snd (snd r))))"
  have "cm.ideal_exec \<theta> () (to_env Z)
        = bind_spmf Src (\<lambda>a. bind_spmf Setup (\<lambda>ks. bind_spmf (fst Z (fst ks) a) (?h ks a)))"
    by (simp add: dphe_model.ideal_exec_def pre_def post_def upost_def to_env_def
        bind_map_spmf o_def split_def cong: if_cong)
  also have "\<dots> = bind_spmf Setup (\<lambda>ks. bind_spmf Src (\<lambda>a. bind_spmf (fst Z (fst ks) a) (?h ks a)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = um.ideal_exec \<theta> () Z"
    by (simp add: dphe_model.ideal_exec_def upre_def exec_def bind_map_spmf o_def split_def)
  finally show ?thesis .
qed

theorem uc_sender_private:
  "um.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * (rr_adv \<theta> (to_env Z) D + sound_err (fst Z)))"
  unfolding um.sender_private_def
proof (intro allI exI[where x = "()"] conjI)
  fix Z :: "('pk, 'a, 'st, 'cw, 'pf, 'zs, 'ct, 'o) uenv" and \<theta> :: '\<theta>
  let ?k = "sound_err (fst Z)"
  have k0: "0 \<le> ?k" by (simp add: sound_err_def)
  have e1: "1 \<le> exp \<epsilon>" using eps by simp
  have r0: "0 \<le> rr_adv \<theta> (to_env Z) D" for D by (simp add: rr_adv_def)
  have "cdp_close (0 + \<epsilon>) (\<lambda>D. ?k + exp 0 * rr_adv \<theta> (to_env Z) D)
          (real_zk \<theta> Z) (cm.ideal_exec \<theta> () (to_env Z))"
    by (rule cdp_close_trans[OF real_zk_hybrid(1) compiler_close(1)])
  then show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rr_adv \<theta> (to_env Z) D + ?k)) (real_zk \<theta> Z) (um.ideal_exec \<theta> () Z)"
    unfolding ideal_to_env
  proof (rule cdp_close_mono)
    fix D
    have "rr_adv \<theta> (to_env Z) D + ?k \<le> exp \<epsilon> * (rr_adv \<theta> (to_env Z) D + ?k)"
      using e1 r0[of D] k0 by (simp add: mult_le_cancel_right1 add_nonneg_nonneg)
    then show "?k + exp 0 * rr_adv \<theta> (to_env Z) D \<le> exp \<epsilon> * (rr_adv \<theta> (to_env Z) D + ?k)"
      by simp
  qed simp
  have "cdp_close (\<epsilon> + 0) (\<lambda>D. exp \<epsilon> * rr_adv \<theta> (to_env Z) D + exp \<epsilon> * ?k)
          (cm.ideal_exec \<theta> () (to_env Z)) (real_zk \<theta> Z)"
    by (rule cdp_close_trans[OF compiler_close(2) real_zk_hybrid(2)])
  then show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rr_adv \<theta> (to_env Z) D + ?k)) (um.ideal_exec \<theta> () Z) (real_zk \<theta> Z)"
    unfolding ideal_to_env by (simp add: distrib_left)
qed

end

end
