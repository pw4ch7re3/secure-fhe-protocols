(*  Title:      UC_Shared.thy
    Sequential composition of sessions that share one setup.

    In UC_Sessions every session draws a fresh setup.  Here the setup key is drawn
    once and used by all k sessions.  The hybrid argument then has to run earlier
    simulated sessions inside the reduction, and the simulator decrypts with the
    trapdoor; so the single-session statement is needed for environments that know
    the trapdoor.  It is obtained from UC_Adversaries without a new proof: the
    locale uc_compiler is instantiated with a setup whose public part contains the
    whole key and the state reached so far (SetupW).  The slack that appears is the
    single-session slack of that instance: re-randomisation advantage plus the
    soundness error against provers that know the decryption trapdoor (the proof
    system's own reference string must therefore be independent of that key).
*)

theory UC_Shared
  imports UC_Sessions
begin

section \<open>The hybrid argument with a shared key\<close>

lemma map_spmf_if: "map_spmf f (if b then p else q) = (if b then map_spmf f p else map_spmf f q)"
  by simp

lemma sum_exp_Suc:
  fixes \<epsilon> :: real
  shows "1 + exp \<epsilon> * (\<Sum>i<k. exp (real i * \<epsilon>)) = (\<Sum>i<Suc k. exp (real i * \<epsilon>))"
proof -
  have "exp \<epsilon> * (\<Sum>i<k. exp (real i * \<epsilon>)) = (\<Sum>i<k. exp (real (Suc i) * \<epsilon>))"
    by (simp add: sum_distrib_left algebra_simps exp_add)
  moreover have "(\<Sum>i<Suc k. exp (real i * \<epsilon>)) = exp (real 0 * \<epsilon>) + (\<Sum>i<k. exp (real (Suc i) * \<epsilon>))"
    by (rule sum.lessThan_Suc_shift)
  ultimately show ?thesis by simp
qed

text \<open>\<open>keyed \<kappa> W F\<close>: draw the key, run the preamble \<open>W\<close>, then \<open>F\<close>; the key is part of
  the output.\<close>

definition keyed :: "'k spmf \<Rightarrow> ('k \<Rightarrow> 's spmf) \<Rightarrow> ('k \<Rightarrow> 's \<Rightarrow> 't spmf) \<Rightarrow> ('k \<times> 't) spmf" where
  "keyed \<kappa> W F = bind_spmf \<kappa> (\<lambda>k. bind_spmf (W k) (\<lambda>s. map_spmf (Pair k) (F k s)))"

lemma accept_keyed:
  "accept (keyed \<kappa> W F) D
   = spmf (bind_spmf \<kappa> (\<lambda>k. bind_spmf (W k) (\<lambda>s. bind_spmf (F k s) (\<lambda>t. D (k, t))))) True"
  by (simp add: accept_def keyed_def bind_map_spmf o_def)

theorem sessions_close_keyed:
  fixes P Q :: "'k \<Rightarrow> 's \<Rightarrow> 's spmf" and \<kappa> :: "'k spmf" and W :: "'k \<Rightarrow> 's spmf"
    and D :: "'k \<times> 's \<Rightarrow> bool spmf"
  assumes single: "\<And>i j. i + j < n \<Longrightarrow>
      accept (keyed \<kappa> (\<lambda>k. bind_spmf (W k) (runs (Q k) i)) P)
        (\<lambda>ks. bind_spmf (runs (P (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t)))
      \<le> exp \<epsilon> * accept (keyed \<kappa> (\<lambda>k. bind_spmf (W k) (runs (Q k) i)) Q)
        (\<lambda>ks. bind_spmf (runs (P (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t))) + \<beta>"
    and eps: "0 \<le> \<epsilon>" and beta: "0 \<le> \<beta>"
  shows "accept (keyed \<kappa> W (\<lambda>k. runs (P k) n)) D
         \<le> exp (real n * \<epsilon>) * accept (keyed \<kappa> W (\<lambda>k. runs (Q k) n)) D
           + \<beta> * (\<Sum>i<n. exp (real i * \<epsilon>))"
  using single
proof (induction n arbitrary: W)
  case 0
  show ?case by simp
next
  case (Suc n)
  let ?S = "\<Sum>i<n. exp (real i * \<epsilon>)"
  let ?Dn = "\<lambda>ks. bind_spmf (runs (P (fst ks)) n (snd ks)) (\<lambda>t. D (fst ks, t))"
  let ?W' = "\<lambda>k. bind_spmf (W k) (Q k)"
  have S0: "0 \<le> ?S" by (rule sum_nonneg) simp
  have 1: "accept (keyed \<kappa> W (\<lambda>k. runs (P k) (Suc n))) D = accept (keyed \<kappa> W P) ?Dn"
    by (simp add: accept_keyed)
  have 2: "accept (keyed \<kappa> W P) ?Dn \<le> exp \<epsilon> * accept (keyed \<kappa> W Q) ?Dn + \<beta>"
    using Suc.prems[of 0 n] by simp
  have 3: "accept (keyed \<kappa> W Q) ?Dn = accept (keyed \<kappa> ?W' (\<lambda>k. runs (P k) n)) D"
    by (simp add: accept_keyed)
  have 4: "accept (keyed \<kappa> ?W' (\<lambda>k. runs (P k) n)) D
           \<le> exp (real n * \<epsilon>) * accept (keyed \<kappa> ?W' (\<lambda>k. runs (Q k) n)) D + \<beta> * ?S"
  proof (rule Suc.IH)
    fix i j assume ij: "i + j < n"
    have e: "(\<lambda>k. bind_spmf (bind_spmf (W k) (Q k)) (runs (Q k) i))
             = (\<lambda>k. bind_spmf (W k) (runs (Q k) (Suc i)))"
    proof (rule ext)
      fix k
      have "runs (Q k) (Suc i) = (\<lambda>s. bind_spmf (Q k s) (runs (Q k) i))" by (rule ext) simp
      then show "bind_spmf (bind_spmf (W k) (Q k)) (runs (Q k) i) = bind_spmf (W k) (runs (Q k) (Suc i))"
        by simp
    qed
    show "accept (keyed \<kappa> (\<lambda>k. bind_spmf (?W' k) (runs (Q k) i)) P)
            (\<lambda>ks. bind_spmf (runs (P (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t)))
          \<le> exp \<epsilon> * accept (keyed \<kappa> (\<lambda>k. bind_spmf (?W' k) (runs (Q k) i)) Q)
            (\<lambda>ks. bind_spmf (runs (P (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t))) + \<beta>"
      unfolding e by (rule Suc.prems) (use ij in simp)
  qed
  have 5: "accept (keyed \<kappa> ?W' (\<lambda>k. runs (Q k) n)) D = accept (keyed \<kappa> W (\<lambda>k. runs (Q k) (Suc n))) D"
    by (simp add: accept_keyed)
  have e0: "0 \<le> exp \<epsilon>" by simp
  have "accept (keyed \<kappa> W (\<lambda>k. runs (P k) (Suc n))) D
        \<le> exp \<epsilon> * (exp (real n * \<epsilon>) * accept (keyed \<kappa> W (\<lambda>k. runs (Q k) (Suc n))) D + \<beta> * ?S) + \<beta>"
    using 2 mult_left_mono[OF 4 e0] unfolding 1 3 5 by linarith
  also have "\<dots> = exp (real (Suc n) * \<epsilon>) * accept (keyed \<kappa> W (\<lambda>k. runs (Q k) (Suc n))) D
                   + \<beta> * (1 + exp \<epsilon> * ?S)"
    by (simp add: algebra_simps exp_add)
  finally show ?case unfolding sum_exp_Suc .
qed

section \<open>The protocol with a shared setup key\<close>

context uc_compiler
begin

text \<open>The instance of the locale whose public key carries the whole key and a state.\<close>

definition Enc2 :: "('pk \<times> 'sk) \<times> 's \<Rightarrow> 'w \<Rightarrow> 'r \<Rightarrow> 'cw" where
  "Enc2 p = Enc (fst (fst p))"

definition V2 :: "('pk \<times> 'sk) \<times> 's \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool" where
  "V2 p = V (fst (fst p))"

definition SetupW :: "('pk \<times> 'sk \<Rightarrow> 's spmf) \<Rightarrow> ((('pk \<times> 'sk) \<times> 's) \<times> 'sk) spmf" where
  "SetupW W = bind_spmf Setup (\<lambda>k. map_spmf (\<lambda>s. ((k, s), snd k)) (W k))"

lemma inst: "uc_compiler rel x_of M out sender \<epsilon> (SetupW W) Enc2 Dec"
proof -
  have "trapdoor_ext (SetupW W) Enc2 Dec"
    unfolding trapdoor_ext_def by (auto simp: SetupW_def Enc2_def correct)
  then show ?thesis
    unfolding uc_compiler_def uc_compiler_axioms_def
    using compiler_axioms lossless_sender by simp
qed

lemma inst_td: "trapdoor_ext (SetupW W) Enc2 Dec"
  using inst[of W] unfolding uc_compiler_def by simp

definition A2 :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                  \<Rightarrow> (('pk \<times> 'sk) \<times> 's, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv" where
  "A2 A = (\<lambda>p. fst A (fst (fst p)), snd A)"

definition Z2 :: "('s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv)
                  \<Rightarrow> (('pk \<times> 'sk) \<times> 's, 'a, 'zm, 'zs \<times> (('pk \<times> 'sk) \<times> 's), 'am, ('pk \<times> 'sk) \<times> 's) genv" where
  "Z2 Z = (\<lambda>p a. map_spmf (\<lambda>z. (fst z, (snd z, p))) (fst (Z (snd p)) (fst (fst p)) a),
           \<lambda>z am. map_spmf (Pair (fst (snd z))) (snd (Z (snd (snd z))) (fst z) am))"

text \<open>One real and one simulated session under the key \<open>k\<close>, started in state \<open>s\<close>.\<close>

definition realS :: "'\<theta> \<Rightarrow> ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                     \<Rightarrow> ('s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv) \<Rightarrow> 'pk \<times> 'sk \<Rightarrow> 's \<Rightarrow> 's spmf" where
  "realS \<theta> A Z k s =
     bind_spmf Src (\<lambda>a. bind_spmf (fst (Z s) (fst k) a) (\<lambda>z.
     bind_spmf (fst A (fst k) a (fst z)) (\<lambda>m.
     bind_spmf (if V (fst k) a (fst m) (fst (snd m)) (fst (snd (snd m)))
                then map_spmf Some (sender \<theta> a (fst m)) else return_spmf None) (\<lambda>c.
     bind_spmf (snd A (snd (snd (snd m))) c) (snd (Z s) (snd z))))))"

definition idealS :: "'\<theta> \<Rightarrow> ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv
                      \<Rightarrow> ('s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv) \<Rightarrow> 'pk \<times> 'sk \<Rightarrow> 's \<Rightarrow> 's spmf" where
  "idealS \<theta> A Z k s =
     bind_spmf Src (\<lambda>a. bind_spmf (fst (Z s) (fst k) a) (\<lambda>z.
     bind_spmf (fst A (fst k) a (fst z)) (\<lambda>m.
     bind_spmf (M \<theta> (x_of (wsel (Dec (snd k) (fst (snd m)))))) (\<lambda>y.
       if rel a (fst m) (wsel (Dec (snd k) (fst (snd m))))
       then bind_spmf (sim a (fst m) (wsel (Dec (snd k) (fst (snd m)))) y) (\<lambda>ct.
              if V (fst k) a (fst m) (fst (snd m)) (fst (snd (snd m)))
              then bind_spmf (snd A (snd (snd (snd m))) (Some ct)) (snd (Z s) (snd z))
              else bind_spmf (snd A (snd (snd (snd m))) None) (snd (Z s) (snd z)))
       else bind_spmf (snd A (snd (snd (snd m))) None) (snd (Z s) (snd z))))))"

lemma real_shared:
  "keyed Setup W (realS \<theta> A Z) = uc_compiler.real_uc Src sender (SetupW W) V2 \<theta> (A2 A) (Z2 Z)"
  unfolding uc_compiler.real_uc_def[OF inst] keyed_def
  by (simp add: SetupW_def realS_def A2_def Z2_def V2_def bind_map_spmf map_bind_spmf o_def split_def)

lemma ideal_shared:
  "keyed Setup W (idealS \<theta> A Z)
   = dphe_model.ideal_exec M (uc_compiler.sim_pre Src x_of (SetupW W) Dec V2)
       (uc_compiler.sim_post rel sim) \<theta> (A2 A) (Z2 Z)"
  unfolding dphe_model.ideal_exec_def uc_compiler.sim_pre_def[OF inst] uc_compiler.sim_post_def[OF inst]
    uc_compiler.upre_def[OF inst] uc_compiler.upost_def[OF inst] uc_compiler.absorb_def[OF inst]
    trapdoor_ext.exec_def[OF inst_td] keyed_def
  by (simp add: SetupW_def idealS_def A2_def Z2_def V2_def bind_map_spmf map_bind_spmf o_def split_def
      map_spmf_if cong: if_cong)

text \<open>The slack of the single session after \<open>i\<close> sessions of kind \<open>F\<close>, against the
  distinguisher that runs \<open>j\<close> further sessions of kind \<open>G\<close>.\<close>

definition shared_slack ::
  "'\<theta> \<Rightarrow> ('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv \<Rightarrow> ('s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv)
   \<Rightarrow> ('pk \<times> 'sk \<Rightarrow> 's spmf) \<Rightarrow> (('pk \<times> 'sk) \<times> 's \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "shared_slack \<theta> A Z W D' =
     uc_compiler.uc_slack Src rel out sender sim \<epsilon> (SetupW W) Enc2 Dec V2 (A2 A) (Z2 Z) \<theta> D'"

lemma shared_single:
  "accept (keyed Setup W (realS \<theta> A Z)) D'
   \<le> exp \<epsilon> * accept (keyed Setup W (idealS \<theta> A Z)) D' + shared_slack \<theta> A Z W D'"
  "accept (keyed Setup W (idealS \<theta> A Z)) D'
   \<le> exp \<epsilon> * accept (keyed Setup W (realS \<theta> A Z)) D' + shared_slack \<theta> A Z W D'"
  unfolding real_shared ideal_shared shared_slack_def
  using uc_compiler.uc_close[OF inst[of W], where Src = Src and sim = sim and V = V2 and A = "A2 A" and Z = "Z2 Z" and \<theta> = \<theta>]
  by (simp_all add: cdp_close_def)

theorem uc_sessions_shared:
  fixes A :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv"
    and Z :: "'s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv"
    and D :: "('pk \<times> 'sk) \<times> 's \<Rightarrow> bool spmf"
  assumes bnd: "\<And>i j. i + j < n \<Longrightarrow>
      shared_slack \<theta> A Z (\<lambda>k. runs (idealS \<theta> A Z k) i s0)
        (\<lambda>ks. bind_spmf (runs (realS \<theta> A Z (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t))) \<le> \<beta>"
    and beta: "0 \<le> \<beta>"
  shows "accept (keyed Setup (\<lambda>_. return_spmf s0) (\<lambda>k. runs (realS \<theta> A Z k) n)) D
         \<le> exp (real n * \<epsilon>) * accept (keyed Setup (\<lambda>_. return_spmf s0) (\<lambda>k. runs (idealS \<theta> A Z k) n)) D
           + \<beta> * (\<Sum>i<n. exp (real i * \<epsilon>))"
proof (rule sessions_close_keyed[OF _ eps beta])
  fix i j assume ij: "i + j < n"
  let ?D = "\<lambda>ks. bind_spmf (runs (realS \<theta> A Z (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t))"
  show "accept (keyed Setup (\<lambda>k. bind_spmf (return_spmf s0) (runs (idealS \<theta> A Z k) i)) (realS \<theta> A Z)) ?D
        \<le> exp \<epsilon> * accept (keyed Setup (\<lambda>k. bind_spmf (return_spmf s0) (runs (idealS \<theta> A Z k) i)) (idealS \<theta> A Z)) ?D + \<beta>"
    using shared_single(1)[of "\<lambda>k. runs (idealS \<theta> A Z k) i s0" \<theta> A Z ?D] bnd[OF ij] by simp
qed

theorem uc_sessions_shared':
  fixes A :: "('pk, 'a, 'zm, 'st, 'cw, 'pf, 'as, 'ct, 'am) uadv"
    and Z :: "'s \<Rightarrow> ('pk, 'a, 'zm, 'zs, 'am, 's) genv"
    and D :: "('pk \<times> 'sk) \<times> 's \<Rightarrow> bool spmf"
  assumes bnd: "\<And>i j. i + j < n \<Longrightarrow>
      shared_slack \<theta> A Z (\<lambda>k. runs (realS \<theta> A Z k) i s0)
        (\<lambda>ks. bind_spmf (runs (idealS \<theta> A Z (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t))) \<le> \<beta>"
    and beta: "0 \<le> \<beta>"
  shows "accept (keyed Setup (\<lambda>_. return_spmf s0) (\<lambda>k. runs (idealS \<theta> A Z k) n)) D
         \<le> exp (real n * \<epsilon>) * accept (keyed Setup (\<lambda>_. return_spmf s0) (\<lambda>k. runs (realS \<theta> A Z k) n)) D
           + \<beta> * (\<Sum>i<n. exp (real i * \<epsilon>))"
proof (rule sessions_close_keyed[OF _ eps beta])
  fix i j assume ij: "i + j < n"
  let ?D = "\<lambda>ks. bind_spmf (runs (idealS \<theta> A Z (fst ks)) j (snd ks)) (\<lambda>t. D (fst ks, t))"
  show "accept (keyed Setup (\<lambda>k. bind_spmf (return_spmf s0) (runs (realS \<theta> A Z k) i)) (idealS \<theta> A Z)) ?D
        \<le> exp \<epsilon> * accept (keyed Setup (\<lambda>k. bind_spmf (return_spmf s0) (runs (realS \<theta> A Z k) i)) (realS \<theta> A Z)) ?D + \<beta>"
    using shared_single(2)[of "\<lambda>k. runs (realS \<theta> A Z k) i s0" \<theta> A Z ?D] bnd[OF ij] by simp
qed

end

end
