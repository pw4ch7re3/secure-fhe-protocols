(*  Title:      UC_Receiver.thy
    Receiver's privacy of the protocol of UC_Style.

    In UC_Style the receiver sends its statement, an encryption cw of its witness
    under the setup key, and a proof.  The witness contains the receiver's secret
    key and input, so the sender's view must hide it.  The view for input x is
    moved to the view for input x' in five steps, each of which is the game of one
    assumption run on an explicit adversary:
      zero knowledge of the proof (simulated with the trapdoor td of the setup),
      IND-CPA of Enc for an adversary that knows td (the two parts of the setup
        are independent in an instantiation),
      hiding of the statement (the receiver's privacy of the protocol without proof;
        for CKKS: RLWE for the key and the ciphertexts).
    The public key of the real setup is the first component of SetupZ.
*)

theory UC_Receiver
  imports FHE_DPHE.DPHE_Definition
begin

locale uc_receiver =
  fixes SetupZ :: "('pk \<times> 'td) spmf"
    and Src :: "'a spmf"
    and Gen :: "'x \<Rightarrow> 'a \<Rightarrow> ('st \<times> 'w) spmf"
    and Rnd :: "'r spmf"
    and Enc :: "'pk \<Rightarrow> 'w \<Rightarrow> 'r \<Rightarrow> 'cw"
    and Prove :: "'pk \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> 'r \<Rightarrow> 'pf spmf"
    and SimP :: "'td \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'cw \<Rightarrow> 'pf spmf"
    and w0 :: 'w
begin

text \<open>The sender's view of the receiver's message, and the two hybrids.\<close>

definition view :: "'x \<Rightarrow> ('pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf) spmf" where
  "view x = bind_spmf SetupZ (\<lambda>k. bind_spmf Src (\<lambda>a. bind_spmf (Gen x a) (\<lambda>sw.
     bind_spmf Rnd (\<lambda>r. bind_spmf (Prove (fst k) a (fst sw) (snd sw) r) (\<lambda>pf.
       return_spmf (fst k, a, fst sw, Enc (fst k) (snd sw) r, pf))))))"

definition h1 :: "'x \<Rightarrow> ('pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf) spmf" where
  "h1 x = bind_spmf SetupZ (\<lambda>k. bind_spmf Src (\<lambda>a. bind_spmf (Gen x a) (\<lambda>sw.
     bind_spmf Rnd (\<lambda>r. bind_spmf (SimP (snd k) a (fst sw) (Enc (fst k) (snd sw) r)) (\<lambda>pf.
       return_spmf (fst k, a, fst sw, Enc (fst k) (snd sw) r, pf))))))"

definition h2 :: "'x \<Rightarrow> ('pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf) spmf" where
  "h2 x = bind_spmf SetupZ (\<lambda>k. bind_spmf Src (\<lambda>a. bind_spmf (Gen x a) (\<lambda>sw.
     bind_spmf Rnd (\<lambda>r. bind_spmf (SimP (snd k) a (fst sw) (Enc (fst k) w0 r)) (\<lambda>pf.
       return_spmf (fst k, a, fst sw, Enc (fst k) w0 r, pf))))))"

text \<open>Zero knowledge: the adversary chooses statement and witness after seeing the
  setup and the public value; it does not get the trapdoor.\<close>

definition zk_game :: "bool \<Rightarrow> ('pk \<Rightarrow> 'a \<Rightarrow> (('st \<times> 'w) \<times> '\<sigma>) spmf) \<times> ('\<sigma> \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "zk_game rl A = bind_spmf SetupZ (\<lambda>k. bind_spmf Src (\<lambda>a. bind_spmf (fst A (fst k) a) (\<lambda>q.
     bind_spmf Rnd (\<lambda>r.
       bind_spmf (if rl then Prove (fst k) a (fst (fst q)) (snd (fst q)) r
                  else SimP (snd k) a (fst (fst q)) (Enc (fst k) (snd (fst q)) r))
         (snd A (snd q) (Enc (fst k) (snd (fst q)) r))))))"

definition zk_adv :: "('pk \<Rightarrow> 'a \<Rightarrow> (('st \<times> 'w) \<times> '\<sigma>) spmf) \<times> ('\<sigma> \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "zk_adv A = \<bar>spmf (zk_game True A) True - spmf (zk_game False A) True\<bar>"

text \<open>IND-CPA of \<open>Enc\<close> (chosen message against the fixed message \<open>w0\<close>) for an
  adversary that also gets the trapdoor.\<close>

definition cpa_game :: "bool \<Rightarrow> ('pk \<Rightarrow> 'td \<Rightarrow> ('w \<times> '\<sigma>) spmf) \<times> ('\<sigma> \<Rightarrow> 'cw \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "cpa_game rl A = bind_spmf SetupZ (\<lambda>k. bind_spmf (fst A (fst k) (snd k)) (\<lambda>q.
     bind_spmf Rnd (\<lambda>r. snd A (snd q) (Enc (fst k) (if rl then fst q else w0) r))))"

definition cpa_adv :: "('pk \<Rightarrow> 'td \<Rightarrow> ('w \<times> '\<sigma>) spmf) \<times> ('\<sigma> \<Rightarrow> 'cw \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "cpa_adv A = \<bar>spmf (cpa_game True A) True - spmf (cpa_game False A) True\<bar>"

text \<open>Hiding of the statement: the receiver's privacy of the protocol without proof.\<close>

definition hide_game :: "'x \<Rightarrow> ('a \<Rightarrow> 'st \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "hide_game x A = bind_spmf Src (\<lambda>a. bind_spmf (Gen x a) (\<lambda>sw. A a (fst sw)))"

definition hide_adv :: "'x \<Rightarrow> 'x \<Rightarrow> ('a \<Rightarrow> 'st \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "hide_adv x x' A = \<bar>spmf (hide_game x A) True - spmf (hide_game x' A) True\<bar>"

text \<open>The three reductions.\<close>

definition zkA :: "'x \<Rightarrow> ('pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf \<Rightarrow> bool spmf)
     \<Rightarrow> ('pk \<Rightarrow> 'a \<Rightarrow> (('st \<times> 'w) \<times> ('pk \<times> 'a \<times> 'st)) spmf) \<times> ('pk \<times> 'a \<times> 'st \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool spmf)" where
  "zkA x D = ((\<lambda>pk a. map_spmf (\<lambda>sw. (sw, (pk, a, fst sw))) (Gen x a)),
              (\<lambda>s cw pf. D (fst s, fst (snd s), snd (snd s), cw, pf)))"

definition cpaA :: "'x \<Rightarrow> ('pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf \<Rightarrow> bool spmf)
     \<Rightarrow> ('pk \<Rightarrow> 'td \<Rightarrow> ('w \<times> ('pk \<times> 'td \<times> 'a \<times> 'st)) spmf) \<times> ('pk \<times> 'td \<times> 'a \<times> 'st \<Rightarrow> 'cw \<Rightarrow> bool spmf)" where
  "cpaA x D = ((\<lambda>pk td. bind_spmf Src (\<lambda>a. map_spmf (\<lambda>sw. (snd sw, (pk, td, a, fst sw))) (Gen x a))),
               (\<lambda>s cw. bind_spmf (SimP (fst (snd s)) (fst (snd (snd s))) (snd (snd (snd s))) cw)
                   (\<lambda>pf. D (fst s, fst (snd (snd s)), snd (snd (snd s)), cw, pf))))"

definition hideA :: "('pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf \<Rightarrow> bool spmf) \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> bool spmf" where
  "hideA D a st = bind_spmf SetupZ (\<lambda>k. bind_spmf Rnd (\<lambda>r.
     bind_spmf (SimP (snd k) a st (Enc (fst k) w0 r)) (\<lambda>pf. D (fst k, a, st, Enc (fst k) w0 r, pf))))"

lemma view_zk: "accept (view x) D = spmf (zk_game True (zkA x D)) True"
  by (simp add: accept_def view_def zk_game_def zkA_def bind_map_spmf o_def)

lemma h1_zk: "accept (h1 x) D = spmf (zk_game False (zkA x D)) True"
  by (simp add: accept_def h1_def zk_game_def zkA_def bind_map_spmf o_def)

lemma h1_cpa: "accept (h1 x) D = spmf (cpa_game True (cpaA x D)) True"
  by (simp add: accept_def h1_def cpa_game_def cpaA_def bind_map_spmf o_def)

lemma h2_cpa: "accept (h2 x) D = spmf (cpa_game False (cpaA x D)) True"
  by (simp add: accept_def h2_def cpa_game_def cpaA_def bind_map_spmf o_def)

lemma h2_hide: "accept (h2 x) D = spmf (hide_game x (hideA D)) True"
proof -
  let ?g = "\<lambda>k a sw. bind_spmf Rnd (\<lambda>r.
     bind_spmf (SimP (snd k) a (fst sw) (Enc (fst k) w0 r)) (\<lambda>pf. D (fst k, a, fst sw, Enc (fst k) w0 r, pf)))"
  have "bind_spmf (h2 x) D = bind_spmf SetupZ (\<lambda>k. bind_spmf Src (\<lambda>a. bind_spmf (Gen x a) (?g k a)))"
    by (simp add: h2_def)
  also have "\<dots> = bind_spmf Src (\<lambda>a. bind_spmf SetupZ (\<lambda>k. bind_spmf (Gen x a) (?g k a)))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf Src (\<lambda>a. bind_spmf (Gen x a) (\<lambda>sw. bind_spmf SetupZ (\<lambda>k. ?g k a sw)))"
    by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  also have "\<dots> = hide_game x (hideA D)"
    by (simp add: hide_game_def hideA_def)
  finally show ?thesis by (simp add: accept_def)
qed

definition recv_slack :: "'x \<Rightarrow> 'x \<Rightarrow> ('pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "recv_slack x x' D = zk_adv (zkA x D) + cpa_adv (cpaA x D) + hide_adv x x' (hideA D)
                       + cpa_adv (cpaA x' D) + zk_adv (zkA x' D)"

lemma view_close: "\<bar>accept (view x) D - accept (view x') D\<bar> \<le> recv_slack x x' D"
proof -
  have 1: "\<bar>accept (view x) D - accept (h1 x) D\<bar> = zk_adv (zkA x D)" for x
    by (simp add: view_zk h1_zk zk_adv_def)
  have 2: "\<bar>accept (h1 x) D - accept (h2 x) D\<bar> = cpa_adv (cpaA x D)" for x
    by (simp add: h1_cpa h2_cpa cpa_adv_def)
  have 3: "\<bar>accept (h2 x) D - accept (h2 x') D\<bar> = hide_adv x x' (hideA D)"
    by (simp add: h2_hide hide_adv_def)
  show ?thesis unfolding recv_slack_def using 1[of x] 2[of x] 3 1[of x'] 2[of x'] by linarith
qed

text \<open>Receiver's privacy in the sense of Definition 11.\<close>

theorem uc_receiver_private:
  "dphe_model.receiver_private (\<lambda>x (_ :: '\<theta>). view x) (\<lambda>x x' _. recv_slack x x')"
  unfolding dphe_model.receiver_private_def cdp_close_def
proof (intro allI)
  fix x x' :: 'x and D :: "'pk \<times> 'a \<times> 'st \<times> 'cw \<times> 'pf \<Rightarrow> bool spmf"
  show "accept (view x) D \<le> exp 0 * accept (view x') D + recv_slack x x' D"
    using view_close[of x D x'] by simp
qed

end

text \<open>Completeness: if honest proofs verify, the honest receiver's run with the proof
  check is the run without it (the sender never aborts), so usefulness of the
  protocol without proofs carries over unchanged.\<close>

lemma (in uc_receiver) honest_no_abort:
  fixes V :: "'pk \<Rightarrow> 'a \<Rightarrow> 'st \<Rightarrow> 'cw \<Rightarrow> 'pf \<Rightarrow> bool"
  assumes complete: "\<And>pf. pf \<in> set_spmf (Prove pk a st w r) \<Longrightarrow> V pk a st (Enc pk w r) pf"
    and ll: "lossless_spmf (Prove pk a st w r)"
  shows "bind_spmf (Prove pk a st w r) (\<lambda>pf. if V pk a st (Enc pk w r) pf then X else Y) = X"
proof -
  have "bind_spmf (Prove pk a st w r) (\<lambda>pf. if V pk a st (Enc pk w r) pf then X else Y)
        = bind_spmf (Prove pk a st w r) (\<lambda>_. X)"
    by (rule bind_spmf_cong[OF refl]) (simp add: complete)
  then show ?thesis using ll by (simp add: bind_spmf_const lossless_weight_spmfD)
qed

end
