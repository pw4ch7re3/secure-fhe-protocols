(*  Title:      CPAD_Reduction.thy
    The key-free IND-CPA-D game of Noise_Flooding is exactly a multi-challenge IND-CPA
    game played by a reduction that simulates evaluation and (simulated) decryption
    from public data.  Together with flood_to_sim this gives
      Adv^{IND-CPA-D, flooded}(A) <= Adv^{mc-IND-CPA}(R(A)) + q * delta.
*)

theory CPAD_Reduction
  imports Noise_Flooding
begin

section \<open>Multi-challenge IND-CPA\<close>

context fhe
begin

fun lr_oracle :: "('pk \<times> bool) \<Rightarrow> ('m \<times> 'm) \<Rightarrow> ('ct \<times> ('pk \<times> bool)) spmf" where
  "lr_oracle (pk, b) (m0, m1) = do {
     _ :: unit \<leftarrow> assert_spmf (valid_plain m0 \<and> valid_plain m1);
     ct \<leftarrow> enc pk (if b then m0 else m1);
     return_spmf (ct, (pk, b)) }"

definition mc_cpa_game :: "('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> bool spmf" where
  "mc_cpa_game \<A> = do {
     (pk, sk) \<leftarrow> key_gen;
     b \<leftarrow> coin_spmf;
     (b', _) \<leftarrow> exec_gpv lr_oracle (\<A> pk) (pk, b);
     return_spmf (b = b') }"

definition mc_cpa_advantage :: "('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> real" where
  "mc_cpa_advantage \<A> = \<bar>spmf (mc_cpa_game \<A>) True - 1/2\<bar>"

end

section \<open>The reduction\<close>

context noise_flooding
begin

text \<open>The reduction keeps its own record list; encryption queries go to the
  left-or-right oracle, evaluation uses the public key, and decryption returns the ideal
  value plus fresh noise.\<close>

fun sim_callee :: "('pk \<times> ('ct \<times> 'm \<times> 'm) list) \<Rightarrow> ('m, 'c) cpad_query
     \<Rightarrow> (('m, 'ct) cpad_answer \<times> ('pk \<times> ('ct \<times> 'm \<times> 'm) list), 'm \<times> 'm, 'ct) gpv" where
  "sim_callee (pk, L) (Q_Enc m0 m1) = Pause (m0, m1) (\<lambda>ct. Done (A_Ct ct, (pk, L @ [(ct, m0, m1)])))"
| "sim_callee (pk, L) (Q_Eval c is) =
     (if (\<forall>i\<in>set is. i < length L) \<and> valid_circ c (length is) \<and> eval_ok pk c (map (\<lambda>i. fst (L ! i)) is)
      then lift_spmf (map_spmf (\<lambda>ct. (A_Ct ct, (pk, L @ [(ct, ev c (map (\<lambda>i. fst (snd (L ! i))) is),
                                                         ev c (map (\<lambda>i. snd (snd (L ! i))) is))])))
                         (eval pk c (map (\<lambda>i. fst (L ! i)) is)))
      else Done (A_Bot, (pk, L)))"
| "sim_callee (pk, L) (Q_Dec i) =
     (if i < length L \<and> fst (snd (L ! i)) = snd (snd (L ! i))
      then lift_spmf (map_spmf (\<lambda>u. (A_Plain (fst (snd (L ! i)) + u), (pk, L))) noise)
      else Done (A_Bot, (pk, L)))"

definition reduction :: "('pk, 'm, 'c, 'ct) cpad_adversary \<Rightarrow> 'pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv" where
  "reduction \<A> pk = map_gpv fst id (inline sim_callee (\<A> pk) (pk, []))"

fun proj :: "('pk, 'sk, 'ct, 'm) cpad_state \<Rightarrow> ('pk \<times> ('ct \<times> 'm \<times> 'm) list) \<times> ('pk \<times> bool)" where
  "proj (pk, sk, b, L) = ((pk, L), (pk, b))"

abbreviation comb_oracle where
  "comb_oracle \<equiv> (\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv lr_oracle (sim_callee s' y) s))"

lemma comb_oracle_eq:
  "comb_oracle (proj s) q = map_spmf (\<lambda>(a, s). (a, proj s)) (cpadD_oracle eval_ok D_sim s q)"
proof -
  obtain pk sk b L where s: "s = (pk, sk, b, L)" by (cases s)
  show ?thesis
    by (cases q) (simp_all add: s D_sim_def map_spmf_conv_bind_spmf bind_spmf_assoc)
qed

lemma rel_comb:
  "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = proj s2') (comb_oracle (proj s) q) (cpadD_oracle eval_ok D_sim s q)"
proof -
  have "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = proj s2')
          (map_spmf (\<lambda>(a, s). (a, proj s)) (cpadD_oracle eval_ok D_sim s q)) (cpadD_oracle eval_ok D_sim s q)"
    by (simp add: spmf_rel_map split_def rel_spmf_reflI)
  then show ?thesis by (simp only: comb_oracle_eq)
qed

lemma run_reduction:
  "run_gpv lr_oracle (reduction \<A> pk) (pk, b) = run_gpv (cpadD_oracle eval_ok D_sim) (\<A> pk) (pk, sk, b, [])"
proof -
  have "run_gpv lr_oracle (reduction \<A> pk) (pk, b) = run_gpv comb_oracle (\<A> pk) ((pk, []), (pk, b))"
    by (simp add: reduction_def exec_gpv_map_gpv_id exec_gpv_inline spmf.map_comp o_def split_def)
  also have "\<dots> = run_gpv (cpadD_oracle eval_ok D_sim) (\<A> pk) (pk, sk, b, [])"
  proof (rule run_gpv_oracle_bisim[where X = "\<lambda>s1 s2. s1 = proj s2"])
    fix s1 s2 x
    assume s1: "s1 = proj s2"
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = proj s2') (comb_oracle s1 x) (cpadD_oracle eval_ok D_sim s2 x)"
      unfolding s1 by (rule rel_comb)
  qed simp
  finally show ?thesis .
qed

theorem sim_game_eq_mc_cpa: "cpadD_game eval_ok D_sim \<A> = mc_cpa_game (reduction \<A>)"
proof -
  have eq: "do { (b', _) \<leftarrow> exec_gpv Orc gpv s; return_spmf (b = b') } = map_spmf ((=) b) (run_gpv Orc gpv s)"
    for Orc :: "'s \<Rightarrow> 'x \<Rightarrow> ('y \<times> 's) spmf" and gpv and s and b
    by (simp add: map_spmf_conv_bind_spmf split_def)
  show ?thesis
    unfolding cpadD_game_def mc_cpa_game_def
    apply (rule bind_spmf_cong[OF refl])
    apply clarsimp
    apply (rule bind_spmf_cong[OF refl])
    apply (simp only: eq run_reduction[symmetric])
    done
qed

subsection \<open>IND-CPA implies IND-CPA-D for noise-flooded decryption\<close>

theorem flooded_cpad_security:
  assumes "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - 1/2\<bar> \<le> mc_cpa_advantage (reduction \<A>) + real q * \<delta>"
proof -
  let ?a = "spmf (cpadD_game eval_ok D_flood \<A>) True" and ?c = "spmf (cpadD_game eval_ok D_sim \<A>) True"
  have d: "\<bar>?a - ?c\<bar> \<le> real q * \<delta>" by (rule flood_to_sim[of \<A> q, OF assms])
  have "\<bar>?a - 1/2\<bar> = \<bar>(?c - 1/2) + (?a - ?c)\<bar>" by simp
  also have "\<dots> \<le> \<bar>?c - 1/2\<bar> + \<bar>?a - ?c\<bar>" by (rule abs_triangle_ineq)
  also have "\<dots> \<le> \<bar>?c - 1/2\<bar> + real q * \<delta>" using d by simp
  finally show ?thesis by (simp add: mc_cpa_advantage_def sim_game_eq_mc_cpa)
qed

end

end
