(*  Title:      Flooding_BC.thy
    Noise flooding analysed with the Bhattacharyya coefficient instead of statistical distance.
    If every admissible decryption error e satisfies BC(e + noise, noise) >= beta, then the
    flooded and simulated IND-CPA-D games differ by at most 2 sqrt(1 - beta^(2q)) for q
    queries. For discrete Gaussian noise of width s and errors |e| <= B this is at most
    2 sqrt(2 pi q B^2 / s^2): the loss grows with sqrt q instead of q.
*)

theory Flooding_BC
  imports Hybrid_CPA FHE_Base.Bhattacharyya
begin

context noise_flooding
begin

lemma D_flood_guard_bc:
  assumes bc_smudge: "\<And>e. small e \<Longrightarrow> ennreal \<beta> \<le> bc (map_spmf (\<lambda>u. e + u) noise) noise"
    and \<beta>1: "\<beta> \<le> 1"
  shows "ennreal \<beta> \<le> bc (D_flood sk ct m) (D_guard sk ct m)"
proof (cases "small (dec sk ct - m)")
  case True
  have "D_flood sk ct m = map_spmf (\<lambda>v. m + v) (map_spmf (\<lambda>u. (dec sk ct - m) + u) noise)"
    by (simp add: D_flood_def spmf.map_comp o_def algebra_simps)
  moreover have "D_guard sk ct m = map_spmf (\<lambda>v. m + v) noise"
    using True by (simp add: D_guard_def)
  ultimately show ?thesis
    using bc_smudge[OF True] by (auto intro: order_trans[OF _ bc_map_spmf_mono])
next
  case False
  then show ?thesis using \<beta>1 by (simp add: D_flood_def D_guard_def bc_refl)
qed

lemma oracle_flood_guard_bc:
  assumes bc_smudge: "\<And>e. small e \<Longrightarrow> ennreal \<beta> \<le> bc (map_spmf (\<lambda>u. e + u) noise) noise"
    and \<beta>1: "\<beta> \<le> 1"
  shows "ennreal \<beta> \<le> bc (cpadD_oracle eval_ok D_flood s x) (cpadD_oracle eval_ok D_guard s x)"
proof (cases s)
  case (fields pk sk b L)
  have one: "ennreal \<beta> \<le> 1" using \<beta>1 by simp
  show ?thesis
    using fields one D_flood_guard_bc[OF bc_smudge \<beta>1]
    by (cases x) (auto simp add: bc_refl intro: order_trans[OF _ bc_map_spmf_mono])
qed

theorem flood_to_guard_bc:
  assumes bc_smudge: "\<And>e. small e \<Longrightarrow> ennreal \<beta> \<le> bc (map_spmf (\<lambda>u. e + u) noise) noise"
    and \<beta>: "0 \<le> \<beta>" "\<beta> \<le> 1"
    and bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - spmf (cpadD_game eval_ok D_guard \<A>) True\<bar>
         \<le> 2 * sqrt (1 - \<beta> ^ (2 * q))"
proof -
  have "sd_close (2 * sqrt (1 - (\<beta> ^ q)\<^sup>2)) (cpadD_game eval_ok D_flood \<A>) (cpadD_game eval_ok D_guard \<A>)"
  proof (rule cpadD_game_sd_close)
    fix pk sk b
    have "ennreal (\<beta> ^ q) \<le> bc (exec_gpv (cpadD_oracle eval_ok D_flood) (\<A> pk) (pk, sk, b, []))
                                (exec_gpv (cpadD_oracle eval_ok D_guard) (\<A> pk) (pk, sk, b, []))"
      by (rule exec_gpv_bc[where I = UNIV, OF oracle_flood_guard_bc[OF bc_smudge \<beta>(2)] _ \<beta> bound])
         simp_all
    then show "sd_close (2 * sqrt (1 - (\<beta> ^ q)\<^sup>2))
                 (exec_gpv (cpadD_oracle eval_ok D_flood) (\<A> pk) (pk, sk, b, []))
                 (exec_gpv (cpadD_oracle eval_ok D_guard) (\<A> pk) (pk, sk, b, []))"
      by (rule sd_close_bc) (simp add: \<beta>)
  next
    have "(\<beta> ^ q)\<^sup>2 \<le> 1" using \<beta> by (simp add: power_le_one)
    then show "0 \<le> 2 * sqrt (1 - (\<beta> ^ q)\<^sup>2)" by simp
  qed
  then have "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - spmf (cpadD_game eval_ok D_guard \<A>) True\<bar>
             \<le> 2 * sqrt (1 - (\<beta> ^ q)\<^sup>2)" by (rule sd_close_spmf)
  moreover have "(\<beta> ^ q)\<^sup>2 = \<beta> ^ (2 * q)" by (simp add: power_mult[symmetric] mult.commute)
  ultimately show ?thesis by simp
qed

theorem flood_to_sim_bc:
  assumes bc_smudge: "\<And>e. small e \<Longrightarrow> ennreal \<beta> \<le> bc (map_spmf (\<lambda>u. e + u) noise) noise"
    and \<beta>: "0 \<le> \<beta>" "\<beta> \<le> 1"
    and bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - spmf (cpadD_game eval_ok D_sim \<A>) True\<bar>
         \<le> 2 * sqrt (1 - \<beta> ^ (2 * q))"
  using flood_to_guard_bc[OF bc_smudge \<beta> bound] guard_to_sim[OF bound] by simp

theorem flooded_cpad_from_sc_cpa_bc:
  assumes bc_smudge: "\<And>e. small e \<Longrightarrow> ennreal \<beta> \<le> bc (map_spmf (\<lambda>u. e + u) noise) noise"
    and \<beta>: "0 \<le> \<beta>" "\<beta> \<le> 1"
    and bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)" and q: "0 < q"
    and lossless: "lossless_spmf (lr_run (reduction \<A>) False)"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - 1/2\<bar>
         \<le> real q / 2 * sc_dist_adv (red_hyb q (reduction \<A>)) + 2 * sqrt (1 - \<beta> ^ (2 * q))"
proof -
  let ?a = "spmf (cpadD_game eval_ok D_flood \<A>) True" and ?c = "spmf (cpadD_game eval_ok D_sim \<A>) True"
  have d: "\<bar>?a - ?c\<bar> \<le> 2 * sqrt (1 - \<beta> ^ (2 * q))" by (rule flood_to_sim_bc[OF bc_smudge \<beta> bound])
  have "\<bar>?a - 1/2\<bar> \<le> \<bar>?c - 1/2\<bar> + \<bar>?a - ?c\<bar>" by linarith
  also have "\<bar>?c - 1/2\<bar> = mc_cpa_advantage (reduction \<A>)"
    by (simp add: mc_cpa_advantage_def sim_game_eq_mc_cpa)
  also have "mc_cpa_advantage (reduction \<A>) = mc_dist_adv (reduction \<A>) / 2"
    by (rule mc_cpa_advantage_conv_dist[OF lossless])
  also have "mc_dist_adv (reduction \<A>) = real q * sc_dist_adv (red_hyb q (reduction \<A>))"
    by (rule mc_to_sc_cpa[OF reduction_bounded[OF bound] q])
  finally show ?thesis using d by simp
qed

end

text \<open>For Gaussian noise the per-query coefficient is \<open>exp (-\<pi> B\<^sup>2 / s\<^sup>2)\<close>, and the total loss
  \<open>2 sqrt (1 - exp (-2 \<pi> q B\<^sup>2 / s\<^sup>2))\<close> is at most \<open>2 sqrt (2 \<pi> q B\<^sup>2 / s\<^sup>2)\<close>.\<close>

lemma gauss_bc_power:
  "(exp (- pi * B\<^sup>2 / s\<^sup>2)) ^ (2 * q) = exp (- (2 * pi * real q * B\<^sup>2 / s\<^sup>2))"
  by (simp add: exp_of_nat_mult[symmetric] field_simps)

lemma gauss_bc_loss:
  assumes "0 < s"
  shows "2 * sqrt (1 - (exp (- pi * B\<^sup>2 / s\<^sup>2)) ^ (2 * q)) \<le> 2 * sqrt (2 * pi * real q * B\<^sup>2 / s\<^sup>2)"
  unfolding gauss_bc_power by (simp add: one_minus_exp_neg_le)

end
