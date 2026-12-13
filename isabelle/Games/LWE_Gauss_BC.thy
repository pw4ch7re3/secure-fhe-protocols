(*  Title:      LWE_Gauss_BC.thy
    The Gaussian-flooded Lindner-Peikert scheme with the Bhattacharyya-coefficient analysis:
    the flooding loss for k queries is 2 sqrt(2 pi k (T E0)^2 / sigma^2), which grows with
    sqrt k instead of k (compare lp_gauss_flooded_cpad in LWE_Gauss).
*)

theory LWE_Gauss_BC
  imports LWE_Gauss Flooding_BC
begin

context lp_gauss
begin

abbreviation (input) gB :: int where
  "gB \<equiv> T * (int mdim * Br * Be + B2 + int n * B1 * Bs)"

lemma gauss_bc_smudge:
  "lwe_small e \<Longrightarrow> ennreal (exp (- pi * (real_of_int gB)\<^sup>2 / \<sigma>\<^sup>2))
     \<le> bc (map_spmf (\<lambda>u. e + u) (discrete_gaussian \<sigma>)) (discrete_gaussian \<sigma>)"
  unfolding lwe_small_def by (rule gaussian_bc_bounded[OF sigma_pos])

lemma gauss_beta_le_1: "exp (- pi * (real_of_int gB)\<^sup>2 / \<sigma>\<^sup>2) \<le> 1"
  by simp

theorem lp_gauss_flooded_cpad_sqrt:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)" and k: "0 < k"
    and lossless: "lossless_spmf (nf.lr_run (ng.reduction \<A>) False)"
  defines "\<B> \<equiv> nf.red_hyb k (ng.reduction \<A>)"
  shows "\<bar>spmf (nf.cpadD_game lwe_eval_ok ng.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
           + 2 * sqrt (2 * pi * real k * (real_of_int gB)\<^sup>2 / \<sigma>\<^sup>2)"
proof -
  let ?\<beta> = "exp (- pi * (real_of_int gB)\<^sup>2 / \<sigma>\<^sup>2)"
  have "\<bar>spmf (nf.cpadD_game lwe_eval_ok ng.D_flood \<A>) True - 1/2\<bar>
        \<le> real k / 2 * nf.sc_dist_adv \<B> + 2 * sqrt (1 - ?\<beta> ^ (2 * k))"
    unfolding \<B>_def
    by (rule ng.flooded_cpad_from_sc_cpa_bc[OF gauss_bc_smudge _ gauss_beta_le_1 bound k lossless]) (assumption, rule exp_ge_zero)
  also have "\<dots> \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
               + 2 * sqrt (2 * pi * real k * (real_of_int gB)\<^sup>2 / \<sigma>\<^sup>2)"
    by (intro add_mono mult_left_mono lp_sc_cpa gauss_bc_loss sigma_pos) simp
  finally show ?thesis .
qed

end

end
