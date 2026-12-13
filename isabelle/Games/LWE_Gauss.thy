(* Title:      LWE_Gauss.thy
   Author:     secure-fhe-protocols contributors

   The Lindner-Peikert-style scheme with discrete Gaussian flooding D_{Z,sigma} of the
   decryption output instead of uniform flooding: end-to-end IND-CPA-D bound in terms of
   decision-LWE advantages and sqrt(exp(2 pi (T E0)^2 / sigma^2) - 1) per query.
*)

theory LWE_Gauss
  imports LWE_LP FHE_Base.Gaussian_Smudging
begin

locale lp_gauss = lp_scheme +
  fixes \<sigma> :: real
  assumes sigma_pos: "0 < \<sigma>"
begin

definition gauss_delta :: real where
  "gauss_delta = sqrt (exp (2 * pi * (real_of_int (T * (int mdim * Br * Be + B2 + int n * B1 * Bs)))\<^sup>2 / \<sigma>\<^sup>2) - 1)"

lemma gauss_delta_nonneg: "0 \<le> gauss_delta"
  by (simp add: gauss_delta_def)

lemma gauss_smudge:
  "lwe_small e \<Longrightarrow> sd_close gauss_delta (map_spmf (\<lambda>u. e + u) (discrete_gaussian \<sigma>)) (discrete_gaussian \<sigma>)"
  unfolding gauss_delta_def lwe_small_def by (rule gaussian_smudging_bounded[OF sigma_pos])

sublocale ng: noise_flooding lp_key_gen lp_enc lwe_dec lwe_eval lwe_ev lwe_valid_plain
  lwe_valid_circ lwe_eval_ok "discrete_gaussian \<sigma>" lwe_small gauss_delta lwe_good
  by unfold_locales (auto intro: gauss_smudge gauss_delta_nonneg lp_good_enc good_eval good_small)

text \<open>The IND-CPA-D game with Gaussian-flooded decryption: for an adversary with at most
  \<open>k\<close> queries, the advantage is at most \<open>k/2\<close> times four decision-LWE advantages plus
  \<open>k \<cdot> sqrt(exp(2\<pi> (T E0)\<^sup>2 / \<sigma>\<^sup>2) - 1)\<close>.\<close>

theorem lp_gauss_flooded_cpad:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)" and k: "0 < k"
    and lossless: "lossless_spmf (nf.lr_run (ng.reduction \<A>) False)"
  defines "\<B> \<equiv> nf.red_hyb k (ng.reduction \<A>)"
  shows "\<bar>spmf (nf.cpadD_game lwe_eval_ok ng.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
           + real k * gauss_delta"
proof -
  have "\<bar>spmf (nf.cpadD_game lwe_eval_ok ng.D_flood \<A>) True - 1/2\<bar>
        \<le> real k / 2 * nf.sc_dist_adv \<B> + real k * gauss_delta"
    unfolding \<B>_def by (rule ng.flooded_cpad_from_sc_cpa[OF bound k lossless])
  also have "real k / 2 * nf.sc_dist_adv \<B> + real k * gauss_delta
             \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
               + real k * gauss_delta"
    by (intro add_right_mono mult_left_mono lp_sc_cpa) simp
  finally show ?thesis .
qed

end

end
