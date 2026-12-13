(*  Title:      LP_Adversary_Class.thy
    The Lindner-Peikert instance without the losslessness hypothesis on the reduction and
    without 0 < k: both follow from the adversary class of Adversary_Class.thy.
*)

theory LP_Adversary_Class
  imports LWE_LP Adversary_Class
begin

context lp_scheme
begin

lemma lossless_lp_key_gen:
  "lossless_spmf \<chi>s \<Longrightarrow> lossless_spmf \<chi>e \<Longrightarrow> lossless_spmf lp_key_gen"
  using q_pos by (simp add: lp_key_gen_def unif_mat_def PiE_eq_empty_iff)

lemma lossless_lp_enc [simp]: "lossless_spmf (lp_enc pk m)"
  using lossless_rand by (simp add: lp_enc_def lp_rand_def)

theorem lp_flooded_cpad_full:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)"
    and ll_s: "lossless_spmf \<chi>s" and ll_e: "lossless_spmf \<chi>e"
    and adv_ll: "\<And>pk. lossless_gpv nf.cpad_iface (\<A> pk)"
    and adv_wt: "\<And>pk. nf.cpad_iface \<turnstile>g \<A> pk \<surd>"
  defines "\<B> \<equiv> nf.red_hyb k (nf.reduction \<A>)"
  shows "\<bar>spmf (nf.cpadD_game lwe_eval_ok nf.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
           + real k * (real_of_int (T * (int mdim * Br * Be + B2 + int n * B1 * Bs)) / real_of_int (2 * S + 1))"
proof -
  have "\<bar>spmf (nf.cpadD_game lwe_eval_ok nf.D_flood \<A>) True - 1/2\<bar>
        \<le> real k / 2 * nf.sc_dist_adv \<B> + real k * lwe_delta"
    unfolding \<B>_def
    by (rule nf.flooded_cpad_from_sc_cpa_full[OF bound lossless_lp_key_gen[OF ll_s ll_e]
          lossless_lp_enc lossless_lwe_eval lossless_uniform_noise[OF S_nonneg] adv_ll adv_wt])
  also have "\<dots> \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1 \<B> False)
                          + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> True) + lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2 \<B> False))
                  + real k * lwe_delta"
    by (intro add_right_mono mult_left_mono lp_sc_cpa) simp
  finally show ?thesis by (simp add: lwe_delta_def)
qed

end

end
