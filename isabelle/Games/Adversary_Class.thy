(*  Title:      Adversary_Class.thy
    Removes the side conditions of flooded_cpad_from_sc_cpa and lwe_flooded_cpad:
    * the hypothesis 0 < q (an adversary with no queries has advantage 0);
    * the hypothesis lossless_spmf (lr_run (reduction A) False), which is now proved from
      losslessness of the scheme's algorithms and the usual adversary class: the adversary
      terminates (lossless_gpv) and only asks valid encryption queries (well-typed for
      the interface cpad_iface).
    For the LWE instance, the scheme's losslessness is proved; with a uniform bounded error
    distribution every locale assumption reduces to the parameter inequalities.
*)

theory Adversary_Class
  imports LWE_Instance
begin

lemma finite_PiE_simp [simp]: "finite I \<Longrightarrow> (\<forall>i\<in>I. finite (S i)) \<Longrightarrow> finite (PiE I S)"
  by (auto intro: finite_PiE)

section \<open>The adversary class for IND-CPA-D\<close>

context fhe
begin

text \<open>An adversary may only submit valid plaintexts to the encryption oracle; all other
  queries are unrestricted.  Every answer is possible.\<close>

definition cpad_valid_query :: "('m, 'c) cpad_query \<Rightarrow> bool" where
  "cpad_valid_query x = (case x of Q_Enc m0 m1 \<Rightarrow> valid_plain m0 \<and> valid_plain m1 | _ \<Rightarrow> True)"

definition cpad_iface :: "(('m, 'c) cpad_query, ('m, 'ct) cpad_answer) \<I>" where
  "cpad_iface = \<I>_uniform (Collect cpad_valid_query) UNIV"

lemma outs_cpad_iface [simp]: "outs_\<I> cpad_iface = Collect cpad_valid_query"
  by (simp add: cpad_iface_def)

lemma responses_cpad_iface [simp]: "responses_\<I> cpad_iface x = UNIV" if "cpad_valid_query x"
  using that by (simp add: cpad_iface_def)

section \<open>Zero queries: the condition \<open>0 < q\<close> is not needed\<close>

lemma lr_run_no_queries:
  assumes "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat 0)"
  shows "lr_run \<A> True = lr_run \<A> False"
  unfolding lr_run_def
proof (intro bind_spmf_cong[OF refl], clarify)
  fix pk sk
  show "run_gpv lr_oracle (\<A> pk) (pk, True) = run_gpv lr_oracle (\<A> pk) (pk, False)"
    by (rule run_gpv_bisim_budget[where X = "\<lambda>n _ _. n = 0", OF _ assms]) simp_all
qed

theorem mc_to_sc_cpa_all:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "mc_dist_adv \<A> = real q * sc_dist_adv (red_hyb q \<A>)"
proof (cases "q = 0")
  case True
  then have "lr_run \<A> True = lr_run \<A> False"
    using bound by (intro lr_run_no_queries) simp
  then show ?thesis using True by (simp add: mc_dist_adv_def)
next
  case False
  then show ?thesis using mc_to_sc_cpa[OF bound] by simp
qed

end

section \<open>Losslessness of the reduction's execution\<close>

context noise_flooding
begin

lemma lossless_cpadD_oracle_sim:
  assumes enc: "\<And>pk m. valid_plain m \<Longrightarrow> lossless_spmf (enc pk m)"
    and ev: "\<And>pk c cts. lossless_spmf (eval pk c cts)"
    and nz: "lossless_spmf noise"
    and x: "cpad_valid_query x"
  shows "lossless_spmf (cpadD_oracle eval_ok D_sim s x)"
proof -
  obtain pk sk b L where s: "s = (pk, sk, b, L)" by (cases s)
  show ?thesis
    using x unfolding s
    by (cases x) (auto simp add: cpad_valid_query_def D_sim_def enc ev nz)
qed

lemma WT_cpadD_oracle: "cpad_iface \<turnstile>c cpadD_oracle eval_ok D s \<surd>"
  by (rule WT_calleeI) simp

lemma lr_run_reduction_conv:
  "lr_run (reduction \<A>) b
   = bind_spmf key_gen (\<lambda>(pk, sk). run_gpv (cpadD_oracle eval_ok D_sim) (\<A> pk) (pk, sk, b, []))"
  unfolding lr_run_def
  by (intro bind_spmf_cong[OF refl]) (clarsimp simp add: run_reduction)

theorem lossless_lr_run_reduction:
  assumes kg: "lossless_spmf key_gen"
    and enc: "\<And>pk m. valid_plain m \<Longrightarrow> lossless_spmf (enc pk m)"
    and ev: "\<And>pk c cts. lossless_spmf (eval pk c cts)"
    and nz: "lossless_spmf noise"
    and adv_ll: "\<And>pk. lossless_gpv cpad_iface (\<A> pk)"
    and adv_wt: "\<And>pk. cpad_iface \<turnstile>g \<A> pk \<surd>"
  shows "lossless_spmf (lr_run (reduction \<A>) b)"
proof -
  have "lossless_spmf (exec_gpv (cpadD_oracle eval_ok D_sim) (\<A> pk) s)" for pk s
    by (rule lossless_exec_gpv[OF adv_ll _ adv_wt WT_cpadD_oracle])
       (auto intro: lossless_cpadD_oracle_sim[OF enc ev nz])
  then show ?thesis
    unfolding lr_run_reduction_conv using kg by (auto simp add: split_def)
qed

section \<open>End-to-end bound without side conditions\<close>

theorem flooded_cpad_from_sc_cpa_full:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
    and kg: "lossless_spmf key_gen"
    and enc: "\<And>pk m. valid_plain m \<Longrightarrow> lossless_spmf (enc pk m)"
    and ev: "\<And>pk c cts. lossless_spmf (eval pk c cts)"
    and nz: "lossless_spmf noise"
    and adv_ll: "\<And>pk. lossless_gpv cpad_iface (\<A> pk)"
    and adv_wt: "\<And>pk. cpad_iface \<turnstile>g \<A> pk \<surd>"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - 1/2\<bar>
         \<le> real q / 2 * sc_dist_adv (red_hyb q (reduction \<A>)) + real q * \<delta>"
proof -
  have "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - 1/2\<bar> \<le> mc_cpa_advantage (reduction \<A>) + real q * \<delta>"
    by (rule flooded_cpad_security[OF bound])
  also have "mc_cpa_advantage (reduction \<A>) = mc_dist_adv (reduction \<A>) / 2"
    by (rule mc_cpa_advantage_conv_dist[OF lossless_lr_run_reduction[OF kg enc ev nz adv_ll adv_wt]])
  also have "mc_dist_adv (reduction \<A>) = real q * sc_dist_adv (red_hyb q (reduction \<A>))"
    by (rule mc_to_sc_cpa_all[OF reduction_bounded[OF bound]])
  finally show ?thesis by simp
qed

end

section \<open>The LWE instance\<close>

context lwe_core
begin

lemma lossless_lwe_eval [simp]: "lossless_spmf (lwe_eval pk c cts)"
  by (simp add: lwe_eval_def)

end

context lwe_scheme
begin

lemma lossless_lwe_key_gen: "lossless_spmf err \<Longrightarrow> lossless_spmf lwe_key_gen"
  using q_pos by (simp add: lwe_key_gen_def PiE_eq_empty_iff)

lemma lossless_lwe_enc [simp]: "lossless_spmf (lwe_enc pk m)"
  by (simp add: lwe_enc_def bits_def PiE_eq_empty_iff)

theorem lwe_flooded_cpad_full:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)"
    and err_ll: "lossless_spmf err"
    and adv_ll: "\<And>pk. lossless_gpv nf.cpad_iface (\<A> pk)"
    and adv_wt: "\<And>pk. nf.cpad_iface \<turnstile>g \<A> pk \<surd>"
  shows "\<bar>spmf (nf.cpadD_game lwe_eval_ok nf.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * nf.sc_dist_adv (nf.red_hyb k (nf.reduction \<A>))
           + real k * (real_of_int (T * int mdim * Be) / real_of_int (2 * S + 1))"
  using nf.flooded_cpad_from_sc_cpa_full[OF bound lossless_lwe_key_gen[OF err_ll]
          lossless_lwe_enc lossless_lwe_eval lossless_uniform_noise[OF S_nonneg] adv_ll adv_wt]
  by (simp add: lwe_delta_def mult.assoc)

end

subsection \<open>A concrete error distribution\<close>

text \<open>Uniform error in \<open>[-Be, Be]\<^sup>m\<close>.  With it, the locale \<open>lwe_scheme\<close> needs only the
  parameter inequalities, and the bound above has no hypothesis on the scheme.\<close>

definition unif_err :: "nat \<Rightarrow> int \<Rightarrow> (nat \<Rightarrow> int) spmf" where
  "unif_err mdim Be = spmf_of_set (PiE {..<mdim} (\<lambda>_. {- Be..Be}))"

locale lwe_scheme_unif =
  fixes n mdim :: nat
    and q Be M T S :: int
  assumes params: "M + T * (int mdim * Be) < q div 2"
    and T_ge: "1 \<le> T" and Be_nonneg: "0 \<le> Be" and M_nonneg: "0 \<le> M" and S_nonneg: "0 \<le> S"

sublocale lwe_scheme_unif \<subseteq> lwe_scheme n mdim q Be M T S "unif_err mdim Be"
proof unfold_locales
  fix e i
  assume "e \<in> set_spmf (unif_err mdim Be)" "i < mdim"
  moreover have "finite (PiE {..<mdim} (\<lambda>_. {- Be..Be}))" by simp
  ultimately have "e i \<in> {- Be..Be}" by (auto simp add: unif_err_def PiE_iff)
  then show "\<bar>e i\<bar> \<le> Be" by (simp add: abs_le_iff)
qed (use params T_ge Be_nonneg M_nonneg S_nonneg in auto)

context lwe_scheme_unif
begin

lemma lossless_unif_err: "lossless_spmf (unif_err mdim Be)"
  using Be_nonneg by (simp add: unif_err_def PiE_eq_empty_iff)

theorem lwe_unif_flooded_cpad:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)"
    and adv_ll: "\<And>pk. lossless_gpv nf.cpad_iface (\<A> pk)"
    and adv_wt: "\<And>pk. nf.cpad_iface \<turnstile>g \<A> pk \<surd>"
  shows "\<bar>spmf (nf.cpadD_game lwe_eval_ok nf.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * nf.sc_dist_adv (nf.red_hyb k (nf.reduction \<A>))
           + real k * (real_of_int (T * int mdim * Be) / real_of_int (2 * S + 1))"
  by (rule lwe_flooded_cpad_full[OF bound lossless_unif_err adv_ll adv_wt])

end

end
