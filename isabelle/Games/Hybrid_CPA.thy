(*  Title:      Hybrid_CPA.thy
    Multi-challenge IND-CPA from single-challenge IND-CPA: the hybrid argument over the
    adversary's left-or-right queries, with a reduction that guesses the switching index.
    Advantages are in distinguishing form (probability of outputting True).
*)

theory Hybrid_CPA
  imports CPAD_Reduction
begin

section \<open>Oracle bisimulation with a query budget\<close>

lemma bind_spmf_eq_rel:
  assumes "rel_spmf R p q" "\<And>a b. R a b \<Longrightarrow> f a = g b"
  shows "bind_spmf p f = bind_spmf q g"
proof -
  have "rel_spmf (=) (bind_spmf p f) (bind_spmf q g)"
    by (rule rel_spmf_bindI[OF assms(1)]) (simp add: assms(2) spmf_rel_eq)
  then show ?thesis by (simp add: spmf_rel_eq)
qed

lemma run_gpv_unfold:
  "run_gpv Orc gpv s = bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
     | IO out c \<Rightarrow> bind_spmf (Orc s out) (\<lambda>(y, s'). run_gpv Orc (c y) s'))"
  by (subst exec_gpv.simps)
     (auto simp add: map_spmf_bind_spmf o_def split_def intro!: bind_spmf_cong split: generat.split)

lemma run_gpv_bisim_budget:
  assumes step: "\<And>n s1 s2 x. X (Suc n) s1 s2 \<Longrightarrow>
                   rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> X n s1' s2') (O1 s1 x) (O2 s2 x)"
  shows "interaction_bounded_by (\<lambda>_. True) gpv (enat n) \<Longrightarrow> X n s1 s2
         \<Longrightarrow> run_gpv O1 gpv s1 = run_gpv O2 gpv s2"
proof (induction n arbitrary: gpv s1 s2)
  case 0
  show ?case
    apply (subst (1 2) run_gpv_unfold)
    apply (rule bind_spmf_cong[OF refl])
    apply (rename_tac g, case_tac g)
     apply simp
    using interaction_bounded_by_IO[OF _ "0.prems"(1)] apply (fastforce simp add: zero_enat_def[symmetric])
    done
next
  case (Suc n)
  show ?case
    apply (subst (1 2) run_gpv_unfold)
    apply (rule bind_spmf_cong[OF refl])
    subgoal for g
    proof (cases g)
      case (IO out c)
      assume g: "g \<in> set_spmf (the_gpv gpv)"
      have bound: "interaction_bounded_by (\<lambda>_. True) (c input) (enat n)" for input
        using interaction_bounded_by_IO[OF g[unfolded IO] Suc.prems(1), of input]
        by (simp add: eSuc_enat[symmetric] eSuc_minus_1)
      have "bind_spmf (O1 s1 out) (\<lambda>(y, s'). run_gpv O1 (c y) s')
            = bind_spmf (O2 s2 out) (\<lambda>(y, s'). run_gpv O2 (c y) s')"
        by (rule bind_spmf_eq_rel[OF step[OF Suc.prems(2)]]) (auto intro: Suc.IH[OF bound])
      then show ?thesis using IO by simp
    qed simp
    done
qed

corollary run_gpv_bisim_budget0:
  assumes "\<And>s1 s2 x. X s1 s2 \<Longrightarrow>
             rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> X s1' s2') (O1 s1 x) (O2 s2 x)" "X s1 s2"
  shows "run_gpv O1 gpv s1 = run_gpv O2 gpv s2"
  by (rule run_gpv_oracle_bisim[OF assms(2,1)])

section \<open>Distinguishing advantages\<close>

context fhe
begin

definition lr_run :: "('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "lr_run \<A> b = bind_spmf key_gen (\<lambda>(pk, sk). run_gpv lr_oracle (\<A> pk) (pk, b))"

definition mc_dist_adv :: "('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> real" where
  "mc_dist_adv \<A> = \<bar>spmf (lr_run \<A> True) True - spmf (lr_run \<A> False) True\<bar>"

text \<open>Single-challenge IND-CPA: the oracle answers one left-or-right query and fails on any
  further one.  The adversary encrypts other messages itself with the public key.\<close>

fun sc_oracle :: "('pk \<times> bool \<times> bool) \<Rightarrow> ('m \<times> 'm) \<Rightarrow> ('ct \<times> ('pk \<times> bool \<times> bool)) spmf" where
  "sc_oracle (pk, c, used) (m0, m1) =
     (if used then return_pmf None else do {
        _ :: unit \<leftarrow> assert_spmf (valid_plain m0 \<and> valid_plain m1);
        ct \<leftarrow> enc pk (if c then m0 else m1);
        return_spmf (ct, (pk, c, True)) })"

definition sc_run :: "('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "sc_run \<B> c = bind_spmf key_gen (\<lambda>(pk, sk). run_gpv sc_oracle (\<B> pk) (pk, c, False))"

definition sc_dist_adv :: "('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> real" where
  "sc_dist_adv \<B> = \<bar>spmf (sc_run \<B> True) True - spmf (sc_run \<B> False) True\<bar>"

section \<open>Hybrids\<close>

text \<open>Hybrid \<open>j\<close>: the first \<open>j\<close> queries are answered with the right message, the rest
  with the left one.\<close>

fun hyb_oracle :: "nat \<Rightarrow> ('pk \<times> nat) \<Rightarrow> ('m \<times> 'm) \<Rightarrow> ('ct \<times> ('pk \<times> nat)) spmf" where
  "hyb_oracle j (pk, i) (m0, m1) = do {
     _ :: unit \<leftarrow> assert_spmf (valid_plain m0 \<and> valid_plain m1);
     ct \<leftarrow> enc pk (if i < j then m1 else m0);
     return_spmf (ct, (pk, Suc i)) }"

definition hyb_run :: "nat \<Rightarrow> ('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> bool spmf" where
  "hyb_run j \<A> = bind_spmf key_gen (\<lambda>(pk, sk). run_gpv (hyb_oracle j) (\<A> pk) (pk, 0))"

lemma hyb_run_0: "hyb_run 0 \<A> = lr_run \<A> True"
  unfolding hyb_run_def lr_run_def
proof (intro bind_spmf_cong[OF refl], clarify)
  fix pk sk
  show "run_gpv (hyb_oracle 0) (\<A> pk) (pk, 0) = run_gpv lr_oracle (\<A> pk) (pk, True)"
  proof (rule run_gpv_bisim_budget0[where X = "\<lambda>(pk1, i) (pk2, b). pk1 = pk2 \<and> b"])
    fix s1 :: "'pk \<times> nat" and s2 :: "'pk \<times> bool" and x :: "'m \<times> 'm"
    assume "(\<lambda>(pk1, i) (pk2, b). pk1 = pk2 \<and> b) s1 s2"
    then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> (\<lambda>(pk1, i) (pk2, b). pk1 = pk2 \<and> b) s1' s2')
                 (hyb_oracle 0 s1 x) (lr_oracle s2 x)"
      by (cases s1; cases s2; cases x)
         (auto intro!: rel_spmf_bind_reflI rel_spmf_reflI)
  qed simp
qed

lemma hyb_run_q:
  assumes "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "hyb_run q \<A> = lr_run \<A> False"
  unfolding hyb_run_def lr_run_def
proof (intro bind_spmf_cong[OF refl], clarify)
  fix pk sk
  show "run_gpv (hyb_oracle q) (\<A> pk) (pk, 0) = run_gpv lr_oracle (\<A> pk) (pk, False)"
  proof (rule run_gpv_bisim_budget[where X = "\<lambda>n (pk1, i) (pk2, b). pk1 = pk2 \<and> \<not> b \<and> i + n \<le> q",
                                    OF _ assms])
    fix n :: nat and s1 :: "'pk \<times> nat" and s2 :: "'pk \<times> bool" and x :: "'m \<times> 'm"
    assume "(\<lambda>n (pk1, i) (pk2, b). pk1 = pk2 \<and> \<not> b \<and> i + n \<le> q) (Suc n) s1 s2"
    then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> (\<lambda>n (pk1, i) (pk2, b). pk1 = pk2 \<and> \<not> b \<and> i + n \<le> q) n s1' s2')
                 (hyb_oracle q s1 x) (lr_oracle s2 x)"
      by (cases s1; cases s2; cases x)
         (auto intro!: rel_spmf_bind_reflI rel_spmf_reflI)
  qed simp
qed

section \<open>The reduction\<close>

fun hyb_callee :: "nat \<Rightarrow> 'pk \<Rightarrow> nat \<Rightarrow> ('m \<times> 'm) \<Rightarrow> ('ct \<times> nat, 'm \<times> 'm, 'ct) gpv" where
  "hyb_callee k pk i (m0, m1) =
     (if i < k then lift_spmf (do {
          _ :: unit \<leftarrow> assert_spmf (valid_plain m0 \<and> valid_plain m1);
          ct \<leftarrow> enc pk m1; return_spmf (ct, Suc i) })
      else if i = k then Pause (m0, m1) (\<lambda>ct. Done (ct, Suc i))
      else lift_spmf (do {
          _ :: unit \<leftarrow> assert_spmf (valid_plain m0 \<and> valid_plain m1);
          ct \<leftarrow> enc pk m0; return_spmf (ct, Suc i) }))"

definition red_k :: "nat \<Rightarrow> ('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> 'pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv" where
  "red_k k \<A> pk = map_gpv fst id (inline (hyb_callee k pk) (\<A> pk) 0)"

definition red_hyb :: "nat \<Rightarrow> ('pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv) \<Rightarrow> 'pk \<Rightarrow> (bool, 'm \<times> 'm, 'ct) gpv" where
  "red_hyb q \<A> pk = bind_gpv (lift_spmf (spmf_of_set {..<q})) (\<lambda>k. red_k k \<A> pk)"

lemma run_red_k:
  "run_gpv sc_oracle (red_k k \<A> pk) (pk, c, False)
   = run_gpv (hyb_oracle (if c then k else Suc k)) (\<A> pk) (pk, 0)"
proof -
  let ?comb = "\<lambda>(s', s) y. map_spmf (\<lambda>((x, s'), s). (x, s', s)) (exec_gpv sc_oracle (hyb_callee k pk s' y) s)"
  let ?X = "\<lambda>(i, (pk1, c1, used)) (pk2, i2). i = i2 \<and> pk1 = pk \<and> pk2 = pk \<and> c1 = c \<and> (used \<longleftrightarrow> k < i)"
  have "run_gpv sc_oracle (red_k k \<A> pk) (pk, c, False) = run_gpv ?comb (\<A> pk) (0, (pk, c, False))"
    by (simp add: red_k_def exec_gpv_map_gpv_id exec_gpv_inline spmf.map_comp o_def split_def)
  also have "\<dots> = run_gpv (hyb_oracle (if c then k else Suc k)) (\<A> pk) (pk, 0)"
  proof (rule run_gpv_bisim_budget0[where X = ?X])
    fix s1 :: "nat \<times> ('pk \<times> bool \<times> bool)" and s2 :: "'pk \<times> nat" and x :: "'m \<times> 'm"
    assume X: "?X s1 s2"
    obtain i pk1 c1 used where s1: "s1 = (i, (pk1, c1, used))" by (cases s1) auto
    obtain pk2 i2 where s2: "s2 = (pk2, i2)" by (cases s2)
    obtain m0 m1 where x: "x = (m0, m1)" by (cases x)
    show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> ?X s1' s2') (?comb s1 x) (hyb_oracle (if c then k else Suc k) s2 x)"
      using X unfolding s1 s2 x
      by (cases "i < k"; cases "i = k")
         (auto simp add: map_spmf_conv_bind_spmf bind_spmf_assoc
               intro!: rel_spmf_bind_reflI rel_spmf_reflI)
  qed simp
  finally show ?thesis .
qed

lemma sc_run_red_k: "sc_run (red_k k \<A>) c = hyb_run (if c then k else Suc k) \<A>"
  by (simp add: sc_run_def hyb_run_def run_red_k)

lemma spmf_sc_run_red_hyb:
  assumes "0 < q"
  shows "spmf (sc_run (red_hyb q \<A>) c) True = (\<Sum>k<q. spmf (sc_run (red_k k \<A>) c) True) / q"
proof -
  have "sc_run (red_hyb q \<A>) c = bind_spmf (spmf_of_set {..<q}) (\<lambda>k. sc_run (red_k k \<A>) c)"
    unfolding sc_run_def red_hyb_def
    by (simp add: exec_gpv_bind_lift_spmf map_spmf_bind_spmf o_def split_def)
       (subst bind_commute_spmf, rule refl)
  then show ?thesis
    using assms by (simp add: spmf_bind integral_spmf_of_set)
qed

theorem mc_to_sc_cpa:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)" and q: "0 < q"
  shows "mc_dist_adv \<A> = real q * sc_dist_adv (red_hyb q \<A>)"
proof -
  let ?h = "\<lambda>j. spmf (hyb_run j \<A>) True"
  have T: "spmf (sc_run (red_hyb q \<A>) True) True = (\<Sum>k<q. ?h k) / q"
    by (simp add: spmf_sc_run_red_hyb[OF q] sc_run_red_k)
  have F: "spmf (sc_run (red_hyb q \<A>) False) True = (\<Sum>k<q. ?h (Suc k)) / q"
    by (simp add: spmf_sc_run_red_hyb[OF q] sc_run_red_k)
  have "spmf (sc_run (red_hyb q \<A>) True) True - spmf (sc_run (red_hyb q \<A>) False) True
        = (\<Sum>k<q. ?h k - ?h (Suc k)) / q"
    by (simp add: T F sum_subtractf diff_divide_distrib)
  also have "\<dots> = (?h 0 - ?h q) / q" using sum_lessThan_telescope'[of ?h q] by simp
  also have "\<dots> = (spmf (lr_run \<A> True) True - spmf (lr_run \<A> False) True) / q"
    by (simp add: hyb_run_0 hyb_run_q[OF bound])
  finally show ?thesis
    using q by (simp add: mc_dist_adv_def sc_dist_adv_def abs_divide)
qed

end


section \<open>Guessing advantage versus distinguishing advantage\<close>

context fhe
begin

lemma bool_sets: "{x :: bool. x} = {True}" "{x :: bool. \<not> x} = {False}"
  by auto

lemma spmf_map_eq_True: "spmf (map_spmf ((=) True) p) True = spmf p True"
  by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def bool_sets)

lemma spmf_map_eq_False: "spmf (map_spmf ((=) False) p) True = spmf p False"
  by (simp add: spmf_conv_measure_spmf measure_map_spmf vimage_def bool_sets)

lemma mc_cpa_game_conv_lr_run:
  "mc_cpa_game \<A> = bind_spmf coin_spmf (\<lambda>b. map_spmf ((=) b) (lr_run \<A> b))"
  unfolding mc_cpa_game_def lr_run_def
  by (simp add: map_spmf_bind_spmf o_def split_def map_spmf_conv_bind_spmf)
     (subst bind_commute_spmf, rule refl)

theorem mc_cpa_advantage_conv_dist:
  assumes "lossless_spmf (lr_run \<A> False)"
  shows "mc_cpa_advantage \<A> = mc_dist_adv \<A> / 2"
proof -
  have "spmf (mc_cpa_game \<A>) True
        = (spmf (lr_run \<A> True) True + spmf (lr_run \<A> False) False) / 2"
    by (simp add: mc_cpa_game_conv_lr_run spmf_bind integral_spmf_of_set
                  UNIV_bool spmf_map_eq_True spmf_map_eq_False)
  also have "spmf (lr_run \<A> False) False = 1 - spmf (lr_run \<A> False) True"
    using assms by (rule spmf_False_conv_True)
  finally show ?thesis
    by (simp add: mc_cpa_advantage_def mc_dist_adv_def abs_divide[symmetric] field_simps)
qed

end

section \<open>End-to-end: single-challenge IND-CPA implies flooded IND-CPA-D\<close>

context noise_flooding
begin

lemma reduction_bounded:
  assumes "interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)"
  shows "interaction_bounded_by (\<lambda>_. True) (reduction \<A> pk) (enat q)"
proof -
  have "interaction_bounded_by (\<lambda>_. True) (inline sim_callee (\<A> pk) (pk, [])) (enat q * 1)"
  proof (rule interaction_bounded_by_inline[OF assms])
    fix s :: "'pk \<times> ('ct \<times> 'm \<times> 'm) list" and x :: "('m, 'c) cpad_query"
    show "interaction_bounded_by (\<lambda>_. True) (sim_callee s x) 1"
      by (cases s; cases x) (auto intro: interaction_bounded_by_mono)
  qed simp
  then show ?thesis
    unfolding reduction_def by (simp add: interaction_bounded_by_map_gpv_id)
qed

theorem flooded_cpad_from_sc_cpa:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat q)" and q: "0 < q"
    and lossless: "lossless_spmf (lr_run (reduction \<A>) False)"
  shows "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - 1/2\<bar>
         \<le> real q / 2 * sc_dist_adv (red_hyb q (reduction \<A>)) + real q * \<delta>"
proof -
  have "\<bar>spmf (cpadD_game eval_ok D_flood \<A>) True - 1/2\<bar> \<le> mc_cpa_advantage (reduction \<A>) + real q * \<delta>"
    by (rule flooded_cpad_security[OF bound])
  also have "mc_cpa_advantage (reduction \<A>) = mc_dist_adv (reduction \<A>) / 2"
    by (rule mc_cpa_advantage_conv_dist[OF lossless])
  also have "mc_dist_adv (reduction \<A>) = real q * sc_dist_adv (red_hyb q (reduction \<A>))"
    by (rule mc_to_sc_cpa[OF reduction_bounded[OF bound] q])
  finally show ?thesis by simp
qed

end

end
