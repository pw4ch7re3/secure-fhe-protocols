(*  Title:      PIOP_HVZK_Compose.thy
    Honest-verifier zero knowledge of the composed PIOPs.
    Pi_Lin (Theorem 13) is Pi_IP on an explicit linear circuit, so perfect HVZK follows from
    ip_hvzk.  Pi_L2 (Theorem 4) opens the same masked oracles at two challenges (alpha1 for
    Pi_AC, alpha2 for Pi_IP); the paper says HVZK "directly follows", but this needs the
    masking polynomial to hide two evaluations at once.  With masks of degree < N and N >= 2
    the pair of answers is uniform on 'a x 'a (or on the diagonal when alpha1 = alpha2),
    which gives perfect HVZK of the joint view.
*)

theory PIOP_HVZK_Compose
  imports PIOP_HVZK PIOP_Complete
begin

context piop_field
begin

definition lin_circ :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a circ" where
  "lin_circ k M v \<gamma> =
     map (\<lambda>i. (smult (\<gamma> ^ i) (lin_w (M i) v), [i])) [0..<k]
     @ map (\<lambda>i. (smult (- (\<gamma> ^ i)) (lin_v v), [k + i])) [0..<k]"

lemma vars_lin_circ: "vars_lt (lin_circ k M v \<gamma>) (2 * k)"
  by (auto simp: vars_lt_def lin_circ_def)

lemma evalP_lin_circ: "evalP (lin_circ k M v \<gamma>) A = lin_ip k M A (\<lambda>i. A (k + i)) v \<gamma>"
  by (simp add: lin_circ_def evalP_def lin_ip_def interv_sum_list_conv_sum_set_nat
      atLeast0LessThan sum_subtractf smult_diff_right sum_negf)

lemma evalV_lin_circ:
  "evalV (lin_circ k M v \<gamma>) a x
     = (\<Sum>i<k. \<gamma> ^ i * (poly (lin_w (M i) v) x * a i x - poly (lin_v v) x * a (k + i) x))"
  by (simp add: lin_circ_def evalV_def interv_sum_list_conv_sum_set_nat
      atLeast0LessThan sum_subtractf right_diff_distrib mult_ac sum_negf)

lemma lin_circ_true:
  assumes valid: "\<And>i j. i < k \<Longrightarrow> j < N \<Longrightarrow> (\<Sum>l<N. M i j l * a i (hs l)) = a (k + i) (hs j)"
  shows "(\<Sum>h\<in>H. evalV (lin_circ k M v \<gamma>) a h) = 0"
proof -
  have pt: "evalV (lin_circ k M v \<gamma>) a h
      = (\<Sum>i<k. \<gamma> ^ i * (poly (lin_w (M i) v) h * poly (Ecd (a i)) h
                           - poly (lin_v v) h * poly (Ecd (a (k + i))) h))" if "h \<in> H" for h
    using that by (simp add: evalV_lin_circ poly_Ecd)
  have "(\<Sum>h\<in>H. evalV (lin_circ k M v \<gamma>) a h)
      = (\<Sum>i<k. \<gamma> ^ i * (\<Sum>h\<in>H. poly (lin_w (M i) v) h * poly (Ecd (a i)) h
                           - poly (lin_v v) h * poly (Ecd (a (k + i))) h))"
    by (simp add: pt sum_distrib_left) (subst sum.swap, simp)
  also have "\<dots> = 0"
  proof (rule sum.neutral, intro ballI)
    fix i assume i: "i \<in> {..<k}"
    have "(\<Sum>h\<in>H. poly (lin_w (M i) v) h * poly (Ecd (a i)) h - poly (lin_v v) h * poly (Ecd (a (k + i))) h)
        = (\<Sum>j<N. v ^ j * ((\<Sum>l<N. M i j l * poly (Ecd (a i)) (hs l)) - poly (Ecd (a (k + i))) (hs j)))"
      by (rule lin_inner)
    also have "\<dots> = 0" using i by (simp add: poly_Ecd hs_in valid)
    finally show "\<gamma> ^ i * (\<Sum>h\<in>H. poly (lin_w (M i) v) h * poly (Ecd (a i)) h
                           - poly (lin_v v) h * poly (Ecd (a (k + i))) h) = 0" by simp
  qed
  finally show ?thesis .
qed

text \<open>The view of \<open>\<Pi>\<^sub>L\<^sub>i\<^sub>n\<close> after the public coins \<open>v, \<gamma>\<close> is the \<open>\<Pi>\<^sub>I\<^sub>P\<close> view on
  \<open>lin_circ\<close>, whose polynomial is exactly \<open>lin_ip\<close> (\<open>evalP_lin_circ\<close>).  Variables
  \<open>0..k-1\<close> hold \<open>\<^bold>a\<^sub>i\<close> and \<open>k..2k-1\<close> hold \<open>\<^bold>b\<^sub>i\<close>.\<close>

theorem lin_hvzk:
  assumes valid: "\<And>i j. i < k \<Longrightarrow> j < N \<Longrightarrow> (\<Sum>l<N. M i j l * a i (hs l)) = a (k + i) (hs j)"
    and DN: "N \<le> D" and \<alpha>: "\<alpha> \<in> chal"
  shows "ip_view (lin_circ k M v \<gamma>) (2 * k) a D \<beta> \<alpha> = ip_sim (lin_circ k M v \<gamma>) (2 * k) D \<beta> \<alpha>"
  by (rule ip_hvzk[OF _ vars_lin_circ DN \<alpha>], rule lin_circ_true, rule valid)

section \<open>Two evaluations of one masked oracle\<close>

lemma pair_UU: "pair_pmf U U = (U :: ('a \<times> 'a) pmf)"
  by (simp add: pair_pmf_of_set)

lemma lin2_U:
  assumes "\<alpha>1 \<noteq> \<alpha>2"
  shows "map_pmf (\<lambda>(x0, x1). (x0 + \<alpha>1 * x1 + c1, x0 + \<alpha>2 * x1 + c2)) (pair_pmf U U) = pair_pmf U (U :: 'a pmf)"
proof -
  let ?f = "\<lambda>(x0, x1). (x0 + \<alpha>1 * x1 + c1, x0 + \<alpha>2 * x1 + c2 :: 'a)"
  have inj: "inj ?f"
  proof (rule injI)
    fix x y :: "'a \<times> 'a" assume h: "?f x = ?f y"
    obtain a b where x: "x = (a, b)" by (cases x)
    obtain c d where y: "y = (c, d)" by (cases y)
    have e1: "a + \<alpha>1 * b = c + \<alpha>1 * d" and e2: "a + \<alpha>2 * b = c + \<alpha>2 * d" using h by (simp_all add: x y)
    have "(\<alpha>1 - \<alpha>2) * (b - d) = (a + \<alpha>1 * b) - (a + \<alpha>2 * b) - ((c + \<alpha>1 * d) - (c + \<alpha>2 * d))"
      by (simp add: algebra_simps)
    also have "\<dots> = 0" by (simp add: e1 e2)
    finally have "b = d" using assms by simp
    with e1 have "a = c" by simp
    with \<open>b = d\<close> show "x = y" by (simp add: x y)
  qed
  have "map_pmf ?f (pair_pmf U U) = map_pmf ?f U" by (simp only: pair_UU)
  also have "\<dots> = pmf_of_set (?f ` UNIV)" by (rule map_pmf_of_set_inj) (use inj in auto)
  also have "?f ` UNIV = UNIV" using finite_UNIV_inj_surj[OF _ inj] by simp
  finally show ?thesis by (simp only: pair_UU)
qed

lemma eval2_upoly:
  assumes "\<alpha>1 \<noteq> \<alpha>2"
  shows "map_pmf (\<lambda>p. (poly p \<alpha>1, poly p \<alpha>2)) (upoly (Suc (Suc m))) = pair_pmf U (U :: 'a pmf)"
proof -
  let ?F = "\<lambda>p x0 x1. (poly (pCons x0 (pCons x1 p)) \<alpha>1, poly (pCons x0 (pCons x1 p)) \<alpha>2)"
  have "map_pmf (\<lambda>p. (poly p \<alpha>1, poly p \<alpha>2)) (upoly (Suc (Suc m)))
      = bind_pmf (upoly (Suc m)) (\<lambda>q. map_pmf (\<lambda>x0. (poly (pCons x0 q) \<alpha>1, poly (pCons x0 q) \<alpha>2)) U)"
    by (simp add: upoly_Suc[of "Suc m"] pmf.map_comp comp_def map_pair_fst_indep case_prod_unfold map_bind_pmf)
  also have "\<dots> = bind_pmf (pair_pmf U (upoly m)) (\<lambda>(x1, p). map_pmf (\<lambda>x0. ?F p x0 x1) U)"
    by (simp add: upoly_Suc[of m] bind_map_pmf case_prod_unfold)
  also have "\<dots> = bind_pmf (upoly m) (\<lambda>p. bind_pmf U (\<lambda>x1. map_pmf (\<lambda>x0. ?F p x0 x1) U))"
    unfolding pair_pmf_def by (simp add: bind_assoc_pmf bind_return_pmf) (rule bind_commute_pmf)
  also have "\<dots> = bind_pmf (upoly m) (\<lambda>p. map_pmf (\<lambda>(x0, x1). ?F p x0 x1) (pair_pmf U U))"
    by (simp add: map_pair_fst_indep)
  also have "\<dots> = bind_pmf (upoly m :: 'a poly pmf) (\<lambda>p. pair_pmf U (U :: 'a pmf))"
  proof -
    have pt: "map_pmf (\<lambda>(x0, x1). ?F p x0 x1) (pair_pmf U U) = pair_pmf U (U :: 'a pmf)" for p
    proof -
      have "(\<lambda>(x0, x1). ?F p x0 x1)
          = (\<lambda>(x0, x1). (x0 + \<alpha>1 * x1 + \<alpha>1 * \<alpha>1 * poly p \<alpha>1, x0 + \<alpha>2 * x1 + \<alpha>2 * \<alpha>2 * poly p \<alpha>2))"
        by (auto simp: algebra_simps)
      then show ?thesis by (simp only: lin2_U[OF assms])
    qed
    show ?thesis by (simp only: pt)
  qed
  also have "\<dots> = pair_pmf U U" by simp
  finally show ?thesis .
qed

definition U2 :: "'a \<Rightarrow> 'a \<Rightarrow> ('a \<times> 'a) pmf" where
  "U2 \<alpha>1 \<alpha>2 = (if \<alpha>1 = \<alpha>2 then map_pmf (\<lambda>e. (e, e)) U else pair_pmf U U)"

lemma eval2_renc:
  assumes \<alpha>1: "\<alpha>1 \<in> chal" and \<alpha>2: "\<alpha>2 \<in> chal" and N2: "2 \<le> N"
  shows "map_pmf (\<lambda>\<rho>. (poly (renc w \<rho>) \<alpha>1, poly (renc w \<rho>) \<alpha>2)) (upoly N) = U2 \<alpha>1 \<alpha>2"
proof (cases "\<alpha>1 = \<alpha>2")
  case True
  have "map_pmf (\<lambda>\<rho>. (poly (renc w \<rho>) \<alpha>1, poly (renc w \<rho>) \<alpha>2)) (upoly N)
      = map_pmf (\<lambda>e. (e, e)) (map_pmf (\<lambda>\<rho>. poly (renc w \<rho>) \<alpha>1) (upoly N))"
    by (simp add: True pmf.map_comp comp_def)
  also have "\<dots> = U2 \<alpha>1 \<alpha>2" by (simp add: eval_renc[OF \<alpha>1] eval_renc[OF \<alpha>2] U2_def True)
  finally show ?thesis .
next
  case False
  obtain m where N: "N = Suc (Suc m)" using N2 by (metis add_2_eq_Suc le_Suc_ex)
  have "map_pmf (\<lambda>\<rho>. (poly (renc w \<rho>) \<alpha>1, poly (renc w \<rho>) \<alpha>2)) (upoly N)
      = map_pmf ((\<lambda>(y1, y2). (poly zH \<alpha>1 * y1 + poly (Ecd w) \<alpha>1, poly zH \<alpha>2 * y2 + poly (Ecd w) \<alpha>2)))
          (map_pmf (\<lambda>p. (poly p \<alpha>1, poly p \<alpha>2)) (upoly N))"
    by (simp add: pmf.map_comp comp_def renc_def algebra_simps)
  also have "\<dots> = map_pmf ((\<lambda>(y1, y2). (poly zH \<alpha>1 * y1 + poly (Ecd w) \<alpha>1, poly zH \<alpha>2 * y2 + poly (Ecd w) \<alpha>2)))
      (pair_pmf U U)"
  proof -
    have "map_pmf (\<lambda>p. (poly p \<alpha>1, poly p \<alpha>2)) (upoly N) = pair_pmf U U"
      using eval2_upoly[OF False, of m] by (simp only: N)
    then show ?thesis by (simp only:)
  qed
  also have "\<dots> = pair_pmf U U"
    by (simp add: map_pair affine_U zH_chal[OF \<alpha>1] zH_chal[OF \<alpha>2])
  finally show ?thesis using False by (simp add: U2_def)
qed

lemma eval2_rencs:
  assumes "\<alpha>1 \<in> chal" "\<alpha>2 \<in> chal" "2 \<le> N"
  shows "map_pmf (\<lambda>\<rho>s. map (\<lambda>i. (poly (renc (a i) (\<rho>s ! i)) \<alpha>1, poly (renc (a i) (\<rho>s ! i)) \<alpha>2)) [0..<k])
           (replicate_pmf k (upoly N)) = replicate_pmf k (U2 \<alpha>1 \<alpha>2)"
  by (rule map_rep_idx0) (rule eval2_renc[OF assms])

section \<open>\<open>\<Pi>\<^sub>A\<^sub>C\<close> and \<open>\<Pi>\<^sub>I\<^sub>P\<close> on the same oracles\<close>

text \<open>Joint view: the \<open>\<Pi>\<^sub>A\<^sub>C\<close> answers at \<open>\<alpha>1\<close> (oracles and the quotient) together with the
  \<open>\<Pi>\<^sub>I\<^sub>P\<close> view at \<open>(\<beta>, \<alpha>2)\<close>, all computed from one set of masked oracles.\<close>

definition acip_view :: "'a circ \<Rightarrow> 'a circ \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a
    \<Rightarrow> (('a list \<times> 'a) \<times> ('a \<times> 'a list \<times> 'a \<times> 'a \<times> 'a)) pmf" where
  "acip_view C1 C2 k a D \<beta> \<alpha>1 \<alpha>2 = bind_pmf (replicate_pmf k (upoly N)) (\<lambda>\<rho>s. map_pmf (\<lambda>g.
     ((map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>1) [0..<k],
       poly (evalP C1 (\<lambda>i. renc (a i) (\<rho>s ! i)) div zH) \<alpha>1),
      (let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C2 ah)
       in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>2) [0..<k], poly g \<alpha>2,
           poly (f div zH) \<alpha>2, poly (f mod zH div [:0, 1:]) \<alpha>2)))) (upoly (Suc D)))"

definition acip_sim :: "'a circ \<Rightarrow> 'a circ \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a
    \<Rightarrow> (('a list \<times> 'a) \<times> ('a \<times> 'a list \<times> 'a \<times> 'a \<times> 'a)) pmf" where
  "acip_sim C1 C2 k D \<beta> \<alpha>1 \<alpha>2 = bind_pmf (replicate_pmf k (U2 \<alpha>1 \<alpha>2)) (\<lambda>ps.
     map_pmf (Pair (map fst ps, evalV C1 (\<lambda>i _. map fst ps ! i) \<alpha>1 / poly zH \<alpha>1))
       (ip_sim_inner C2 \<beta> \<alpha>2 (map snd ps)))"

lemma ac_quot:
  assumes true: "\<forall>h\<in>H. evalV C a h = 0" and vars: "vars_lt C k" and \<alpha>: "\<alpha> \<in> chal"
  shows "poly (evalP C (\<lambda>i. renc (a i) (\<rho>s ! i)) div zH) \<alpha>
           = evalV C (\<lambda>i _. map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k] ! i) \<alpha> / poly zH \<alpha>"
proof -
  let ?c = "evalP C (\<lambda>i. renc (a i) (\<rho>s ! i))"
  have "\<forall>h\<in>H. poly ?c h = 0" using true renc_on_H[OF vars] by simp
  then have "zH dvd ?c" using zero_test by blast
  then have "?c = zH * (?c div zH)" by simp
  then have "poly ?c \<alpha> = poly zH \<alpha> * poly (?c div zH) \<alpha>" by (metis poly_mult)
  then have "poly (?c div zH) \<alpha> = poly ?c \<alpha> / poly zH \<alpha>" using zH_chal[OF \<alpha>] by (simp add: field_simps)
  then show ?thesis by (simp add: poly_evalP evalV_list[OF vars])
qed

theorem acip_hvzk:
  assumes true1: "\<forall>h\<in>H. evalV C1 a h = 0" and vars1: "vars_lt C1 k"
    and true2: "(\<Sum>h\<in>H. evalV C2 a h) = 0" and vars2: "vars_lt C2 k"
    and DN: "N \<le> D" and N2: "2 \<le> N" and \<alpha>1: "\<alpha>1 \<in> chal" and \<alpha>2: "\<alpha>2 \<in> chal"
  shows "acip_view C1 C2 k a D \<beta> \<alpha>1 \<alpha>2 = acip_sim C1 C2 k D \<beta> \<alpha>1 \<alpha>2"
proof -
  let ?es = "\<lambda>\<rho>s \<alpha>. map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k]"
  let ?ps = "\<lambda>\<rho>s. map (\<lambda>i. (poly (renc (a i) (\<rho>s ! i)) \<alpha>1, poly (renc (a i) (\<rho>s ! i)) \<alpha>2)) [0..<k]"
  have inner: "map_pmf (\<lambda>g.
     ((?es \<rho>s \<alpha>1, poly (evalP C1 (\<lambda>i. renc (a i) (\<rho>s ! i)) div zH) \<alpha>1),
      (let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C2 ah)
       in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>2) [0..<k], poly g \<alpha>2,
           poly (f div zH) \<alpha>2, poly (f mod zH div [:0, 1:]) \<alpha>2)))) (upoly (Suc D))
     = map_pmf (Pair (map fst (?ps \<rho>s), evalV C1 (\<lambda>i _. map fst (?ps \<rho>s) ! i) \<alpha>1 / poly zH \<alpha>1))
         (ip_sim_inner C2 \<beta> \<alpha>2 (map snd (?ps \<rho>s)))" for \<rho>s
  proof -
    have fst_ps: "map fst (?ps \<rho>s) = ?es \<rho>s \<alpha>1" and snd_ps: "map snd (?ps \<rho>s) = ?es \<rho>s \<alpha>2" by simp_all
    have "map_pmf (\<lambda>g.
     ((?es \<rho>s \<alpha>1, poly (evalP C1 (\<lambda>i. renc (a i) (\<rho>s ! i)) div zH) \<alpha>1),
      (let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C2 ah)
       in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>2) [0..<k], poly g \<alpha>2,
           poly (f div zH) \<alpha>2, poly (f mod zH div [:0, 1:]) \<alpha>2)))) (upoly (Suc D))
       = map_pmf (Pair (?es \<rho>s \<alpha>1, poly (evalP C1 (\<lambda>i. renc (a i) (\<rho>s ! i)) div zH) \<alpha>1))
           (map_pmf (\<lambda>g. let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C2 ah)
             in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>2) [0..<k], poly g \<alpha>2,
                 poly (f div zH) \<alpha>2, poly (f mod zH div [:0, 1:]) \<alpha>2)) (upoly (Suc D)))"
      by (simp only: pmf.map_comp comp_def)
    also have "\<dots> = map_pmf (Pair (?es \<rho>s \<alpha>1, poly (evalP C1 (\<lambda>i. renc (a i) (\<rho>s ! i)) div zH) \<alpha>1))
           (ip_sim_inner C2 \<beta> \<alpha>2 (?es \<rho>s \<alpha>2))"
      by (simp only: ip_inner[OF true2 vars2 DN \<alpha>2])
    finally show ?thesis by (simp only: fst_ps snd_ps ac_quot[OF true1 vars1 \<alpha>1])
  qed
  have "acip_view C1 C2 k a D \<beta> \<alpha>1 \<alpha>2 = bind_pmf (replicate_pmf k (upoly N)) (\<lambda>\<rho>s.
          map_pmf (Pair (map fst (?ps \<rho>s), evalV C1 (\<lambda>i _. map fst (?ps \<rho>s) ! i) \<alpha>1 / poly zH \<alpha>1))
            (ip_sim_inner C2 \<beta> \<alpha>2 (map snd (?ps \<rho>s))))"
    unfolding acip_view_def inner by (rule refl)
  also have "\<dots> = bind_pmf (map_pmf ?ps (replicate_pmf k (upoly N))) (\<lambda>ps.
          map_pmf (Pair (map fst ps, evalV C1 (\<lambda>i _. map fst ps ! i) \<alpha>1 / poly zH \<alpha>1))
            (ip_sim_inner C2 \<beta> \<alpha>2 (map snd ps)))"
    by (simp only: bind_map_pmf comp_def)
  also have "\<dots> = acip_sim C1 C2 k D \<beta> \<alpha>1 \<alpha>2"
    by (simp only: eval2_rencs[OF \<alpha>1 \<alpha>2 N2] acip_sim_def)
  finally show ?thesis .
qed

section \<open>\<open>\<Pi>\<^sub>L\<^sub>2\<close>\<close>

text \<open>Variables \<open>0..k-1\<close> hold the witness vectors \<open>\<^bold>a\<^sub>i\<close>, variables \<open>k..2k-1\<close> the bit
  vectors \<open>\<^bold>u\<^sub>i\<close> sent by the prover; both are masked.\<close>

definition l2_ac_circ :: "nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a circ" where
  "l2_ac_circ k B \<gamma> =
     map (\<lambda>i. (smult (\<gamma> ^ i) 1, [k + i, k + i])) [0..<k]
     @ map (\<lambda>i. (smult (- (\<gamma> ^ i)) (Ecd (l2_cvec B)), [k + i])) [0..<k]"

definition l2_ip_circ :: "nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a circ" where
  "l2_ip_circ k B \<gamma> =
     map (\<lambda>i. (smult (\<gamma> ^ i) 1, [i, i])) [0..<k]
     @ map (\<lambda>i. (smult (- (\<gamma> ^ i)) (Ecd (l2_bvec B)), [k + i])) [0..<k]"

lemma vars_l2_circ: "vars_lt (l2_ac_circ k B \<gamma>) (2 * k)" "vars_lt (l2_ip_circ k B \<gamma>) (2 * k)"
  by (auto simp: vars_lt_def l2_ac_circ_def l2_ip_circ_def)

lemma evalP_l2_ac_circ: "evalP (l2_ac_circ k B \<gamma>) A = l2_ac k B (\<lambda>i. A (k + i)) \<gamma>"
  by (simp add: l2_ac_circ_def evalP_def l2_ac_def interv_sum_list_conv_sum_set_nat
      atLeast0LessThan sum_subtractf sum_negf right_diff_distrib smult_diff_right mult_ac)

lemma evalP_l2_ip_circ: "evalP (l2_ip_circ k B \<gamma>) A = l2_ip k B A (\<lambda>i. A (k + i)) \<gamma>"
  by (simp add: l2_ip_circ_def evalP_def l2_ip_def interv_sum_list_conv_sum_set_nat
      atLeast0LessThan sum_subtractf sum_negf smult_diff_right power2_eq_square mult_ac)

lemma evalV_l2_ac_circ:
  "evalV (l2_ac_circ k B \<gamma>) a x
     = (\<Sum>i<k. \<gamma> ^ i * (a (k + i) x * a (k + i) x - poly (Ecd (l2_cvec B)) x * a (k + i) x))"
  by (simp add: l2_ac_circ_def evalV_def interv_sum_list_conv_sum_set_nat
      atLeast0LessThan sum_subtractf sum_negf right_diff_distrib mult_ac)

lemma evalV_l2_ip_circ:
  "evalV (l2_ip_circ k B \<gamma>) a x
     = (\<Sum>i<k. \<gamma> ^ i * (a i x * a i x - poly (Ecd (l2_bvec B)) x * a (k + i) x))"
  by (simp add: l2_ip_circ_def evalV_def interv_sum_list_conv_sum_set_nat
      atLeast0LessThan sum_subtractf sum_negf right_diff_distrib mult_ac)

theorem l2_hvzk:
  assumes bits: "\<And>i h. i < k \<Longrightarrow> h \<in> H \<Longrightarrow> a (k + i) h * (a (k + i) h - l2_cvec B h) = 0"
    and norm: "\<And>i. i < k \<Longrightarrow> (\<Sum>h\<in>H. a i h * a i h) = (\<Sum>h\<in>H. l2_bvec B h * a (k + i) h)"
    and DN: "N \<le> D" and N2: "2 \<le> N" and \<alpha>1: "\<alpha>1 \<in> chal" and \<alpha>2: "\<alpha>2 \<in> chal"
  shows "acip_view (l2_ac_circ k B \<gamma>) (l2_ip_circ k B \<gamma>) (2 * k) a D \<beta> \<alpha>1 \<alpha>2
           = acip_sim (l2_ac_circ k B \<gamma>) (l2_ip_circ k B \<gamma>) (2 * k) D \<beta> \<alpha>1 \<alpha>2"
proof (rule acip_hvzk[OF _ vars_l2_circ(1) _ vars_l2_circ(2) DN N2 \<alpha>1 \<alpha>2])
  show "\<forall>h\<in>H. evalV (l2_ac_circ k B \<gamma>) a h = 0"
  proof
    fix h assume h: "h \<in> H"
    have "evalV (l2_ac_circ k B \<gamma>) a h = (\<Sum>i<k. \<gamma> ^ i * (a (k + i) h * (a (k + i) h - l2_cvec B h)))"
      by (simp add: evalV_l2_ac_circ poly_Ecd[OF h] algebra_simps)
    also have "\<dots> = 0"
    proof (rule sum.neutral, intro ballI)
      fix i assume "i \<in> {..<k}"
      then have "a (k + i) h * (a (k + i) h - l2_cvec B h) = 0" using bits[of i h] h by simp
      then show "\<gamma> ^ i * (a (k + i) h * (a (k + i) h - l2_cvec B h)) = 0" by simp
    qed
    finally show "evalV (l2_ac_circ k B \<gamma>) a h = 0" .
  qed
  have "(\<Sum>h\<in>H. evalV (l2_ip_circ k B \<gamma>) a h)
      = (\<Sum>i<k. \<gamma> ^ i * ((\<Sum>h\<in>H. a i h * a i h) - (\<Sum>h\<in>H. l2_bvec B h * a (k + i) h)))"
  proof -
    have "(\<Sum>h\<in>H. evalV (l2_ip_circ k B \<gamma>) a h)
        = (\<Sum>h\<in>H. \<Sum>i<k. \<gamma> ^ i * (a i h * a i h - l2_bvec B h * a (k + i) h))"
      by (rule sum.cong[OF refl]) (simp add: evalV_l2_ip_circ poly_Ecd)
    also have "\<dots> = (\<Sum>i<k. \<gamma> ^ i * ((\<Sum>h\<in>H. a i h * a i h) - (\<Sum>h\<in>H. l2_bvec B h * a (k + i) h)))"
      by (subst sum.swap) (rule sum.cong[OF refl], simp add: sum_subtractf right_diff_distrib flip: sum_distrib_left)
    finally show ?thesis .
  qed
  also have "\<dots> = 0" using norm by simp
  finally show "(\<Sum>h\<in>H. evalV (l2_ip_circ k B \<gamma>) a h) = 0" .
qed

end

end
