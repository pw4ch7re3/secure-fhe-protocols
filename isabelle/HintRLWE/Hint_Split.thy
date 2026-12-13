(*  Title:      Hint_Split.thy
    Parameter conditions of Theorem 1.  With p = 1/sigma^2, a = 1/sigma_s^2, b = 1/sigma_f^2
    and an operator-norm bound |C x| <= B |x|, the condition a + b B^2 <= p/2 gives
    Qh <= (p/2) I; then Q2 = (Qh^-1 - sigma^2 I)^-1 exists, satisfies the convolution
    identity (p I)^-1 + Q2^-1 = Qh^-1, and p I + Q2 <= 2 p I, so smoothing at any
    t < sigma / sqrt 2 applies.
*)

theory Hint_Split
  imports Hint_Cond
begin

section \<open>Loewner-order bounds for inverses\<close>

lemma cs_qf:
  fixes A :: "real^'n::finite^'n"
  assumes sA: "symm A" and psd: "\<And>x. 0 \<le> qf A x"
  shows "(u \<bullet> (A *v v))\<^sup>2 \<le> qf A u * qf A v"
proof -
  define \<beta> where "\<beta> = u \<bullet> (A *v v)"
  define U where "U = qf A u"
  define V where "V = qf A v"
  have quad: "0 \<le> U - 2 * l * \<beta> + l\<^sup>2 * V" for l
  proof -
    have "0 \<le> qf A (u - l *\<^sub>R v)" by (rule psd)
    also have "\<dots> = U - 2 * l * \<beta> + l\<^sup>2 * V"
      by (simp add: qf_diff[OF sA] qf_scaleR U_def V_def \<beta>_def matrix_vector_mult_scaleR)
    finally show ?thesis .
  qed
  have V0: "0 \<le> V" by (simp add: V_def psd)
  show ?thesis
  proof (cases "V = 0")
    case True
    have "\<beta> = 0"
    proof (rule ccontr)
      assume b: "\<beta> \<noteq> 0"
      have "0 \<le> U - 2 * ((U + 1) / (2 * \<beta>)) * \<beta>" using quad[of "(U + 1) / (2 * \<beta>)"] True by simp
      also have "\<dots> = - 1" using b by (simp add: field_simps)
      finally show False by simp
    qed
    then show ?thesis using True by (simp add: \<beta>_def U_def V_def)
  next
    case False
    then have Vp: "0 < V" using V0 by simp
    have "0 \<le> U - 2 * (\<beta> / V) * \<beta> + (\<beta> / V)\<^sup>2 * V" by (rule quad)
    also have "\<dots> = U - \<beta>\<^sup>2 / V" using Vp by (simp add: field_simps power2_eq_square)
    finally have "\<beta>\<^sup>2 / V \<le> U" by simp
    then have "\<beta>\<^sup>2 \<le> U * V" using Vp by (simp add: field_simps)
    then show ?thesis by (simp add: \<beta>_def U_def V_def)
  qed
qed

lemma qf_minv:
  assumes A: "pd A"
  shows "qf (minv A) (A *v x) = qf A x"
  by (simp add: qf_def pd_minv_vec[OF A] inner_commute)

lemma minv_upper:
  fixes A :: "real^'n::finite^'n"
  assumes A: "pd A" and c: "0 < c" and lo: "\<And>x. c * (x \<bullet> x) \<le> qf A x"
  shows "c * qf (minv A) y \<le> y \<bullet> y"
proof -
  define x where "x = minv A *v y"
  have y: "y = A *v x" by (simp add: x_def pd_minv_vec[OF A])
  define q where "q = qf A x"
  define W where "W = (A *v x) \<bullet> (A *v x)"
  have q0: "0 \<le> q" by (simp add: q_def pd_qf_pos[OF A])
  have cs: "q\<^sup>2 \<le> (x \<bullet> x) * W"
    unfolding q_def W_def qf_def by (rule Cauchy_Schwarz_ineq)
  have "c * q \<le> W"
  proof (cases "q = 0")
    case True then show ?thesis by (simp add: W_def)
  next
    case False
    then have qp: "0 < q" using q0 by simp
    have "c * q\<^sup>2 \<le> c * (x \<bullet> x) * W" using cs c by (simp add: mult_left_mono mult.assoc)
    also have "\<dots> \<le> q * W"
      using lo[of x] by (intro mult_right_mono) (simp_all add: q_def W_def)
    finally have "q * (c * q) \<le> q * W" by (simp add: power2_eq_square ac_simps)
    then show ?thesis using qp by simp
  qed
  then show ?thesis by (simp add: y qf_minv[OF A] q_def W_def)
qed

lemma minv_lower:
  fixes A :: "real^'n::finite^'n"
  assumes A: "pd A" and d: "0 < d" and up: "\<And>x. qf A x \<le> d * (x \<bullet> x)"
  shows "y \<bullet> y \<le> d * qf (minv A) y"
proof -
  have sA: "symm A" using A by (simp add: pd_def)
  define x where "x = minv A *v y"
  have y: "y = A *v x" by (simp add: x_def pd_minv_vec[OF A])
  define q where "q = qf A x"
  define W where "W = (A *v x) \<bullet> (A *v x)"
  have W0: "0 \<le> W" by (simp add: W_def)
  have q0: "0 \<le> q" by (simp add: q_def pd_qf_pos[OF A])
  have "W\<^sup>2 \<le> q * qf A (A *v x)"
  proof -
    have "x \<bullet> (A *v (A *v x)) = W" by (simp add: W_def symm_inner[OF sA])
    then show ?thesis
      using cs_qf[OF sA pd_qf_pos[OF A], of x "A *v x"] by (simp add: q_def)
  qed
  also have "\<dots> \<le> q * (d * W)"
    using up[of "A *v x"] q0 by (intro mult_left_mono) (simp_all add: W_def)
  finally have "W * W \<le> W * (d * q)" by (simp add: power2_eq_square ac_simps)
  then have "W \<le> d * q"
    using W0 d q0 by (cases "W = 0") simp_all
  then show ?thesis by (simp add: y qf_minv[OF A] q_def W_def)
qed

section \<open>One secret component: the hint split\<close>

locale hint_split = hint_cond a b c
  for a b :: real and c :: "'n::finite \<Rightarrow> 'n \<Rightarrow> int" +
  fixes p B :: real
  assumes p: "0 < p" and B0: "0 \<le> B"
    and opnorm: "\<And>x. norm (Cm *v x) \<le> B * norm x"
    and cond: "a + b * B\<^sup>2 \<le> p / 2"
begin

definition Kh :: "real^'n^'n" where "Kh = minv Qh"
definition D :: "real^'n^'n" where "D = Kh - (1 / p) *\<^sub>R mat 1"
definition Q2 :: "real^'n^'n" where "Q2 = minv D"

lemma qf_Qh_upper: "qf Qh x \<le> (p / 2) * (x \<bullet> x)"
proof -
  have "(Cm *v x) \<bullet> (Cm *v x) \<le> B\<^sup>2 * (x \<bullet> x)"
  proof -
    have "norm (Cm *v x) ^ 2 \<le> (B * norm x) ^ 2"
      using opnorm[of x] by (intro power_mono) simp_all
    then show ?thesis by (simp add: power2_norm_eq_inner power_mult_distrib)
  qed
  then have "qf Qh x \<le> a * (x \<bullet> x) + b * (B\<^sup>2 * (x \<bullet> x))"
    using b by (simp add: qf_Qh mult_left_mono)
  also have "\<dots> = (a + b * B\<^sup>2) * (x \<bullet> x)" by (simp add: algebra_simps)
  also have "\<dots> \<le> (p / 2) * (x \<bullet> x)" using cond by (intro mult_right_mono) simp_all
  finally show ?thesis .
qed

lemma qf_Kh_lower: "(2 / p) * (y \<bullet> y) \<le> qf Kh y"
proof -
  have "y \<bullet> y \<le> (p / 2) * qf Kh y"
    unfolding Kh_def by (rule minv_lower[OF pdQh _ qf_Qh_upper]) (use p in simp)
  then show ?thesis using p by (simp add: field_simps)
qed

lemma pdD: "pd D"
  unfolding pd_def
proof (intro conjI allI impI)
  show "symm D" unfolding D_def Kh_def
    by (intro symm_diff symm_minv[OF pdQh] symm_scaleR symm_id)
  fix y :: "real^'n" assume "y \<noteq> 0"
  have "qf D y = qf Kh y - (1 / p) * (y \<bullet> y)" by (simp add: D_def qf_mat_diff qf_scaleR_mat)
  moreover have "(2 / p) * (y \<bullet> y) \<le> qf Kh y" by (rule qf_Kh_lower)
  moreover have "0 < (1 / p) * (y \<bullet> y)" using p \<open>y \<noteq> 0\<close> by simp
  moreover have "(2 / p) * (y \<bullet> y) = 2 * ((1 / p) * (y \<bullet> y))" by simp
  ultimately show "0 < qf D y" by linarith
qed

lemma qf_D_lower: "(1 / p) * (y \<bullet> y) \<le> qf D y"
proof -
  have "qf D y = qf Kh y - (1 / p) * (y \<bullet> y)" by (simp add: D_def qf_mat_diff qf_scaleR_mat)
  moreover have "(2 / p) * (y \<bullet> y) \<le> qf Kh y" by (rule qf_Kh_lower)
  moreover have "(2 / p) * (y \<bullet> y) = 2 * ((1 / p) * (y \<bullet> y))" by simp
  ultimately show ?thesis by linarith
qed

lemma pdQ2: "pd Q2" unfolding Q2_def by (rule pd_minv_pd[OF pdD])

lemma qf_Q2_upper: "qf Q2 y \<le> p * (y \<bullet> y)"
proof -
  have "(1 / p) * qf Q2 y \<le> y \<bullet> y"
    unfolding Q2_def by (rule minv_upper[OF pdD _ qf_D_lower]) (use p in simp)
  then show ?thesis using p by (simp add: field_simps)
qed

lemma H: "p *\<^sub>R (minv (p *\<^sub>R mat 1 + Q2) *v (Q2 *v v)) = Qh *v v"
proof -
  define Q3 where "Q3 = p *\<^sub>R mat 1 + Q2"
  have pdQ3: "pd Q3" unfolding Q3_def by (intro pd_add pd_scaleR[OF pd_id p] pdQ2)
  have DQ: "D *v (Qh *v v) = v - (1 / p) *\<^sub>R (Qh *v v)"
    by (simp add: D_def Kh_def matrix_vector_mult_diff_rdistrib pd_minv_vec[OF pdQh]
                  scaleR_matrix_vector_assoc[symmetric])
  have "Qh *v v = Q2 *v (D *v (Qh *v v))" by (simp add: Q2_def pd_minv_vec[OF pdD])
  also have "\<dots> = Q2 *v v - (1 / p) *\<^sub>R (Q2 *v (Qh *v v))"
    by (simp add: DQ matrix_vector_mult_diff_distrib matrix_vector_mult_scaleR)
  finally have e: "Q2 *v v = Qh *v v + (1 / p) *\<^sub>R (Q2 *v (Qh *v v))" by (metis diff_add_cancel)
  have "Q3 *v (Qh *v v) = p *\<^sub>R (Qh *v v) + Q2 *v (Qh *v v)"
    by (simp add: Q3_def matrix_vector_mult_add_rdistrib scaleR_matrix_vector_assoc[symmetric])
  also have "\<dots> = p *\<^sub>R (Q2 *v v)" using p by (simp add: e scaleR_add_right)
  finally have "Q2 *v v = (1 / p) *\<^sub>R (Q3 *v (Qh *v v))" using p by simp
  then have "minv Q3 *v (Q2 *v v) = (1 / p) *\<^sub>R (Qh *v v)"
    by (simp add: matrix_vector_mult_scaleR pd_minv_vec[OF pdQ3])
  then show ?thesis using p by (simp add: Q3_def)
qed

lemma conv_ok: "conv_setup p Q2 Qh"
  by (unfold_locales) (rule p, rule pdQ2, rule pdQh, rule H)

lemma wide:
  assumes t: "0 < t" "2 * p * t\<^sup>2 < 1"
  shows "pd (mat 1 - t\<^sup>2 *\<^sub>R conv_setup.Q3 p Q2)"
  unfolding pd_def
proof (intro conjI allI impI)
  have "symm (conv_setup.Q3 p Q2)"
    by (rule conv_setup.symQ3[OF conv_ok])
  then show "symm (mat 1 - t\<^sup>2 *\<^sub>R conv_setup.Q3 p Q2)"
    by (intro symm_diff symm_id symm_scaleR)
  fix y :: "real^'n" assume y: "y \<noteq> 0"
  have q3: "qf (conv_setup.Q3 p Q2) y = p * (y \<bullet> y) + qf Q2 y"
    by (simp add: conv_setup.Q3_def[OF conv_ok] qf_mat_add qf_scaleR_mat)
  have "t\<^sup>2 * qf (conv_setup.Q3 p Q2) y \<le> t\<^sup>2 * (2 * p * (y \<bullet> y))"
    using qf_Q2_upper[of y] by (intro mult_left_mono) (simp_all add: q3)
  also have "\<dots> < y \<bullet> y" using t y
    by (simp add: mult.assoc[symmetric] mult.commute[of "t\<^sup>2"])
  finally show "0 < qf (mat 1 - t\<^sup>2 *\<^sub>R conv_setup.Q3 p Q2) y"
    by (simp add: qf_mat_diff qf_scaleR_mat)
qed

text \<open>The reduction's sampler for this component: hint first, then the shift s1.\<close>

definition red_shift :: "(('n \<Rightarrow> int) \<times> ('n \<Rightarrow> int)) spmf" where
  "red_shift = bind_spmf hdist (\<lambda>k. map_spmf (Pair k) (dgauss Q2 (mu k)))"

definition red_joint :: "(('n \<Rightarrow> int) \<times> ('n \<Rightarrow> int)) spmf" where
  "red_joint = bind_spmf red_shift (\<lambda>(k, y).
      map_spmf (\<lambda>s0. (k, \<lambda>i. s0 i + y i)) (dgauss (p *\<^sub>R mat 1) 0))"

lemma red_joint_eq:
  "red_joint = bind_spmf hdist (\<lambda>k. map_spmf (Pair k) (conv_setup.conv p Q2 (mu k)))"
  unfolding red_joint_def red_shift_def conv_setup.conv_def[OF conv_ok]
  by (simp add: bind_spmf_assoc bind_map_spmf map_bind_spmf o_def spmf.map_comp)

theorem split_dominates:
  assumes t: "0 < t" "2 * p * t\<^sup>2 < 1" and e: "eps1 t \<le> 1"
  shows "dominates (((1 - eps1 t) / (1 + eps1 t)) ^ CARD('n)) red_joint joint"
proof -
  have "dominates (((1 - eps1 t) / (1 + eps1 t)) ^ CARD('n))
         (bind_spmf hdist (\<lambda>k. map_spmf (Pair k) (conv_setup.conv p Q2 (mu k))))
         (bind_spmf hdist (\<lambda>k. map_spmf (Pair k) (dgauss Qh (mu k))))"
  proof (rule dominates_bind_right)
    fix k
    show "dominates (((1 - eps1 t) / (1 + eps1 t)) ^ CARD('n))
            (map_spmf (Pair k) (conv_setup.conv p Q2 (mu k))) (map_spmf (Pair k) (dgauss Qh (mu k)))"
      by (rule dominates_map[OF conv_setup.conv_dominates[OF conv_ok t(1) wide[OF t] e]])
         (use e eps1_nonneg[OF t(1)] in simp)
  qed (use e eps1_nonneg[OF t(1)] in simp)
  then show ?thesis by (simp add: red_joint_eq joint_decomp[symmetric])
qed

lemma lossless_red_shift [simp]: "lossless_spmf red_shift"
  by (simp add: red_shift_def)

lemma lossless_red_joint [simp]: "lossless_spmf red_joint"
  by (simp add: red_joint_def split_def)

lemma map_fst_red_shift: "map_spmf fst red_shift = hdist"
proof -
  have "map_spmf fst (map_spmf (Pair k) (dgauss Q2 (mu k))) = return_spmf k" for k
    by (simp add: spmf.map_comp o_def map_spmf_conv_bind_spmf bind_spmf_const lossless_weight_spmfD)
  then show ?thesis by (simp add: red_shift_def map_bind_spmf o_def)
qed

end

end
