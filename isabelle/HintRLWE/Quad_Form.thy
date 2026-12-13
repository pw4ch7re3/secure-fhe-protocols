(*  Title:      Quad_Form.thy
    Quadratic forms of real symmetric matrices on R^n, positive definiteness, the
    inverse of a positive definite matrix, and the lower eigenvalue bound.
*)

theory Quad_Form
  imports Lattice_Sums
begin

definition qf :: "real^'n::finite^'n \<Rightarrow> real^'n \<Rightarrow> real" where
  "qf A x = x \<bullet> (A *v x)"

definition symm :: "real^'n::finite^'n \<Rightarrow> bool" where
  "symm A \<longleftrightarrow> transpose A = A"

definition pd :: "real^'n::finite^'n \<Rightarrow> bool" where
  "pd A \<longleftrightarrow> symm A \<and> (\<forall>x. x \<noteq> 0 \<longrightarrow> 0 < qf A x)"

lemma inner_transpose:
  fixes A :: "real^'n::finite^'n"
  shows "x \<bullet> (A *v y) = (transpose A *v x) \<bullet> y"
  by (simp only: transpose_matrix_vector dot_lmul_matrix)

lemma symm_inner: "symm A \<Longrightarrow> x \<bullet> (A *v y) = (A *v x) \<bullet> y"
  by (simp add: inner_transpose symm_def)

lemma symm_inner': "symm A \<Longrightarrow> x \<bullet> (A *v y) = y \<bullet> (A *v x)"
  using symm_inner[of A x y] inner_commute[of "A *v x" y] by simp

lemma qf_add:
  assumes "symm A" shows "qf A (x + y) = qf A x + 2 * (x \<bullet> (A *v y)) + qf A y"
proof -
  have e: "y \<bullet> (A *v x) = x \<bullet> (A *v y)" using symm_inner'[OF assms, of y x] .
  show ?thesis unfolding qf_def
    by (simp add: matrix_vector_right_distrib inner_add_left inner_add_right e)
qed

lemma qf_diff:
  assumes "symm A" shows "qf A (x - y) = qf A x - 2 * (x \<bullet> (A *v y)) + qf A y"
proof -
  have e: "y \<bullet> (A *v x) = x \<bullet> (A *v y)" using symm_inner'[OF assms, of y x] .
  show ?thesis unfolding qf_def
    by (simp add: matrix_vector_mult_diff_distrib inner_diff_left inner_diff_right e)
qed

lemma qf_scaleR: "qf A (c *\<^sub>R x) = c\<^sup>2 * qf A x"
  unfolding qf_def by (simp add: matrix_vector_mult_scaleR power2_eq_square)

lemma qf_zero [simp]: "qf A 0 = 0"
  by (simp add: qf_def)

lemma qf_mat_add: "qf (A + B) x = qf A x + qf B x"
  unfolding qf_def by (simp add: matrix_vector_mult_add_rdistrib inner_add_right)

lemma qf_mat_diff: "qf (A - B) x = qf A x - qf B x"
  unfolding qf_def by (simp add: matrix_vector_mult_diff_rdistrib inner_diff_right)

lemma qf_scaleR_mat: "qf (c *\<^sub>R A) x = c * qf A x"
  unfolding qf_def by (simp add: scaleR_matrix_vector_assoc[symmetric])

lemma qf_id [simp]: "qf (mat 1) x = x \<bullet> x"
  by (simp add: qf_def)

lemma symm_add: "symm A \<Longrightarrow> symm B \<Longrightarrow> symm (A + B)"
  by (simp add: symm_def transpose_def vec_eq_iff)

lemma symm_diff: "symm A \<Longrightarrow> symm B \<Longrightarrow> symm (A - B)"
  by (simp add: symm_def transpose_def vec_eq_iff)

lemma symm_scaleR: "symm A \<Longrightarrow> symm (c *\<^sub>R A)"
  by (simp add: symm_def transpose_def vec_eq_iff)

lemma symm_id [simp]: "symm (mat 1)"
  by (simp add: symm_def transpose_mat)

lemma continuous_on_qf [continuous_intros]: "continuous_on T (qf A)"
  unfolding qf_def by (intro continuous_intros continuous_on_compose2[OF linear_continuous_on[OF matrix_vector_mul_bounded_linear]]) auto

section \<open>The lower eigenvalue bound\<close>

lemma pd_lower:
  assumes A: "pd A"
  obtains l where "0 < l" "\<And>x. l * (x \<bullet> x) \<le> qf A x"
proof -
  have sph: "compact (sphere (0::real^'n) 1)" "sphere (0::real^'n) 1 \<noteq> {}"
    by (rule compact_sphere) (metis empty_iff mem_sphere_0 norm_axis_1)
  obtain x0 where x0: "x0 \<in> sphere 0 1" "\<And>y. y \<in> sphere 0 1 \<Longrightarrow> qf A x0 \<le> qf A y"
    using continuous_attains_inf[OF sph continuous_on_qf] by blast
  have "x0 \<noteq> 0" using x0(1) by auto
  then have l: "0 < qf A x0" using A by (auto simp: pd_def)
  have "qf A x0 * (x \<bullet> x) \<le> qf A x" for x
  proof (cases "x = 0")
    case False
    define u where "u = (1 / norm x) *\<^sub>R x"
    have u: "u \<in> sphere 0 1" using False by (simp add: u_def)
    have x_eq: "x = norm x *\<^sub>R u" using False by (simp add: u_def)
    have "qf A x = (norm x)\<^sup>2 * qf A u" by (subst x_eq) (rule qf_scaleR)
    moreover have "x \<bullet> x = (norm x)\<^sup>2" by (simp add: power2_norm_eq_inner)
    moreover have "qf A x0 \<le> qf A u" using x0(2)[OF u] .
    ultimately show ?thesis by (metis mult.commute mult_right_mono zero_le_power2)
  qed simp
  with l that show ?thesis by blast
qed

section \<open>Inverse of a positive definite matrix\<close>

definition minv :: "real^'n::finite^'n \<Rightarrow> real^'n^'n" where
  "minv A = (SOME B. B ** A = mat 1)"

lemma pd_kernel: "pd A \<Longrightarrow> A *v x = 0 \<Longrightarrow> x = 0"
  by (metis inner_zero_right less_irrefl pd_def qf_def)

lemma pd_minv:
  assumes A: "pd A"
  shows "minv A ** A = mat 1" "A ** minv A = mat 1"
proof -
  have "\<exists>B. B ** A = mat 1"
    using matrix_left_invertible_ker pd_kernel[OF A] by blast
  then show l: "minv A ** A = mat 1" unfolding minv_def by (rule someI_ex)
  then show "A ** minv A = mat 1" by (simp add: matrix_left_right_inverse)
qed

lemma pd_minv_vec:
  assumes A: "pd A"
  shows "minv A *v (A *v x) = x" "A *v (minv A *v x) = x"
  by (simp_all add: matrix_vector_mul_assoc pd_minv[OF A])

lemma left_inverse_unique:
  fixes A B C :: "real^'n::finite^'n"
  assumes "B ** A = mat 1" "A ** C = mat 1"
  shows "B = C"
proof -
  have "B = B ** (A ** C)" using assms(2) by simp
  also have "\<dots> = (B ** A) ** C" by (rule matrix_mul_assoc)
  finally show ?thesis using assms(1) by simp
qed

lemma symm_minv:
  assumes A: "pd A"
  shows "symm (minv A)"
proof -
  have sA: "transpose A = A" using A by (simp add: pd_def symm_def)
  have "transpose (minv A) ** A = transpose (A ** minv A)"
    by (simp add: matrix_transpose_mul sA)
  also have "\<dots> = mat 1" by (simp add: pd_minv[OF A] transpose_mat)
  finally have "transpose (minv A) = minv A"
    by (rule left_inverse_unique) (rule pd_minv(2)[OF A])
  then show ?thesis by (simp add: symm_def)
qed

lemma pd_minv_pd:
  fixes A :: "real^'n::finite^'n"
  assumes A: "pd A"
  shows "pd (minv A)"
  unfolding pd_def
proof (intro conjI allI impI)
  show "symm (minv A)" by (rule symm_minv[OF A])
  fix x :: "real^'n" assume x: "x \<noteq> 0"
  define y where "y = minv A *v x"
  have xy: "x = A *v y" by (simp add: y_def pd_minv_vec[OF A])
  have "y \<noteq> 0" using x xy by auto
  then have "0 < qf A y" using A by (simp add: pd_def)
  also have "qf A y = qf (minv A) x"
  proof -
    have "qf A y = y \<bullet> x" by (simp add: qf_def xy)
    also have "\<dots> = x \<bullet> (minv A *v x)" by (simp add: y_def inner_commute)
    finally show ?thesis by (simp add: qf_def)
  qed
  finally show "0 < qf (minv A) x" .
qed

lemma pd_qf_pos: "pd A \<Longrightarrow> 0 \<le> qf A x"
  by (cases "x = 0") (auto simp: pd_def intro: less_imp_le)

end
