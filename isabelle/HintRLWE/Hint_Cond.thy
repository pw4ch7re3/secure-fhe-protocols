(*  Title:      Hint_Cond.thy
    The joint law of a discrete Gaussian secret s and an integer hint h = C s + f with
    discrete Gaussian f: conditioned on h, s is the discrete Gaussian with precision
    Qh = a I + b C^T C and centre mu(h) = b Qh^-1 C^T h  (a = 1/sigma_s^2, b = 1/sigma_f^2).
*)

theory Hint_Cond
  imports Conv
begin

section \<open>Joint distributions with a first component\<close>

lemma spmf_bind_Pair:
  "spmf (bind_spmf p (\<lambda>a'. map_spmf (Pair a') (f a'))) (a, b) = spmf p a * spmf (f a) b"
proof -
  have "ennreal (spmf (bind_spmf p (\<lambda>a'. map_spmf (Pair a') (f a'))) (a, b))
      = (\<integral>\<^sup>+a'. ennreal (spmf p a') * ennreal (spmf (map_spmf (Pair a') (f a')) (a, b)) \<partial>count_space UNIV)"
    by (simp add: ennreal_spmf_bind nn_integral_measure_spmf)
  also have "\<dots> = (\<integral>\<^sup>+a'. ennreal (spmf p a * spmf (f a) b) * indicator {a} a' \<partial>count_space UNIV)"
  proof (intro nn_integral_cong)
    fix a'
    show "ennreal (spmf p a') * ennreal (spmf (map_spmf (Pair a') (f a')) (a, b))
        = ennreal (spmf p a * spmf (f a) b) * indicator {a} a'"
    proof (cases "a' = a")
      case True
      have "spmf (map_spmf (Pair a) (f a)) (Pair a b) = spmf (f a) b"
        by (rule spmf_map_inj') (simp add: inj_on_def)
      then show ?thesis using True by (simp add: ennreal_mult)
    next
      case False
      then have "spmf (map_spmf (Pair a') (f a')) (a, b) = 0" by (intro spmf_map_outside) auto
      then show ?thesis using False by simp
    qed
  qed
  also have "\<dots> = ennreal (spmf p a * spmf (f a) b)"
    by (simp add: nn_integral_cmult_indicator)
  finally show ?thesis by simp
qed

lemma spmf_map_fst_sum:
  "ennreal (spmf (map_spmf fst J) k) = (\<integral>\<^sup>+x. ennreal (spmf J (k, x)) \<partial>count_space UNIV)"
proof -
  have b: "bij_betw (Pair k) UNIV (fst -` {k})"
    by (auto simp: bij_betw_def inj_on_def image_def)
  have "ennreal (spmf (map_spmf fst J) k) = emeasure (measure_spmf J) (fst -` {k})"
    by (rule ennreal_spmf_map)
  also have "\<dots> = (\<integral>\<^sup>+y. ennreal (spmf J y) \<partial>count_space (fst -` {k}))"
    by (rule nn_integral_spmf[symmetric])
  also have "\<dots> = (\<integral>\<^sup>+x. ennreal (spmf J (k, x)) \<partial>count_space UNIV)"
    by (rule nn_integral_bij_count_space[OF b, symmetric])
  finally show ?thesis .
qed

lemma bind_fst_Pair:
  assumes J: "\<And>k x. spmf J (k, x) = A k * spmf (B k) x"
    and lB: "\<And>k. lossless_spmf (B k)" and A0: "\<And>k. 0 \<le> A k"
  shows "J = bind_spmf (map_spmf fst J) (\<lambda>k. map_spmf (Pair k) (B k))"
proof (rule spmf_eqI)
  fix z :: "'a \<times> 'b"
  obtain k x where z: "z = (k, x)" by (cases z)
  have "ennreal (spmf (map_spmf fst J) k) = (\<integral>\<^sup>+x. ennreal (A k) * ennreal (spmf (B k) x) \<partial>count_space UNIV)"
    unfolding spmf_map_fst_sum J using A0 by (simp add: ennreal_mult)
  also have "\<dots> = ennreal (A k)"
    by (simp add: nn_integral_cmult nn_integral_spmf_lossless[OF lB])
  finally have "spmf (map_spmf fst J) k = A k" using A0 by simp
  then show "spmf J z = spmf (bind_spmf (map_spmf fst J) (\<lambda>k. map_spmf (Pair k) (B k))) z"
    by (simp add: z spmf_bind_Pair J)
qed

section \<open>Integer matrices acting on integer vectors\<close>

definition hmul :: "('n::finite \<Rightarrow> 'n \<Rightarrow> int) \<Rightarrow> ('n \<Rightarrow> int) \<Rightarrow> ('n \<Rightarrow> int)" where
  "hmul c s = (\<lambda>i. \<Sum>j\<in>UNIV. c i j * s j)"

definition rmat :: "('n::finite \<Rightarrow> 'n \<Rightarrow> int) \<Rightarrow> real^'n^'n" where
  "rmat c = (\<chi> i j. real_of_int (c i j))"

lemma iv_hmul: "iv (hmul c s) = rmat c *v iv s"
  by (simp add: vec_eq_iff hmul_def rmat_def matrix_vector_mult_def)

lemma qf_transpose_mul:
  fixes C :: "real^'n::finite^'n"
  shows "qf (transpose C ** C) x = (C *v x) \<bullet> (C *v x)"
proof -
  have "qf (transpose C ** C) x = x \<bullet> (transpose C *v (C *v x))"
    by (simp add: qf_def matrix_vector_mul_assoc)
  also have "\<dots> = (C *v x) \<bullet> (C *v x)"
    using inner_transpose[of x "transpose C" "C *v x"] by (simp only: transpose_transpose)
  finally show ?thesis .
qed

lemma symm_transpose_mul: "symm (transpose C ** (C :: real^'n::finite^'n))"
  by (simp add: symm_def matrix_transpose_mul)

section \<open>The conditional law of the secret given the hint\<close>

locale hint_cond =
  fixes a b :: real and c :: "'n::finite \<Rightarrow> 'n \<Rightarrow> int"
  assumes a: "0 < a" and b: "0 < b"
begin

definition Cm :: "real^'n^'n" where "Cm = rmat c"
definition Qh :: "real^'n^'n" where "Qh = a *\<^sub>R mat 1 + b *\<^sub>R (transpose Cm ** Cm)"
definition mu :: "('n \<Rightarrow> int) \<Rightarrow> real^'n" where
  "mu k = b *\<^sub>R (minv Qh *v (transpose Cm *v iv k))"

lemma qf_Qh: "qf Qh x = a * (x \<bullet> x) + b * ((Cm *v x) \<bullet> (Cm *v x))"
  by (simp add: Qh_def qf_mat_add qf_scaleR_mat qf_transpose_mul)

lemma pdQh: "pd Qh"
  unfolding pd_def
proof (intro conjI allI impI)
  show "symm Qh" unfolding Qh_def
    by (intro symm_add symm_scaleR symm_id symm_transpose_mul)
  fix x :: "real^'n" assume "x \<noteq> 0"
  then have "0 < a * (x \<bullet> x)" using a by simp
  moreover have "0 \<le> b * ((Cm *v x) \<bullet> (Cm *v x))" using b by simp
  ultimately show "0 < qf Qh x" by (simp add: qf_Qh)
qed

lemma Qh_mu: "Qh *v mu k = b *\<^sub>R (transpose Cm *v iv k)"
  by (simp add: mu_def matrix_vector_mult_scaleR pd_minv_vec[OF pdQh])

definition psi :: "('n \<Rightarrow> int) \<Rightarrow> real" where
  "psi k = b * (iv k \<bullet> iv k) - qf Qh (mu k)"

lemma hint_square:
  "a * (X \<bullet> X) + b * ((iv k - Cm *v X) \<bullet> (iv k - Cm *v X)) = qf Qh (X - mu k) + psi k"
proof -
  have t: "X \<bullet> (transpose Cm *v iv k) = (Cm *v X) \<bullet> iv k"
    using inner_transpose[of X "transpose Cm" "iv k"] by (simp only: transpose_transpose)
  have e1: "qf Qh (X - mu k) = qf Qh X - 2 * (X \<bullet> (Qh *v mu k)) + qf Qh (mu k)"
    by (rule qf_diff[OF pd_symm[OF pdQh]])
  have e2: "X \<bullet> (Qh *v mu k) = b * ((Cm *v X) \<bullet> iv k)"
    by (simp add: Qh_mu t del: transpose_matrix_vector)
  have e3: "(iv k - Cm *v X) \<bullet> (iv k - Cm *v X)
      = iv k \<bullet> iv k - 2 * ((Cm *v X) \<bullet> iv k) + (Cm *v X) \<bullet> (Cm *v X)"
    by (simp add: inner_diff_left inner_diff_right inner_commute[of "iv k" "Cm *v X"])
  show ?thesis
    unfolding e1 e2 e3 qf_Qh[of X] psi_def by (simp add: algebra_simps)
qed

definition Ds :: "('n \<Rightarrow> int) spmf" where "Ds = dgauss (a *\<^sub>R mat 1) 0"
definition Df :: "('n \<Rightarrow> int) spmf" where "Df = dgauss (b *\<^sub>R mat 1) 0"

definition joint :: "(('n \<Rightarrow> int) \<times> ('n \<Rightarrow> int)) spmf" where
  "joint = map_spmf (\<lambda>(s, f). (\<lambda>i. hmul c s i + f i, s)) (pair_spmf Ds Df)"

definition hdist :: "('n \<Rightarrow> int) spmf" where "hdist = map_spmf fst joint"

lemma lossless_joint [simp]: "lossless_spmf joint"
  by (simp add: joint_def Ds_def Df_def pair_spmf_alt_def)

lemma lossless_hdist [simp]: "lossless_spmf hdist"
  by (simp add: hdist_def)

lemma pdA: "pd (a *\<^sub>R mat 1 :: real^'n^'n)" by (rule pd_scaleR[OF pd_id a])
lemma pdB: "pd (b *\<^sub>R mat 1 :: real^'n^'n)" by (rule pd_scaleR[OF pd_id b])

lemma spmf_joint:
  "spmf joint (k, x)
     = (gmass Qh (mu k) * exp (- pi * psi k) / (gmass (a *\<^sub>R mat 1 :: real^'n^'n) 0 * gmass (b *\<^sub>R mat 1 :: real^'n^'n) 0))
       * spmf (dgauss Qh (mu k)) x"
proof -
  define f where "f = (\<lambda>i. k i - hmul c x i)"
  have inj: "inj (\<lambda>(s :: 'n \<Rightarrow> int, f :: 'n \<Rightarrow> int). (\<lambda>i. hmul c s i + f i, s))"
    by (rule inj_on_inverseI[where g = "\<lambda>(k, s). (s, \<lambda>i. k i - hmul c s i)"]) auto
  have kx: "(k, x) = (\<lambda>(s, f). (\<lambda>i. hmul c s i + f i, s)) (x, f)" by (simp add: f_def)
  have "spmf joint (k, x) = spmf Ds x * spmf Df f"
    unfolding joint_def kx spmf_map_inj'[OF inj] by simp
  also have "\<dots> = rhoQ (a *\<^sub>R mat 1) (iv x) * rhoQ (b *\<^sub>R mat 1) (iv k - Cm *v iv x)
      / (gmass (a *\<^sub>R mat 1 :: real^'n^'n) 0 * gmass (b *\<^sub>R mat 1 :: real^'n^'n) 0)"
    by (simp add: Ds_def Df_def spmf_dgauss[OF pdA] spmf_dgauss[OF pdB] f_def iv_diff
                  iv_hmul Cm_def)
  also have "rhoQ (a *\<^sub>R mat 1) (iv x) * rhoQ (b *\<^sub>R mat 1) (iv k - Cm *v iv x)
      = rhoQ Qh (iv x - mu k) * exp (- pi * psi k)"
  proof -
    have "- pi * (a * (iv x \<bullet> iv x)) + - pi * (b * ((iv k - Cm *v iv x) \<bullet> (iv k - Cm *v iv x)))
        = - pi * (a * (iv x \<bullet> iv x) + b * ((iv k - Cm *v iv x) \<bullet> (iv k - Cm *v iv x)))"
      by (simp add: algebra_simps)
    also have "\<dots> = - pi * (qf Qh (iv x - mu k) + psi k)" by (simp only: hint_square)
    also have "\<dots> = - pi * qf Qh (iv x - mu k) + - pi * psi k" by (simp add: algebra_simps)
    finally show ?thesis by (simp add: rhoQ_def qf_scaleR_mat mult_exp_exp)
  qed
  finally show ?thesis
    using gmass_pos[OF pdQh, of "mu k"] by (simp add: spmf_dgauss[OF pdQh])
qed

theorem joint_decomp:
  "joint = bind_spmf hdist (\<lambda>k. map_spmf (Pair k) (dgauss Qh (mu k)))"
  unfolding hdist_def
proof (rule bind_fst_Pair[OF spmf_joint lossless_dgauss])
  fix k
  show "0 \<le> gmass Qh (mu k) * exp (- pi * psi k) /
          (gmass (a *\<^sub>R mat 1 :: real^'n^'n) 0 * gmass (b *\<^sub>R mat 1 :: real^'n^'n) 0)"
    using gmass_pos[OF pdQh, of "mu k"] gmass_pos[OF pdA, of 0] gmass_pos[OF pdB, of 0]
    by (simp add: less_imp_le)
qed

end

end
