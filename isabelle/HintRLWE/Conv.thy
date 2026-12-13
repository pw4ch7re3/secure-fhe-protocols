(*  Title:      Conv.thy
    Convolution of a spherical discrete Gaussian with a non-spherical one.
    If s0 ~ D_{Z^n, p I, 0} and s1 ~ D_{Z^n, Q2, mu}, and Qh is the precision with
    Qh^-1 = (p I)^-1 + Q2^-1, then s0 + s1 dominates D_{Z^n, Qh, mu} with factor
    ((1 - eps1 t) / (1 + eps1 t))^n, as soon as t^2 (p I + Q2) < I.
*)

theory Conv
  imports DGauss
begin

lemma pd_add: "pd A \<Longrightarrow> pd B \<Longrightarrow> pd (A + B)"
  by (auto simp: pd_def symm_add qf_mat_add add_pos_pos)

lemma pd_id: "pd (mat 1)"
  by (simp add: pd_def)

lemma rhoQ_scaled_id: "rhoQ (p *\<^sub>R mat 1) v = exp (- pi * (p * (v \<bullet> v)))"
  by (simp add: rhoQ_def qf_scaleR_mat)

locale conv_setup =
  fixes p :: real and Q2 Qh :: "real^'n::finite^'n"
  assumes p: "0 < p" and Q2: "pd Q2" and Qh: "pd Qh"
    and H: "\<And>v. p *\<^sub>R (minv (p *\<^sub>R mat 1 + Q2) *v (Q2 *v v)) = Qh *v v"
begin

definition Q3 :: "real^'n^'n" where "Q3 = p *\<^sub>R mat 1 + Q2"
definition R :: "real^'n^'n" where "R = minv Q3"
definition nu :: "real^'n \<Rightarrow> real^'n \<Rightarrow> real^'n" where
  "nu mu x = R *v (p *\<^sub>R x + Q2 *v mu)"

lemma pdQ3: "pd Q3"
  unfolding Q3_def by (intro pd_add pd_scaleR[OF pd_id p] Q2)

lemma symQ3: "symm Q3" by (rule pd_symm[OF pdQ3])
lemma symR: "symm R" unfolding R_def by (rule symm_minv[OF pdQ3])
lemma symQ2: "symm Q2" by (rule pd_symm[OF Q2])
lemma symQh: "symm Qh" by (rule pd_symm[OF Qh])

lemma Q3v: "Q3 *v v = p *\<^sub>R v + Q2 *v v"
  by (simp add: Q3_def matrix_vector_mult_add_rdistrib scaleR_matrix_vector_assoc[symmetric])

lemma F1: "p *\<^sub>R (R *v v) + R *v (Q2 *v v) = v"
proof -
  have "v = R *v (Q3 *v v)" by (simp add: R_def pd_minv_vec[OF pdQ3])
  also have "\<dots> = p *\<^sub>R (R *v v) + R *v (Q2 *v v)"
    by (simp add: Q3v matrix_vector_right_distrib matrix_vector_mult_scaleR)
  finally show ?thesis ..
qed

lemma Hv: "Qh *v v = p *\<^sub>R (R *v (Q2 *v v))"
  using H[of v] by (simp add: R_def Q3_def)

lemma complete_square:
  "p * ((x - y) \<bullet> (x - y)) + qf Q2 (y - mu) = qf Q3 (y - nu mu x) + qf Qh (x - mu)"
proof -
  define w where "w = p *\<^sub>R x + Q2 *v mu"
  define v where "v = nu mu x"
  have vw: "Q3 *v v = w" by (simp add: v_def nu_def R_def w_def pd_minv_vec[OF pdQ3])
  have e1: "qf Q3 (y - v) = qf Q3 y - 2 * (y \<bullet> w) + v \<bullet> w"
    unfolding qf_diff[OF symQ3] by (simp add: vw qf_def[of Q3 v])
  have e2: "qf Q3 y = p * (y \<bullet> y) + qf Q2 y"
    by (simp add: qf_def Q3v inner_add_right)
  have e3: "y \<bullet> w = p * (y \<bullet> x) + y \<bullet> (Q2 *v mu)"
    by (simp add: w_def inner_add_right)
  have e4: "qf Q2 (y - mu) = qf Q2 y - 2 * (y \<bullet> (Q2 *v mu)) + qf Q2 mu"
    by (rule qf_diff[OF symQ2])
  have e5: "(x - y) \<bullet> (x - y) = x \<bullet> x - 2 * (y \<bullet> x) + y \<bullet> y"
    by (simp add: inner_diff_left inner_diff_right inner_commute[of x y])
  have v_eq: "v = p *\<^sub>R (R *v x) + R *v (Q2 *v mu)"
    by (simp add: v_def nu_def matrix_vector_right_distrib matrix_vector_mult_scaleR)
  have s1: "(R *v x) \<bullet> x = x \<bullet> (R *v x)" by (rule inner_commute)
  have s2: "(R *v x) \<bullet> (Q2 *v mu) = x \<bullet> (R *v (Q2 *v mu))"
    by (rule symm_inner[OF symR, symmetric])
  have s3: "(R *v (Q2 *v mu)) \<bullet> x = x \<bullet> (R *v (Q2 *v mu))" by (rule inner_commute)
  have e6: "v \<bullet> w = p * p * (x \<bullet> (R *v x)) + 2 * p * (x \<bullet> (R *v (Q2 *v mu)))
                     + (R *v (Q2 *v mu)) \<bullet> (Q2 *v mu)"
    unfolding v_eq w_def
    by (simp add: inner_add_left inner_add_right s1 s2 s3 algebra_simps)
  have e7: "qf Qh (x - mu) = qf Qh x - 2 * (x \<bullet> (Qh *v mu)) + qf Qh mu"
    by (rule qf_diff[OF symQh])
  have e8: "qf Qh x = p * (x \<bullet> x) - p * p * (x \<bullet> (R *v x))"
  proof -
    have a8: "R *v (Q2 *v x) = x - p *\<^sub>R (R *v x)" using F1[of x] by (simp add: algebra_simps)
    have "qf Qh x = p * (x \<bullet> (R *v (Q2 *v x)))" by (simp add: qf_def Hv)
    also have "\<dots> = p * (x \<bullet> x) - p * p * (x \<bullet> (R *v x))"
      unfolding a8 by (simp add: inner_diff_right algebra_simps)
    finally show ?thesis .
  qed
  have e9: "x \<bullet> (Qh *v mu) = p * (x \<bullet> (R *v (Q2 *v mu)))"
    by (simp add: Hv)
  have e10: "qf Qh mu = qf Q2 mu - (R *v (Q2 *v mu)) \<bullet> (Q2 *v mu)"
  proof -
    have a: "R *v (Q2 *v mu) = mu - p *\<^sub>R (R *v mu)" using F1[of mu] by (simp add: algebra_simps)
    have b: "(R *v mu) \<bullet> (Q2 *v mu) = mu \<bullet> (R *v (Q2 *v mu))"
      by (rule symm_inner[OF symR, symmetric])
    have c0: "(R *v (Q2 *v mu)) \<bullet> (Q2 *v mu) = (mu - p *\<^sub>R (R *v mu)) \<bullet> (Q2 *v mu)"
      by (simp only: a)
    have c: "(R *v (Q2 *v mu)) \<bullet> (Q2 *v mu) = qf Q2 mu - p * (mu \<bullet> (R *v (Q2 *v mu)))"
      unfolding c0 by (simp add: inner_diff_left b qf_def)
    have "qf Qh mu = p * (mu \<bullet> (R *v (Q2 *v mu)))" by (simp add: qf_def Hv)
    then show ?thesis using c by linarith
  qed
  show ?thesis
    unfolding v_def[symmetric] e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    by (simp add: algebra_simps)
qed

definition conv :: "real^'n \<Rightarrow> ('n \<Rightarrow> int) spmf" where
  "conv mu = bind_spmf (dgauss Q2 mu) (\<lambda>y. map_spmf (\<lambda>s i. s i + y i) (dgauss (p *\<^sub>R mat 1) 0))"

lemma lossless_conv [simp]: "lossless_spmf (conv mu)"
  by (simp add: conv_def)

definition S :: "real^'n \<Rightarrow> real^'n \<Rightarrow> real" where
  "S mu x = enn2real (LS (\<lambda>v. rhoQ Q3 (v - nu mu x)))"

lemma S_eq: "ennreal (S mu x) = LS (\<lambda>v. rhoQ Q3 (v - nu mu x))"
  unfolding S_def using LS_rhoQ_finite[OF pdQ3] by (simp add: less_top[symmetric])

lemma S_nonneg: "0 \<le> S mu x" by (simp add: S_def)

lemma pdP0: "pd (p *\<^sub>R mat 1 :: real^'n^'n)"
  by (rule pd_scaleR[OF pd_id p])

lemma rho_product:
  "rhoQ Q2 (iv y - mu) * rhoQ (p *\<^sub>R mat 1) (iv x - iv y)
     = rhoQ Qh (iv x - mu) * rhoQ Q3 (iv y - nu mu (iv x))"
proof -
  have "- pi * qf Q2 (iv y - mu) + - pi * (p * ((iv x - iv y) \<bullet> (iv x - iv y)))
      = - pi * qf Qh (iv x - mu) + - pi * qf Q3 (iv y - nu mu (iv x))"
  proof -
    note cs = complete_square[of "iv x" "iv y" mu]
    have "- pi * qf Q2 (iv y - mu) + - pi * (p * ((iv x - iv y) \<bullet> (iv x - iv y)))
        = - pi * (p * ((iv x - iv y) \<bullet> (iv x - iv y)) + qf Q2 (iv y - mu))"
      by (simp add: algebra_simps)
    also have "\<dots> = - pi * (qf Q3 (iv y - nu mu (iv x)) + qf Qh (iv x - mu))"
      by (simp only: cs)
    also have "\<dots> = - pi * qf Qh (iv x - mu) + - pi * qf Q3 (iv y - nu mu (iv x))"
      by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  then show ?thesis
    unfolding rhoQ_scaled_id by (simp add: rhoQ_def mult_exp_exp)
qed

lemma spmf_conv:
  "spmf (conv mu) x = rhoQ Qh (iv x - mu) / (gmass Q2 mu * gmass (p *\<^sub>R mat 1 :: real^'n^'n) 0) * S mu (iv x)"
proof -
  define g0 where "g0 = gmass (p *\<^sub>R mat 1 :: real^'n^'n) 0"
  define g1 where "g1 = gmass Q2 mu"
  have g0: "0 < g0" unfolding g0_def by (rule gmass_pos[OF pdP0])
  have g1: "0 < g1" unfolding g1_def by (rule gmass_pos[OF Q2])
  define c where "c = rhoQ Qh (iv x - mu) / (g1 * g0)"
  have c: "0 \<le> c" using g0 g1 by (simp add: c_def rhoQ_pos less_imp_le)
  have m: "spmf (map_spmf (\<lambda>s i. s i + y i) (dgauss (p *\<^sub>R mat 1) 0)) x
           = spmf (dgauss (p *\<^sub>R mat 1) 0) (\<lambda>i. x i - y i)" for y
  proof -
    have inj: "inj (\<lambda>(s::'n \<Rightarrow> int) i. s i + y i)"
      by (rule injI) (simp add: fun_eq_iff)
    have "x = (\<lambda>i. (x i - y i) + y i)" by simp
    then show ?thesis using spmf_map_inj'[OF inj, of "dgauss (p *\<^sub>R mat 1) 0" "\<lambda>i. x i - y i"]
      by simp
  qed
  have "ennreal (spmf (conv mu) x)
      = (\<integral>\<^sup>+y. ennreal (spmf (dgauss Q2 mu) y) * ennreal (spmf (dgauss (p *\<^sub>R mat 1) 0) (\<lambda>i. x i - y i))
            \<partial>count_space UNIV)"
    unfolding conv_def ennreal_spmf_bind nn_integral_measure_spmf m ..
  also have "\<dots> = (\<integral>\<^sup>+y. ennreal c * ennreal (rhoQ Q3 (iv y - nu mu (iv x))) \<partial>count_space UNIV)"
  proof (intro nn_integral_cong)
    fix y :: "'n \<Rightarrow> int"
    have "spmf (dgauss Q2 mu) y * spmf (dgauss (p *\<^sub>R mat 1) 0) (\<lambda>i. x i - y i)
        = rhoQ Q2 (iv y - mu) * rhoQ (p *\<^sub>R mat 1) (iv x - iv y) / (g1 * g0)"
      by (simp add: spmf_dgauss[OF Q2] spmf_dgauss[OF pdP0] g0_def g1_def iv_diff)
    also have "\<dots> = c * rhoQ Q3 (iv y - nu mu (iv x))"
      by (simp add: rho_product c_def)
    finally show "ennreal (spmf (dgauss Q2 mu) y) * ennreal (spmf (dgauss (p *\<^sub>R mat 1) 0) (\<lambda>i. x i - y i))
        = ennreal c * ennreal (rhoQ Q3 (iv y - nu mu (iv x)))"
      using c by (simp add: ennreal_mult[symmetric] rhoQ_pos less_imp_le)
  qed
  also have "\<dots> = ennreal c * ennreal (S mu (iv x))"
    unfolding S_eq LS_def by (rule nn_integral_cmult) simp
  also have "\<dots> = ennreal (c * S mu (iv x))" using c S_nonneg by (simp add: ennreal_mult)
  finally have "spmf (conv mu) x = c * S mu (iv x)"
    using c S_nonneg by (simp add: mult_nonneg_nonneg)
  then show ?thesis by (simp add: c_def g0_def g1_def mult.commute)
qed

theorem conv_dominates:
  assumes t: "0 < t" and wide: "pd (mat 1 - t\<^sup>2 *\<^sub>R Q3)" and e: "eps1 t \<le> 1"
  shows "dominates (((1 - eps1 t) / (1 + eps1 t)) ^ CARD('n)) (conv mu) (dgauss Qh mu)"
proof -
  define L where "L = (t * (1 - eps1 t)) ^ CARD('n)"
  define U where "U = (t * (1 + eps1 t)) ^ CARD('n)"
  have e0: "0 \<le> eps1 t" by (rule eps1_nonneg[OF t])
  have L0: "0 \<le> L" using t e by (simp add: L_def)
  have U0: "0 < U" using t e0 by (simp add: U_def)
  have LU: "L / U = ((1 - eps1 t) / (1 + eps1 t)) ^ CARD('n)"
    using t by (simp add: L_def U_def power_divide[symmetric])
  define g0 where "g0 = gmass (p *\<^sub>R mat 1 :: real^'n^'n) 0"
  define g1 where "g1 = gmass Q2 mu"
  define gh where "gh = gmass Qh mu"
  have g0: "0 < g0" unfolding g0_def by (rule gmass_pos[OF pdP0])
  have g1: "0 < g1" unfolding g1_def by (rule gmass_pos[OF Q2])
  have gh: "0 < gh" unfolding gh_def by (rule gmass_pos[OF Qh])
  define r where "r z = gh / (g1 * g0) * S mu (iv z)" for z :: "'n \<Rightarrow> int"
  have r0: "0 \<le> r z" for z using g0 g1 gh S_nonneg by (simp add: r_def)
  have eq: "spmf (conv mu) z = spmf (dgauss Qh mu) z * r z" for z
    using gh by (simp add: spmf_conv spmf_dgauss[OF Qh] r_def g0_def g1_def gh_def)
  have SS: "L * S mu (iv z') \<le> U * S mu (iv z)" for z z'
  proof -
    have "ennreal L * LS (\<lambda>v. rhoQ Q3 (v + - nu mu (iv z')))
        \<le> ennreal U * LS (\<lambda>v. rhoQ Q3 (v + - nu mu (iv z)))"
      unfolding L_def U_def by (rule ns_smoothing[OF t wide e])
    then have "ennreal L * ennreal (S mu (iv z')) \<le> ennreal U * ennreal (S mu (iv z))"
      by (simp add: S_eq)
    then show ?thesis using L0 U0 S_nonneg
      by (simp add: ennreal_mult[symmetric] ennreal_le_iff mult_nonneg_nonneg)
  qed
  have rr: "L / U * r z' \<le> r z" for z z'
  proof -
    have "L / U * S mu (iv z') \<le> S mu (iv z)"
      using SS[of z' z] U0 by (simp add: field_simps)
    then have "gh / (g1 * g0) * (L / U * S mu (iv z')) \<le> gh / (g1 * g0) * S mu (iv z)"
      using g0 g1 gh by (intro mult_left_mono) simp_all
    then show ?thesis by (simp add: r_def ac_simps)
  qed
  have "dominates (L / U) (conv mu) (dgauss Qh mu)"
    by (rule dominates_ratio[OF lossless_conv lossless_dgauss eq rr _ r0]) (use L0 U0 in simp)
  then show ?thesis by (simp add: LU)
qed

end

end
