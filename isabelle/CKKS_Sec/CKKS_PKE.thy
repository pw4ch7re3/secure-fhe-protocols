(*  Title:      CKKS_PKE.thy
    A CKKS-style public-key scheme over R_q = Z_q[X]/(X^N + 1) on top of the CKKS noise
    library (FHE_CKKS): ring-LWE games, key generation, encryption, and homomorphic
    evaluation of circuits with additions and plaintext multiplications. Decryption is
    approximate (it returns m + e), and decryption answers are flooded with a discrete
    Gaussian on every coefficient. Relinearisation and rotations need evaluation keys
    (and so a circular-security assumption); they are not part of this instance.
*)

theory CKKS_PKE
  imports FHE_Security.Flooding_BC FHE_Security.LWE_LP FHE_CKKS.CKKS_Noise
begin

section \<open>Products of independent samples\<close>

lemma round_Ints: "x \<in> \<int> \<Longrightarrow> real_of_int (round x) = x"
  by (auto elim!: Ints_cases)

lemma set_sequence_spmfD':
  assumes "ys \<in> set_spmf (sequence_spmf Ds)"
  shows "length ys = length Ds \<and> (\<forall>j<length Ds. ys ! j \<in> set_spmf (Ds ! j))"
  using assms
proof (induction Ds arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons D Ds)
  then obtain y ys' where "ys = y # ys'" "y \<in> set_spmf D" "ys' \<in> set_spmf (sequence_spmf Ds)"
    by auto
  then show ?case using Cons.IH by (auto simp add: nth_Cons split: nat.split)
qed

lemma lossless_sequence_spmf':
  "(\<And>d. d \<in> set ds \<Longrightarrow> lossless_spmf d) \<Longrightarrow> lossless_spmf (sequence_spmf ds)"
  by (induction ds) simp_all

lemma sequence_spmf_map2:
  assumes "length fs = length ds"
  shows "map_spmf (\<lambda>xs. map2 (\<lambda>f x. f x) fs xs) (sequence_spmf ds) = sequence_spmf (map2 map_spmf fs ds)"
  using assms
proof (induction ds arbitrary: fs)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  then obtain f fs' where fs: "fs = f # fs'" "length fs' = length ds" by (cases fs) auto
  have IH': "sequence_spmf (map2 map_spmf fs' ds) = map_spmf (\<lambda>xs. map2 (\<lambda>f x. f x) fs' xs) (sequence_spmf ds)"
    by (rule Cons.IH[OF fs(2), symmetric])
  show ?case
    by (simp add: fs IH' map_spmf_bind_spmf bind_map_spmf o_def)
qed

lemma bc_sequence:
  assumes len: "length ps = length qs"
    and b: "\<And>i. i < length ps \<Longrightarrow> ennreal \<beta> \<le> bc (ps ! i) (qs ! i)" and \<beta>: "0 \<le> \<beta>" "\<beta> \<le> 1"
  shows "ennreal (\<beta> ^ length ps) \<le> bc (sequence_spmf ps) (sequence_spmf qs)"
  using len b
proof (induction ps arbitrary: qs)
  case Nil
  then show ?case by (simp add: bc_refl)
next
  case (Cons p ps)
  then obtain r rs where qs: "qs = r # rs" "length ps = length rs" by (cases qs) auto
  have IH: "ennreal (\<beta> ^ length ps) \<le> bc (sequence_spmf ps) (sequence_spmf rs)"
    using Cons.prems(2)[of "Suc i" for i] qs by (intro Cons.IH) auto
  have hd: "ennreal \<beta> \<le> bc p r" using Cons.prems(2)[of 0] qs by simp
  have "bc p r * ennreal (\<beta> ^ length ps)
        \<le> bc (bind_spmf p (\<lambda>x. map_spmf (\<lambda>xs. x # xs) (sequence_spmf ps)))
             (bind_spmf r (\<lambda>x. map_spmf (\<lambda>xs. x # xs) (sequence_spmf rs)))"
  proof (rule bc_bind_spmf_lower)
    show "ennreal (\<beta> ^ length ps) \<le> 1" using \<beta> by (simp add: power_le_one)
    fix x
    show "ennreal (\<beta> ^ length ps) \<le> bc (map_spmf (\<lambda>xs. x # xs) (sequence_spmf ps))
                                          (map_spmf (\<lambda>xs. x # xs) (sequence_spmf rs))"
      using IH bc_map_spmf_mono order_trans by blast
  qed
  moreover have "ennreal (\<beta> ^ length (p # ps)) \<le> bc p r * ennreal (\<beta> ^ length ps)"
  proof -
    have "ennreal (\<beta> ^ length (p # ps)) = ennreal \<beta> * ennreal (\<beta> ^ length ps)"
      using \<beta> by (simp add: ennreal_mult[symmetric])
    also have "\<dots> \<le> bc p r * ennreal (\<beta> ^ length ps)" by (rule mult_right_mono[OF hd]) simp
    finally show ?thesis .
  qed
  ultimately show ?case by (simp add: qs map_spmf_conv_bind_spmf)
qed

section \<open>A full-vector shift keeps a uniform vector uniform\<close>

lemma shift_unif_vec_all:
  assumes q: "0 < q"
  shows "map_spmf (\<lambda>y. restrict (\<lambda>i. (y i + d i) mod q) {..<R}) (unif_vec q R) = unif_vec q R"
proof -
  define P where "P = PiE {..<R} (\<lambda>_. {0..<q::int})"
  define h where "h = (\<lambda>(d :: vec) (y :: vec). restrict (\<lambda>i. (y i + d i) mod q) {..<R})"
  have mem: "h d' y \<in> P" for d' y
    unfolding P_def h_def using q by (intro PiE_I) auto
  have inv: "h (- d') (h d' y) = y" if "y \<in> P" for d' y
  proof (rule ext)
    fix i
    show "h (- d') (h d' y) i = y i"
    proof (cases "i < R")
      case True
      have yi: "0 \<le> y i" "y i < q" using PiE_mem[OF that[unfolded P_def], of i] True by auto
      have "((y i + d' i) mod q + - d' i) mod q = (y i + d' i + - d' i) mod q" by (rule mod_add_left_eq)
      then have "((y i + d' i) mod q + - d' i) mod q = y i mod q" by simp
      also have "\<dots> = y i" using yi by simp
      finally show ?thesis using True by (simp add: h_def)
    next
      case False
      then show ?thesis using PiE_arb[OF that[unfolded P_def], of i] by (simp add: h_def)
    qed
  qed
  have inv': "h d (h (- d) y) = y" if "y \<in> P" for y
    using inv[OF that, of "- d"] by simp
  have "bij_betw (h d) P P"
  proof (rule bij_betw_byWitness[where f' = "h (- d)"])
    show "\<forall>a\<in>P. h (- d) (h d a) = a" using inv by blast
    show "\<forall>a'\<in>P. h d (h (- d) a') = a'" using inv' by blast
    show "h d ` P \<subseteq> P" using mem by blast
    show "h (- d) ` P \<subseteq> P" using mem by blast
  qed
  then have "map_spmf (h d) (spmf_of_set P) = spmf_of_set P" by (rule map_spmf_of_set_bij)
  then show ?thesis unfolding unif_vec_def P_def h_def .
qed

section \<open>Ring elements and ring-LWE\<close>

context negacyclic
begin

definition pv :: "vec \<Rightarrow> real poly" where
  "pv v = (\<Sum>i<N. monom (of_int (v i)) i)"

lemma coeff_pv: "coeff (pv v) i = (if i < N then of_int (v i) else 0)"
  by (simp add: pv_def coeff_sum coeff_monom)

lemma degree_pv: "degree (pv v) < N"
proof -
  have "coeff (pv v) i = 0" if "N \<le> i" for i using that by (simp add: coeff_pv)
  then show ?thesis using N_pos by (metis degree_le leD le_less_linear less_Suc_eq_le
      Suc_pred le_degree)
qed

lemma ints_pv: "ints (pv v)"
  by (simp add: ints_def coeff_pv)

definition cvec :: "int \<Rightarrow> real poly \<Rightarrow> vec" where
  "cvec q p = restrict (\<lambda>i. round (coeff (rd p) i) mod q) {..<N}"

definition canon :: "int \<Rightarrow> real poly \<Rightarrow> real poly" where
  "canon q p = pv (cvec q p)"

definition Ur :: "int \<Rightarrow> real poly spmf" where
  "Ur q = map_spmf pv (unif_vec q N)"

lemma lossless_Ur: "0 < q \<Longrightarrow> lossless_spmf (Ur q)"
  by (simp add: Ur_def lossless_unif_vec)

lemma reduced_canon: "reduced (canon q p)"
  by (simp add: reduced_def canon_def ints_pv degree_pv)

lemma coeff_rd_int: "ints p \<Longrightarrow> of_int (round (coeff (rd p) i)) = coeff (rd p) i"
  using ints_rd[of p] by (simp add: ints_def round_Ints)

lemma pcong_canon:
  assumes q: "0 < q" and p: "ints p"
  shows "pcong (of_int q) (canon q p) (rd p)"
  unfolding pcong_def
proof (intro exI conjI)
  let ?k = "\<Sum>i<N. monom (- of_int (round (coeff (rd p) i) div q)) i"
  show "ints ?k" by (intro ints_sum ints_monom) simp
  show "canon q p - rd p = smult (of_int q) ?k"
  proof (rule poly_eqI)
    fix i
    show "coeff (canon q p - rd p) i = coeff (smult (of_int q) ?k) i"
    proof (cases "i < N")
      case True
      have "of_int (round (coeff (rd p) i) mod q) - coeff (rd p) i
            = - of_int q * of_int (round (coeff (rd p) i) div q)"
      proof -
        have "round (coeff (rd p) i) mod q - round (coeff (rd p) i) = - q * (round (coeff (rd p) i) div q)"
          using mult_div_mod_eq[of q "round (coeff (rd p) i)"] by linarith
        then have "of_int (round (coeff (rd p) i) mod q) - of_int (round (coeff (rd p) i))
                   = (- of_int q * of_int (round (coeff (rd p) i) div q) :: real)"
          by (metis of_int_diff of_int_minus of_int_mult)
        then show ?thesis by (simp add: coeff_rd_int[OF p])
      qed
      then show ?thesis
        using True by (simp add: canon_def cvec_def coeff_pv coeff_sum coeff_monom)
    next
      case False
      then show ?thesis by (simp add: canon_def coeff_pv coeff_sum coeff_monom coeff_rd_ge)
    qed
  qed
qed

lemma canon_pcong_eq:
  assumes q: "0 < q" and pc: "pcong (of_int q) p p'" and p: "ints p" and p': "ints p'"
  shows "canon q p = canon q p'"
proof -
  have "pcong (of_int q) (rd p) (rd p')" by (rule pcong_rd[OF pc])
  then obtain k where k: "ints k" "rd p - rd p' = smult (of_int q) k" by (auto simp add: pcong_def)
  have "round (coeff (rd p) i) mod q = round (coeff (rd p') i) mod q" for i
  proof -
    obtain z where z: "coeff k i = of_int z" using k(1) by (auto simp add: ints_def elim: Ints_cases)
    have "coeff (rd p) i - coeff (rd p') i = of_int q * of_int z"
      using arg_cong[OF k(2), of "\<lambda>r. coeff r i"] z by simp
    then have "round (coeff (rd p) i) = round (coeff (rd p') i) + q * z"
      using coeff_rd_int[OF p, of i] coeff_rd_int[OF p', of i]
      by (metis add_diff_cancel_left' diff_add_cancel of_int_add of_int_eq_iff of_int_mult)
    then show ?thesis by simp
  qed
  then show ?thesis by (simp add: canon_def cvec_def)
qed

lemma rd_pv: "rd (pv v) = pv v"
  by (rule rd_id[OF degree_pv])

lemma canon_shift:
  assumes q: "0 < q" and m: "ints m"
  shows "map_spmf (\<lambda>y. canon q (y + m)) (Ur q) = Ur q"
proof -
  define d where "d i = round (coeff (rd m) i)" for i
  have eq: "canon q (pv v + m) = pv (restrict (\<lambda>i. (v i + d i) mod q) {..<N})" for v
  proof -
    have "coeff (rd (pv v + m)) i = of_int (v i) + of_int (d i)" if "i < N" for i
      using that by (simp add: rd_add rd_pv coeff_pv d_def coeff_rd_int[OF m])
    then have "cvec q (pv v + m) = restrict (\<lambda>i. (v i + d i) mod q) {..<N}"
      by (auto simp add: cvec_def fun_eq_iff of_int_add[symmetric] simp del: of_int_add)
    then show ?thesis by (simp add: canon_def)
  qed
  have "map_spmf (\<lambda>y. canon q (y + m)) (Ur q)
        = map_spmf pv (map_spmf (\<lambda>v. restrict (\<lambda>i. (v i + d i) mod q) {..<N}) (unif_vec q N))"
    by (simp add: Ur_def spmf.map_comp o_def eq)
  also have "\<dots> = Ur q" by (simp add: shift_unif_vec_all[OF q] Ur_def)
  finally show ?thesis .
qed

text \<open>Ring-LWE with \<open>k\<close> samples: uniform \<open>a\<^sub>i\<close>, one short secret \<open>s\<close>, short errors.
  The decision ring-LWE assumption says that \<open>rlwe_adv\<close> is small for efficient
  distinguishers; it is a hypothesis, never proved.\<close>

definition rlwe_real :: "int \<Rightarrow> nat \<Rightarrow> real poly spmf \<Rightarrow> real poly spmf \<Rightarrow> (real poly list \<times> real poly list) spmf" where
  "rlwe_real q k \<chi>s \<chi>e =
     bind_spmf (sequence_spmf (replicate k (Ur q))) (\<lambda>as. bind_spmf \<chi>s (\<lambda>s.
       bind_spmf (sequence_spmf (replicate k \<chi>e)) (\<lambda>es.
         return_spmf (as, map2 (\<lambda>a e. canon q (a * s + e)) as es))))"

definition rlwe_ideal :: "int \<Rightarrow> nat \<Rightarrow> (real poly list \<times> real poly list) spmf" where
  "rlwe_ideal q k =
     bind_spmf (sequence_spmf (replicate k (Ur q))) (\<lambda>as.
       bind_spmf (sequence_spmf (replicate k (Ur q))) (\<lambda>ys. return_spmf (as, ys)))"

definition rlwe_adv :: "int \<Rightarrow> nat \<Rightarrow> real poly spmf \<Rightarrow> real poly spmf
                        \<Rightarrow> (real poly list \<times> real poly list \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "rlwe_adv q k \<chi>s \<chi>e \<D> =
     \<bar>spmf (bind_spmf (rlwe_real q k \<chi>s \<chi>e) \<D>) True - spmf (bind_spmf (rlwe_ideal q k) \<D>) True\<bar>"

subsection \<open>Coefficient-wise discrete Gaussian on ring elements\<close>

definition gpoly :: "real \<Rightarrow> real poly spmf" where
  "gpoly \<sigma> = map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i) (sequence_spmf (replicate N (discrete_gaussian \<sigma>)))"

lemma gpoly_shift:
  assumes e: "ints e" "degree e < N"
  shows "map_spmf (\<lambda>u. e + u) (gpoly \<sigma>)
         = map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i)
             (sequence_spmf (map (\<lambda>i. map_spmf (\<lambda>u. round (coeff e i) + u) (discrete_gaussian \<sigma>)) [0..<N]))"
proof -
  define fs where "fs = map (\<lambda>i u. round (coeff e i) + u) [0..<N]"
  have len: "length fs = length (replicate N (discrete_gaussian \<sigma>))" by (simp add: fs_def)
  have m2: "map2 map_spmf fs (replicate N (discrete_gaussian \<sigma>))
            = map (\<lambda>i. map_spmf (\<lambda>u. round (coeff e i) + u) (discrete_gaussian \<sigma>)) [0..<N]"
    by (simp add: fs_def list_eq_iff_nth_eq)
  have pt: "e + (\<Sum>i<N. monom (of_int (xs ! i)) i) = (\<Sum>i<N. monom (of_int (map2 (\<lambda>f x. f x) fs xs ! i)) i)"
    if "length xs = N" for xs
  proof (rule poly_eqI)
    fix j
    have "coeff e j \<in> \<int>" using e(1) by (simp add: ints_def)
    then obtain z where ej: "coeff e j = of_int z" by (rule Ints_cases)
    have cs: "coeff (\<Sum>i<N. monom (g i) i) j = (if j < N then g j else 0)" for g :: "nat \<Rightarrow> real"
      by (simp add: coeff_sum coeff_monom)
    show "coeff (e + (\<Sum>i<N. monom (of_int (xs ! i)) i)) j
          = coeff (\<Sum>i<N. monom (of_int (map2 (\<lambda>f x. f x) fs xs ! i)) i) j"
    proof (cases "j < N")
      case True
      have "map2 (\<lambda>f x. f x) fs xs ! j = round (coeff e j) + xs ! j"
        using True that by (simp add: fs_def)
      then show ?thesis using True by (simp only: coeff_add cs if_True) (simp add: ej)
    next
      case False
      then have "coeff e j = 0" using e(2) by (simp add: coeff_eq_0)
      then show ?thesis using False by (simp only: coeff_add cs if_False)
    qed
  qed
  have "map_spmf (\<lambda>u. e + u) (gpoly \<sigma>)
        = map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i)
            (map_spmf (\<lambda>xs. map2 (\<lambda>f x. f x) fs xs) (sequence_spmf (replicate N (discrete_gaussian \<sigma>))))"
    unfolding gpoly_def spmf.map_comp o_def
    by (intro map_spmf_cong refl) (simp add: pt set_sequence_spmfD'[THEN conjunct1])
  also have "\<dots> = map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i)
             (sequence_spmf (map (\<lambda>i. map_spmf (\<lambda>u. round (coeff e i) + u) (discrete_gaussian \<sigma>)) [0..<N]))"
    by (simp only: sequence_spmf_map2[OF len] m2)
  finally show ?thesis .
qed

theorem gpoly_bc:
  assumes s: "0 < \<sigma>" and e: "ints e" "degree e < N" "ninf e \<le> real_of_int B"
  shows "ennreal (exp (- pi * (real_of_int B)\<^sup>2 / \<sigma>\<^sup>2) ^ N) \<le> bc (map_spmf (\<lambda>u. e + u) (gpoly \<sigma>)) (gpoly \<sigma>)"
proof -
  let ?\<beta> = "exp (- pi * (real_of_int B)\<^sup>2 / \<sigma>\<^sup>2)"
  let ?ps = "map (\<lambda>i. map_spmf (\<lambda>u. round (coeff e i) + u) (discrete_gaussian \<sigma>)) [0..<N]"
  let ?qs = "replicate N (discrete_gaussian \<sigma>)"
  have "ennreal (?\<beta> ^ length ?ps) \<le> bc (sequence_spmf ?ps) (sequence_spmf ?qs)"
  proof (rule bc_sequence)
    fix i assume i: "i < length ?ps"
    then have iN: "i < N" by simp
    have "\<bar>round (coeff e i)\<bar> \<le> B"
    proof -
      have ei: "coeff e i = of_int (round (coeff e i))"
        using e(1) by (simp add: ints_def round_Ints)
      have "\<bar>coeff e i\<bar> \<le> real_of_int B" using coeff_le_ninf[OF iN, of e] e(3) by linarith
      then have "real_of_int \<bar>round (coeff e i)\<bar> \<le> real_of_int B" using ei by (metis of_int_abs)
      then show ?thesis by linarith
    qed
    then show "ennreal ?\<beta> \<le> bc (?ps ! i) (?qs ! i)"
      using iN gaussian_bc_bounded[OF s, of "round (coeff e i)" B] by simp
  qed simp_all
  also have "\<dots> \<le> bc (map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i) (sequence_spmf ?ps))
                    (map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i) (sequence_spmf ?qs))"
    by (rule bc_map_spmf_mono)
  finally have X: "ennreal (?\<beta> ^ N)
      \<le> bc (map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i) (sequence_spmf ?ps))
            (map_spmf (\<lambda>xs. \<Sum>i<N. monom (of_int (xs ! i)) i) (sequence_spmf ?qs))" by simp
  show ?thesis by (subst gpoly_shift[OF e(1,2)]) (simp only: gpoly_def X)
qed

end

end
