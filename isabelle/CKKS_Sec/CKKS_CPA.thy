(*  Title:      CKKS_CPA.thy
    IND-CPA of the CKKS-style public-key scheme from two decision ring-LWE instances
    (one sample with secret s for the key, two samples with secret v for the challenge),
    and the end-to-end IND-CPA-D bound for the scheme with Gaussian flooding.
*)

theory CKKS_CPA
  imports CKKS_Scheme
begin

lemma sequence_spmf_one: "sequence_spmf [X] = map_spmf (\<lambda>x. [x]) X"
  by (simp add: map_spmf_conv_bind_spmf)

lemma sequence_spmf_two: "sequence_spmf [X, Y] = bind_spmf X (\<lambda>x. map_spmf (\<lambda>y. [x, y]) Y)"
  by (simp add: map_spmf_conv_bind_spmf)

context ckks_pke
begin

subsection \<open>Lazy and eager sampling in the single-challenge game\<close>

type_synonym ck_st = "(real poly \<times> real poly) \<times> bool \<times> bool"

fun co_lazy :: "(real poly \<times> real poly \<Rightarrow> real poly \<Rightarrow> ckct spmf) \<Rightarrow> ck_st \<Rightarrow> real poly \<times> real poly
                \<Rightarrow> (ckct \<times> ck_st) spmf" where
  "co_lazy D (pk, c, used) (m0, m1) =
     (if used then return_pmf None else do {
        _ :: unit \<leftarrow> assert_spmf (ck_valid m0 \<and> ck_valid m1);
        ct \<leftarrow> D pk (if c then m0 else m1);
        return_spmf (ct, (pk, c, True)) })"

fun co_ct :: "(real poly \<times> real poly \<Rightarrow> real poly \<Rightarrow> ckct) \<Rightarrow> ck_st \<Rightarrow> real poly \<times> real poly
              \<Rightarrow> (ckct \<times> ck_st) spmf" where
  "co_ct F (pk, c, used) (m0, m1) =
     (if used then return_pmf None else do {
        _ :: unit \<leftarrow> assert_spmf (ck_valid m0 \<and> ck_valid m1);
        return_spmf (F pk (if c then m0 else m1), (pk, c, True)) })"

lemma ck_sc_oracle_eq: "cf.sc_oracle = co_lazy ck_enc"
  by (intro ext) (auto simp add: cf.sc_oracle.simps)

text \<open>Only the values on valid messages matter.\<close>

lemma co_lazy_cong:
  assumes "\<And>pk m. ck_valid m \<Longrightarrow> D pk m = D' pk m"
  shows "co_lazy D = co_lazy D'"
proof (intro ext)
  fix s :: ck_st and x :: "real poly \<times> real poly"
  obtain pk c u where s: "s = (pk, c, u)" by (cases s) auto
  obtain m0 m1 where x: "x = (m0, m1)" by fastforce
  show "co_lazy D s x = co_lazy D' s x"
    using assms[of m0 pk] assms[of m1 pk] by (cases u) (auto simp add: s x intro!: bind_spmf_cong)
qed

lemma co_ct_cong:
  assumes "\<And>pk m. ck_valid m \<Longrightarrow> F pk m = F' pk m"
  shows "co_ct F = co_ct F'"
proof (intro ext)
  fix s :: ck_st and x :: "real poly \<times> real poly"
  obtain pk c u where s: "s = (pk, c, u)" by (cases s) auto
  obtain m0 m1 where x: "x = (m0, m1)" by fastforce
  show "co_ct F s x = co_ct F' s x"
    using assms[of m0 pk] assms[of m1 pk] by (cases u) (auto simp add: s x intro!: bind_spmf_cong)
qed

lemma co_run_used: "run_gpv (co_ct F) gpv (pk, c, True) = run_gpv (co_lazy D) gpv (pk, c, True)"
proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. s1 = s2 \<and> snd (snd s1)"])
  fix s1 s2 :: ck_st and x :: "real poly \<times> real poly"
  assume "s1 = s2 \<and> snd (snd s1)"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = s2' \<and> snd (snd s1'))
               (co_ct F s1 x) (co_lazy D s2 x)"
    by (cases s1; cases x) auto
qed simp

lemma co_eager:
  assumes "lossless_spmf \<rho>d"
  shows "run_gpv (co_lazy (\<lambda>pk m. map_spmf (G pk m) \<rho>d)) gpv (pk, c, False)
         = bind_spmf \<rho>d (\<lambda>\<rho>. run_gpv (co_ct (\<lambda>pk m. G pk m \<rho>)) gpv (pk, c, False))"
    (is "?L = ?R")
proof -
  let ?D = "\<lambda>pk m. map_spmf (G pk m) \<rho>d"
  have "?R = bind_spmf \<rho>d (\<lambda>\<rho>. bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (co_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (co_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s')))"
    by (subst run_gpv_unfold) (rule refl)
  also have "\<dots> = bind_spmf (the_gpv gpv) (\<lambda>g. bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (co_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (co_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s')))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (co_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (co_lazy ?D) (k y) s'))"
  proof (rule bind_spmf_cong[OF refl])
    fix g
    show "bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (co_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (co_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s'))
          = (case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (co_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (co_lazy ?D) (k y) s'))"
    proof (cases g)
      case (Pure x)
      then show ?thesis using assms by (simp add: bind_spmf_const lossless_weight_spmfD)
    next
      case (IO out k)
      obtain m0 m1 where out: "out = (m0, m1)" by fastforce
      define P where "P = (ck_valid m0 \<and> ck_valid m1)"
      define m' where "m' = (if c then m0 else m1)"
      have "bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (co_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (co_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s'))
            = bind_spmf \<rho>d (\<lambda>\<rho>. bind_spmf (assert_spmf P)
                (\<lambda>_. run_gpv (co_lazy ?D) (k (G pk m' \<rho>)) (pk, c, True)))"
        by (simp add: IO out co_run_used[where D = ?D] P_def m'_def[symmetric])
      also have "\<dots> = bind_spmf (assert_spmf P)
                (\<lambda>_. bind_spmf \<rho>d (\<lambda>\<rho>. run_gpv (co_lazy ?D) (k (G pk m' \<rho>)) (pk, c, True)))"
        by (rule bind_commute_spmf)
      also have "\<dots> = (case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (co_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (co_lazy ?D) (k y) s'))"
        by (simp add: IO out P_def m'_def[symmetric] bind_map_spmf o_def)
      finally show ?thesis .
    qed
  qed
  also have "\<dots> = ?L"
    by (subst (2) run_gpv_unfold) (rule refl)
  finally show ?thesis by simp
qed

lemma co_run_pk_fix:
  "run_gpv (co_lazy D) gpv (p0, c, u) = run_gpv (co_lazy (\<lambda>_. D p0)) gpv (p0, c, u)"
proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. s1 = s2 \<and> fst s1 = p0"])
  fix s1 s2 :: ck_st and x :: "real poly \<times> real poly"
  assume "s1 = s2 \<and> fst s1 = p0"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = s2' \<and> fst s1' = p0)
               (co_lazy D s1 x) (co_lazy (\<lambda>_. D p0) s2 x)"
    by (cases s1; cases x) (auto intro!: rel_spmf_bind_reflI)
qed simp

subsection \<open>The reductions\<close>

text \<open>The first distinguisher receives one ring-LWE sample \<open>(a, y)\<close> and plays the
  single-challenge game with public key \<open>(y, a)\<close>. The second receives two samples
  \<open>(a0, y0), (a1, y1)\<close> with a common secret (the encryption randomness \<open>v\<close>): it uses
  \<open>(a0, a1)\<close> as the public key and answers the challenge with \<open>(y0 + m, y1)\<close>.\<close>

definition D1c :: "(real poly \<times> real poly \<Rightarrow> (bool, real poly \<times> real poly, ckct) gpv) \<Rightarrow> bool
                   \<Rightarrow> real poly list \<times> real poly list \<Rightarrow> bool spmf" where
  "D1c \<B> c asys = (case asys of (as, ys) \<Rightarrow>
     run_gpv cf.sc_oracle (\<B> (hd ys, hd as)) ((hd ys, hd as), c, False))"

definition ch_of :: "real poly list \<Rightarrow> real poly \<Rightarrow> ckct" where
  "ch_of ys m = CCt (canon q (hd ys + m), ys ! 1) E0 M"

definition D2c :: "(real poly \<times> real poly \<Rightarrow> (bool, real poly \<times> real poly, ckct) gpv) \<Rightarrow> bool
                   \<Rightarrow> real poly list \<times> real poly list \<Rightarrow> bool spmf" where
  "D2c \<B> c asys = (case asys of (as, ys) \<Rightarrow>
     run_gpv (co_ct (\<lambda>_. ch_of ys)) (\<B> (hd as, as ! 1)) ((hd as, as ! 1), c, False))"

lemma ck_game0: "cf.sc_run \<B> c = bind_spmf (rlwe_real q 1 \<chi>s \<chi>e) (D1c \<B> c)"
  by (simp add: fhe.sc_run_def ck_key_gen_def rlwe_real_def D1c_def sequence_spmf_one bind_map_spmf o_def)

lemma canon_rd: "canon q (rd p) = canon q p"
  by (simp add: canon_def cvec_def)

lemma canon_canon_add:
  assumes "ints p" "ints m"
  shows "canon q (canon q p + m) = canon q (p + m)"
proof -
  have "canon q (canon q p + m) = canon q (rd p + m)"
  proof (rule canon_pcong_eq[OF ck_q_pos])
    show "pcong (of_int q) (canon q p + m) (rd p + m)"
      by (rule pcong_add[OF pcong_canon[OF ck_q_pos assms(1)] pcong_refl])
  qed (use assms in \<open>auto simp add: canon_def ints_pv ints_rd\<close>)
  also have "\<dots> = canon q (rd (rd p + m))" by (rule canon_rd[symmetric])
  also have "rd (rd p + m) = rd (p + m)" by (simp add: rd_add)
  finally show ?thesis by (simp add: canon_rd)
qed

lemma ch_of_real:
  assumes "ints a0" "ints v" "ints e0" "ck_valid m"
  shows "ch_of [canon q (a0 * v + e0), canon q (a1 * v + e1)] m
         = CCt (ck_encr (a0, a1) m (v, e0, e1)) E0 M"
proof -
  have "canon q (canon q (a0 * v + e0) + m) = canon q (a0 * v + e0 + m)"
    using assms by (intro canon_canon_add) (auto simp add: ck_valid_def)
  then show ?thesis by (simp add: ch_of_def ck_encr_def mult.commute)
qed

lemma ints_Ur: "a \<in> set_spmf (Ur q) \<Longrightarrow> ints a"
  by (auto simp add: Ur_def ints_pv)

lemma lossless_ck_rand: "lossless_spmf ck_rand"
  using lossless_enc_rand by (simp add: ck_rand_def pair_spmf_alt_def)

lemma ck_game1:
  assumes \<chi>01: "\<chi>1 = \<chi>0"
  shows "bind_spmf (rlwe_ideal q 1) (D1c \<B> c) = bind_spmf (rlwe_real q 2 \<chi>v \<chi>0) (D2c \<B> c)"
proof -
  let ?run = "\<lambda>a0 a1 F. run_gpv (co_ct F) (\<B> (a0, a1)) ((a0, a1), c, False)"
  have "bind_spmf (rlwe_real q 2 \<chi>v \<chi>0) (D2c \<B> c)
        = bind_spmf (Ur q) (\<lambda>a0. bind_spmf (Ur q) (\<lambda>a1. bind_spmf \<chi>v (\<lambda>v. bind_spmf \<chi>0 (\<lambda>e0.
            bind_spmf \<chi>0 (\<lambda>e1. ?run a0 a1 (\<lambda>_. ch_of [canon q (a0 * v + e0), canon q (a1 * v + e1)]))))))"
    by (simp add: rlwe_real_def numeral_2_eq_2 sequence_spmf_two D2c_def bind_map_spmf o_def)
  also have "\<dots> = bind_spmf (Ur q) (\<lambda>a0. bind_spmf (Ur q) (\<lambda>a1. bind_spmf \<chi>v (\<lambda>v. bind_spmf \<chi>0 (\<lambda>e0.
            bind_spmf \<chi>0 (\<lambda>e1. ?run a0 a1 (\<lambda>_ m. CCt (ck_encr (a0, a1) m (v, e0, e1)) E0 M))))))"
  proof (intro bind_spmf_cong refl)
    fix a0 a1 v e0 e1
    assume a0: "a0 \<in> set_spmf (Ur q)" and v: "v \<in> set_spmf \<chi>v" and e0: "e0 \<in> set_spmf \<chi>0"
    have "co_ct (\<lambda>_. ch_of [canon q (a0 * v + e0), canon q (a1 * v + e1)])
          = co_ct (\<lambda>_ m. CCt (ck_encr (a0, a1) m (v, e0, e1)) E0 M)"
      by (rule co_ct_cong) (simp add: ch_of_real ints_Ur[OF a0] supp_v[OF v] supp_0[OF e0])
    then show "?run a0 a1 (\<lambda>_. ch_of [canon q (a0 * v + e0), canon q (a1 * v + e1)])
               = ?run a0 a1 (\<lambda>_ m. CCt (ck_encr (a0, a1) m (v, e0, e1)) E0 M)" by simp
  qed
  also have "\<dots> = bind_spmf (Ur q) (\<lambda>a0. bind_spmf (Ur q) (\<lambda>a1. bind_spmf ck_rand (\<lambda>\<rho>.
            ?run a0 a1 (\<lambda>_ m. CCt (ck_encr (a0, a1) m \<rho>) E0 M))))"
    unfolding ck_rand_def by (simp add: \<chi>01 pair_spmf_alt_def)
  also have "\<dots> = bind_spmf (Ur q) (\<lambda>a0. bind_spmf (Ur q) (\<lambda>a1.
            run_gpv (co_lazy (\<lambda>_ m. map_spmf (\<lambda>\<rho>. CCt (ck_encr (a0, a1) m \<rho>) E0 M) ck_rand))
              (\<B> (a0, a1)) ((a0, a1), c, False)))"
    by (simp add: co_eager[OF lossless_ck_rand, of "\<lambda>_ m \<rho>. CCt (ck_encr _ m \<rho>) E0 M"])
  also have "\<dots> = bind_spmf (Ur q) (\<lambda>a0. bind_spmf (Ur q) (\<lambda>a1. D1c \<B> c ([a1], [a0])))"
  proof (intro bind_spmf_cong refl)
    fix a0 a1
    have "run_gpv (co_lazy ck_enc) (\<B> (a0, a1)) ((a0, a1), c, False)
          = run_gpv (co_lazy (\<lambda>_. ck_enc (a0, a1))) (\<B> (a0, a1)) ((a0, a1), c, False)"
      by (rule co_run_pk_fix)
    then show "run_gpv (co_lazy (\<lambda>_ m. map_spmf (\<lambda>\<rho>. CCt (ck_encr (a0, a1) m \<rho>) E0 M) ck_rand))
              (\<B> (a0, a1)) ((a0, a1), c, False) = D1c \<B> c ([a1], [a0])"
      unfolding D1c_def ck_sc_oracle_eq by (simp add: ck_enc_def[abs_def])
  qed
  also have "\<dots> = bind_spmf (Ur q) (\<lambda>a1. bind_spmf (Ur q) (\<lambda>a0. D1c \<B> c ([a1], [a0])))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (rlwe_ideal q 1) (D1c \<B> c)"
    by (simp add: rlwe_ideal_def sequence_spmf_one bind_map_spmf o_def)
  finally show ?thesis by simp
qed

lemma ck_game2:
  "bind_spmf (rlwe_ideal q 2) (D2c \<B> c) = bind_spmf (rlwe_ideal q 2) (D2c \<B> True)"
proof -
  let ?UU = "pair_spmf (Ur q) (Ur q)"
  let ?D0 = "\<lambda>(_ :: real poly \<times> real poly) (_ :: real poly). map_spmf (\<lambda>(y0, y1). CCt (y0, y1) E0 M) ?UU"
  have llUU: "lossless_spmf ?UU" using lossless_Ur[OF ck_q_pos] by (simp add: pair_spmf_alt_def)
  have shiftm: "map_spmf (\<lambda>y. ch_of [fst y, snd y] m) ?UU = map_spmf (\<lambda>(y0, y1). CCt (y0, y1) E0 M) ?UU"
    if m: "ck_valid m" for m
  proof -
    have "map_spmf (\<lambda>y. ch_of [fst y, snd y] m) ?UU
          = map_spmf (\<lambda>(y0, y1). CCt (y0, y1) E0 M) (pair_spmf (map_spmf (\<lambda>y. canon q (y + m)) (Ur q)) (Ur q))"
      by (simp add: pair_map_spmf1 spmf.map_comp o_def ch_of_def split_def apfst_def map_prod_def)
    also have "map_spmf (\<lambda>y. canon q (y + m)) (Ur q) = Ur q"
      by (rule canon_shift[OF ck_q_pos]) (use m in \<open>simp add: ck_valid_def\<close>)
    finally show ?thesis .
  qed
  have step: "bind_spmf ?UU (\<lambda>y. run_gpv (co_ct (\<lambda>_. ch_of [fst y, snd y])) gpv (pk, c', False))
              = run_gpv (co_lazy ?D0) gpv (pk, c', False)" for gpv pk c'
  proof -
    have "bind_spmf ?UU (\<lambda>y. run_gpv (co_ct (\<lambda>_. ch_of [fst y, snd y])) gpv (pk, c', False))
          = run_gpv (co_lazy (\<lambda>_ m. map_spmf (\<lambda>y. ch_of [fst y, snd y] m) ?UU)) gpv (pk, c', False)"
      by (rule co_eager[OF llUU, of "\<lambda>_ m y. ch_of [fst y, snd y] m", symmetric])
    also have "co_lazy (\<lambda>_ m. map_spmf (\<lambda>y. ch_of [fst y, snd y] m) ?UU) = co_lazy ?D0"
      by (rule co_lazy_cong) (simp add: shiftm)
    finally show ?thesis .
  qed
  have indep: "run_gpv (co_lazy ?D0) gpv (pk, c', False) = run_gpv (co_lazy ?D0) gpv (pk, True, False)" for gpv pk c'
  proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. fst s1 = fst s2 \<and> snd (snd s1) = snd (snd s2)"])
    fix s1 s2 :: ck_st and x :: "real poly \<times> real poly"
    assume "fst s1 = fst s2 \<and> snd (snd s1) = snd (snd s2)"
    then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> fst s1' = fst s2' \<and> snd (snd s1') = snd (snd s2'))
                 (co_lazy ?D0 s1 x) (co_lazy ?D0 s2 x)"
      by (cases s1; cases s2; cases x) (auto intro!: rel_spmf_bind_reflI)
  qed simp
  have red: "bind_spmf (rlwe_ideal q 2) (D2c \<B> c') = bind_spmf ?UU (\<lambda>a. bind_spmf ?UU (\<lambda>y.
               run_gpv (co_ct (\<lambda>_. ch_of [fst y, snd y])) (\<B> a) (a, c', False)))" for c'
    by (simp add: rlwe_ideal_def numeral_2_eq_2 sequence_spmf_two D2c_def bind_map_spmf o_def
                  pair_spmf_alt_def)
  show ?thesis
    unfolding red by (simp only: step indep[of _ _ c])
qed

lemma abs_chain4': "\<bar>a - e\<bar> \<le> \<bar>a - b\<bar> + \<bar>b - c\<bar> + \<bar>c - d\<bar> + \<bar>d - e\<bar>" for a b c d e :: real
  by linarith

theorem ck_sc_cpa:
  assumes \<chi>01: "\<chi>1 = \<chi>0"
  shows "cf.sc_dist_adv \<B>
   \<le> rlwe_adv q 1 \<chi>s \<chi>e (D1c \<B> True) + rlwe_adv q 1 \<chi>s \<chi>e (D1c \<B> False)
     + rlwe_adv q 2 \<chi>v \<chi>0 (D2c \<B> True) + rlwe_adv q 2 \<chi>v \<chi>0 (D2c \<B> False)"
proof -
  define G0 where "G0 c = spmf (bind_spmf (rlwe_real q 1 \<chi>s \<chi>e) (D1c \<B> c)) True" for c
  define G1 where "G1 c = spmf (bind_spmf (rlwe_ideal q 1) (D1c \<B> c)) True" for c
  define H1 where "H1 c = spmf (bind_spmf (rlwe_real q 2 \<chi>v \<chi>0) (D2c \<B> c)) True" for c
  define G2 where "G2 c = spmf (bind_spmf (rlwe_ideal q 2) (D2c \<B> c)) True" for c
  have g1: "G1 c = H1 c" for c unfolding G1_def H1_def by (simp only: ck_game1[OF \<chi>01])
  have g2: "G2 False = G2 True" unfolding G2_def by (rule arg_cong[where f = "\<lambda>p. spmf p True", OF ck_game2])
  have a1: "\<bar>G0 c - G1 c\<bar> = rlwe_adv q 1 \<chi>s \<chi>e (D1c \<B> c)" for c
    by (simp only: G0_def G1_def rlwe_adv_def)
  have a2: "\<bar>H1 c - G2 c\<bar> = rlwe_adv q 2 \<chi>v \<chi>0 (D2c \<B> c)" for c
    by (simp only: H1_def G2_def rlwe_adv_def)
  have "cf.sc_dist_adv \<B> = \<bar>G0 True - G0 False\<bar>"
    unfolding cf.sc_dist_adv_def G0_def by (simp only: ck_game0)
  also have "\<dots> \<le> \<bar>G0 True - G1 True\<bar> + \<bar>G1 True - G2 True\<bar> + \<bar>G2 True - G1 False\<bar>
                  + \<bar>G1 False - G0 False\<bar>"
    by (rule abs_chain4')
  also have "\<bar>G1 True - G2 True\<bar> = \<bar>H1 True - G2 True\<bar>" by (simp only: g1)
  also have "\<bar>G2 True - G1 False\<bar> = \<bar>H1 False - G2 False\<bar>"
    by (simp only: g1 g2 abs_minus_commute)
  also have "\<bar>G1 False - G0 False\<bar> = \<bar>G0 False - G1 False\<bar>" by (rule abs_minus_commute)
  finally show ?thesis by (simp only: a1 a2)
qed

subsection \<open>End-to-end IND-CPA-D bound\<close>

text \<open>For an IND-CPA-D adversary with at most \<open>k\<close> queries against the scheme whose
  decryption outputs are flooded with a coefficient-wise discrete Gaussian of parameter
  \<open>\<sigma>\<close>, the advantage is at most \<open>k/2\<close> times four ring-LWE advantages of explicit
  distinguishers, plus \<open>2 \<surd>(2 \<pi> k N Emax\<^sup>2 / \<sigma>\<^sup>2)\<close>.\<close>

theorem ck_flooded_cpad:
  assumes \<chi>01: "\<chi>1 = \<chi>0"
    and bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)" and k: "0 < k"
    and lossless: "lossless_spmf (cf.lr_run (cf.reduction \<A>) False)"
  defines "\<B> \<equiv> cf.red_hyb k (cf.reduction \<A>)"
  shows "\<bar>spmf (cf.cpadD_game ck_eval_ok cf.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * (rlwe_adv q 1 \<chi>s \<chi>e (D1c \<B> True) + rlwe_adv q 1 \<chi>s \<chi>e (D1c \<B> False)
                          + rlwe_adv q 2 \<chi>v \<chi>0 (D2c \<B> True) + rlwe_adv q 2 \<chi>v \<chi>0 (D2c \<B> False))
           + 2 * sqrt (2 * pi * real (k * N) * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2)"
proof -
  have "\<bar>spmf (cf.cpadD_game ck_eval_ok cf.D_flood \<A>) True - 1/2\<bar>
        \<le> real k / 2 * cf.sc_dist_adv \<B> + 2 * sqrt (1 - ck_beta ^ (2 * k))"
    unfolding \<B>_def
    by (rule cf.flooded_cpad_from_sc_cpa_bc[OF ck_bc_smudge ck_beta_bounds bound k lossless])
  also have "\<dots> \<le> real k / 2 * (rlwe_adv q 1 \<chi>s \<chi>e (D1c \<B> True) + rlwe_adv q 1 \<chi>s \<chi>e (D1c \<B> False)
                          + rlwe_adv q 2 \<chi>v \<chi>0 (D2c \<B> True) + rlwe_adv q 2 \<chi>v \<chi>0 (D2c \<B> False))
                  + 2 * sqrt (1 - ck_beta ^ (2 * k))"
    by (intro add_right_mono mult_left_mono ck_sc_cpa[OF \<chi>01]) simp
  also have "ck_beta ^ (2 * k) = exp (- pi * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2) ^ (2 * (k * N))"
    by (simp add: ck_beta_def power_mult[symmetric] mult_ac)
  also have "2 * sqrt (1 - exp (- pi * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2) ^ (2 * (k * N)))
             \<le> 2 * sqrt (2 * pi * real (k * N) * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2)"
    by (rule gauss_bc_loss[OF ck_sigma_pos])
  finally show ?thesis by simp
qed

end

end
