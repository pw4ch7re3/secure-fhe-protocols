(*  Title:      GSW_CPA.thy
    IND-CPA of the GSW-style scheme from decision LWE: one LWE instance makes the public
    key uniform, then N = (n+1) * l hybrids replace the ciphertext columns (LP encryptions
    of 0) one by one with uniform vectors (one LWE instance each). A matrix of uniform
    columns plus m G is uniform whatever m is. Then the end-to-end IND-CPA-D bound for
    Gaussian-flooded decryption with arbitrary add/mul circuits.
*)

theory GSW_CPA
  imports GSW_LP
begin

section \<open>Products of independent samples\<close>

lemma sequence_spmf_append:
  "sequence_spmf (as @ bs) = bind_spmf (sequence_spmf as) (\<lambda>xs. map_spmf (\<lambda>ys. xs @ ys) (sequence_spmf bs))"
  by (induction as) (simp_all add: map_spmf_conv_bind_spmf)

lemma lossless_sequence_spmf:
  "(\<And>d. d \<in> set ds \<Longrightarrow> lossless_spmf d) \<Longrightarrow> lossless_spmf (sequence_spmf ds)"
  by (induction ds) simp_all

lemma sequence_spmf_shift:
  assumes "length fs = length ds" "\<And>j. j < length ds \<Longrightarrow> map_spmf (fs ! j) (ds ! j) = ds ! j"
  shows "map_spmf (\<lambda>ys. map2 (\<lambda>f y. f y) fs ys) (sequence_spmf ds) = sequence_spmf ds"
  using assms
proof (induction ds arbitrary: fs)
  case Nil
  then show ?case by simp
next
  case (Cons d ds)
  then obtain f fs' where fs: "fs = f # fs'" by (cases fs) auto
  have hd: "map_spmf f d = d" using Cons.prems(2)[of 0] fs by simp
  have tl: "map_spmf (\<lambda>ys. map2 (\<lambda>f y. f y) fs' ys) (sequence_spmf ds) = sequence_spmf ds"
  proof (rule Cons.IH)
    show "length fs' = length ds" using Cons.prems(1) fs by simp
    fix j assume "j < length ds"
    then show "map_spmf (fs' ! j) (ds ! j) = ds ! j" using Cons.prems(2)[of "Suc j"] fs by simp
  qed
  have "map_spmf (\<lambda>ys. map2 (\<lambda>f y. f y) fs ys) (sequence_spmf (d # ds))
        = bind_spmf (map_spmf f d) (\<lambda>x. bind_spmf (map_spmf (\<lambda>ys. map2 (\<lambda>f y. f y) fs' ys) (sequence_spmf ds))
            (\<lambda>xs. return_spmf (x # xs)))"
    by (simp add: fs map_spmf_bind_spmf bind_map_spmf o_def)
  also have "\<dots> = sequence_spmf (d # ds)" by (simp only: hd tl) simp
  finally show ?case .
qed

lemma abs_telescope:
  fixes f :: "nat \<Rightarrow> real"
  shows "\<bar>f 0 - f N\<bar> \<le> (\<Sum>t<N. \<bar>f t - f (Suc t)\<bar>)"
proof (induction N)
  case 0
  then show ?case by simp
next
  case (Suc N)
  have "\<bar>f 0 - f (Suc N)\<bar> \<le> \<bar>f 0 - f N\<bar> + \<bar>f N - f (Suc N)\<bar>" by linarith
  then show ?case using Suc.IH by simp
qed

context gsw_lp
begin

section \<open>Lazy and eager challenge sampling\<close>

fun go_lazy :: "(mat \<times> vec \<Rightarrow> int \<Rightarrow> gsw_ct spmf) \<Rightarrow> (mat \<times> vec) \<times> bool \<times> bool \<Rightarrow> int \<times> int
               \<Rightarrow> (gsw_ct \<times> ((mat \<times> vec) \<times> bool \<times> bool)) spmf" where
  "go_lazy D (pk, c, used) (m0, m1) =
     (if used then return_pmf None else do {
        _ :: unit \<leftarrow> assert_spmf (gsw_valid_plain m0 \<and> gsw_valid_plain m1);
        ct \<leftarrow> D pk (if c then m0 else m1);
        return_spmf (ct, (pk, c, True)) })"

fun go_ct :: "(mat \<times> vec \<Rightarrow> int \<Rightarrow> gsw_ct) \<Rightarrow> (mat \<times> vec) \<times> bool \<times> bool \<Rightarrow> int \<times> int
             \<Rightarrow> (gsw_ct \<times> ((mat \<times> vec) \<times> bool \<times> bool)) spmf" where
  "go_ct F (pk, c, used) (m0, m1) =
     (if used then return_pmf None else do {
        _ :: unit \<leftarrow> assert_spmf (gsw_valid_plain m0 \<and> gsw_valid_plain m1);
        return_spmf (F pk (if c then m0 else m1), (pk, c, True)) })"

lemma g_sc_oracle_eq: "gf.sc_oracle = go_lazy gsw_enc"
  by (intro ext) (auto simp add: gf.sc_oracle.simps)

lemma g_run_used: "run_gpv (go_ct F) gpv (pk, c, True) = run_gpv (go_lazy D) gpv (pk, c, True)"
proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. s1 = s2 \<and> snd (snd s1)"])
  fix s1 s2 :: "(mat \<times> vec) \<times> bool \<times> bool" and x :: "int \<times> int"
  assume "s1 = s2 \<and> snd (snd s1)"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = s2' \<and> snd (snd s1'))
               (go_ct F s1 x) (go_lazy D s2 x)"
    by (cases s1; cases x) auto
qed simp

lemma g_eager:
  assumes "lossless_spmf \<rho>d"
  shows "run_gpv (go_lazy (\<lambda>pk m. map_spmf (G pk m) \<rho>d)) gpv (pk, c, False)
         = bind_spmf \<rho>d (\<lambda>\<rho>. run_gpv (go_ct (\<lambda>pk m. G pk m \<rho>)) gpv (pk, c, False))"
    (is "?L = ?R")
proof -
  let ?D = "\<lambda>pk m. map_spmf (G pk m) \<rho>d"
  have "?R = bind_spmf \<rho>d (\<lambda>\<rho>. bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (go_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (go_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s')))"
    by (subst run_gpv_unfold) (rule refl)
  also have "\<dots> = bind_spmf (the_gpv gpv) (\<lambda>g. bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (go_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (go_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s')))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (the_gpv gpv) (\<lambda>g. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (go_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (go_lazy ?D) (k y) s'))"
  proof (rule bind_spmf_cong[OF refl])
    fix g
    show "bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (go_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (go_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s'))
          = (case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (go_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (go_lazy ?D) (k y) s'))"
    proof (cases g)
      case (Pure x)
      then show ?thesis using assms by (simp add: bind_spmf_const lossless_weight_spmfD)
    next
      case (IO out k)
      obtain m0 m1 where out: "out = (m0, m1)" by fastforce
      define P where "P = (gsw_valid_plain m0 \<and> gsw_valid_plain m1)"
      define m' where "m' = (if c then m0 else m1)"
      have "bind_spmf \<rho>d (\<lambda>\<rho>. case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (go_ct (\<lambda>pk m. G pk m \<rho>) (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (go_ct (\<lambda>pk m. G pk m \<rho>)) (k y) s'))
            = bind_spmf \<rho>d (\<lambda>\<rho>. bind_spmf (assert_spmf P)
                (\<lambda>_. run_gpv (go_lazy ?D) (k (G pk m' \<rho>)) (pk, c, True)))"
        by (simp add: IO out g_run_used[where D = ?D] P_def m'_def[symmetric])
      also have "\<dots> = bind_spmf (assert_spmf P)
                (\<lambda>_. bind_spmf \<rho>d (\<lambda>\<rho>. run_gpv (go_lazy ?D) (k (G pk m' \<rho>)) (pk, c, True)))"
        by (rule bind_commute_spmf)
      also have "\<dots> = (case g of Pure x \<Rightarrow> return_spmf x
               | IO out k \<Rightarrow> bind_spmf (go_lazy ?D (pk, c, False) out)
                                (\<lambda>(y, s'). run_gpv (go_lazy ?D) (k y) s'))"
        by (simp add: IO out P_def m'_def[symmetric] bind_map_spmf o_def)
      finally show ?thesis .
    qed
  qed
  also have "\<dots> = ?L"
    by (subst (2) run_gpv_unfold) (rule refl)
  finally show ?thesis by simp
qed

lemma g_run_pk_fix:
  "run_gpv (go_lazy D) gpv (p0, c, u) = run_gpv (go_lazy (\<lambda>_. D p0)) gpv (p0, c, u)"
proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. s1 = s2 \<and> fst s1 = p0"])
  fix s1 s2 :: "(mat \<times> vec) \<times> bool \<times> bool" and x :: "int \<times> int"
  assume "s1 = s2 \<and> fst s1 = p0"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> s1' = s2' \<and> fst s1' = p0)
               (go_lazy D s1 x) (go_lazy (\<lambda>_. D p0) s2 x)"
    by (cases s1; cases x) (auto intro!: rel_spmf_bind_reflI)
qed simp

lemma g_indep:
  "run_gpv (go_lazy (\<lambda>_ _. D0)) gpv (pk, c, False) = run_gpv (go_lazy (\<lambda>_ _. D0)) gpv (pk, True, False)"
proof (rule run_gpv_bisim_budget0[where X = "\<lambda>s1 s2. fst s1 = fst s2 \<and> snd (snd s1) = snd (snd s2)"])
  fix s1 s2 :: "(mat \<times> vec) \<times> bool \<times> bool" and x :: "int \<times> int"
  assume "fst s1 = fst s2 \<and> snd (snd s1) = snd (snd s2)"
  then show "rel_spmf (\<lambda>(a, s1') (b, s2'). a = b \<and> fst s1' = fst s2' \<and> snd (snd s1') = snd (snd s2'))
               (go_lazy (\<lambda>_ _. D0) s1 x) (go_lazy (\<lambda>_ _. D0) s2 x)"
    by (cases s1; cases s2; cases x) (auto intro!: rel_spmf_bind_reflI)
qed simp

section \<open>Hybrids over the ciphertext columns\<close>

definition chal :: "vec list \<Rightarrow> int \<Rightarrow> gsw_ct" where
  "chal ys m = GCt (gmat_of ys m) lpE M"

definition colL :: "mat \<Rightarrow> vec spmf" where
  "colL Mt = bind_spmf \<chi>r (\<lambda>r. bind_spmf \<chi>' (\<lambda>e. return_spmf (mat_vec q (Suc n) mdim Mt r e)))"

abbreviation Uc :: "vec spmf" where
  "Uc \<equiv> unif_vec q (Suc n)"

definition cols :: "nat \<Rightarrow> mat \<Rightarrow> vec list spmf" where
  "cols t Mt = sequence_spmf (replicate t Uc @ replicate (nw - t) (colL Mt))"

definition runY :: "vec list \<Rightarrow> (mat \<times> vec \<Rightarrow> (bool, int \<times> int, gsw_ct) gpv) \<Rightarrow> bool \<Rightarrow> mat \<times> vec \<Rightarrow> bool spmf" where
  "runY ys \<B> c pk = run_gpv (go_ct (\<lambda>_ m. chal ys m)) (\<B> pk) (pk, c, False)"

definition hyb :: "nat \<Rightarrow> (mat \<times> vec \<Rightarrow> (bool, int \<times> int, gsw_ct) gpv) \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "hyb t \<B> c = bind_spmf (unif_mat q (Suc n) mdim)
     (\<lambda>Mt. bind_spmf (cols t Mt) (\<lambda>ys. runY ys \<B> c (split_mat mdim n Mt)))"

text \<open>The first reduction plays the game with the LWE sample as public key; reduction
  \<open>t\<close> puts the LWE sample (secret: the encryption randomness of one column) in column
  \<open>t\<close>, uniform vectors before it and honest columns after it.\<close>

definition D1g :: "(mat \<times> vec \<Rightarrow> (bool, int \<times> int, gsw_ct) gpv) \<Rightarrow> bool \<Rightarrow> mat \<times> vec \<Rightarrow> bool spmf" where
  "D1g \<B> c pk = run_gpv gf.sc_oracle (\<B> pk) (pk, c, False)"

definition D2g :: "nat \<Rightarrow> (mat \<times> vec \<Rightarrow> (bool, int \<times> int, gsw_ct) gpv) \<Rightarrow> bool \<Rightarrow> mat \<times> vec \<Rightarrow> bool spmf" where
  "D2g t \<B> c My = (case My of (Mt, y) \<Rightarrow>
     bind_spmf (sequence_spmf (replicate t Uc)) (\<lambda>xs.
       bind_spmf (sequence_spmf (replicate (nw - Suc t) (colL Mt))) (\<lambda>zs.
         runY (xs @ y # zs) \<B> c (split_mat mdim n Mt))))"

lemma colvec_ct_of:
  "colvec (ct_of (mat_vec q (Suc n) mdim Mt r e) 0) = mat_vec q (Suc n) mdim Mt r e"
proof (rule ext)
  fix i
  show "colvec (ct_of (mat_vec q (Suc n) mdim Mt r e) 0) i = mat_vec q (Suc n) mdim Mt r e i"
    by (cases "i < n"; cases "i = n") (simp_all add: colvec_def ct_of_def mat_vec_def)
qed

lemma col_dist_split: "col_dist (split_mat mdim n Mt) = colL Mt"
proof -
  have "col_dist (split_mat mdim n Mt)
        = map_spmf (\<lambda>(r, e1, e2). mat_vec q (Suc n) mdim Mt r (comb_err (e1, e2))) lp_rand"
    unfolding col_dist_def
  proof (intro map_spmf_cong refl)
    fix \<rho> :: "vec \<times> vec \<times> int"
    obtain r e1 e2 where \<rho>: "\<rho> = (r, e1, e2)" by (cases \<rho>) auto
    have "lp_encr (split_mat mdim n Mt) 0 (r, e1, e2) = ct_of (mat_vec q (Suc n) mdim Mt r (comb_err (e1, e2))) 0"
      using fun_cong[OF ct_of_real[of Mt r e1 e2], of 0] by simp
    then show "colvec (lp_encr (split_mat mdim n Mt) 0 \<rho>)
               = (\<lambda>(r, e1, e2). mat_vec q (Suc n) mdim Mt r (comb_err (e1, e2))) \<rho>"
      by (simp add: \<rho> colvec_ct_of)
  qed
  also have "\<dots> = colL Mt"
    by (simp add: lp_rand_def colL_def \<chi>'_def pair_spmf_alt_def map_spmf_conv_bind_spmf)
  finally show ?thesis .
qed

lemma lossless_colL: "lossless_spmf (colL Mt)"
  using lossless_rand by (simp add: colL_def \<chi>'_def pair_spmf_alt_def)

lemma lossless_Uc: "lossless_spmf Uc"
  by (rule lossless_unif_vec[OF gq_pos])

lemma D1g_eager:
  "D1g \<B> c pk = bind_spmf (sequence_spmf (replicate nw (col_dist pk))) (\<lambda>ys. runY ys \<B> c pk)"
proof -
  let ?S = "sequence_spmf (replicate nw (col_dist pk))"
  have ls: "lossless_spmf ?S"
    by (rule lossless_sequence_spmf) (auto simp add: col_dist_def lossless_lp_rand)
  have "D1g \<B> c pk = run_gpv (go_lazy (\<lambda>_. gsw_enc pk)) (\<B> pk) (pk, c, False)"
    unfolding D1g_def g_sc_oracle_eq by (rule g_run_pk_fix)
  also have "\<dots> = run_gpv (go_lazy (\<lambda>_ m. map_spmf (\<lambda>ys. chal ys m) ?S)) (\<B> pk) (pk, c, False)"
    by (simp add: gsw_enc_def[abs_def] chal_def)
  also have "\<dots> = bind_spmf ?S (\<lambda>ys. runY ys \<B> c pk)"
    unfolding runY_def by (rule g_eager[OF ls, of "\<lambda>_ m ys. chal ys m"])
  finally show ?thesis .
qed

lemma ggame0: "gf.sc_run \<B> c = bind_spmf (lwe_real q mdim n \<chi>s \<chi>e) (D1g \<B> c)"
  by (simp add: fhe.sc_run_def lp_key_gen_def lwe_real_def D1g_def)

lemma ggame1: "bind_spmf (lwe_ideal q mdim n) (D1g \<B> c) = hyb 0 \<B> c"
proof -
  have "lwe_ideal q mdim n = map_spmf (split_mat mdim n) (unif_mat q (Suc n) mdim)"
    by (simp add: split_unif_mat lwe_ideal_def pair_spmf_alt_def)
  then have "bind_spmf (lwe_ideal q mdim n) (D1g \<B> c)
             = bind_spmf (unif_mat q (Suc n) mdim) (\<lambda>Mt. D1g \<B> c (split_mat mdim n Mt))"
    by (simp add: bind_map_spmf o_def)
  also have "\<dots> = hyb 0 \<B> c"
    unfolding hyb_def by (intro bind_spmf_cong refl) (simp add: D1g_eager col_dist_split cols_def)
  finally show ?thesis .
qed

lemma cols_split:
  assumes t: "t < nw"
  shows "cols t Mt = bind_spmf (sequence_spmf (replicate t Uc)) (\<lambda>xs. bind_spmf (colL Mt) (\<lambda>y.
           bind_spmf (sequence_spmf (replicate (nw - Suc t) (colL Mt))) (\<lambda>zs. return_spmf (xs @ y # zs))))"
proof -
  have "nw - t = Suc (nw - Suc t)" using t by simp
  then have "replicate (nw - t) (colL Mt) = colL Mt # replicate (nw - Suc t) (colL Mt)" by simp
  then show ?thesis by (simp add: cols_def sequence_spmf_append map_spmf_conv_bind_spmf)
qed

lemma cols_split_Suc:
  assumes t: "t < nw"
  shows "cols (Suc t) Mt = bind_spmf (sequence_spmf (replicate t Uc)) (\<lambda>xs. bind_spmf Uc (\<lambda>y.
           bind_spmf (sequence_spmf (replicate (nw - Suc t) (colL Mt))) (\<lambda>zs. return_spmf (xs @ y # zs))))"
proof -
  have "replicate (Suc t) Uc @ replicate (nw - Suc t) (colL Mt)
        = replicate t Uc @ (Uc # replicate (nw - Suc t) (colL Mt))"
    by (simp add: replicate_append_same[symmetric])
  then show ?thesis by (simp add: cols_def sequence_spmf_append map_spmf_conv_bind_spmf)
qed

lemma hop_real:
  assumes t: "t < nw"
  shows "bind_spmf (lwe_real q (Suc n) mdim \<chi>r \<chi>') (D2g t \<B> c) = hyb t \<B> c"
proof -
  have "bind_spmf (lwe_real q (Suc n) mdim \<chi>r \<chi>') (D2g t \<B> c)
        = bind_spmf (unif_mat q (Suc n) mdim) (\<lambda>Mt. bind_spmf (colL Mt) (\<lambda>y. D2g t \<B> c (Mt, y)))"
    by (simp add: lwe_real_def colL_def)
  also have "\<dots> = hyb t \<B> c"
    unfolding hyb_def
  proof (intro bind_spmf_cong refl)
    fix Mt
    show "bind_spmf (colL Mt) (\<lambda>y. D2g t \<B> c (Mt, y))
          = bind_spmf (cols t Mt) (\<lambda>ys. runY ys \<B> c (split_mat mdim n Mt))"
      unfolding cols_split[OF t] D2g_def
      by (simp add: bind_commute_spmf[of "colL Mt" "sequence_spmf (replicate t Uc)"])
  qed
  finally show ?thesis .
qed

lemma hop_ideal:
  assumes t: "t < nw"
  shows "bind_spmf (lwe_ideal q (Suc n) mdim) (D2g t \<B> c) = hyb (Suc t) \<B> c"
proof -
  have "bind_spmf (lwe_ideal q (Suc n) mdim) (D2g t \<B> c)
        = bind_spmf (unif_mat q (Suc n) mdim) (\<lambda>Mt. bind_spmf Uc (\<lambda>y. D2g t \<B> c (Mt, y)))"
    by (simp add: lwe_ideal_def)
  also have "\<dots> = hyb (Suc t) \<B> c"
    unfolding hyb_def
  proof (intro bind_spmf_cong refl)
    fix Mt
    show "bind_spmf Uc (\<lambda>y. D2g t \<B> c (Mt, y))
          = bind_spmf (cols (Suc t) Mt) (\<lambda>ys. runY ys \<B> c (split_mat mdim n Mt))"
      unfolding cols_split_Suc[OF t] D2g_def
      by (simp add: bind_commute_spmf[of Uc "sequence_spmf (replicate t Uc)"])
  qed
  finally show ?thesis .
qed

subsection \<open>Uniform columns hide the plaintext\<close>

definition shiftL :: "int \<Rightarrow> vec list \<Rightarrow> vec list" where
  "shiftL m ys = map2 (\<lambda>f y. f y)
     (map (\<lambda>j y. y(j div l := (y (j div l) + m * 2 ^ (j mod l)) mod q)) [0..<nw]) ys"

lemma shiftL_unif: "map_spmf (shiftL m) (sequence_spmf (replicate nw Uc)) = sequence_spmf (replicate nw Uc)"
  unfolding shiftL_def
proof (rule sequence_spmf_shift)
  fix j assume "j < length (replicate nw Uc)"
  then have j: "j < nw" by simp
  then have "j div l < Suc n" using l_pos by (simp add: div_less_iff_less_mult mult.commute)
  then show "map_spmf (map (\<lambda>j y. y(j div l := (y (j div l) + m * 2 ^ (j mod l)) mod q)) [0..<nw] ! j)
               (replicate nw Uc ! j) = replicate nw Uc ! j"
    using j by (simp add: shift_unif_vec[OF gq_pos])
qed simp

lemma chal_shiftL:
  assumes "length ys = nw"
  shows "chal (shiftL m ys) 0 = chal ys m"
proof -
  have "gmat_of (shiftL m ys) 0 = gmat_of ys m"
  proof (rule ext)
    fix x :: "nat \<times> nat"
    obtain i j where x: "x = (i, j)" by fastforce
    show "gmat_of (shiftL m ys) 0 x = gmat_of ys m x"
    proof (cases "i < Suc n \<and> j < nw")
      case True
      then have j: "j < nw" by simp
      have nth: "shiftL m ys ! j = (ys ! j)(j div l := ((ys ! j) (j div l) + m * 2 ^ (j mod l)) mod q)"
        using j assms by (simp add: shiftL_def)
      show ?thesis
        using True by (cases "i = j div l") (simp_all add: x gmat_of_def nth gad_def)
    next
      case False
      then show ?thesis by (auto simp add: x gmat_of_def)
    qed
  qed
  then show ?thesis by (simp add: chal_def)
qed

lemma hyb_last: "hyb nw \<B> c = hyb nw \<B> True"
proof -
  let ?S = "sequence_spmf (replicate nw Uc)"
  have ls: "lossless_spmf ?S" by (rule lossless_sequence_spmf) (auto simp add: lossless_Uc)
  have len: "ys \<in> set_spmf ?S \<Longrightarrow> length ys = nw" for ys
    using set_sequence_spmfD[of ys "replicate nw Uc"] by simp
  have D: "map_spmf (\<lambda>ys. chal ys m) ?S = map_spmf (\<lambda>ys. chal ys 0) ?S" for m
  proof -
    have "map_spmf (\<lambda>ys. chal ys 0) ?S = map_spmf (\<lambda>ys. chal ys 0) (map_spmf (shiftL m) ?S)"
      by (simp only: shiftL_unif)
    also have "\<dots> = map_spmf (\<lambda>ys. chal (shiftL m ys) 0) ?S" by (simp add: spmf.map_comp o_def)
    also have "\<dots> = map_spmf (\<lambda>ys. chal ys m) ?S"
      by (intro map_spmf_cong refl) (simp add: chal_shiftL len)
    finally show ?thesis by simp
  qed
  have r: "bind_spmf ?S (\<lambda>ys. runY ys \<B> c' pk)
           = run_gpv (go_lazy (\<lambda>_ _. map_spmf (\<lambda>ys. chal ys 0) ?S)) (\<B> pk) (pk, c', False)" for c' pk
  proof -
    have "bind_spmf ?S (\<lambda>ys. runY ys \<B> c' pk)
          = run_gpv (go_lazy (\<lambda>_ m. map_spmf (\<lambda>ys. chal ys m) ?S)) (\<B> pk) (pk, c', False)"
      unfolding runY_def by (rule g_eager[OF ls, of "\<lambda>_ m ys. chal ys m", symmetric])
    also have "(\<lambda>(_ :: mat \<times> vec) m. map_spmf (\<lambda>ys. chal ys m) ?S) = (\<lambda>_ _. map_spmf (\<lambda>ys. chal ys 0) ?S)"
      by (intro ext) (rule D)
    finally show ?thesis .
  qed
  have cn: "cols nw Mt = ?S" for Mt by (simp add: cols_def)
  show ?thesis
    unfolding hyb_def cn r g_indep[of _ _ _ c] by (rule refl)
qed

section \<open>IND-CPA from decision LWE\<close>

theorem gsw_sc_cpa:
  "gf.sc_dist_adv \<B>
   \<le> lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> False)
     + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> True))
     + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> False))"
proof -
  define G0 where "G0 c = spmf (bind_spmf (lwe_real q mdim n \<chi>s \<chi>e) (D1g \<B> c)) True" for c
  define H where "H c t = spmf (hyb t \<B> c) True" for c t
  have a1: "\<bar>G0 c - H c 0\<bar> = lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> c)" for c
    unfolding G0_def H_def lwe_adv_def by (simp only: ggame1)
  have a2: "\<bar>H c t - H c (Suc t)\<bar> = lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> c)" if "t < nw" for c t
    unfolding H_def lwe_adv_def by (simp only: hop_real[OF that] hop_ideal[OF that])
  have chain: "\<bar>H c 0 - H c nw\<bar> \<le> (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> c))" for c
  proof -
    have "\<bar>H c 0 - H c nw\<bar> \<le> (\<Sum>t<nw. \<bar>H c t - H c (Suc t)\<bar>)" by (rule abs_telescope)
    also have "\<dots> = (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> c))"
      by (intro sum.cong refl) (simp add: a2)
    finally show ?thesis .
  qed
  have last: "H False nw = H True nw" unfolding H_def by (simp only: hyb_last[of _ False])
  have "gf.sc_dist_adv \<B> = \<bar>G0 True - G0 False\<bar>"
    unfolding gf.sc_dist_adv_def G0_def by (simp only: ggame0)
  also have "\<dots> \<le> \<bar>G0 True - H True 0\<bar> + \<bar>H True 0 - H True nw\<bar> + \<bar>H False 0 - H False nw\<bar>
                  + \<bar>G0 False - H False 0\<bar>"
    using last by linarith
  also have "\<dots> \<le> lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> True)
                  + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> True))
                  + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> False))
                  + lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> False)"
    using chain[of True] chain[of False] by (simp only: a1)
  finally show ?thesis by simp
qed

section \<open>End-to-end: IND-CPA-D with Gaussian flooding\<close>

theorem gsw_flooded_cpad:
  assumes bound: "\<And>pk. interaction_bounded_by (\<lambda>_. True) (\<A> pk) (enat k)" and k: "0 < k"
    and lossless: "lossless_spmf (gf.lr_run (gf.reduction \<A>) False)"
  defines "\<B> \<equiv> gf.red_hyb k (gf.reduction \<A>)"
  shows "\<bar>spmf (gf.cpadD_game gsw_eval_ok gf.D_flood \<A>) True - 1/2\<bar>
         \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> False)
                          + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> True))
                          + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> False)))
           + 2 * sqrt (2 * pi * real k * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2)"
proof -
  let ?\<beta> = "exp (- pi * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2)"
  have bc: "ennreal ?\<beta> \<le> bc (map_spmf (\<lambda>u. e + u) (discrete_gaussian \<sigma>)) (discrete_gaussian \<sigma>)"
    if "gsw_small e" for e
    using that unfolding gsw_small_def by (rule gaussian_bc_bounded[OF gsw_sigma_pos])
  have "\<bar>spmf (gf.cpadD_game gsw_eval_ok gf.D_flood \<A>) True - 1/2\<bar>
        \<le> real k / 2 * gf.sc_dist_adv \<B> + 2 * sqrt (1 - ?\<beta> ^ (2 * k))"
    unfolding \<B>_def
    by (rule gf.flooded_cpad_from_sc_cpa_bc[OF bc _ _ bound k lossless])
       (assumption | rule exp_ge_zero | simp)+
  also have "\<dots> \<le> real k / 2 * (lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> True) + lwe_adv q mdim n \<chi>s \<chi>e (D1g \<B> False)
                          + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> True))
                          + (\<Sum>t<nw. lwe_adv q (Suc n) mdim \<chi>r \<chi>' (D2g t \<B> False)))
           + 2 * sqrt (2 * pi * real k * (real_of_int Emax)\<^sup>2 / \<sigma>\<^sup>2)"
    by (intro add_mono mult_left_mono gsw_sc_cpa gauss_bc_loss gsw_sigma_pos) simp
  finally show ?thesis .
qed

end

end
