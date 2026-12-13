(*  Title:      PIOP_Complete.thy
    Completeness of Pi_Lin (Theorem 13) and Pi_L2 (Theorem 4): an honest prover with a valid
    witness makes the verifier accept for every choice of challenges (perfect completeness).
    The honest prover's extra oracles are constructed explicitly (for Pi_L2: the bit
    decomposition of each squared norm, Ecd-encoded at the first length(bdec B) points of H).
*)

theory PIOP_Complete
  imports PIOP_Compose
begin

context piop_field
begin

section \<open>\<open>\<Pi>\<^sub>L\<^sub>i\<^sub>n\<close>\<close>

lemma lin_ip_sum:
  "(\<Sum>h\<in>H. poly (lin_ip k M a b v \<gamma>) h)
     = (\<Sum>i<k. \<gamma> ^ i * (\<Sum>j<N. v ^ j * ((\<Sum>l<N. M i j l * poly (a i) (hs l)) - poly (b i) (hs j))))"
proof -
  have "(\<Sum>h\<in>H. poly (lin_ip k M a b v \<gamma>) h)
          = (\<Sum>i<k. \<gamma> ^ i * (\<Sum>h\<in>H. poly (lin_w (M i) v * a i - lin_v v * b i) h))"
    by (simp add: lin_ip_def poly_sum sum_distrib_left) (subst sum.swap, simp)
  also have "\<dots> = (\<Sum>i<k. \<gamma> ^ i * (\<Sum>j<N. v ^ j * ((\<Sum>l<N. M i j l * poly (a i) (hs l)) - poly (b i) (hs j))))"
    by (simp add: lin_inner)
  finally show ?thesis .
qed

theorem lin_complete:
  fixes a b :: "nat \<Rightarrow> 'a poly"
  assumes valid: "\<And>i j. i < k \<Longrightarrow> j < N \<Longrightarrow> (\<Sum>l<N. M i j l * poly (a i) (hs l)) = poly (b i) (hs j)"
    and da: "\<And>i. degree (a i) \<le> 2 * N - 1" and db: "\<And>i. degree (b i) \<le> 2 * N - 1"
    and dg: "degree g \<le> D1"
  shows "\<exists>q r. degree q \<le> D1 - N \<and> (\<forall>i\<ge>N - 1. coeff r i = 0) \<and>
           (\<forall>\<alpha>. ip_accept (lin_ip k M a b v \<gamma>) g (\<Sum>h\<in>H. poly g h) q r \<beta> \<alpha>)"
proof (rule ip_complete)
  show "(\<Sum>h\<in>H. poly (lin_ip k M a b v \<gamma>) h) = 0"
    unfolding lin_ip_sum by (rule sum.neutral) (simp add: valid)
  show "N \<le> D1" by simp
  show "degree (lin_ip k M a b v \<gamma>) \<le> D1" by (rule degree_lin_ip[OF da db])
  show "degree g \<le> D1" by (rule dg)
qed

section \<open>\<open>\<Pi>\<^sub>L\<^sub>2\<close>\<close>

definition bits_poly :: "nat \<Rightarrow> nat list \<Rightarrow> 'a poly" where
  "bits_poly B ub = Ecd (\<lambda>h. if idx h < length (bdec B) then of_nat (ub ! idx h) else 0)"

lemma poly_bits_poly:
  "h \<in> H \<Longrightarrow> poly (bits_poly B ub) h = (if idx h < length (bdec B) then of_nat (ub ! idx h) else 0)"
  by (simp add: bits_poly_def poly_Ecd)

lemma degree_bits_poly: "degree (bits_poly B ub) \<le> 2 * N - 1"
  using degree_Ecd[of "\<lambda>h. if idx h < length (bdec B) then of_nat (ub ! idx h) else 0"]
  by (simp add: bits_poly_def)

lemma bits_ac:
  assumes "set ub \<subseteq> {0, 1}" "length ub = length (bdec B)" "h \<in> H"
  shows "poly (bits_poly B ub) h * (poly (bits_poly B ub) h - poly (Ecd (l2_cvec B)) h) = 0"
proof (cases "idx h < length (bdec B)")
  case True
  then have "ub ! idx h \<in> {0, 1}" using assms(1,2) nth_mem by (metis subsetD)
  then show ?thesis using True assms(3) by (auto simp: poly_bits_poly poly_Ecd l2_cvec_def)
next
  case False
  then show ?thesis using assms(3) by (simp add: poly_bits_poly)
qed

lemma bits_sum:
  assumes lN: "length (bdec B) \<le> N" and lu: "length ub = length (bdec B)"
  shows "(\<Sum>h\<in>H. l2_bvec B h * poly (bits_poly B ub) h) = of_nat (wsum ub (bdec B))"
proof -
  have "(\<Sum>h\<in>H. l2_bvec B h * poly (bits_poly B ub) h)
          = wsum (map (\<lambda>j. poly (bits_poly B ub) (hs j)) [0..<length (bdec B)]) (bdec B)"
    by (rule sum_bvec[OF lN])
  also have "map (\<lambda>j. poly (bits_poly B ub) (hs j)) [0..<length (bdec B)] = map of_nat ub"
  proof (rule nth_equalityI)
    show "length (map (\<lambda>j. poly (bits_poly B ub) (hs j)) [0..<length (bdec B)]) = length (map of_nat ub)"
      using lu by simp
    fix j assume "j < length (map (\<lambda>j. poly (bits_poly B ub) (hs j)) [0..<length (bdec B)])"
    then have j: "j < length (bdec B)" by simp
    then have "j < N" using lN by linarith
    then show "map (\<lambda>j. poly (bits_poly B ub) (hs j)) [0..<length (bdec B)] ! j = map of_nat ub ! j"
      using j lu by (simp add: poly_bits_poly hs_in idx_hs)
  qed
  also have "wsum (map of_nat ub) (bdec B) = (of_nat (wsum ub (bdec B)) :: 'a)"
    using lu by (simp add: wsum_def)
  finally show ?thesis .
qed

theorem l2_complete:
  fixes a :: "nat \<Rightarrow> 'a poly"
  assumes lN: "length (bdec B) \<le> N"
    and valid: "\<And>i. i < k \<Longrightarrow> in_range B (\<Sum>h\<in>H. poly (a i) h ^ 2)"
    and da: "\<And>i. degree (a i) \<le> 2 * N - 1"
  shows "\<exists>u. (\<forall>i. degree (u i) \<le> 2 * N - 1) \<and>
           (\<forall>\<gamma>. \<exists>qa. degree qa \<le> D2 - N \<and> (\<forall>\<alpha>. ac_accept (l2_ac k B u \<gamma>) qa \<alpha>)) \<and>
           (\<forall>\<gamma> \<beta> g. degree g \<le> D2 \<longrightarrow> (\<exists>q r. degree q \<le> D2 - N \<and> (\<forall>i\<ge>N - 1. coeff r i = 0) \<and>
               (\<forall>\<alpha>. ip_accept (l2_ip k B a u \<gamma>) g (\<Sum>h\<in>H. poly g h) q r \<beta> \<alpha>)))"
proof -
  have "\<forall>i. \<exists>ub. i < k \<longrightarrow> length ub = length (bdec B) \<and> set ub \<subseteq> {0, 1} \<and>
            (\<Sum>h\<in>H. poly (a i) h ^ 2) = of_nat (wsum ub (bdec B))"
  proof
    fix i
    show "\<exists>ub. i < k \<longrightarrow> length ub = length (bdec B) \<and> set ub \<subseteq> {0, 1} \<and>
            (\<Sum>h\<in>H. poly (a i) h ^ 2) = of_nat (wsum ub (bdec B))"
    proof (cases "i < k")
      case True
      obtain x :: int where x: "0 \<le> x" "x \<le> int B" "(\<Sum>h\<in>H. poly (a i) h ^ 2) = of_int x"
        using valid[OF True] by (auto simp: in_range_def)
      have xB: "nat x \<le> B" using x by linarith
      obtain ub where ub: "length ub = length (bdec B)" "set ub \<subseteq> {0, 1}" "nat x = wsum ub (bdec B)"
        using binary_cover[OF xB] by blast
      have "(\<Sum>h\<in>H. poly (a i) h ^ 2) = of_nat (wsum ub (bdec B))"
      proof -
        have "(of_int x :: 'a) = of_nat (nat x)" using x(1) by simp
        then show ?thesis using x(3) ub(3) by simp
      qed
      then show ?thesis using ub by blast
    qed simp
  qed
  then obtain U where U: "\<And>i. i < k \<Longrightarrow> length (U i) = length (bdec B) \<and> set (U i) \<subseteq> {0, 1} \<and>
                               (\<Sum>h\<in>H. poly (a i) h ^ 2) = of_nat (wsum (U i) (bdec B))"
    by metis
  define u where "u i = bits_poly B (U i)" for i
  have du: "\<And>i. degree (u i) \<le> 2 * N - 1" unfolding u_def by (rule degree_bits_poly)
  have ac: "\<exists>qa. degree qa \<le> D2 - N \<and> (\<forall>\<alpha>. ac_accept (l2_ac k B u \<gamma>) qa \<alpha>)" for \<gamma>
  proof (rule ac_complete)
    show "\<forall>h\<in>H. poly (l2_ac k B u \<gamma>) h = 0"
    proof
      fix h assume h: "h \<in> H"
      have z: "\<And>i. i < k \<Longrightarrow> poly (u i) h * (poly (u i) h - poly (Ecd (l2_cvec B)) h) = 0"
        using U h by (simp add: u_def bits_ac)
      have "poly (l2_ac k B u \<gamma>) h
              = (\<Sum>i<k. \<gamma> ^ i * (poly (u i) h * (poly (u i) h - poly (Ecd (l2_cvec B)) h)))"
        by (simp add: l2_ac_def poly_sum)
      also have "\<dots> = 0" by (rule sum.neutral) (simp add: z)
      finally show "poly (l2_ac k B u \<gamma>) h = 0" .
    qed
    show "degree (l2_ac k B u \<gamma>) \<le> D2" by (rule degree_l2_ac[OF du])
  qed
  have ip: "\<exists>q r. degree q \<le> D2 - N \<and> (\<forall>i\<ge>N - 1. coeff r i = 0) \<and>
               (\<forall>\<alpha>. ip_accept (l2_ip k B a u \<gamma>) g (\<Sum>h\<in>H. poly g h) q r \<beta> \<alpha>)"
    if dg: "degree g \<le> D2" for \<gamma> \<beta> g
  proof (rule ip_complete)
    have inner: "(\<Sum>h\<in>H. poly (a i ^ 2 - Ecd (l2_bvec B) * u i) h) = 0" if i: "i < k" for i
    proof -
      have "(\<Sum>h\<in>H. poly (a i ^ 2 - Ecd (l2_bvec B) * u i) h)
              = (\<Sum>h\<in>H. poly (a i) h ^ 2) - (\<Sum>h\<in>H. l2_bvec B h * poly (u i) h)"
        by (simp add: sum_subtractf poly_Ecd cong: sum.cong)
      also have "(\<Sum>h\<in>H. l2_bvec B h * poly (u i) h) = of_nat (wsum (U i) (bdec B))"
        unfolding u_def using U[OF i] by (intro bits_sum[OF lN]) simp
      finally show ?thesis using U[OF i] by simp
    qed
    show "(\<Sum>h\<in>H. poly (l2_ip k B a u \<gamma>) h) = 0"
    proof -
      have "(\<Sum>h\<in>H. poly (l2_ip k B a u \<gamma>) h)
              = (\<Sum>i<k. \<gamma> ^ i * (\<Sum>h\<in>H. poly (a i ^ 2 - Ecd (l2_bvec B) * u i) h))"
        by (simp add: l2_ip_def poly_sum sum_distrib_left) (subst sum.swap, simp)
      also have "\<dots> = 0" by (rule sum.neutral) (use inner in auto)
      finally show ?thesis .
    qed
    show "N \<le> D2" by simp
    show "degree (l2_ip k B a u \<gamma>) \<le> D2" by (rule degree_l2_ip[OF da du])
    show "degree g \<le> D2" by (rule dg)
  qed
  show ?thesis using du ac ip by blast
qed

end

end
