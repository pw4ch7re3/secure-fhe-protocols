theory PIOP_Compose
  imports PIOP_Sound "FHE_PIOP_Alg.PIOP_Batch" "FHE_PIOP_Alg.PIOP_Encoding"
begin

section \<open>Soundness of the batched PIOPs \<open>\<Pi>\<^sub>L\<^sub>\<infinity>\<close> (Thm 15), \<open>\<Pi>\<^sub>L\<^sub>2\<close> (Thm 4), \<open>\<Pi>\<^sub>L\<^sub>i\<^sub>n\<close> (Thm 13)\<close>

context piop_field
begin

subsection \<open>A challenge that makes a false batched statement true is rare\<close>

lemma batch_then:
  fixes G :: "'a \<Rightarrow> bool pmf"
  assumes bad: "card {\<gamma>\<in>chal. P \<gamma>} \<le> m" and e: "0 \<le> e"
    and good: "\<And>\<gamma>. \<gamma> \<in> chal \<Longrightarrow> \<not> P \<gamma> \<Longrightarrow> pmf (G \<gamma>) True \<le> e"
  shows "pmf (bind_pmf (pmf_of_set chal) G) True \<le> real m / real (card chal) + e"
proof -
  let ?c = "real (card chal)"
  have "pmf (bind_pmf (pmf_of_set chal) G) True = (\<Sum>\<gamma>\<in>chal. pmf (G \<gamma>) True) / ?c"
    by (simp add: pmf_bind integral_pmf_of_set[OF chal_ne chal_fin])
  moreover have "(\<Sum>\<gamma>\<in>chal. pmf (G \<gamma>) True) \<le> (\<Sum>\<gamma>\<in>chal. of_bool (P \<gamma>) + e)"
  proof (rule sum_mono)
    fix \<gamma> assume "\<gamma> \<in> chal"
    then show "pmf (G \<gamma>) True \<le> of_bool (P \<gamma>) + e"
      using good[of \<gamma>] e pmf_le_1[of "G \<gamma>" True] by (cases "P \<gamma>") auto
  qed
  moreover have "(\<Sum>\<gamma>\<in>chal. of_bool (P \<gamma>) + e) = real (card {\<gamma>\<in>chal. P \<gamma>}) + ?c * e"
    by (simp add: sum.distrib chal_fin Int_def)
  ultimately have "pmf (bind_pmf (pmf_of_set chal) G) True \<le> (real m + ?c * e) / ?c"
    using bad card_chal_pos by (smt (verit) divide_right_mono of_nat_le_iff of_nat_0_le_iff)
  also have "\<dots> = real m / ?c + e" using card_chal_pos chal_ne by (simp add: add_divide_distrib)
  finally show ?thesis .
qed

lemma bad_card:
  assumes "finite {x. Q x}" "card {x. Q x} \<le> m"
  shows "card {\<gamma>\<in>chal. Q \<gamma>} \<le> m"
proof -
  have "card {\<gamma>\<in>chal. Q \<gamma>} \<le> card {x. Q x}" by (rule card_mono[OF assms(1)]) auto
  then show ?thesis using assms(2) by linarith
qed

lemma degree_sum_lessThan:
  fixes k :: nat shows "(\<And>i. i < k \<Longrightarrow> degree (f i :: 'a poly) \<le> D) \<Longrightarrow> degree (\<Sum>i<k. f i) \<le> D"
  by (rule degree_sum_le) auto

lemma ac_sound_pt:
  assumes "h \<in> H" "poly c h \<noteq> 0" "N \<le> D" "degree c \<le> D" "degree q \<le> D - N"
  shows "pmf (one_round (ac_accept c q)) True \<le> real D / real (card chal)"
  using ac_sound[of c D q] assms by blast

subsection \<open>\<open>\<Pi>\<^sub>L\<^sub>\<infinity>\<close> (Fig. 12)\<close>

text \<open>After the prover has sent the digit oracles \<open>aa i j\<close>, the verifier draws \<open>\<beta>, \<gamma>\<close> and both
  run \<open>\<Pi>\<^sub>A\<^sub>C\<close> on the polynomial below; the prover's quotient \<open>q \<beta> \<gamma>\<close> may depend on both.\<close>

definition linf_inner :: "nat \<Rightarrow> 'a poly \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "linf_inner B a aa \<beta> = a - (\<Sum>j<length (bdec B). smult (of_nat (bdec B ! j)) (aa j))
      + (\<Sum>j<length (bdec B). smult (\<beta> ^ Suc j) (aa j ^ 3 - aa j))"

definition linf_poly :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a poly) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "linf_poly k B a aa \<beta> \<gamma> = (\<Sum>i<k. smult (\<gamma> ^ i) (linf_inner B (a i) (aa i) \<beta>))"

definition linf_game :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a poly)
    \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'a poly) \<Rightarrow> bool pmf" where
  "linf_game k B a aa q = bind_pmf (pmf_of_set chal) (\<lambda>\<beta>. bind_pmf (pmf_of_set chal) (\<lambda>\<gamma>.
      one_round (ac_accept (linf_poly k B a aa \<beta> \<gamma>) (q \<beta> \<gamma>))))"

lemma degree_linf_inner:
  assumes "degree a \<le> 2 * N - 1" "\<And>j. degree (aa j) \<le> 2 * N - 1"
  shows "degree (linf_inner B a aa \<beta>) \<le> 3 * (2 * N - 1)"
proof -
  have d3: "degree (aa j ^ 3) \<le> 3 * (2 * N - 1)" for j
    using degree_power_le[of "aa j" 3] assms(2)[of j] by simp
  have s1: "degree (\<Sum>j<length (bdec B). smult (of_nat (bdec B ! j)) (aa j)) \<le> 3 * (2 * N - 1)"
  proof (rule degree_sum_lessThan)
    fix j
    have "degree (aa j) \<le> 3 * (2 * N - 1)" using assms(2)[of j] by linarith
    then show "degree (smult (of_nat (bdec B ! j)) (aa j)) \<le> 3 * (2 * N - 1)"
      by (rule order.trans[OF degree_smult_le])
  qed
  have s2: "degree (\<Sum>j<length (bdec B). smult (\<beta> ^ Suc j) (aa j ^ 3 - aa j)) \<le> 3 * (2 * N - 1)"
  proof (rule degree_sum_lessThan)
    fix j
    have "degree (aa j ^ 3 - aa j) \<le> 3 * (2 * N - 1)"
      using d3[of j] assms(2)[of j] by (intro degree_diff_le) auto
    then show "degree (smult (\<beta> ^ Suc j) (aa j ^ 3 - aa j)) \<le> 3 * (2 * N - 1)"
      by (rule order.trans[OF degree_smult_le])
  qed
  show ?thesis unfolding linf_inner_def
    using assms(1) s1 s2 by (intro degree_add_le degree_diff_le) auto
qed

lemma degree_linf_poly:
  assumes "\<And>i. degree (a i) \<le> 2 * N - 1" "\<And>i j. degree (aa i j) \<le> 2 * N - 1"
  shows "degree (linf_poly k B a aa \<beta> \<gamma>) \<le> 3 * (2 * N - 1)"
  unfolding linf_poly_def
  by (rule degree_sum_lessThan)
     (use degree_linf_inner[OF assms] in \<open>auto intro: order.trans[OF degree_smult_le]\<close>)

lemma poly_linf_inner:
  "poly (linf_inner B a aa \<beta>) x =
     (\<Sum>n<Suc (length (bdec B)).
        \<beta> ^ n * (if n = 0 then poly a x - wsum (map (\<lambda>j. poly (aa j) x) [0..<length (bdec B)]) (bdec B)
                 else poly (aa (n - 1)) x ^ 3 - poly (aa (n - 1)) x))"
proof -
  have w: "wsum (map (\<lambda>j. poly (aa j) x) [0..<length (bdec B)]) (bdec B)
             = (\<Sum>j<length (bdec B). of_nat (bdec B ! j) * poly (aa j) x)"
    by (simp add: wsum_def mult.commute)
  show ?thesis
    by (simp add: sum.lessThan_Suc_shift linf_inner_def poly_sum w del: sum.lessThan_Suc)
qed

lemma N_le_D3: "N \<le> 3 * (2 * N - 1)"
  using N_pos by simp

theorem linf_sound:
  fixes a :: "nat \<Rightarrow> 'a poly" and aa :: "nat \<Rightarrow> nat \<Rightarrow> 'a poly" and q :: "'a \<Rightarrow> 'a \<Rightarrow> 'a poly"
  assumes false: "i0 < k" "h0 \<in> H" "\<not> small B (poly (a i0) h0)"
    and da: "\<And>i. degree (a i) \<le> 2 * N - 1" and daa: "\<And>i j. degree (aa i j) \<le> 2 * N - 1"
    and dq: "\<And>\<beta> \<gamma>. degree (q \<beta> \<gamma>) \<le> 3 * (2 * N - 1) - N"
  shows "pmf (linf_game k B a aa q) True
           \<le> (real (length (bdec B)) + real (k - 1) + real (3 * (2 * N - 1))) / real (card chal)"
proof -
  let ?l = "length (bdec B)" and ?D = "3 * (2 * N - 1)" and ?c = "real (card chal)"
  let ?u = "map (\<lambda>j. poly (aa i0 j) h0) [0..<?l]"
  define S where "S n = (if n = 0 then poly (a i0) h0 - wsum ?u (bdec B)
                         else poly (aa i0 (n - 1)) h0 ^ 3 - poly (aa i0 (n - 1)) h0)" for n
  have nd: "\<not> ((\<forall>j\<in>set ?u. j ^ 3 - j = 0) \<and> poly (a i0) h0 = wsum ?u (bdec B))"
  proof
    assume H: "(\<forall>j\<in>set ?u. j ^ 3 - j = 0) \<and> poly (a i0) h0 = wsum ?u (bdec B)"
    have "small B (poly (a i0) h0)"
      by (rule iffD2[OF linf_decomp_iff], rule exI[of _ ?u]) (use H in simp)
    then show False using false(3) by simp
  qed
  then obtain n where n: "n < Suc ?l" "S n \<noteq> 0"
  proof (cases "poly (a i0) h0 = wsum ?u (bdec B)")
    case True
    then have "\<exists>x\<in>set ?u. x ^ 3 - x \<noteq> 0" using nd by blast
    then obtain j where "j < ?l" "poly (aa i0 j) h0 ^ 3 - poly (aa i0 j) h0 \<noteq> 0" by auto
    then show ?thesis using that[of "Suc j"] by (simp add: S_def)
  next
    case False
    then show ?thesis using that[of 0] by (simp add: S_def)
  qed
  have inner: "poly (linf_inner B (a i0) (aa i0) \<beta>) h0 = (\<Sum>n<Suc ?l. \<beta> ^ n * S n)" for \<beta>
    by (simp add: poly_linf_inner S_def)
  have badb: "card {\<beta>\<in>chal. (\<Sum>n<Suc ?l. \<beta> ^ n * S n) = 0} \<le> ?l"
    using batch_roots[where i=n and k="Suc ?l" and s=S, OF n] by (intro bad_card) auto
  have step: "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<gamma>.
                  one_round (ac_accept (linf_poly k B a aa \<beta> \<gamma>) (q \<beta> \<gamma>)))) True
              \<le> real (k - 1) / ?c + real ?D / ?c"
    if b: "\<beta> \<in> chal" "\<not> (\<Sum>n<Suc ?l. \<beta> ^ n * S n) = 0" for \<beta>
  proof -
    define s where "s i = poly (linf_inner B (a i) (aa i) \<beta>) h0" for i
    have si0: "s i0 \<noteq> 0" using b(2) inner by (simp add: s_def)
    have outer: "poly (linf_poly k B a aa \<beta> \<gamma>) h0 = (\<Sum>i<k. \<gamma> ^ i * s i)" for \<gamma>
      by (simp add: linf_poly_def poly_sum s_def)
    have badg: "card {\<gamma>\<in>chal. (\<Sum>i<k. \<gamma> ^ i * s i) = 0} \<le> k - 1"
      using batch_roots[where i=i0 and k=k and s=s, OF false(1) si0] by (intro bad_card) auto
    show ?thesis
    proof (rule batch_then[OF badg])
      show "0 \<le> real ?D / ?c" by simp
      fix \<gamma> assume "\<gamma> \<in> chal" "\<not> (\<Sum>i<k. \<gamma> ^ i * s i) = 0"
      then have "poly (linf_poly k B a aa \<beta> \<gamma>) h0 \<noteq> 0" by (simp add: outer)
      then show "pmf (one_round (ac_accept (linf_poly k B a aa \<beta> \<gamma>) (q \<beta> \<gamma>))) True \<le> real ?D / ?c"
        by (rule ac_sound_pt[OF false(2) _ N_le_D3 degree_linf_poly[OF da daa] dq])
    qed
  qed
  have "pmf (linf_game k B a aa q) True \<le> real ?l / ?c + (real (k - 1) / ?c + real ?D / ?c)"
    unfolding linf_game_def
    by (rule batch_then[OF badb]) (use step in auto)
  then show ?thesis by (simp add: add_divide_distrib)
qed

text \<open>Completeness of \<open>\<Pi>\<^sub>L\<^sub>\<infinity>\<close>: an honest prover with \<open>\<parallel>a\<^sub>i\<parallel>\<^sub>\<infinity> \<le> B\<close> finds digit vectors, encodes
  them, and its \<open>\<Pi>\<^sub>A\<^sub>C\<close> instance is true for every \<open>\<beta>, \<gamma>\<close>.\<close>

theorem linf_complete:
  assumes small: "\<And>i h. i < k \<Longrightarrow> h \<in> H \<Longrightarrow> small B (poly (a i) h)"
    and da: "\<And>i. degree (a i) \<le> 2 * N - 1"
  shows "\<exists>aa. (\<forall>i j. degree (aa i j) \<le> 2 * N - 1) \<and>
           (\<forall>\<beta> \<gamma>. \<exists>q. degree q \<le> 3 * (2 * N - 1) - N \<and>
                      (\<forall>\<alpha>. ac_accept (linf_poly k B a aa \<beta> \<gamma>) q \<alpha>))"
proof -
  let ?l = "length (bdec B)"
  have "\<forall>i h. \<exists>u. i < k \<longrightarrow> h \<in> H \<longrightarrow>
          length u = ?l \<and> (\<forall>j\<in>set u. j ^ 3 - j = 0) \<and> poly (a i) h = wsum u (bdec B)"
    using small linf_decomp_iff by blast
  then obtain U where U: "\<And>i h. i < k \<Longrightarrow> h \<in> H \<Longrightarrow> length (U i h) = ?l \<and>
      (\<forall>j\<in>set (U i h). j ^ 3 - j = 0) \<and> poly (a i) h = wsum (U i h) (bdec B)" by metis
  define aa where "aa i j = Ecd (\<lambda>h. U i h ! j)" for i j
  have daa: "degree (aa i j) \<le> 2 * N - 1" for i j
    using degree_Ecd[of "\<lambda>h. U i h ! j"] by (simp add: aa_def)
  have van: "poly (linf_poly k B a aa \<beta> \<gamma>) h = 0" if h: "h \<in> H" for \<beta> \<gamma> h
  proof -
    have "poly (linf_inner B (a i) (aa i) \<beta>) h = 0" if i: "i < k" for i
    proof -
      have aah: "poly (aa i j) h = U i h ! j" for j by (simp add: aa_def poly_Ecd h)
      have "map (\<lambda>j. poly (aa i j) h) [0..<?l] = U i h"
        using U[OF i h] by (intro nth_equalityI) (auto simp: aah)
      moreover have "poly (aa i j) h ^ 3 - poly (aa i j) h = 0" if "j < ?l" for j
        using U[OF i h] that by (auto simp: aah)
      ultimately show ?thesis using U[OF i h] unfolding poly_linf_inner
        by (intro sum.neutral ballI) (auto simp del: sum.lessThan_Suc)
    qed
    then show ?thesis by (simp add: linf_poly_def poly_sum)
  qed
  have "\<exists>q. degree q \<le> 3 * (2 * N - 1) - N \<and> (\<forall>\<alpha>. ac_accept (linf_poly k B a aa \<beta> \<gamma>) q \<alpha>)" for \<beta> \<gamma>
    by (rule ac_complete) (use van degree_linf_poly[OF da daa] in auto)
  then show ?thesis using daa by blast
qed

subsection \<open>Conjunctions of sub-protocols\<close>

lemma two_round_mono:
  assumes "\<And>\<beta> \<alpha>. P \<beta> \<alpha> \<Longrightarrow> Q \<beta> \<alpha>"
  shows "pmf (two_round P) True \<le> pmf (two_round Q) True"
proof -
  have "(\<Sum>\<beta>\<in>chal. real (card {\<alpha>\<in>chal. P \<beta> \<alpha>})) \<le> (\<Sum>\<beta>\<in>chal. real (card {\<alpha>\<in>chal. Q \<beta> \<alpha>}))"
    by (intro sum_mono of_nat_mono card_mono) (use chal_fin assms in auto)
  then show ?thesis by (simp add: two_round_prob divide_right_mono)
qed

lemma and_left:
  "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<alpha>1. two_round (\<lambda>\<beta> \<alpha>2. A \<alpha>1 \<and> X \<alpha>1 \<beta> \<alpha>2))) True
     \<le> pmf (one_round A) True"
proof -
  let ?c = "real (card chal)"
  have le: "pmf (two_round (\<lambda>\<beta> \<alpha>2. A \<alpha>1 \<and> X \<alpha>1 \<beta> \<alpha>2)) True \<le> of_bool (A \<alpha>1)" for \<alpha>1
  proof (cases "A \<alpha>1")
    case False
    then show ?thesis by (simp add: two_round_prob)
  qed (simp add: pmf_le_1)
  have "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<alpha>1. two_round (\<lambda>\<beta> \<alpha>2. A \<alpha>1 \<and> X \<alpha>1 \<beta> \<alpha>2))) True
          = (\<Sum>\<alpha>1\<in>chal. pmf (two_round (\<lambda>\<beta> \<alpha>2. A \<alpha>1 \<and> X \<alpha>1 \<beta> \<alpha>2)) True) / ?c"
    by (simp add: pmf_bind integral_pmf_of_set[OF chal_ne chal_fin])
  also have "\<dots> \<le> (\<Sum>\<alpha>1\<in>chal. of_bool (A \<alpha>1)) / ?c"
    by (intro divide_right_mono sum_mono le) simp
  also have "\<dots> = pmf (one_round A) True"
    by (simp add: one_round_prob chal_fin Int_def)
  finally show ?thesis .
qed

lemma and_right:
  assumes "\<And>\<alpha>1. \<alpha>1 \<in> chal \<Longrightarrow> pmf (two_round (X \<alpha>1)) True \<le> e"
  shows "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<alpha>1. two_round (\<lambda>\<beta> \<alpha>2. A \<alpha>1 \<and> X \<alpha>1 \<beta> \<alpha>2))) True \<le> e"
proof (rule randomised_bound)
  fix \<alpha>1 assume "\<alpha>1 \<in> set_pmf (pmf_of_set chal)"
  then have "\<alpha>1 \<in> chal" using chal_fin chal_ne by simp
  have "pmf (two_round (\<lambda>\<beta> \<alpha>2. A \<alpha>1 \<and> X \<alpha>1 \<beta> \<alpha>2)) True \<le> pmf (two_round (X \<alpha>1)) True"
    by (rule two_round_mono) simp
  then show "pmf (two_round (\<lambda>\<beta> \<alpha>2. A \<alpha>1 \<and> X \<alpha>1 \<beta> \<alpha>2)) True \<le> e"
    using assms[OF \<open>\<alpha>1 \<in> chal\<close>] by linarith
qed

subsection \<open>\<open>\<Pi>\<^sub>L\<^sub>2\<close> (Fig. 5)\<close>

definition l2_bvec :: "nat \<Rightarrow> 'a \<Rightarrow> 'a" where
  "l2_bvec B h = (if idx h < length (bdec B) then of_nat (bdec B ! idx h) else 0)"

definition l2_cvec :: "nat \<Rightarrow> 'a \<Rightarrow> 'a" where
  "l2_cvec B h = (if idx h < length (bdec B) then 1 else 0)"

definition l2_ac :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "l2_ac k B u \<gamma> = (\<Sum>i<k. smult (\<gamma> ^ i) (u i * (u i - Ecd (l2_cvec B))))"

definition l2_ip :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "l2_ip k B a u \<gamma> = (\<Sum>i<k. smult (\<gamma> ^ i) (a i ^ 2 - Ecd (l2_bvec B) * u i))"

text \<open>The prover first sends the bit oracles \<open>u\<close>; after \<open>\<gamma>\<close> both sub-protocols run, with
  prover messages allowed to depend on every earlier challenge.\<close>

definition l2_game where
  "l2_game k B a u qa g \<mu> qi ri = bind_pmf (pmf_of_set chal) (\<lambda>\<gamma>.
     bind_pmf (pmf_of_set chal) (\<lambda>\<alpha>1. two_round (\<lambda>\<beta> \<alpha>2.
       ac_accept (l2_ac k B u \<gamma>) (qa \<gamma>) \<alpha>1 \<and>
       ip_accept (l2_ip k B a u \<gamma>) (g \<gamma> \<alpha>1) (\<mu> \<gamma> \<alpha>1) (qi \<gamma> \<alpha>1 \<beta>) (ri \<gamma> \<alpha>1 \<beta>) \<beta> \<alpha>2)))"

abbreviation D2 :: nat where "D2 \<equiv> 2 * (2 * N - 1) + (N - 1)"

lemma degree_l2_ac:
  assumes "\<And>i. degree (u i) \<le> 2 * N - 1"
  shows "degree (l2_ac k B u \<gamma>) \<le> D2"
  unfolding l2_ac_def
proof (rule degree_sum_lessThan)
  fix i
  have "degree (u i - Ecd (l2_cvec B)) \<le> 2 * N - 1"
    using assms[of i] degree_Ecd[of "l2_cvec B"] by (intro degree_diff_le) auto
  then have "degree (u i * (u i - Ecd (l2_cvec B))) \<le> D2"
    using degree_mult_le[of "u i" "u i - Ecd (l2_cvec B)"] assms[of i] by linarith
  then show "degree (smult (\<gamma> ^ i) (u i * (u i - Ecd (l2_cvec B)))) \<le> D2"
    by (rule order.trans[OF degree_smult_le])
qed

lemma degree_l2_ip:
  assumes "\<And>i. degree (a i) \<le> 2 * N - 1" "\<And>i. degree (u i) \<le> 2 * N - 1"
  shows "degree (l2_ip k B a u \<gamma>) \<le> D2"
  unfolding l2_ip_def
proof (rule degree_sum_lessThan)
  fix i
  have "degree (a i ^ 2) \<le> D2" using degree_power_le[of "a i" 2] assms(1)[of i] by simp
  moreover have "degree (Ecd (l2_bvec B) * u i) \<le> D2"
    using degree_mult_le[of "Ecd (l2_bvec B)" "u i"] degree_Ecd[of "l2_bvec B"] assms(2)[of i] by linarith
  ultimately have "degree (a i ^ 2 - Ecd (l2_bvec B) * u i) \<le> D2" by (rule degree_diff_le)
  then show "degree (smult (\<gamma> ^ i) (a i ^ 2 - Ecd (l2_bvec B) * u i)) \<le> D2"
    by (rule order.trans[OF degree_smult_le])
qed

lemma sum_prefix:
  assumes "l \<le> N"
  shows "(\<Sum>j<N. (if j < l then f j else 0)) = (\<Sum>j<l. f j :: 'a)"
proof -
  have "(\<Sum>j<N. (if j < l then f j else 0)) = (\<Sum>j\<in>{..<N} \<inter> {j. j < l}. f j)"
    by (simp add: sum.inter_restrict)
  also have "{..<N} \<inter> {j. j < l} = {..<l}" using assms by auto
  finally show ?thesis .
qed

lemma sum_bvec:
  assumes "length (bdec B) \<le> N"
  shows "(\<Sum>h\<in>H. l2_bvec B h * U h) = wsum (map (\<lambda>j. U (hs j)) [0..<length (bdec B)]) (bdec B)"
proof -
  have "(\<Sum>h\<in>H. l2_bvec B h * U h) = (\<Sum>j<N. l2_bvec B (hs j) * U (hs j))" by (rule sum_H_enum)
  also have "\<dots> = (\<Sum>j<N. if j < length (bdec B) then of_nat (bdec B ! j) * U (hs j) else 0)"
    by (rule sum.cong) (auto simp: l2_bvec_def idx_hs)
  also have "\<dots> = (\<Sum>j<length (bdec B). of_nat (bdec B ! j) * U (hs j))" by (rule sum_prefix[OF assms])
  also have "\<dots> = wsum (map (\<lambda>j. U (hs j)) [0..<length (bdec B)]) (bdec B)"
    by (simp add: wsum_def mult.commute)
  finally show ?thesis .
qed

theorem l2_sound:
  fixes a u :: "nat \<Rightarrow> 'a poly"
  assumes lN: "length (bdec B) \<le> N"
    and false: "i0 < k" "\<not> in_range B (\<Sum>h\<in>H. poly (a i0) h ^ 2)"
    and da: "\<And>i. degree (a i) \<le> 2 * N - 1" and du: "\<And>i. degree (u i) \<le> 2 * N - 1"
    and dqa: "\<And>\<gamma>. degree (qa \<gamma>) \<le> D2 - N" and dg: "\<And>\<gamma> \<alpha>1. degree (g \<gamma> \<alpha>1) \<le> D2"
    and dqi: "\<And>\<gamma> \<alpha>1 \<beta>. degree (qi \<gamma> \<alpha>1 \<beta>) \<le> D2 - N"
    and dri: "\<And>\<gamma> \<alpha>1 \<beta>. \<forall>i\<ge>N - 1. coeff (ri \<gamma> \<alpha>1 \<beta>) i = 0"
  shows "pmf (l2_game k B a u qa g \<mu> qi ri) True \<le> (real (k - 1) + 1 + real D2) / real (card chal)"
proof -
  let ?c = "real (card chal)" and ?l = "length (bdec B)"
  have ND: "N \<le> D2" by simp
  have cv: "poly (Ecd (l2_cvec B)) h = l2_cvec B h" if "h \<in> H" for h using that by (rule poly_Ecd)
  have bv: "poly (Ecd (l2_bvec B)) h = l2_bvec B h" if "h \<in> H" for h using that by (rule poly_Ecd)
  have "pmf (l2_game k B a u qa g \<mu> qi ri) True \<le> real (k - 1) / ?c + (1 + real D2) / ?c"
  proof (cases "\<exists>h0\<in>H. poly (u i0) h0 * (poly (u i0) h0 - l2_cvec B h0) \<noteq> 0")
    case True
    then obtain h0 where h0: "h0 \<in> H" "poly (u i0) h0 * (poly (u i0) h0 - l2_cvec B h0) \<noteq> 0" by blast
    define S where "S i = poly (u i) h0 * (poly (u i) h0 - l2_cvec B h0)" for i
    have ev: "poly (l2_ac k B u \<gamma>) h0 = (\<Sum>i<k. \<gamma> ^ i * S i)" for \<gamma>
      by (simp add: l2_ac_def poly_sum S_def cv[OF h0(1)])
    have bad: "card {\<gamma>\<in>chal. (\<Sum>i<k. \<gamma> ^ i * S i) = 0} \<le> k - 1"
      using batch_roots[where i=i0 and k=k and s=S] false(1) h0(2) by (intro bad_card) (auto simp: S_def)
    show ?thesis unfolding l2_game_def
    proof (rule batch_then[OF bad])
      fix \<gamma> assume "\<gamma> \<in> chal" "\<not> (\<Sum>i<k. \<gamma> ^ i * S i) = 0"
      then have nz: "poly (l2_ac k B u \<gamma>) h0 \<noteq> 0" by (simp add: ev)
      have ac: "pmf (one_round (ac_accept (l2_ac k B u \<gamma>) (qa \<gamma>))) True \<le> real D2 / ?c"
        by (rule ac_sound_pt[OF h0(1) nz ND degree_l2_ac[OF du] dqa])
      have le1: "real D2 / ?c \<le> (1 + real D2) / ?c" by (rule divide_right_mono) simp_all
      show "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<alpha>1. two_round (\<lambda>\<beta> \<alpha>2.
          ac_accept (l2_ac k B u \<gamma>) (qa \<gamma>) \<alpha>1 \<and>
          ip_accept (l2_ip k B a u \<gamma>) (g \<gamma> \<alpha>1) (\<mu> \<gamma> \<alpha>1) (qi \<gamma> \<alpha>1 \<beta>) (ri \<gamma> \<alpha>1 \<beta>) \<beta> \<alpha>2))) True
          \<le> (1 + real D2) / ?c"
        by (rule order.trans[OF and_left]) (use ac le1 in linarith)
    qed simp
  next
    case False
    then have bin: "poly (u i0) h * (poly (u i0) h - l2_cvec B h) = 0" if "h \<in> H" for h
      using that by blast
    define s where "s i = (\<Sum>h\<in>H. poly (a i) h ^ 2 - l2_bvec B h * poly (u i) h)" for i
    have s0: "s i0 \<noteq> 0"
    proof
      assume "s i0 = 0"
      let ?w = "map (\<lambda>j. poly (u i0) (hs j)) [0..<?l]"
      have "(\<Sum>h\<in>H. poly (a i0) h ^ 2) = (\<Sum>h\<in>H. l2_bvec B h * poly (u i0) h)"
        using \<open>s i0 = 0\<close> by (simp add: s_def sum_subtractf)
      also have "\<dots> = wsum ?w (bdec B)" by (rule sum_bvec[OF lN])
      finally have eq: "(\<Sum>h\<in>H. poly (a i0) h ^ 2) = wsum ?w (bdec B)" .
      have "\<forall>x\<in>set ?w. x * (x - 1) = 0"
      proof
        fix x assume "x \<in> set ?w"
        then obtain j where j: "j < ?l" "x = poly (u i0) (hs j)" by auto
        then have "j < N" using lN by simp
        then show "x * (x - 1) = 0"
          using bin[OF hs_in[OF \<open>j < N\<close>]] j by (simp add: l2_cvec_def idx_hs)
      qed
      then have "in_range B (\<Sum>h\<in>H. poly (a i0) h ^ 2)"
        using l2_decomp_iff eq by (metis length_map length_upt minus_nat.diff_0)
      then show False using false(2) by simp
    qed
    have ev: "(\<Sum>h\<in>H. poly (l2_ip k B a u \<gamma>) h) = (\<Sum>i<k. \<gamma> ^ i * s i)" for \<gamma>
    proof -
      have "(\<Sum>h\<in>H. poly (l2_ip k B a u \<gamma>) h)
              = (\<Sum>h\<in>H. \<Sum>i<k. \<gamma> ^ i * (poly (a i) h ^ 2 - l2_bvec B h * poly (u i) h))"
        by (rule sum.cong) (simp_all add: l2_ip_def poly_sum bv)
      also have "\<dots> = (\<Sum>i<k. \<gamma> ^ i * s i)"
        by (subst sum.swap) (simp add: s_def sum_distrib_left)
      finally show ?thesis .
    qed
    have bad: "card {\<gamma>\<in>chal. (\<Sum>i<k. \<gamma> ^ i * s i) = 0} \<le> k - 1"
      using batch_roots[where i=i0 and k=k and s=s, OF false(1) s0] by (intro bad_card) auto
    show ?thesis unfolding l2_game_def
    proof (rule batch_then[OF bad])
      fix \<gamma> assume "\<gamma> \<in> chal" "\<not> (\<Sum>i<k. \<gamma> ^ i * s i) = 0"
      then have nz: "(\<Sum>h\<in>H. poly (l2_ip k B a u \<gamma>) h) \<noteq> 0" by (simp add: ev)
      show "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<alpha>1. two_round (\<lambda>\<beta> \<alpha>2.
          ac_accept (l2_ac k B u \<gamma>) (qa \<gamma>) \<alpha>1 \<and>
          ip_accept (l2_ip k B a u \<gamma>) (g \<gamma> \<alpha>1) (\<mu> \<gamma> \<alpha>1) (qi \<gamma> \<alpha>1 \<beta>) (ri \<gamma> \<alpha>1 \<beta>) \<beta> \<alpha>2))) True
          \<le> (1 + real D2) / ?c"
        by (rule and_right, rule ip_sound[OF nz ND degree_l2_ip[OF da du] dg dqi dri])
    qed simp
  qed
  then show ?thesis by (simp add: add_divide_distrib)
qed

subsection \<open>\<open>\<Pi>\<^sub>L\<^sub>i\<^sub>n\<close> (Fig. 10)\<close>

text \<open>\<open>M i j l\<close> is entry \<open>(j, l)\<close> of \<open>M\<^sub>i\<close>; vector slot \<open>j\<close> is the value at \<open>h\<^sub>j\<close>.  With
  \<open>\<^bold>v = (1, v, \<dots>, v\<^sup>N\<^sup>-\<^sup>1)\<close> and \<open>\<^bold>w\<^sub>i = M\<^sub>i\<^sup>\<top> \<^bold>v\<close>, the sub-protocol is \<open>\<Pi>\<^sub>I\<^sub>P\<close> on
  \<open>\<Sum>\<^sub>i \<gamma>\<^sup>i (\<^bold>w\<^sub>i \<odot> X\<^sub>i - \<^bold>v \<odot> X\<^sub>i\<^sub>+\<^sub>k)\<close>.\<close>

definition lin_v :: "'a \<Rightarrow> 'a poly" where "lin_v v = Ecd (\<lambda>h. v ^ idx h)"

definition lin_w :: "(nat \<Rightarrow> nat \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "lin_w M v = Ecd (\<lambda>h. \<Sum>j<N. M j (idx h) * v ^ j)"

definition lin_ip :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a) \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> (nat \<Rightarrow> 'a poly)
    \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "lin_ip k M a b v \<gamma> = (\<Sum>i<k. smult (\<gamma> ^ i) (lin_w (M i) v * a i - lin_v v * b i))"

definition lin_game where
  "lin_game k M a b g \<mu> q r = bind_pmf (pmf_of_set chal) (\<lambda>v. bind_pmf (pmf_of_set chal) (\<lambda>\<gamma>.
     two_round (\<lambda>\<beta> \<alpha>. ip_accept (lin_ip k M a b v \<gamma>) (g v \<gamma>) (\<mu> v \<gamma>) (q v \<gamma> \<beta>) (r v \<gamma> \<beta>) \<beta> \<alpha>)))"

abbreviation D1 :: nat where "D1 \<equiv> (2 * N - 1) + (N - 1)"

lemma degree_lin_ip:
  assumes "\<And>i. degree (a i) \<le> 2 * N - 1" "\<And>i. degree (b i) \<le> 2 * N - 1"
  shows "degree (lin_ip k M a b v \<gamma>) \<le> D1"
  unfolding lin_ip_def
proof (rule degree_sum_lessThan)
  fix i
  have w: "degree (lin_w (M i) v) \<le> N - 1"
    using degree_Ecd[of "\<lambda>h. \<Sum>j<N. M i j (idx h) * v ^ j"] unfolding lin_w_def by linarith
  have vv: "degree (lin_v v) \<le> N - 1"
    using degree_Ecd[of "\<lambda>h. v ^ idx h"] unfolding lin_v_def by linarith
  have "degree (lin_w (M i) v * a i) \<le> D1"
    using degree_mult_le[of "lin_w (M i) v" "a i"] w assms(1)[of i] by linarith
  moreover have "degree (lin_v v * b i) \<le> D1"
    using degree_mult_le[of "lin_v v" "b i"] vv assms(2)[of i] by linarith
  ultimately have "degree (lin_w (M i) v * a i - lin_v v * b i) \<le> D1" by (rule degree_diff_le)
  then show "degree (smult (\<gamma> ^ i) (lin_w (M i) v * a i - lin_v v * b i)) \<le> D1"
    by (rule order.trans[OF degree_smult_le])
qed

lemma lin_inner:
  "(\<Sum>h\<in>H. poly (lin_w Mi v) h * poly ai h - poly (lin_v v) h * poly bi h)
     = (\<Sum>j<N. v ^ j * ((\<Sum>l<N. Mi j l * poly ai (hs l)) - poly bi (hs j)))"
proof -
  have "(\<Sum>h\<in>H. poly (lin_w Mi v) h * poly ai h - poly (lin_v v) h * poly bi h)
          = (\<Sum>l<N. (\<Sum>j<N. Mi j l * v ^ j) * poly ai (hs l) - v ^ l * poly bi (hs l))"
    by (simp add: sum_H_enum lin_w_def lin_v_def poly_Ecd hs_in idx_hs)
  also have "\<dots> = (\<Sum>l<N. \<Sum>j<N. v ^ j * (Mi j l * poly ai (hs l))) - (\<Sum>j<N. v ^ j * poly bi (hs j))"
    by (simp add: sum_subtractf sum_distrib_right sum_distrib_left mult_ac)
  also have "\<dots> = (\<Sum>j<N. v ^ j * ((\<Sum>l<N. Mi j l * poly ai (hs l)) - poly bi (hs j)))"
    by (subst sum.swap) (simp add: sum_subtractf sum_distrib_left right_diff_distrib)
  finally show ?thesis .
qed

theorem lin_sound:
  fixes a b :: "nat \<Rightarrow> 'a poly"
  assumes false: "i0 < k" "j0 < N" "(\<Sum>l<N. M i0 j0 l * poly (a i0) (hs l)) \<noteq> poly (b i0) (hs j0)"
    and da: "\<And>i. degree (a i) \<le> 2 * N - 1" and db: "\<And>i. degree (b i) \<le> 2 * N - 1"
    and dg: "\<And>v \<gamma>. degree (g v \<gamma>) \<le> D1"
    and dq: "\<And>v \<gamma> \<beta>. degree (q v \<gamma> \<beta>) \<le> D1 - N"
    and dr: "\<And>v \<gamma> \<beta>. \<forall>i\<ge>N - 1. coeff (r v \<gamma> \<beta>) i = 0"
  shows "pmf (lin_game k M a b g \<mu> q r) True
           \<le> (real (N - 1) + real (k - 1) + 1 + real D1) / real (card chal)"
proof -
  let ?c = "real (card chal)"
  have ND: "N \<le> D1" by simp
  define E where "E i j = (\<Sum>l<N. M i j l * poly (a i) (hs l)) - poly (b i) (hs j)" for i j
  define t where "t i v = (\<Sum>j<N. v ^ j * E i j)" for i v
  have E0: "E i0 j0 \<noteq> 0" using false(3) by (simp add: E_def)
  have badv: "card {v\<in>chal. t i0 v = 0} \<le> N - 1"
    using batch_roots[where i=j0 and k=N and s="E i0", OF false(2) E0] by (intro bad_card) (auto simp: t_def)
  have ev: "(\<Sum>h\<in>H. poly (lin_ip k M a b v \<gamma>) h) = (\<Sum>i<k. \<gamma> ^ i * t i v)" for v \<gamma>
  proof -
    have "(\<Sum>h\<in>H. poly (lin_ip k M a b v \<gamma>) h)
            = (\<Sum>i<k. \<gamma> ^ i * (\<Sum>h\<in>H. poly (lin_w (M i) v * a i - lin_v v * b i) h))"
      by (simp add: lin_ip_def poly_sum sum_distrib_left) (subst sum.swap, simp)
    also have "\<dots> = (\<Sum>i<k. \<gamma> ^ i * t i v)" by (simp add: lin_inner t_def E_def)
    finally show ?thesis .
  qed
  have step: "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<gamma>. two_round (\<lambda>\<beta> \<alpha>.
                 ip_accept (lin_ip k M a b v \<gamma>) (g v \<gamma>) (\<mu> v \<gamma>) (q v \<gamma> \<beta>) (r v \<gamma> \<beta>) \<beta> \<alpha>))) True
              \<le> real (k - 1) / ?c + (1 + real D1) / ?c"
    if "v \<in> chal" "\<not> t i0 v = 0" for v
  proof -
    have badg: "card {\<gamma>\<in>chal. (\<Sum>i<k. \<gamma> ^ i * t i v) = 0} \<le> k - 1"
      using batch_roots[where i=i0 and k=k and s="\<lambda>i. t i v", OF false(1) that(2)] by (intro bad_card) auto
    show ?thesis
    proof (rule batch_then[OF badg])
      fix \<gamma> assume "\<gamma> \<in> chal" "\<not> (\<Sum>i<k. \<gamma> ^ i * t i v) = 0"
      then have nz: "(\<Sum>h\<in>H. poly (lin_ip k M a b v \<gamma>) h) \<noteq> 0" by (simp add: ev)
      show "pmf (two_round (\<lambda>\<beta> \<alpha>. ip_accept (lin_ip k M a b v \<gamma>) (g v \<gamma>) (\<mu> v \<gamma>)
                (q v \<gamma> \<beta>) (r v \<gamma> \<beta>) \<beta> \<alpha>)) True \<le> (1 + real D1) / ?c"
        by (rule ip_sound[OF nz ND degree_lin_ip[OF da db] dg dq dr])
    qed simp
  qed
  have "pmf (lin_game k M a b g \<mu> q r) True \<le> real (N - 1) / ?c + (real (k - 1) / ?c + (1 + real D1) / ?c)"
    unfolding lin_game_def by (rule batch_then[OF badv]) (use step in auto)
  then show ?thesis by (simp add: add_divide_distrib)
qed

end

end
