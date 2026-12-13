(*  Title:      Negacyclic.thy
    Multiplication by c in Z[X]/(X^N + 1), as an integer matrix on coefficient vectors,
    has operator norm at most ||c||_1: it is a sum of c_k times the matrix of X^k, and
    each X^k acts as a signed permutation of coordinates (an isometry).  This turns the
    paper's hypothesis ||c||_1 <= B into the hypothesis opbound of Theorem 1.
*)

theory Negacyclic
  imports Hint_RLWE
begin

text \<open>Coordinates are numbered 0 .. N-1 by a fixed bijection ix (N = CARD('n)).\<close>

definition ix :: "'n::finite \<Rightarrow> nat" where
  "ix = (SOME f. bij_betw f (UNIV :: 'n set) {..<CARD('n)})"

lemma bij_ix: "bij_betw (ix :: 'n::finite \<Rightarrow> nat) UNIV {..<CARD('n)}"
proof -
  have "\<exists>f. bij_betw f (UNIV :: 'n set) {..<CARD('n)}"
    by (metis bij_betw_inv ex_bij_betw_nat_finite finite lessThan_atLeast0)
  then show ?thesis unfolding ix_def by (rule someI_ex)
qed

lemma ix_lt: "ix (i :: 'n::finite) < CARD('n)"
  using bij_betw_apply[OF bij_ix] by auto

lemma ix_inj: "ix (i :: 'n::finite) = ix j \<longleftrightarrow> i = j"
  using bij_betw_imp_inj_on[OF bij_ix] by (auto simp: inj_on_def)

lemma ix_surj: "k < CARD('n) \<Longrightarrow> \<exists>i :: 'n::finite. ix i = k"
  using bij_betw_imp_surj_on[OF bij_ix] by (metis image_iff lessThan_iff UNIV_I)

text \<open>The exponent of X that sends coordinate j to coordinate i, and its sign.\<close>

definition dd :: "'n::finite \<Rightarrow> 'n \<Rightarrow> nat" where
  "dd i j = (if ix j \<le> ix i then ix i - ix j else CARD('n) + ix i - ix j)"

definition sg :: "'n::finite \<Rightarrow> 'n \<Rightarrow> int" where
  "sg i j = (if ix j \<le> ix i then 1 else - 1)"

lemma dd_lt: "dd (i :: 'n::finite) j < CARD('n)"
  using ix_lt[of i] ix_lt[of j] by (auto simp: dd_def)

text \<open>The negacyclic multiplication matrix of c = sum_k c_k X^k:
  (c * s)_a = sum_{b <= a} c_{a-b} s_b - sum_{b > a} c_{N+a-b} s_b.\<close>

definition nc :: "(nat \<Rightarrow> int) \<Rightarrow> 'n::finite \<Rightarrow> 'n \<Rightarrow> int" where
  "nc c i j = sg i j * c (dd i j)"

definition pm :: "nat \<Rightarrow> real^'n::finite^'n" where
  "pm k = (\<chi> i j. if dd i j = k then real_of_int (sg i j) else 0)"

lemma rmat_nc: "rmat (nc c) = (\<Sum>k<CARD('n). real_of_int (c k) *\<^sub>R (pm k :: real^'n::finite^'n))"
proof -
  have "(\<Sum>k<CARD('n). real_of_int (c k) * (if dd i j = k then real_of_int (sg i j) else 0))
      = real_of_int (sg i j) * real_of_int (c (dd i j))" for i j :: 'n
    using dd_lt[of i j] by (simp add: if_distrib[of "\<lambda>x. _ * x"] sum.delta' mult.commute cong: if_cong)
  then show ?thesis
    by (simp add: vec_eq_iff rmat_def nc_def pm_def sum_component)
qed

lemma sum_matrix_vector:
  "(\<Sum>k\<in>K. (A k :: real^'n::finite^'m)) *v x = (\<Sum>k\<in>K. A k *v x)"
  by (induction K rule: infinite_finite_induct) (simp_all add: matrix_vector_mult_add_rdistrib)

definition tt :: "'n::finite \<Rightarrow> nat \<Rightarrow> nat" where
  "tt i k = (if k \<le> ix i then ix i - k else CARD('n) + ix i - k)"

lemma dd_iff: "k < CARD('n) \<Longrightarrow> dd (i :: 'n::finite) j = k \<longleftrightarrow> ix j = tt i k"
  using ix_lt[of i] ix_lt[of j] by (auto simp: dd_def tt_def)

lemma tt_lt: "k < CARD('n) \<Longrightarrow> tt (i :: 'n::finite) k < CARD('n)"
  using ix_lt[of i] by (auto simp: tt_def)

definition pi_k :: "nat \<Rightarrow> 'n::finite \<Rightarrow> 'n" where
  "pi_k k i = (THE j. ix j = tt i k)"

lemma pi_k: "k < CARD('n) \<Longrightarrow> ix (pi_k k (i :: 'n::finite)) = tt i k"
proof -
  assume k: "k < CARD('n)"
  obtain j :: 'n where j: "ix j = tt i k" using ix_surj[OF tt_lt[OF k]] by blast
  have u: "\<exists>!j :: 'n. ix j = tt i k" using j ix_inj by metis
  have "(THE j. ix j = tt i k) = j" by (rule the1_equality[OF u j])
  then show ?thesis by (simp add: pi_k_def j)
qed

lemma inj_pi_k: "k < CARD('n) \<Longrightarrow> inj (pi_k k :: 'n::finite \<Rightarrow> 'n)"
proof (rule injI)
  fix i i' :: 'n assume k: "k < CARD('n)" and e: "pi_k k i = pi_k k i'"
  then have "tt i k = tt i' k" using pi_k[OF k, of i] pi_k[OF k, of i'] by simp
  then have "ix i = ix i'" using ix_lt[of i] ix_lt[of i'] k by (auto simp: tt_def split: if_splits)
  then show "i = i'" by (simp add: ix_inj)
qed

lemma pm_vec: "k < CARD('n) \<Longrightarrow> (pm k *v x) $ i = real_of_int (sg i (pi_k k i)) * x $ pi_k k (i :: 'n::finite)"
proof -
  assume k: "k < CARD('n)"
  have "(pm k *v x) $ i = (\<Sum>j\<in>UNIV. (if j = pi_k k i then real_of_int (sg i j) else 0) * x $ j)"
  proof -
    have "dd i j = k \<longleftrightarrow> j = pi_k k i" for j
      using dd_iff[OF k, of i j] pi_k[OF k, of i] ix_inj by metis
    then show ?thesis by (simp add: matrix_vector_mult_def pm_def)
  qed
  also have "\<dots> = real_of_int (sg i (pi_k k i)) * x $ pi_k k i"
    by (simp add: if_distrib[of "\<lambda>y. y * _"] sum.delta cong: if_cong)
  finally show ?thesis .
qed

lemma pm_isometry: "k < CARD('n) \<Longrightarrow> norm (pm k *v x) = norm (x :: real^'n::finite)"
proof -
  assume k: "k < CARD('n)"
  have sq: "(real_of_int (sg i j))\<^sup>2 = 1" for i j :: 'n by (simp add: sg_def)
  have "(pm k *v x) \<bullet> (pm k *v x) = (\<Sum>i\<in>UNIV. (x $ pi_k k i)\<^sup>2)"
    by (simp add: inner_vec_def pm_vec[OF k] power2_eq_square[symmetric] power_mult_distrib sq)
  also have "\<dots> = (\<Sum>i\<in>UNIV. (x $ i)\<^sup>2)"
  proof -
    have s: "pi_k k ` UNIV = (UNIV :: 'n set)"
      using inj_pi_k[OF k] by (simp add: finite_UNIV_inj_surj)
    show ?thesis
      using sum.reindex[OF inj_pi_k[OF k], of "\<lambda>j. (x $ j)\<^sup>2"] s by simp
  qed
  also have "\<dots> = x \<bullet> x" by (simp add: inner_vec_def power2_eq_square)
  finally show ?thesis by (simp add: norm_eq_sqrt_inner)
qed

theorem nc_opbound:
  assumes "(\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> B"
  shows "opbound (nc c :: 'n::finite \<Rightarrow> 'n \<Rightarrow> int) B"
  unfolding opbound_def
proof
  fix x :: "real^'n"
  have "norm (rmat (nc c) *v x) = norm (\<Sum>k<CARD('n). real_of_int (c k) *\<^sub>R (pm k *v x))"
    by (simp add: rmat_nc sum_matrix_vector scaleR_matrix_vector_assoc)
  also have "\<dots> \<le> (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar> * norm (pm k *v x))"
    by (rule order_trans[OF norm_sum]) simp
  also have "\<dots> = (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) * norm x"
    by (simp add: pm_isometry sum_distrib_right)
  also have "\<dots> \<le> B * norm x"
    using assms by (intro mult_right_mono) simp_all
  finally show "norm (rmat (nc c) *v x) \<le> B * norm x" .
qed

text \<open>Theorem 1 with the paper's hypothesis on hint polynomials: the adversary outputs
  coefficient sequences (c_s, c_e) with ||c_s||_1 <= Bs and ||c_e||_1 <= Be.\<close>

context hint_rlwe_params
begin

theorem thm1_l1:
  assumes valid: "\<And>a cs ce st. (cs, ce, st) \<in> set_spmf (fst A a) \<Longrightarrow>
      (\<exists>c. cs = nc c \<and> (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Bs) \<and>
      (\<exists>c. ce = nc c \<and> (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Be)"
  shows "hint_adv A \<le> rlwe_adv (red A) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))"
proof (rule thm1)
  fix a cs ce st assume "(cs, ce, st) \<in> set_spmf (fst A a)"
  then obtain c c' where "cs = nc c" "(\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Bs"
      "ce = nc c'" "(\<Sum>k<CARD('n). \<bar>real_of_int (c' k)\<bar>) \<le> Be"
    using valid by blast
  then show "opbound cs Bs \<and> opbound ce Be" by (simp add: nc_opbound)
qed

end

end
