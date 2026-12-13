theory PIOP_Batch
  imports "HOL-Computational_Algebra.Polynomial" "HOL-Library.Discrete_Functions"
begin

section \<open>Algebraic facts behind \<open>\<Pi>\<^sub>L\<^sub>i\<^sub>n\<close>, \<open>\<Pi>\<^sub>L\<^sub>\<infinity>\<close> and \<open>\<Pi>\<^sub>L\<^sub>2\<close> (Thms 13, 15, 4)\<close>

subsection \<open>Random-linear-combination batching (Schwartz--Zippel in one variable)\<close>

lemma batch_poly:
  fixes s :: "nat \<Rightarrow> 'a::field" and k :: nat
  defines "P \<equiv> (\<Sum>j<k. monom (s j) j)"
  shows "poly P x = (\<Sum>j<k. x ^ j * s j)" and "degree P \<le> k - 1"
    and "i < k \<Longrightarrow> coeff P i = s i"
proof -
  show "poly P x = (\<Sum>j<k. x ^ j * s j)" by (simp add: P_def poly_sum poly_monom mult.commute)
  show "degree P \<le> k - 1" unfolding P_def
    by (rule degree_sum_le) (auto intro: order.trans[OF degree_monom_le])
  assume "i < k"
  then show "coeff P i = s i" by (simp add: P_def coeff_sum coeff_monom)
qed

theorem batch_roots:
  fixes s :: "nat \<Rightarrow> 'a::field"
  assumes "i < k" "s i \<noteq> 0"
  shows "finite {x. (\<Sum>j<k. x ^ j * s j) = 0}" "card {x. (\<Sum>j<k. x ^ j * s j) = 0} \<le> k - 1"
proof -
  define P where "P = (\<Sum>j<k. monom (s j) j)"
  have ev: "\<And>x. poly P x = (\<Sum>j<k. x ^ j * s j)" and dg: "degree P \<le> k - 1"
    and cf: "coeff P i = s i" using batch_poly[where s=s and k=k] assms(1) by (simp_all add: P_def)
  have Pnz: "P \<noteq> 0" using cf assms(2) by auto
  have set: "{x. (\<Sum>j<k. x ^ j * s j) = 0} = {x. poly P x = 0}" by (simp add: ev)
  show "finite {x. (\<Sum>j<k. x ^ j * s j) = 0}" unfolding set by (rule poly_roots_finite[OF Pnz])
  show "card {x. (\<Sum>j<k. x ^ j * s j) = 0} \<le> k - 1"
    unfolding set using poly_roots_degree[OF Pnz] dg by simp
qed

subsection \<open>The decomposition \<open>B\<^sub>0 = \<lceil>B/2\<rceil>, B\<^sub>1 = \<lceil>(B - B\<^sub>0)/2\<rceil>, \<dots>, B\<^sub>\<ell>\<^sub>-\<^sub>1 = 1\<close>\<close>

fun bdec :: "nat \<Rightarrow> nat list" where
  "bdec 0 = []"
| "bdec (Suc n) = (Suc n + 1) div 2 # bdec (Suc n div 2)"

lemma sum_bdec: "sum_list (bdec B) = B"
  by (induction B rule: bdec.induct) auto

lemma length_bdec: "length (bdec B) = (if B = 0 then 0 else floor_log B + 1)"
proof (induction B rule: bdec.induct)
  case (2 n)
  define m where "m = Suc n div 2"
  have IH: "length (bdec m) = (if m = 0 then 0 else floor_log m + 1)" using 2 unfolding m_def .
  have L: "length (bdec (Suc n)) = Suc (length (bdec m))" by (simp add: m_def)
  show ?case
  proof (cases "m = 0")
    case True
    then have "n = 0" by (simp add: m_def)
    then show ?thesis by simp
  next
    case False
    then have "2 \<le> Suc n" by (auto simp: m_def)
    then have fl: "floor_log (Suc n) = Suc (floor_log m)" unfolding m_def by (rule floor_log_rec)
    show ?thesis using L IH False fl by (simp del: floor_log_half bdec.simps)
  qed
qed simp

text \<open>So \<open>\<ell> = \<lfloor>log\<^sub>2 B\<rfloor> + 1\<close> as in the paper.\<close>

corollary length_bdec_log: "B > 0 \<Longrightarrow> length (bdec B) = nat \<lfloor>log 2 (real B)\<rfloor> + 1"
  by (simp add: length_bdec floor_log_altdef)

lemma bdec_Nil: "bdec B = [] \<longleftrightarrow> B = 0"
  by (cases B) auto

lemma last_bdec: "B > 0 \<Longrightarrow> last (bdec B) = 1"
proof (induction B rule: bdec.induct)
  case (2 n)
  then show ?case by (cases "Suc n div 2 = 0") (auto simp: bdec_Nil)
qed simp

definition wsum :: "'a::semiring_1 list \<Rightarrow> nat list \<Rightarrow> 'a" where
  "wsum u bs = (\<Sum>j<length bs. u ! j * of_nat (bs ! j))"

lemma wsum_Cons: "wsum (a # u) (b # bs) = a * of_nat b + wsum u bs"
  by (simp add: wsum_def lessThan_Suc_eq_insert_0 sum.reindex)

lemma binary_cover:
  assumes "x \<le> B"
  shows "\<exists>u::nat list. length u = length (bdec B) \<and> set u \<subseteq> {0, 1} \<and> x = wsum u (bdec B)"
  using assms
proof (induction B arbitrary: x rule: bdec.induct)
  case 1
  then show ?case by (simp add: wsum_def)
next
  case (2 n)
  let ?b = "(Suc n + 1) div 2" and ?R = "Suc n div 2"
  show ?case
  proof (cases "x \<le> ?R")
    case True
    obtain u where "length u = length (bdec ?R)" "set u \<subseteq> {0, 1}" "x = wsum u (bdec ?R)"
      using 2(1)[OF True] by blast
    then show ?thesis by (intro exI[of _ "0 # u"]) (simp add: wsum_Cons)
  next
    case False
    then have "x - ?b \<le> ?R" "?b \<le> x" using 2(2) by auto
    then obtain u where "length u = length (bdec ?R)" "set u \<subseteq> {0, 1}" "x - ?b = wsum u (bdec ?R)"
      using 2(1) by blast
    then show ?thesis using \<open>?b \<le> x\<close> by (intro exI[of _ "1 # u"]) (simp add: wsum_Cons)
  qed
qed

lemma wsum_int_bounds:
  fixes u :: "int list"
  assumes "length u = length bs" "set u \<subseteq> {-1, 0, 1}"
  shows "\<bar>wsum u bs\<bar> \<le> int (sum_list bs)"
  using assms
proof (induction u arbitrary: bs)
  case (Cons a u)
  then obtain b bs' where bs: "bs = b # bs'" by (cases bs) auto
  have "\<bar>a * int b\<bar> \<le> int b" using Cons(3) by auto
  moreover have "\<bar>wsum u bs'\<bar> \<le> int (sum_list bs')"
    using Cons.IH[of bs'] Cons.prems bs by auto
  ultimately show ?case using bs abs_triangle_ineq[of "a * int b" "wsum u bs'"] by (simp add: wsum_Cons)
qed (simp add: wsum_def)

lemma wsum_binary_bounds:
  fixes u :: "int list"
  assumes "length u = length bs" "set u \<subseteq> {0, 1}"
  shows "0 \<le> wsum u bs \<and> wsum u bs \<le> int (sum_list bs)"
  using assms
proof (induction u arbitrary: bs)
  case (Cons a u)
  then obtain b bs' where bs: "bs = b # bs'" by (cases bs) auto
  have "0 \<le> a * int b \<and> a * int b \<le> int b" using Cons(3) by auto
  moreover have "0 \<le> wsum u bs' \<and> wsum u bs' \<le> int (sum_list bs')"
    using Cons.IH[of bs'] Cons.prems bs by auto
  ultimately show ?case using bs by (simp add: wsum_Cons)
qed (simp add: wsum_def)

lemma wsum_map_of_int: "wsum (map of_int u) bs = (of_int (wsum u bs) :: 'a::ring_1)"
  if "length u = length bs"
  using that by (simp add: wsum_def)

lemma wsum_map_of_nat_int: "wsum (map int u) bs = int (wsum u bs)"
  if "length u = length bs"
  using that by (simp add: wsum_def)

theorem ternary_cover:
  fixes x :: int
  assumes "\<bar>x\<bar> \<le> int B"
  shows "\<exists>u::int list. length u = length (bdec B) \<and> set u \<subseteq> {-1, 0, 1} \<and> x = wsum u (bdec B)"
proof -
  obtain v where v: "length v = length (bdec B)" "set v \<subseteq> {0, 1}" "nat \<bar>x\<bar> = wsum v (bdec B)"
    using binary_cover[of "nat \<bar>x\<bar>" B] assms by (auto simp: nat_le_iff)
  define s :: int where "s = (if x < 0 then -1 else 1)"
  define u where "u = map (\<lambda>a. s * int a) v"
  have l: "length u = length (bdec B)" using v by (simp add: u_def)
  have st: "set u \<subseteq> {-1, 0, 1}" using v(2) by (auto simp: u_def s_def)
  have w1: "wsum u (bdec B) = s * int (wsum v (bdec B))"
    using v(1) by (simp add: u_def wsum_def sum_distrib_left mult.assoc)
  have w2: "int (wsum v (bdec B)) = \<bar>x\<bar>" using v(3) by simp
  have "x = wsum u (bdec B)" using w1 w2 by (auto simp: s_def)
  then show ?thesis using l st by blast
qed

subsection \<open>Ternary and binary checks in a field\<close>

lemma cube_eq_self: "(u :: 'a::field) ^ 3 - u = 0 \<longleftrightarrow> u = 0 \<or> u = 1 \<or> u = -1"
proof -
  have "u ^ 3 - u = u * (u - 1) * (u + 1)" by (simp add: algebra_simps power3_eq_cube)
  then show ?thesis by (simp add: eq_neg_iff_add_eq_0)
qed

lemma binary_eq: "(u :: 'a::field) * (u - 1) = 0 \<longleftrightarrow> u = 0 \<or> u = 1"
  by simp

text \<open>``\<open>\<parallel>a\<parallel>\<^sub>\<infinity> \<le> B\<close>'' for a field element means that \<open>a\<close> is the image of an integer of absolute
  value at most \<open>B\<close>; in \<open>\<int>\<^sub>p\<close> with \<open>2B < p\<close> this is the centred representative.\<close>

definition small :: "nat \<Rightarrow> 'a::ring_1 \<Rightarrow> bool" where
  "small B a \<longleftrightarrow> (\<exists>x::int. \<bar>x\<bar> \<le> int B \<and> a = of_int x)"

definition in_range :: "nat \<Rightarrow> 'a::ring_1 \<Rightarrow> bool" where
  "in_range B a \<longleftrightarrow> (\<exists>x::int. 0 \<le> x \<and> x \<le> int B \<and> a = of_int x)"

theorem linf_decomp_iff:
  fixes a :: "'a::field"
  shows "small B a \<longleftrightarrow>
    (\<exists>u. length u = length (bdec B) \<and> (\<forall>j\<in>set u. j ^ 3 - j = 0) \<and> a = wsum u (bdec B))"
proof
  assume "small B a"
  then obtain x where x: "\<bar>x\<bar> \<le> int B" "a = of_int x" by (auto simp: small_def)
  obtain u where u: "length u = length (bdec B)" "set u \<subseteq> {-1, 0, 1}" "x = wsum u (bdec B)"
    using ternary_cover[OF x(1)] by blast
  show "\<exists>u. length u = length (bdec B) \<and> (\<forall>j\<in>set u. j ^ 3 - j = 0) \<and> a = wsum u (bdec B)"
    using u x(2) cube_eq_self
    by (intro exI[of _ "map of_int u"]) (auto simp: wsum_map_of_int)
next
  assume "\<exists>u. length u = length (bdec B) \<and> (\<forall>j\<in>set u. j ^ 3 - j = 0) \<and> a = wsum u (bdec B)"
  then obtain u :: "'a list" where u: "length u = length (bdec B)" "\<forall>j\<in>set u. j ^ 3 - j = 0"
    "a = wsum u (bdec B)" by blast
  have "\<forall>j\<in>set u. \<exists>z::int. z \<in> {-1, 0, 1} \<and> j = of_int z"
    using u(2) cube_eq_self by (metis insertI1 insertI2 of_int_0 of_int_1 of_int_minus)
  then obtain z where z: "\<forall>j\<in>set u. z j \<in> {-1, 0, 1} \<and> j = of_int (z j)" by metis
  let ?v = "map z u"
  have "u = map of_int ?v" using z by (simp add: map_idI)
  then have "a = of_int (wsum ?v (bdec B))" using u(1,3) by (metis length_map wsum_map_of_int)
  moreover have "\<bar>wsum ?v (bdec B)\<bar> \<le> int B"
    using wsum_int_bounds[of ?v "bdec B"] u(1) z by (auto simp: sum_bdec)
  ultimately show "small B a" by (auto simp: small_def)
qed

theorem l2_decomp_iff:
  fixes a :: "'a::field"
  shows "in_range B a \<longleftrightarrow>
    (\<exists>u. length u = length (bdec B) \<and> (\<forall>j\<in>set u. j * (j - 1) = 0) \<and> a = wsum u (bdec B))"
proof
  assume "in_range B a"
  then obtain x where x: "0 \<le> x" "x \<le> int B" "a = of_int x" by (auto simp: in_range_def)
  obtain u where u: "length u = length (bdec B)" "set u \<subseteq> {0, 1}" "nat x = wsum u (bdec B)"
    using binary_cover[of "nat x" B] x by (auto simp: nat_le_iff)
  have "x = wsum (map int u) (bdec B)" using u(1,3) x(1) by (simp add: wsum_map_of_nat_int)
  moreover have "wsum (map of_nat u) (bdec B) = (of_int (wsum (map int u) (bdec B)) :: 'a)"
    using wsum_map_of_int[of "map int u" "bdec B"] u(1) by (simp add: comp_def)
  ultimately have "a = wsum (map of_nat u) (bdec B)" using x(3) by simp
  then show "\<exists>u. length u = length (bdec B) \<and> (\<forall>j\<in>set u. j * (j - 1) = 0) \<and> a = wsum u (bdec B)"
    using u(1,2) by (intro exI[of _ "map of_nat u"]) auto
next
  assume "\<exists>u. length u = length (bdec B) \<and> (\<forall>j\<in>set u. j * (j - 1) = 0) \<and> a = wsum u (bdec B)"
  then obtain u :: "'a list" where u: "length u = length (bdec B)" "\<forall>j\<in>set u. j * (j - 1) = 0"
    "a = wsum u (bdec B)" by blast
  have "\<forall>j\<in>set u. \<exists>z::int. z \<in> {0, 1} \<and> j = of_int z"
    using u(2) by (metis binary_eq insertI1 insertI2 of_int_0 of_int_1)
  then obtain z where z: "\<forall>j\<in>set u. z j \<in> {0, 1} \<and> j = of_int (z j)" by metis
  let ?v = "map z u"
  have "u = map of_int ?v" using z by (simp add: map_idI)
  then have "a = of_int (wsum ?v (bdec B))" using u(1,3) by (metis length_map wsum_map_of_int)
  moreover have "0 \<le> wsum ?v (bdec B) \<and> wsum ?v (bdec B) \<le> int B"
    using wsum_binary_bounds[of ?v "bdec B"] u(1) z by (auto simp: sum_bdec)
  ultimately show "in_range B a" by (auto simp: in_range_def)
qed

end
