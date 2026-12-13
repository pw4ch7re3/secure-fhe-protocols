theory PIOP_Circuit
  imports "HOL-Computational_Algebra.Polynomial"
begin

section \<open>Circuits over \<open>\<int>\<^sub>p\<^sup>N\<close> and their polynomial encoding\<close>

text \<open>A \<open>k\<close>-ary circuit \<open>C \<in> (\<int>\<^sub>p\<^sup>N)[X\<^sub>0, \<dots>, X\<^sub>k\<^sub>-\<^sub>1]\<close> is a list of monomials \<open>(c, vs)\<close>:
  a vector coefficient, given by its encoding \<open>c = Ecd(c\<^sub>v\<^sub>e\<^sub>c)\<close> (degree \<open>< N\<close>), times the product
  of the variables listed in \<open>vs\<close>.  Its degree is the longest \<open>vs\<close>.  \<open>evalP\<close> is step 1 of
  Figs. 4 and 11 (apply \<open>Ecd\<close> to the coefficients and evaluate on the encoded witnesses);
  \<open>evalV\<close> evaluates the circuit slot-wise on vectors given as functions of the point.\<close>

type_synonym 'a circ = "('a poly \<times> nat list) list"

definition evalP :: "'a::comm_ring_1 circ \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> 'a poly" where
  "evalP C a = (\<Sum>m\<leftarrow>C. fst m * (\<Prod>i\<leftarrow>snd m. a i))"

definition evalV :: "'a::comm_ring_1 circ \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> 'a" where
  "evalV C v x = (\<Sum>m\<leftarrow>C. poly (fst m) x * (\<Prod>i\<leftarrow>snd m. v i x))"

lemma poly_prod_list_vars: "poly (\<Prod>i\<leftarrow>vs. a i) x = (\<Prod>i\<leftarrow>vs. poly (a i) x)"
  by (induction vs) auto

text \<open>Decoding commutes with circuit evaluation: \<open>Dcd(C(\<^bold>a)) = C(Dcd \<^bold>a)\<close> at every point,
  in particular on \<open>H\<close>.\<close>

lemma poly_evalP: "poly (evalP C a) x = evalV C (\<lambda>i. poly (a i)) x"
  by (induction C) (auto simp: evalP_def evalV_def poly_prod_list_vars)

lemma degree_prod_vars:
  fixes a :: "nat \<Rightarrow> 'a::comm_ring_1 poly"
  assumes "\<And>i. degree (a i) \<le> e"
  shows "degree (\<Prod>i\<leftarrow>vs. a i) \<le> length vs * e"
proof (induction vs)
  case (Cons i vs)
  have "degree (a i * (\<Prod>i\<leftarrow>vs. a i)) \<le> degree (a i) + degree (\<Prod>i\<leftarrow>vs. a i)"
    by (rule degree_mult_le)
  also have "\<dots> \<le> e + length vs * e" using assms[of i] Cons by (rule add_mono)
  finally show ?case by simp
qed simp

theorem degree_evalP:
  fixes a :: "nat \<Rightarrow> 'a::comm_ring_1 poly"
  assumes C: "\<And>m. m \<in> set C \<Longrightarrow> degree (fst m) < N \<and> length (snd m) \<le> d"
    and a: "\<And>i. degree (a i) \<le> 2 * N - 1"
  shows "degree (evalP C a) \<le> d * (2 * N - 1) + (N - 1)"
  using C
proof (induction C)
  case Nil
  then show ?case by (simp add: evalP_def)
next
  case (Cons m C)
  have "degree (fst m * (\<Prod>i\<leftarrow>snd m. a i)) \<le> degree (fst m) + degree (\<Prod>i\<leftarrow>snd m. a i)"
    by (rule degree_mult_le)
  also have "\<dots> \<le> (N - 1) + length (snd m) * (2 * N - 1)"
    using Cons.prems[of m] degree_prod_vars[OF a, where vs = "snd m"] by (intro add_mono) auto
  also have "\<dots> \<le> (N - 1) + d * (2 * N - 1)"
    using Cons.prems[of m] by (intro add_mono mult_le_mono1) auto
  finally have hd: "degree (fst m * (\<Prod>i\<leftarrow>snd m. a i)) \<le> d * (2 * N - 1) + (N - 1)" by simp
  have tl: "degree (evalP C a) \<le> d * (2 * N - 1) + (N - 1)" using Cons by simp
  have "evalP (m # C) a = fst m * (\<Prod>i\<leftarrow>snd m. a i) + evalP C a" by (simp add: evalP_def)
  then show ?case using hd tl degree_add_le by metis
qed

end
