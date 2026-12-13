(*  Title:      Rounded_Output_Privacy.thy
    Repair (B) of the integer/real output mismatch in the proof of Theorem 8:
    the ideal output is M = round(f + t) with a real-valued f and real Laplace
    noise t, coordinate by coordinate.  The real output round(f + e + t), with
    an arbitrary real evaluation error e, is then (l1(e)/b, 0)-close to the
    ideal one in both directions.  No integrality condition on f is needed.
*)

theory Rounded_Output_Privacy
  imports Rounded_Shift_Laplace FHE_DPHE.DP_Closeness
begin

section \<open>One coordinate\<close>

theorem rround_dp_close:
  assumes "0 < b" and "\<bar>x - y\<bar> \<le> r"
  shows "dp_close (r / b) 0 (rround b x) (rround b y)"
  unfolding dp_close_def using rround_ratio[OF assms] by simp

lemma dp_close_mono_eps:
  assumes "dp_close \<epsilon> \<delta> p q" and "\<epsilon> \<le> \<epsilon>'"
  shows "dp_close \<epsilon>' \<delta> p q"
  unfolding dp_close_def
proof
  fix A
  have "prob p A \<le> exp \<epsilon> * prob q A + \<delta>"
    using assms(1) by (simp add: dp_close_def)
  moreover have "exp \<epsilon> * prob q A \<le> exp \<epsilon>' * prob q A"
    using assms(2) by (intro mult_right_mono) simp_all
  ultimately show "prob p A \<le> exp \<epsilon>' * prob q A + \<delta>" by linarith
qed

section \<open>Vectors: independent noise on every coordinate\<close>

definition rround_vec :: "real \<Rightarrow> real list \<Rightarrow> int list spmf" where
  "rround_vec b cs = sequence_spmf (map (rround b) cs)"

lemma rround_vec_Nil [simp]: "rround_vec b [] = return_spmf []"
  by (simp add: rround_vec_def)

lemma rround_vec_Cons:
  "rround_vec b (c # cs)
   = bind_spmf (rround b c) (\<lambda>k. bind_spmf (rround_vec b cs) (\<lambda>ks. return_spmf (k # ks)))"
  by (simp add: rround_vec_def)

definition l1_dist :: "real list \<Rightarrow> real list \<Rightarrow> real" where
  "l1_dist xs ys = sum_list (map2 (\<lambda>x y. \<bar>x - y\<bar>) xs ys)"

lemma l1_dist_Nil [simp]: "l1_dist [] [] = 0"
  by (simp add: l1_dist_def)

lemma l1_dist_Cons [simp]: "l1_dist (x # xs) (y # ys) = \<bar>x - y\<bar> + l1_dist xs ys"
  by (simp add: l1_dist_def)

lemma l1_dist_sym: "length xs = length ys \<Longrightarrow> l1_dist xs ys = l1_dist ys xs"
  by (induction xs ys rule: list_induct2) simp_all

theorem rround_vec_dp_close:
  assumes b: "0 < b" and len: "length xs = length ys"
  shows "dp_close (l1_dist xs ys / b) 0 (rround_vec b xs) (rround_vec b ys)"
  using len
proof (induction xs ys rule: list_induct2)
  case Nil
  show ?case by (simp add: dp_close_refl)
next
  case (Cons x xs y ys)
  let ?F = "\<lambda>cs k. bind_spmf (rround_vec b cs) (\<lambda>ks. return_spmf (k # ks))"
  have one: "dp_close (\<bar>x - y\<bar> / b) 0 (rround b x) (rround b y)"
    by (rule rround_dp_close[OF b]) simp
  have s1: "dp_close (\<bar>x - y\<bar> / b) 0
              (bind_spmf (rround b x) (?F xs)) (bind_spmf (rround b y) (?F xs))"
    by (rule dp_close_bind[OF one])
  have s2: "dp_close (l1_dist xs ys / b) 0
              (bind_spmf (rround b y) (?F xs)) (bind_spmf (rround b y) (?F ys))"
  proof (rule dp_close_bind_cont)
    fix k
    show "dp_close (l1_dist xs ys / b) 0 (?F xs k) (?F ys k)"
      by (rule dp_close_bind[OF Cons.IH])
  qed simp
  have "dp_close (\<bar>x - y\<bar> / b + l1_dist xs ys / b) (0 + exp (\<bar>x - y\<bar> / b) * 0)
          (bind_spmf (rround b x) (?F xs)) (bind_spmf (rround b y) (?F ys))"
    by (rule dp_close_trans[OF s1 s2])
  moreover have "\<bar>x - y\<bar> / b + l1_dist xs ys / b = l1_dist (x # xs) (y # ys) / b"
    by (simp add: add_divide_distrib)
  ultimately show ?case by (simp add: rround_vec_Cons)
qed

corollary rround_vec_dp_equiv:
  assumes "0 < b" and "length xs = length ys"
  shows "dp_equiv (l1_dist xs ys / b) 0 (rround_vec b xs) (rround_vec b ys)"
  unfolding dp_equiv_def
  using rround_vec_dp_close[OF assms] rround_vec_dp_close[OF assms(1) assms(2)[symmetric]]
  by (simp add: l1_dist_sym[OF assms(2)])

section \<open>Worst-case coordinate bound\<close>

lemma l1_dist_le_linf:
  assumes "list_all2 (\<lambda>x y. \<bar>x - y\<bar> \<le> \<tau>) xs ys"
  shows "l1_dist xs ys \<le> real (length xs) * \<tau>"
  using assms by (induction rule: list_all2_induct) (simp_all add: algebra_simps)

theorem rround_vec_dp_equiv_linf:
  assumes b: "0 < b" and cl: "list_all2 (\<lambda>x y. \<bar>x - y\<bar> \<le> \<tau>) xs ys"
  shows "dp_equiv (real (length xs) * \<tau> / b) 0 (rround_vec b xs) (rround_vec b ys)"
proof -
  have len: "length xs = length ys" using cl by (rule list_all2_lengthD)
  have le: "l1_dist xs ys / b \<le> real (length xs) * \<tau> / b"
    using l1_dist_le_linf[OF cl] b by (simp add: divide_right_mono)
  have eq: "dp_equiv (l1_dist xs ys / b) 0 (rround_vec b xs) (rround_vec b ys)"
    by (rule rround_vec_dp_equiv[OF b len])
  show ?thesis
    using eq le unfolding dp_equiv_def by (auto intro: dp_close_mono_eps)
qed

section \<open>The repaired output of Theorem 8\<close>

text \<open>
  The sender's real output decrypts to \<open>round(f + e + t)\<close>, where \<open>f\<close> is the real-valued
  result, \<open>e\<close> the evaluation error (bounded in the worst case, also for a malicious receiver)
  and \<open>t\<close> the Laplace noise.  The ideal output is \<open>round(f + t)\<close>.
\<close>

theorem repaired_output_private:
  assumes b: "0 < b" and len: "length es = length fs"
    and err: "\<And>e. e \<in> set es \<Longrightarrow> \<bar>e\<bar> \<le> \<tau>"
  shows "dp_equiv (real (length fs) * \<tau> / b) 0
           (rround_vec b (map2 (+) fs es)) (rround_vec b fs)"
proof -
  have "list_all2 (\<lambda>x y. \<bar>x - y\<bar> \<le> \<tau>) (map2 (+) fs es) fs"
    using len err by (auto simp: list_all2_conv_all_nth)
  from rround_vec_dp_equiv_linf[OF b this] show ?thesis using len by simp
qed

end
