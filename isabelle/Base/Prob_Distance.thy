(*  Title:      Prob_Distance.thy
    Statistical distance and (epsilon, delta)-closeness for discrete
    subprobability distributions (spmf), stated with events.
*)

theory Prob_Distance
  imports CryptHOL.CryptHOL
begin

section \<open>Statistical closeness and differential-privacy closeness on spmf\<close>

text \<open>
  We work with CryptHOL's discrete subprobability mass functions.  Both notions are
  phrased with events, which avoids any summability side conditions:
  \<^item> \<open>sd_close \<epsilon> p q\<close>: every event has probabilities that differ by at most \<open>\<epsilon>\<close>
    (statistical distance at most \<open>\<epsilon>\<close>);
  \<^item> \<open>dp_close \<epsilon> \<delta> p q\<close>: every event \<open>A\<close> satisfies
    \<open>Pr[p \<in> A] \<le> e\<^sup>\<epsilon> Pr[q \<in> A] + \<delta>\<close> (one direction of \<open>(\<epsilon>, \<delta>)\<close>-indistinguishability).
\<close>

abbreviation prob :: "'a spmf \<Rightarrow> 'a set \<Rightarrow> real" where
  "prob p A \<equiv> measure (measure_spmf p) A"

definition sd_close :: "real \<Rightarrow> 'a spmf \<Rightarrow> 'a spmf \<Rightarrow> bool" where
  "sd_close \<epsilon> p q \<longleftrightarrow> (\<forall>A. \<bar>prob p A - prob q A\<bar> \<le> \<epsilon>)"

definition dp_close :: "real \<Rightarrow> real \<Rightarrow> 'a spmf \<Rightarrow> 'a spmf \<Rightarrow> bool" where
  "dp_close \<epsilon> \<delta> p q \<longleftrightarrow> (\<forall>A. prob p A \<le> exp \<epsilon> * prob q A + \<delta>)"

text \<open>Independent sampling of a list of distributions.\<close>

primrec sequence_spmf :: "'a spmf list \<Rightarrow> 'a list spmf" where
  "sequence_spmf [] = return_spmf []"
| "sequence_spmf (p # ps) = do { x \<leftarrow> p; xs \<leftarrow> sequence_spmf ps; return_spmf (x # xs) }"

subsection \<open>Basic properties of statistical closeness\<close>

lemma sd_close_refl: "0 \<le> \<epsilon> \<Longrightarrow> sd_close \<epsilon> p p"
  by (simp add: sd_close_def)

lemma sd_close_sym: "sd_close \<epsilon> p q \<Longrightarrow> sd_close \<epsilon> q p"
  by (simp add: sd_close_def abs_minus_commute)

lemma sd_close_trans:
  assumes "sd_close \<epsilon>1 p q" "sd_close \<epsilon>2 q r"
  shows "sd_close (\<epsilon>1 + \<epsilon>2) p r"
  unfolding sd_close_def
proof
  fix A
  have "\<bar>prob p A - prob r A\<bar> \<le> \<bar>prob p A - prob q A\<bar> + \<bar>prob q A - prob r A\<bar>"
    by linarith
  also have "\<dots> \<le> \<epsilon>1 + \<epsilon>2"
    using assms by (simp add: sd_close_def add_mono)
  finally show "\<bar>prob p A - prob r A\<bar> \<le> \<epsilon>1 + \<epsilon>2" .
qed

lemma sd_close_mono: "sd_close \<epsilon> p q \<Longrightarrow> \<epsilon> \<le> \<epsilon>' \<Longrightarrow> sd_close \<epsilon>' p q"
  by (auto simp add: sd_close_def intro: order_trans)

lemma sd_close_nonneg: "sd_close \<epsilon> p q \<Longrightarrow> 0 \<le> \<epsilon>"
  unfolding sd_close_def by (erule allE[where x = "{}"]) simp

lemma sd_close_eq: "p = q \<Longrightarrow> 0 \<le> \<epsilon> \<Longrightarrow> sd_close \<epsilon> p q"
  by (simp add: sd_close_refl)

text \<open>Post-processing by a deterministic function.\<close>

lemma sd_close_map:
  "sd_close \<epsilon> p q \<Longrightarrow> sd_close \<epsilon> (map_spmf f p) (map_spmf f q)"
  by (simp add: sd_close_def measure_map_spmf)

subsection \<open>Basic properties of DP closeness\<close>

lemma dp_close_map:
  "dp_close \<epsilon> \<delta> p q \<Longrightarrow> dp_close \<epsilon> \<delta> (map_spmf f p) (map_spmf f q)"
  by (simp add: dp_close_def measure_map_spmf)

lemma dp_close_mono:
  assumes "dp_close \<epsilon> \<delta> p q" "\<epsilon> \<le> \<epsilon>'" "\<delta> \<le> \<delta>'"
  shows "dp_close \<epsilon>' \<delta>' p q"
  unfolding dp_close_def
proof
  fix A
  have "prob p A \<le> exp \<epsilon> * prob q A + \<delta>"
    using assms(1) by (simp add: dp_close_def)
  also have "\<dots> \<le> exp \<epsilon>' * prob q A + \<delta>'"
    using assms(2,3) by (intro add_mono mult_right_mono) simp_all
  finally show "prob p A \<le> exp \<epsilon>' * prob q A + \<delta>'" .
qed

lemma sd_close_imp_dp_close: "sd_close \<delta> p q \<Longrightarrow> dp_close 0 \<delta> p q"
  unfolding sd_close_def dp_close_def
proof safe
  fix A
  assume "\<forall>A. \<bar>prob p A - prob q A\<bar> \<le> \<delta>"
  then have "\<bar>prob p A - prob q A\<bar> \<le> \<delta>" ..
  then show "prob p A \<le> exp 0 * prob q A + \<delta>" by simp
qed

lemma dp_close_0_imp_sd_close:
  assumes "dp_close 0 \<delta> p q" "dp_close 0 \<delta> q p"
  shows "sd_close \<delta> p q"
  unfolding sd_close_def
proof
  fix A
  have "prob p A \<le> prob q A + \<delta>" "prob q A \<le> prob p A + \<delta>"
    using assms by (simp_all add: dp_close_def)
  then show "\<bar>prob p A - prob q A\<bar> \<le> \<delta>" by linarith
qed

lemma sd_close_iff_dp_close_0:
  "sd_close \<delta> p q \<longleftrightarrow> dp_close 0 \<delta> p q \<and> dp_close 0 \<delta> q p"
  by (meson dp_close_0_imp_sd_close sd_close_imp_dp_close sd_close_sym)

subsection \<open>Differentially private mechanisms\<close>

definition differentially_private ::
  "('x \<Rightarrow> 'x \<Rightarrow> bool) \<Rightarrow> ('x \<Rightarrow> 'a spmf) \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "differentially_private adj M \<epsilon> \<delta> \<longleftrightarrow> (\<forall>x x'. adj x x' \<longrightarrow> dp_close \<epsilon> \<delta> (M x) (M x'))"

lemma differentially_private_post_processing:
  "differentially_private adj M \<epsilon> \<delta> \<Longrightarrow>
   differentially_private adj (\<lambda>x. map_spmf f (M x)) \<epsilon> \<delta>"
  by (simp add: differentially_private_def dp_close_map)

end
