(*  Title:      General_Impossibility.thy
    F3: no witness relation protects a re-randomisation that uses a receiver-chosen
    public value, for any scheme.

    Setting.  The sender's answer depends on a public value a supplied by the receiver
    and is released only if a relation R on the receiver's statement and witness holds.
    K is the honest distribution of a.  Kt outputs a value together with a trapdoor; a
    test with the trapdoor accepts the answer for theta with probability at least
    1 - beta and the answer for theta' with probability at most beta.

    Result.  For every relation R that honest receivers satisfy with probability
    1 - alpha, the trapdoor receiver wins the stand-alone game with advantage at least
      1 - alpha - (advantage of an explicit distinguisher between K and the trapdoor
      values) - beta - e^eps beta.
    So either trapdoor values can be told from honest ones, or sender privacy fails;
    the relation does not matter.
*)

theory General_Impossibility
  imports No_Relation_Fix Leak_Attack
begin

lemma spmf_bind_geI:
  assumes ge: "\<And>x. x \<in> S \<Longrightarrow> c \<le> spmf (f x) y" and c: "0 \<le> c"
  shows "c * prob p S \<le> spmf (bind_spmf p f) y"
proof -
  have "c * prob p S = (\<integral>x. c * indicator S x \<partial>measure_spmf p)"
    by simp
  also have "\<dots> \<le> (\<integral>x. spmf (f x) y \<partial>measure_spmf p)"
  proof (rule integral_mono)
    show "integrable (measure_spmf p) (\<lambda>x. c * indicator S x)"
      by (rule measure_spmf.integrable_const_bound[where B = c])
         (use c in \<open>auto split: split_indicator\<close>)
    show "integrable (measure_spmf p) (\<lambda>x. spmf (f x) y)"
      by (rule measure_spmf.integrable_const_bound[where B = 1]) (simp_all add: pmf_le_1)
    show "c * indicator S x \<le> spmf (f x) y" for x
      using ge[of x] by (cases "x \<in> S") simp_all
  qed
  also have "\<dots> = spmf (bind_spmf p f) y" by (simp add: spmf_bind)
  finally show ?thesis .
qed

locale gated_answer =
  fixes R :: "'s \<Rightarrow> 'w \<Rightarrow> bool"
    and honest :: "'a \<Rightarrow> ('s \<times> 'w) spmf"
    and Kt :: "('a \<times> 'td) spmf"
    and answer :: "'\<theta> \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> 'm spmf"
    and tst :: "'td \<Rightarrow> 'm \<Rightarrow> bool"
begin

text \<open>The trapdoor receiver: draw a value with trapdoor, compute statement and witness
  as the honest receiver would, and test the sender's answer.\<close>

definition pre :: "('a \<times> 'td \<times> 's \<times> 'w) spmf" where
  "pre = bind_spmf Kt (\<lambda>(a, td). map_spmf (\<lambda>(st, w). (a, td, st, w)) (honest a))"

definition tail :: "'\<theta> \<Rightarrow> 'a \<times> 'td \<times> 's \<times> 'w \<Rightarrow> bool spmf" where
  "tail \<theta> = (\<lambda>(a, td, st, w).
     if R st w then map_spmf (tst td) (answer \<theta> a st) else return_spmf False)"

definition exec :: "'\<theta> \<Rightarrow> bool spmf" where
  "exec \<theta> = bind_spmf pre (tail \<theta>)"

lemma pre_pass: "prob pre {(a, td, st, w). R st w} = pass R honest (map_spmf fst Kt)"
proof -
  have "map_spmf (\<lambda>(a, td, st, w). (st, w)) pre = bind_spmf (map_spmf fst Kt) honest"
    by (simp add: pre_def map_spmf_bind_spmf bind_map_spmf o_def split_def spmf.map_comp)
  then have "pass R honest (map_spmf fst Kt)
             = prob (map_spmf (\<lambda>(a, td, st, w). (st, w)) pre) {(st, w). R st w}"
    by (simp add: pass_def)
  also have "\<dots> = prob pre ((\<lambda>(a, td, st, w). (st, w)) -` {(st, w). R st w})"
    by (simp only: measure_map_spmf)
  also have "(\<lambda>(a :: 'a, td :: 'td, st, w). (st, w)) -` {(st, w). R st w} = {(a, td, st, w). R st w}"
    by auto
  finally show ?thesis by simp
qed

lemma exec_hit:
  assumes hit: "\<And>a td st. 1 - \<beta> \<le> spmf (map_spmf (tst td) (answer \<theta> a st)) True"
    and b: "\<beta> \<le> 1"
  shows "(1 - \<beta>) * pass R honest (map_spmf fst Kt) \<le> spmf (exec \<theta>) True"
  unfolding exec_def pre_pass[symmetric]
proof (rule spmf_bind_geI)
  fix x :: "'a \<times> 'td \<times> 's \<times> 'w"
  assume "x \<in> {(a, td, st, w). R st w}"
  then show "1 - \<beta> \<le> spmf (tail \<theta> x) True"
    using hit by (auto simp: tail_def)
qed (use b in simp)

lemma exec_miss:
  assumes miss: "\<And>a td st. spmf (map_spmf (tst td) (answer \<theta>' a st)) True \<le> \<beta>"
    and b: "0 \<le> \<beta>"
  shows "spmf (exec \<theta>') True \<le> \<beta>"
  unfolding exec_def
proof (rule spmf_bind_leI)
  fix x :: "'a \<times> 'td \<times> 's \<times> 'w"
  show "spmf (tail \<theta>' x) True \<le> \<beta>"
    using miss b by (auto simp: tail_def split: prod.splits)
qed (rule b)

theorem general_impossibility:
  assumes complete: "1 - \<alpha> \<le> pass R honest K"
    and hit: "\<And>a td st. 1 - \<beta> \<le> spmf (map_spmf (tst td) (answer \<theta> a st)) True"
    and miss: "\<And>a td st. spmf (map_spmf (tst td) (answer \<theta>' a st)) True \<le> \<beta>"
    and b: "0 \<le> \<beta>" "\<beta> \<le> 1"
  shows "1 - \<alpha> - dist_adv K (map_spmf fst Kt) (rel_dist R honest) - \<beta> - exp \<epsilon> * \<beta>
         \<le> spind_adv \<epsilon> (exec \<theta>) (exec \<theta>') (\<lambda>x. return_spmf (x \<in> {True}))"
proof -
  let ?P = "pass R honest (map_spmf fst Kt)"
  have P1: "?P \<le> 1" by (simp add: pass_def measure_spmf.subprob_measure_le_1)
  have P: "1 - \<alpha> - dist_adv K (map_spmf fst Kt) (rel_dist R honest) \<le> ?P"
    by (rule no_relation_excludes_trapdoor[OF complete])
  have "\<beta> * ?P \<le> \<beta> * 1" using b(1) P1 by (rule mult_left_mono[rotated])
  then have "?P - \<beta> \<le> (1 - \<beta>) * ?P" by (simp add: algebra_simps)
  also have "\<dots> \<le> spmf (exec \<theta>) True" by (rule exec_hit[OF hit b(2)])
  finally have h: "?P - \<beta> \<le> spmf (exec \<theta>) True" .
  have "exp \<epsilon> * spmf (exec \<theta>') True \<le> exp \<epsilon> * \<beta>"
    by (rule mult_left_mono[OF exec_miss[OF miss b(1)]]) simp
  then have m: "exp \<epsilon> * prob (exec \<theta>') {True} \<le> exp \<epsilon> * \<beta>"
    by (simp only: spmf_conv_measure_spmf)
  have h': "?P - \<beta> \<le> prob (exec \<theta>) {True}"
    using h by (simp only: spmf_conv_measure_spmf)
  show ?thesis
    unfolding spind_adv_def accept_event using h' m P by linarith
qed

text \<open>In particular the two answers seen by the trapdoor receiver are not
  \<open>(\<epsilon>, \<delta>')\<close>-close, whatever the relation.\<close>

corollary general_not_dp_close:
  assumes complete: "1 - \<alpha> \<le> pass R honest K"
    and hit: "\<And>a td st. 1 - \<beta> \<le> spmf (map_spmf (tst td) (answer \<theta> a st)) True"
    and miss: "\<And>a td st. spmf (map_spmf (tst td) (answer \<theta>' a st)) True \<le> \<beta>"
    and b: "0 \<le> \<beta>" "\<beta> \<le> 1"
    and small: "\<delta>' < 1 - \<alpha> - dist_adv K (map_spmf fst Kt) (rel_dist R honest) - \<beta> - exp \<epsilon> * \<beta>"
  shows "\<not> dp_close \<epsilon> \<delta>' (exec \<theta>) (exec \<theta>')"
proof
  assume "dp_close \<epsilon> \<delta>' (exec \<theta>) (exec \<theta>')"
  then have "cdp_close \<epsilon> (\<lambda>_. \<delta>') (exec \<theta>) (exec \<theta>')" by (simp add: cdp_close_const_iff)
  then have "spind_adv \<epsilon> (exec \<theta>) (exec \<theta>') (\<lambda>x. return_spmf (x \<in> {True})) \<le> \<delta>'"
    by (simp add: cdp_close_iff_spind)
  with general_impossibility[OF complete hit miss b, of \<epsilon>] small show False by linarith
qed

end

end
