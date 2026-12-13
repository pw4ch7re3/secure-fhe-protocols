(*  Title:      No_Relation_Fix.thy
    No witness relation on the receiver's key can exclude trapdoor keys (V6).

    A relation R(statement, witness) is checked by the zero-knowledge argument.  The
    honest receiver computes its statement and witness from the mask a = ek1 alone
    (it does not use the random coins that produced a).  Then a key whose mask comes
    from any other distribution K' passes R with the honest pass probability, up to
    the advantage of an explicit distinguisher between the two mask distributions.
    For K' = NTRU keys g/f this advantage is the decisional small polynomial ratio
    advantage: strengthening the relation cannot exclude the trapdoor attack.
*)

theory No_Relation_Fix
  imports FHE_DPHE.DP_Closeness
begin

text \<open>\<open>honest a\<close> is the honest receiver's (randomised) computation of statement and
  witness from the mask \<open>a\<close>.  \<open>pass K\<close> is the probability that the relation holds when
  the mask is drawn from \<open>K\<close>.\<close>

definition pass :: "('s \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> ('s \<times> 'w) spmf) \<Rightarrow> 'a spmf \<Rightarrow> real" where
  "pass R honest K = prob (bind_spmf K honest) {(st, w). R st w}"

text \<open>The distinguisher: run the honest receiver on the given mask and check the relation.\<close>

definition rel_dist :: "('s \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> ('s \<times> 'w) spmf) \<Rightarrow> 'a \<Rightarrow> bool spmf" where
  "rel_dist R honest a = map_spmf (\<lambda>(st, w). R st w) (honest a)"

definition dist_adv :: "'a spmf \<Rightarrow> 'a spmf \<Rightarrow> ('a \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "dist_adv K K' D = \<bar>accept K D - accept K' D\<bar>"

lemma pass_conv_accept: "pass R honest K = accept K (rel_dist R honest)"
proof -
  have "accept K (rel_dist R honest) = prob (map_spmf (\<lambda>(st, w). R st w) (bind_spmf K honest)) {True}"
    by (simp add: accept_conv_prob rel_dist_def[abs_def] map_bind_spmf o_def)
  also have "\<dots> = prob (bind_spmf K honest) {(st, w). R st w}"
    by (simp add: measure_map_spmf vimage_def split_def)
  finally show ?thesis by (simp add: pass_def)
qed

theorem trapdoor_key_passes:
  "pass R honest K - dist_adv K K' (rel_dist R honest) \<le> pass R honest K'"
  by (simp add: pass_conv_accept dist_adv_def)

text \<open>If honest keys pass except with probability \<open>\<alpha>\<close> (completeness of the relation), so do
  keys with masks from \<open>K'\<close>, except with probability \<open>\<alpha>\<close> plus the distinguishing
  advantage.\<close>

corollary no_relation_excludes_trapdoor:
  assumes complete: "1 - \<alpha> \<le> pass R honest K"
  shows "1 - \<alpha> - dist_adv K K' (rel_dist R honest) \<le> pass R honest K'"
  using trapdoor_key_passes[of R honest K K'] complete by simp

end
