(*  Title:      CKKS_All_Adversaries.thy
    Theorem 6 instantiated for the repaired CKKS protocol: sender's privacy against
    every adversary corrupting the receiver, from the dummy-adversary result.
*)

theory CKKS_All_Adversaries
  imports CKKS_Sender_Privacy UC_Composition
begin

context ckks_dphe
begin

text \<open>
  A general adversary corrupting the receiver: on the reference string and the
  environment's message it produces the statement and witness sent to \<open>F\<^sub>Z\<^sub>K\<^sub>A\<^sub>o\<^sub>K\<close> and its
  state; on the sender's answer it produces a message for the environment.  The
  environment sends one message before and receives one after the protocol run;
  since the protocol has a single round, any interleaving of messages between the
  environment and the adversary is internal to these two randomised steps.
\<close>

type_synonym ('a, 'st, 'w, 'zm, 'as, 'am) adversary =
  "('a \<Rightarrow> 'zm \<Rightarrow> ('st \<times> 'w \<times> 'as) spmf) \<times> ('as \<Rightarrow> ('a \<times> 'a) option \<Rightarrow> 'am spmf)"

type_synonym ('a, 'zm, 'zs, 'am, 'out) genv =
  "('a \<Rightarrow> ('zm \<times> 'zs) spmf) \<times> ('zs \<Rightarrow> 'am \<Rightarrow> 'out spmf)"

definition real_gen :: "'\<theta> \<Rightarrow> ('r, 'st, 'w, 'zm, 'as, 'am) adversary \<Rightarrow> ('r, 'zm, 'zs, 'am, 'out) genv \<Rightarrow> 'out spmf" where
  "real_gen \<theta> A Z = do {
     a \<leftarrow> unif;
     (zm, zs) \<leftarrow> fst Z a;
     (st, w, as) \<leftarrow> fst A a zm;
     c \<leftarrow> (if rel a st w then map_spmf Some (sender_out \<theta> a st) else return_spmf None);
     am \<leftarrow> snd A as c;
     snd Z zs am }"

text \<open>The adversary absorbed into the environment (\<open>A|Z\<close> in the paper).\<close>

definition comp_env :: "('r, 'st, 'w, 'zm, 'as, 'am) adversary \<Rightarrow> ('r, 'zm, 'zs, 'am, 'out) genv
                        \<Rightarrow> ('r, 'st, 'w, 'as \<times> 'zs, 'out) env" where
  "comp_env A Z =
    (\<lambda>a. do { (zm, zs) \<leftarrow> fst Z a; (st, w, as) \<leftarrow> fst A a zm; return_spmf (st, w, (as, zs)) },
     \<lambda>(as, zs) c. bind_spmf (snd A as c) (snd Z zs))"

lemma real_gen_comp: "real_gen \<theta> A Z = real_exec \<theta> (comp_env A Z)"
  unfolding real_gen_def real_exec_def comp_env_def
  by (simp add: bind_spmf_assoc split_def bind_map_spmf o_def if_distrib if_distribR cong: if_cong)

text \<open>The simulator for \<open>A\<close> is the paper's simulator for the dummy adversary
  composed with \<open>A\<close> (\<open>S\<^sup>*|A\<close>); the simulator type is therefore the adversary type.\<close>

sublocale gm: dphe_model "\<lambda>_ _. True" "lap_M N \<tau> \<epsilon> f" real_gen
  "\<lambda>A Z. ideal_pre (comp_env A Z)" "\<lambda>A Z. ideal_post (comp_env A Z)" .

lemma ideal_gen_comp: "gm.ideal_exec \<theta> A Z = dm.ideal_exec \<theta> () (comp_env A Z)"
  by (simp add: gm.ideal_exec_def dm.ideal_exec_def)

theorem sender_private_all_adversaries:
  "gm.sender_private \<epsilon> (\<lambda>A Z \<theta> D. exp \<epsilon> * hint_adv (red \<theta> (comp_env A Z) D))"
  unfolding gm.sender_private_def
proof (intro allI)
  fix A :: "('r, 'st, 'w, 'zm, 'as, 'am) adversary"
  show "\<exists>S. \<forall>(Z :: ('r, 'zm, 'zs, 'am, 'out) genv) \<theta>.
     cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> (comp_env A Z) D)) (real_gen \<theta> A Z) (gm.ideal_exec \<theta> S Z) \<and>
     cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> (comp_env A Z) D)) (gm.ideal_exec \<theta> S Z) (real_gen \<theta> A Z)"
  proof (intro exI[where x = A] allI conjI)
    fix Z :: "('r, 'zm, 'zs, 'am, 'out) genv" and \<theta>
    have sp: "dm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * hint_adv (red \<theta> Z D))"
      by (rule sender_private_repaired)
    then obtain S :: unit where
      "\<And>Z' \<theta>'. cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta>' Z' D)) (real_exec \<theta>' Z') (dm.ideal_exec \<theta>' S Z')"
      "\<And>Z' \<theta>'. cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta>' Z' D)) (dm.ideal_exec \<theta>' S Z') (real_exec \<theta>' Z')"
      unfolding dm.sender_private_def by blast
    then show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> (comp_env A Z) D)) (real_gen \<theta> A Z) (gm.ideal_exec \<theta> A Z)"
      and "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> (comp_env A Z) D)) (gm.ideal_exec \<theta> A Z) (real_gen \<theta> A Z)"
      by (simp_all add: real_gen_comp ideal_gen_comp)
  qed
qed

end

end
