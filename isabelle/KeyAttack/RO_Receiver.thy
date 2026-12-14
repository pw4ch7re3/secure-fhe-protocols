(*  Title:      RO_Receiver.thy
    S6: receiver privacy when the sender chooses the oracle input (a = H(n)).

    A malicious sender sees q oracle outputs and picks the one the receiver has to use.
    The receiver publishes one sample for the chosen element under its secret
    (for CKKS: ek0 = -a s + e).  This game equals the ordinary q-sample game for an
    explicit reduction, so no factor q is lost and the assumption is the usual
    multi-sample one (RLWE with q samples).
*)

theory RO_Receiver
  imports Attack_Prob
begin

lemma bind_sequence_nth:
  assumes "\<And>p. p \<in> set ps \<Longrightarrow> lossless_spmf p" and "i < length ps"
  shows "bind_spmf (sequence_spmf ps) (\<lambda>xs. g (xs ! i)) = bind_spmf (ps ! i) g"
  using assms
proof (induction ps arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons p ps)
  have lp: "lossless_spmf p" using Cons.prems(1) by simp
  have ls: "lossless_spmf (sequence_spmf ps)"
    by (rule lossless_sequence_spmf) (use Cons.prems(1) in simp)
  show ?case
  proof (cases i)
    case 0
    have "bind_spmf (sequence_spmf (p # ps)) (\<lambda>xs. g (xs ! i))
          = bind_spmf p (\<lambda>x. bind_spmf (sequence_spmf ps) (\<lambda>xs. g x))"
      by (simp add: 0)
    also have "\<dots> = bind_spmf p g"
      using ls by (simp add: bind_spmf_const lossless_weight_spmfD)
    finally show ?thesis by (simp add: 0)
  next
    case (Suc k)
    have k: "k < length ps" using Cons.prems(2) Suc by simp
    have "bind_spmf (sequence_spmf (p # ps)) (\<lambda>xs. g (xs ! i))
          = bind_spmf p (\<lambda>x. bind_spmf (sequence_spmf ps) (\<lambda>xs. g (xs ! k)))"
      by (simp add: Suc)
    also have "\<dots> = bind_spmf p (\<lambda>x. bind_spmf (ps ! k) g)"
      by (subst Cons.IH[OF _ k]) (use Cons.prems(1) in simp_all)
    also have "\<dots> = bind_spmf (ps ! k) g"
      using lp by (simp add: bind_spmf_const lossless_weight_spmfD)
    finally show ?thesis by (simp add: Suc)
  qed
qed

locale ro_receiver =
  fixes D :: "'s spmf"
    and Smp :: "bool \<Rightarrow> 's \<Rightarrow> 'a :: finite \<Rightarrow> 'x spmf"
    and q :: nat
  assumes lossless_Smp: "lossless_spmf (Smp b s a)"
begin

definition cands :: "'a list spmf" where
  "cands = sequence_spmf (replicate q (spmf_of_set UNIV))"

text \<open>The ordinary q-sample game.\<close>

definition Gm :: "bool \<Rightarrow> ('a list \<Rightarrow> 'x list \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "Gm b A = bind_spmf D (\<lambda>s. bind_spmf cands (\<lambda>as.
              bind_spmf (sequence_spmf (map (Smp b s) as)) (A as)))"

text \<open>The sender picks the element; the receiver answers with one sample for it.\<close>

definition Gp :: "bool \<Rightarrow> ('a list \<Rightarrow> (nat \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "Gp b A1 A2 = bind_spmf D (\<lambda>s. bind_spmf cands (\<lambda>as. bind_spmf (A1 as) (\<lambda>(i, st).
                  bind_spmf (Smp b s (as ! i)) (A2 st))))"

definition Rd :: "('a list \<Rightarrow> (nat \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> 'a list \<Rightarrow> 'x list \<Rightarrow> bool spmf" where
  "Rd A1 A2 as xs = bind_spmf (A1 as) (\<lambda>(i, st). A2 st (xs ! i))"

theorem sender_choice_multi_sample:
  assumes idx: "\<And>as i st. (i, st) \<in> set_spmf (A1 as) \<Longrightarrow> i < q"
  shows "Gp b A1 A2 = Gm b (Rd A1 A2)"
proof -
  have inner: "bind_spmf (sequence_spmf (map (Smp b s) as)) (Rd A1 A2 as)
               = bind_spmf (A1 as) (\<lambda>(i, st). bind_spmf (Smp b s (as ! i)) (A2 st))"
    if as: "as \<in> set_spmf cands" for s as
  proof -
    have len: "length as = q"
      using length_set_sequence_spmf[OF as[unfolded cands_def]] by simp
    have "bind_spmf (sequence_spmf (map (Smp b s) as)) (Rd A1 A2 as)
          = bind_spmf (A1 as) (\<lambda>r. bind_spmf (sequence_spmf (map (Smp b s) as))
              (\<lambda>xs. A2 (snd r) (xs ! fst r)))"
      unfolding Rd_def split_def by (rule bind_commute_spmf)
    also have "\<dots> = bind_spmf (A1 as) (\<lambda>r. bind_spmf (Smp b s (as ! fst r)) (A2 (snd r)))"
    proof (rule bind_spmf_cong[OF refl])
      fix r assume "r \<in> set_spmf (A1 as)"
      then have i: "fst r < length (map (Smp b s) as)"
        using idx[of "fst r" "snd r" as] len by simp
      have "bind_spmf (sequence_spmf (map (Smp b s) as)) (\<lambda>xs. A2 (snd r) (xs ! fst r))
            = bind_spmf (map (Smp b s) as ! fst r) (A2 (snd r))"
        by (rule bind_sequence_nth[OF _ i]) (auto simp: lossless_Smp)
      then show "bind_spmf (sequence_spmf (map (Smp b s) as)) (\<lambda>xs. A2 (snd r) (xs ! fst r))
            = bind_spmf (Smp b s (as ! fst r)) (A2 (snd r))"
        using i by simp
    qed
    finally show ?thesis by (simp add: split_def)
  qed
  show ?thesis
    unfolding Gp_def Gm_def
    by (intro bind_spmf_cong refl) (simp add: inner)
qed

corollary sender_choice_adv:
  assumes "\<And>as i st. (i, st) \<in> set_spmf (A1 as) \<Longrightarrow> i < q"
  shows "\<bar>spmf (Gp True A1 A2) True - spmf (Gp False A1 A2) True\<bar>
         = \<bar>spmf (Gm True (Rd A1 A2)) True - spmf (Gm False (Rd A1 A2)) True\<bar>"
  by (simp add: sender_choice_multi_sample[OF assms])

end

end
