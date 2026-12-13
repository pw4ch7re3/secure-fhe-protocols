(*  Title:      PIOP_CTPK.thy
    Theorem 11 (Fig. 9, Appendix D.7): soundness of Pi_CT&PK.
    * all_pmf: the verifier accepts iff every sub-protocol accepts; the acceptance
      probability is at most that of any single sub-protocol (all_pmf_le).
    * batched_ac_sound: Eqs. (6)-(9) batch n identities with powers of the challenge delta;
      if one identity fails at a point of H the batched Pi_AC accepts with probability at most
      (n - 1)/|chal| + D/|chal|.
    * ctpk_sound: the composite Pi_CT&PK.  If some sub-statement of Eqs. (1)-(4) is false
      (its own soundness theorem in PIOP_Compose bounds its game by e) or some identity of
      Eqs. (5)-(9) fails, the verifier accepts with probability at most
      (n - 1)/|chal| + max(e, D/|chal|), which is O((k + L + N)/(p - N)).
    * thm11_key_eq / thm11_square_eq / thm11_l1: the accepted statements give the ring
      relation R'_CKKS (via NTT.thy), including the Hamming-weight bound from Pi_L2.
*)

theory PIOP_CTPK
  imports PIOP_Compose "FHE_PIOP_Alg.NTT"
begin

section \<open>Acceptance of a conjunction of sub-protocols\<close>

fun all_pmf :: "bool pmf list \<Rightarrow> bool pmf" where
  "all_pmf [] = return_pmf True"
| "all_pmf (g # gs) = map_pmf (\<lambda>(b, c). b \<and> c) (pair_pmf g (all_pmf gs))"

lemma all_pmf_Cons_True: "pmf (all_pmf (g # gs)) True = pmf g True * pmf (all_pmf gs) True"
proof -
  have pre: "(\<lambda>(b, c). b \<and> c) -` {True} = {(True, True)}" by auto
  show ?thesis by (simp add: pmf_map pre measure_pmf_single pmf_pair)
qed

lemma all_pmf_le: "j < length gs \<Longrightarrow> pmf (all_pmf gs) True \<le> pmf (gs ! j) True"
proof (induction gs arbitrary: j)
  case Nil
  then show ?case by simp
next
  case (Cons g gs)
  have g0: "0 \<le> pmf g True" "pmf g True \<le> 1" and a0: "0 \<le> pmf (all_pmf gs) True" "pmf (all_pmf gs) True \<le> 1"
    by (simp_all add: pmf_le_1)
  show ?case
  proof (cases j)
    case 0
    have "pmf g True * pmf (all_pmf gs) True \<le> pmf g True"
      by (rule mult_right_le_one_le[OF g0(1) a0])
    then show ?thesis using 0 by (simp del: all_pmf.simps add: all_pmf_Cons_True)
  next
    case (Suc j')
    then have "j' < length gs" using Cons.prems by simp
    then have ih: "pmf (all_pmf gs) True \<le> pmf (gs ! j') True" by (rule Cons.IH)
    have "pmf g True * pmf (all_pmf gs) True \<le> pmf (all_pmf gs) True"
      by (rule mult_left_le_one_le[OF a0(1) g0])
    then show ?thesis using ih Suc by (simp del: all_pmf.simps add: all_pmf_Cons_True)
  qed
qed

context piop_field
begin

theorem compose_sound:
  fixes Gs :: "'a \<Rightarrow> bool pmf list"
  assumes bad: "card {\<delta>\<in>chal. P \<delta>} \<le> m" and e: "0 \<le> e"
    and good: "\<And>\<delta>. \<delta> \<in> chal \<Longrightarrow> \<not> P \<delta> \<Longrightarrow> \<exists>j < length (Gs \<delta>). pmf (Gs \<delta> ! j) True \<le> e"
  shows "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<delta>. all_pmf (Gs \<delta>))) True \<le> real m / real (card chal) + e"
proof (rule batch_then[OF bad e])
  fix \<delta> assume "\<delta> \<in> chal" "\<not> P \<delta>"
  then obtain j where "j < length (Gs \<delta>)" "pmf (Gs \<delta> ! j) True \<le> e" using good by blast
  then show "pmf (all_pmf (Gs \<delta>)) True \<le> e" using all_pmf_le[of j "Gs \<delta>"] by linarith
qed

section \<open>Batched arithmetic checks, Eqs. (6)-(9)\<close>

definition batch_ac :: "nat \<Rightarrow> (nat \<Rightarrow> 'a poly) \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "batch_ac n c \<delta> = (\<Sum>i<n. smult (\<delta> ^ i) (c i))"

lemma poly_batch_ac: "poly (batch_ac n c \<delta>) x = (\<Sum>i<n. \<delta> ^ i * poly (c i) x)"
  by (simp add: batch_ac_def poly_sum)

lemma degree_batch_ac: "(\<And>i. degree (c i) \<le> D) \<Longrightarrow> degree (batch_ac n c \<delta>) \<le> D"
  unfolding batch_ac_def
  by (rule degree_sum_lessThan) (use degree_smult_le order_trans in blast)

lemma batch_bad:
  assumes "ii < n" "poly (c ii) hh \<noteq> 0"
  shows "card {\<delta>\<in>chal. poly (batch_ac n c \<delta>) hh = 0} \<le> n - 1"
  using batch_roots[where i=ii and k=n and s="\<lambda>i. poly (c i) hh", OF assms]
  by (intro bad_card) (auto simp: poly_batch_ac)

theorem batched_ac_sound:
  fixes c :: "nat \<Rightarrow> 'a poly" and q :: "'a \<Rightarrow> 'a poly"
  assumes false: "i0 < n" "h0 \<in> H" "poly (c i0) h0 \<noteq> 0"
    and ND: "N \<le> D" and dc: "\<And>i. degree (c i) \<le> D" and dq: "\<And>\<delta>. degree (q \<delta>) \<le> D - N"
  shows "pmf (bind_pmf (pmf_of_set chal) (\<lambda>\<delta>. one_round (ac_accept (batch_ac n c \<delta>) (q \<delta>)))) True
           \<le> real (n - 1) / real (card chal) + real D / real (card chal)"
proof (rule batch_then[OF batch_bad[where ii=i0 and n=n and c=c and hh=h0, OF false(1,3)]])
  show "0 \<le> real D / real (card chal)" by simp
  fix \<delta> assume "\<delta> \<in> chal" "\<not> poly (batch_ac n c \<delta>) h0 = 0"
  then show "pmf (one_round (ac_accept (batch_ac n c \<delta>) (q \<delta>))) True \<le> real D / real (card chal)"
  proof -
    have dB: "degree (batch_ac n c \<delta>) \<le> D" by (rule degree_batch_ac) (rule dc)
    show ?thesis using ac_sound_pt[OF false(2) _ ND dB dq[of \<delta>]] \<open>\<not> poly (batch_ac n c \<delta>) h0 = 0\<close> by blast
  qed
qed

section \<open>The composite protocol\<close>

text \<open>\<open>Gs \<delta>\<close>: the sub-protocols of Eqs. (1)-(4) (each with its own prover messages, which may
  depend on \<open>\<delta>\<close>); \<open>cs g\<close> (\<open>g < ng\<close>): the \<open>ns g\<close> identities of the \<open>g\<close>-th batched check of
  Eqs. (5)-(9), with quotient \<open>qs g \<delta>\<close>.  The verifier draws \<open>\<delta>\<close> and accepts iff all accept.\<close>

definition ctpk_game :: "('a \<Rightarrow> bool pmf list) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> 'a poly)
    \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a poly) \<Rightarrow> bool pmf" where
  "ctpk_game Gs ng ns cs qs = bind_pmf (pmf_of_set chal) (\<lambda>\<delta>.
     all_pmf (Gs \<delta> @ map (\<lambda>g. one_round (ac_accept (batch_ac (ns g) (cs g) \<delta>) (qs g \<delta>))) [0..<ng]))"

theorem ctpk_sound:
  fixes Gs :: "'a \<Rightarrow> bool pmf list"
  assumes false: "(\<exists>j. j < nG \<and> (\<forall>\<delta>\<in>chal. pmf (Gs \<delta> ! j) True \<le> e))
                  \<or> (\<exists>g i h. g < ng \<and> i < ns g \<and> h \<in> H \<and> poly (cs g i) h \<noteq> 0)"
    and len: "\<And>\<delta>. length (Gs \<delta>) = nG"
    and nmax: "\<And>g. g < ng \<Longrightarrow> ns g \<le> n" and e: "0 \<le> e"
    and ND: "N \<le> D" and dc: "\<And>g i. degree (cs g i) \<le> D" and dq: "\<And>g \<delta>. degree (qs g \<delta>) \<le> D - N"
  shows "pmf (ctpk_game Gs ng ns cs qs) True \<le> real (n - 1) / real (card chal) + max e (real D / real (card chal))"
proof -
  let ?c = "real (card chal)"
  let ?L = "\<lambda>\<delta>. Gs \<delta> @ map (\<lambda>g. one_round (ac_accept (batch_ac (ns g) (cs g) \<delta>) (qs g \<delta>))) [0..<ng]"
  have em: "0 \<le> max e (real D / ?c)" using e by simp
  from false show ?thesis
  proof
    assume "\<exists>j. j < nG \<and> (\<forall>\<delta>\<in>chal. pmf (Gs \<delta> ! j) True \<le> e)"
    then obtain j where j: "j < nG" "\<And>\<delta>. \<delta> \<in> chal \<Longrightarrow> pmf (Gs \<delta> ! j) True \<le> e" by blast
    have "pmf (ctpk_game Gs ng ns cs qs) True \<le> real 0 / ?c + max e (real D / ?c)"
      unfolding ctpk_game_def
    proof (rule compose_sound[where P = "\<lambda>_. False"])
      show "card {\<delta>\<in>chal. False} \<le> 0" by simp
      show "0 \<le> max e (real D / ?c)" by (rule em)
      fix \<delta> assume "\<delta> \<in> chal"
      then have "pmf (?L \<delta> ! j) True \<le> max e (real D / ?c)"
        using j(2)[OF \<open>\<delta> \<in> chal\<close>] j(1) len by (simp add: nth_append le_max_iff_disj)
      moreover have "j < length (?L \<delta>)" using j len by simp
      ultimately show "\<exists>j' < length (?L \<delta>). pmf (?L \<delta> ! j') True \<le> max e (real D / ?c)" by blast
    qed
    also have "\<dots> \<le> real (n - 1) / ?c + max e (real D / ?c)" by simp
    finally show ?thesis .
  next
    assume "\<exists>g i h. g < ng \<and> i < ns g \<and> h \<in> H \<and> poly (cs g i) h \<noteq> 0"
    then obtain g0 i0 h0 where f: "g0 < ng" "i0 < ns g0" "h0 \<in> H" "poly (cs g0 i0) h0 \<noteq> 0" by blast
    let ?P = "\<lambda>\<delta>. poly (batch_ac (ns g0) (cs g0) \<delta>) h0 = 0"
    have bad: "card {\<delta>\<in>chal. ?P \<delta>} \<le> n - 1"
      using batch_bad[where ii=i0 and n="ns g0" and c="cs g0" and hh=h0, OF f(2,4)] nmax[OF f(1)] by linarith
    show ?thesis unfolding ctpk_game_def
    proof (rule compose_sound[OF bad em])
      fix \<delta> assume "\<delta> \<in> chal" "\<not> ?P \<delta>"
      then have "pmf (one_round (ac_accept (batch_ac (ns g0) (cs g0) \<delta>) (qs g0 \<delta>))) True \<le> real D / ?c"
      proof -
        have dB: "degree (batch_ac (ns g0) (cs g0) \<delta>) \<le> D" by (rule degree_batch_ac) (rule dc)
        show ?thesis using ac_sound_pt[OF f(3) _ ND dB dq[of g0 \<delta>]] \<open>\<not> ?P \<delta>\<close> by blast
      qed
      then have "pmf (?L \<delta> ! (nG + g0)) True \<le> max e (real D / ?c)"
        using f(1) len by (simp add: nth_append)
      moreover have "nG + g0 < length (?L \<delta>)" using f(1) len by simp
      ultimately show "\<exists>j < length (?L \<delta>). pmf (?L \<delta> ! j) True \<le> max e (real D / ?c)" by blast
    qed
  qed
qed

end

section \<open>What an accepting transcript proves: the relation \<open>R'\<^sub>C\<^sub>K\<^sub>K\<^sub>S\<close>\<close>

context ntt_roots
begin

text \<open>Eq. (4) with the NTT matrix links the coefficient vector \<open>sc\<close> to the NTT vector \<open>sn\<close>
  (and \<open>ec\<close> to \<open>en\<close>); Eq. (5)/(9) is the pointwise identity.  Together: the ring identity
  \<open>a\<^sub>0 + a\<^sub>1 s = c t + e\<close> in \<open>F[X]/(X\<^sup>N + 1)\<close>, with \<open>s, e\<close> the polynomials of the coefficient
  vectors.  \<open>t\<close> is either a third linked vector (plaintext, \<open>\<phi>(s)\<close>, \<open>\<psi>(s)\<close>) or \<open>s\<^sup>2\<close>.\<close>

theorem thm11_key_eq:
  assumes ls: "\<forall>j<N. (\<Sum>l<N. Tntt j l * sc l) = sn j"
    and lt: "\<forall>j<N. (\<Sum>l<N. Tntt j l * tc l) = tn j"
    and le: "\<forall>j<N. (\<Sum>l<N. Tntt j l * ec l) = en j"
    and ac: "\<forall>j<N. poly a0 (ws j) + poly a1 (ws j) * sn j - c * tn j - en j = 0"
  shows "xn1 dvd (a0 + a1 * pv sc - smult c (pv tc) - pv ec)"
proof (rule ntt_identity)
  show "\<forall>j<N. poly a0 (ws j) + poly a1 (ws j) * poly (pv sc) (ws j) = c * poly (pv tc) (ws j) + poly (pv ec) (ws j)"
    using lin_ntt[OF ls] lin_ntt[OF lt] lin_ntt[OF le] ac by (auto simp: algebra_simps)
qed

theorem thm11_square_eq:
  assumes ls: "\<forall>j<N. (\<Sum>l<N. Tntt j l * sc l) = sn j"
    and le: "\<forall>j<N. (\<Sum>l<N. Tntt j l * ec l) = en j"
    and ac: "\<forall>j<N. poly a0 (ws j) + poly a1 (ws j) * sn j - c * sn j ^ 2 - en j = 0"
  shows "xn1 dvd (a0 + a1 * pv sc - smult c (pv sc * pv sc) - pv ec)"
proof (rule ntt_identity)
  show "\<forall>j<N. poly a0 (ws j) + poly a1 (ws j) * poly (pv sc) (ws j)
              = c * poly (pv sc * pv sc) (ws j) + poly (pv ec) (ws j)"
    using lin_ntt[OF ls] lin_ntt[OF le] ac by (auto simp: algebra_simps power2_eq_square)
qed

end

text \<open>Eq. (1): \<open>\<Pi>\<^sub>L\<^sub>\<infinity>(1)\<close> gives \<open>s\<^sub>i = z\<^sub>i\<close> with \<open>|z\<^sub>i| \<le> 1\<close>, and \<open>\<Pi>\<^sub>L\<^sub>2(h)\<close> gives
  \<open>[\<Sum> s\<^sub>i\<^sup>2]\<^sub>p \<le> h\<close>; so \<open>||z||\<^sub>1 \<le> h\<close> (when \<open>N, h < p\<close>).\<close>

theorem thm11_l1:
  fixes sv :: "nat \<Rightarrow> 'a::ring_1"
  assumes linf: "\<And>i. i < n \<Longrightarrow> small 1 (sv i)"
    and l2: "in_range h (\<Sum>i<n. sv i ^ 2)"
    and nC: "n < CHAR('a)" and hC: "h < CHAR('a)"
  shows "\<exists>z :: nat \<Rightarrow> int. (\<forall>i<n. \<bar>z i\<bar> \<le> 1 \<and> sv i = of_int (z i)) \<and> (\<Sum>i<n. \<bar>z i\<bar>) \<le> int h"
proof -
  have "\<forall>i<n. \<exists>x::int. \<bar>x\<bar> \<le> 1 \<and> sv i = of_int x" using linf by (auto simp: small_def)
  then obtain z where z: "\<forall>i<n. \<bar>z i\<bar> \<le> 1 \<and> sv i = of_int (z i)" by metis
  have "(\<Sum>i<n. sv i ^ 2) = (\<Sum>i<n. (of_int (z i) :: 'a) ^ 2)" by (rule sum.cong) (use z in auto)
  then have inr: "in_range h (\<Sum>i<n. (of_int (z i) :: 'a) ^ 2)" using l2 by simp
  have "(\<Sum>i<n. \<bar>z i\<bar>) \<le> int h"
  proof (rule l2_is_l1[OF _ inr nC hC])
    fix i assume "i < n"
    then show "\<bar>z i\<bar> \<le> 1" using z by auto
  qed
  then show ?thesis using z by blast
qed

end
