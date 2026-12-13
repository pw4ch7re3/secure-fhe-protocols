(*  Title:      Trapdoor_Algebra.thy
    The algebra of the trapdoor attack on the rerandomised ciphertext, in an arbitrary
    commutative ring.  The ring stands for Z[X]; P is the cyclotomic polynomial, so that
    equations "modulo P" are equations in R = Z[X]/(P).  q0 and q1 are the two RNS
    moduli, Q1 = q0 q1.
*)

theory Trapdoor_Algebra
  imports Main
begin

locale rq =
  fixes P q0 q1 :: "'r::comm_ring_1"
    and small :: "'r \<Rightarrow> bool"
    and dec :: "'r \<Rightarrow> 'r"
  assumes dec: "small e \<Longrightarrow> \<exists>t u. dec (e + q1 * c + q0 * q1 * k + P * m) = c + q0 * t + P * u"
begin

text \<open>Congruence modulo \<open>(q\<^sub>0, P)\<close> and modulo \<open>(Q\<^sub>1, P)\<close>.\<close>

definition cong0 :: "'r \<Rightarrow> 'r \<Rightarrow> bool" where
  "cong0 a b \<longleftrightarrow> (\<exists>t u. a - b = q0 * t + P * u)"

definition congQ :: "'r \<Rightarrow> 'r \<Rightarrow> bool" where
  "congQ a b \<longleftrightarrow> (\<exists>k m. a - b = q0 * q1 * k + P * m)"

lemma cong0_refl [simp]: "cong0 a a"
  unfolding cong0_def by (intro exI[of _ 0]) simp

lemma congQ_refl [simp]: "congQ a a"
  unfolding congQ_def by (intro exI[of _ 0]) simp

lemma cong0_sym: "cong0 a b \<Longrightarrow> cong0 b a"
proof -
  assume "cong0 a b"
  then obtain t u where "a - b = q0 * t + P * u" unfolding cong0_def by blast
  then have "b - a = q0 * (- t) + P * (- u)" by (simp add: algebra_simps)
  then show ?thesis unfolding cong0_def by blast
qed

lemma cong0_trans: "cong0 a b \<Longrightarrow> cong0 b c \<Longrightarrow> cong0 a c"
proof -
  assume "cong0 a b" "cong0 b c"
  then obtain t u t' u' where "a - b = q0 * t + P * u" "b - c = q0 * t' + P * u'"
    unfolding cong0_def by blast
  then have "a - c = q0 * (t + t') + P * (u + u')" by (simp add: algebra_simps)
  then show ?thesis unfolding cong0_def by blast
qed

text \<open>
  The trapdoor attack.  The receiver knows \<open>(f, g)\<close> with \<open>f ek\<^sub>1 = g\<close> in \<open>R\<^bsub>Q1\<^esub>\<close> and an
  inverse \<open>finv\<close> of \<open>f\<close> in \<open>R\<^bsub>q0\<^esub>\<close>.  The sender's second component is
  \<open>b\<^sub>1 = ek\<^sub>1 r\<^sub>0 + r\<^sub>3 + q\<^sub>1 c\<^sub>1\<close> in \<open>R\<^bsub>Q1\<^esub>\<close>.  If \<open>g r\<^sub>0 + f r\<^sub>3\<close> is small, decoding
  \<open>f b\<^sub>1\<close> and multiplying by \<open>finv\<close> returns \<open>c\<^sub>1\<close> in \<open>R\<^bsub>q0\<^esub>\<close>.
\<close>

theorem trapdoor_recovers:
  assumes td: "congQ (f * ek1) g"
    and inv: "cong0 (f * finv) 1"
    and b1: "congQ b1 (ek1 * r0 + r3 + q1 * c1)"
    and sm: "small (g * r0 + f * r3)"
  shows "cong0 (finv * dec (f * b1)) c1"
proof -
  obtain k1 m1 where "f * ek1 - g = q0 * q1 * k1 + P * m1"
    using td unfolding congQ_def by blast
  then have td': "f * ek1 = g + q0 * q1 * k1 + P * m1" by (simp add: algebra_simps)
  obtain k3 m3 where "b1 - (ek1 * r0 + r3 + q1 * c1) = q0 * q1 * k3 + P * m3"
    using b1 unfolding congQ_def by blast
  then have b1': "b1 = ek1 * r0 + r3 + q1 * c1 + q0 * q1 * k3 + P * m3" by (simp add: algebra_simps)
  obtain t2 u2 where "f * finv - 1 = q0 * t2 + P * u2"
    using inv unfolding cong0_def by blast
  then have inv': "f * finv = 1 + q0 * t2 + P * u2" by (simp add: algebra_simps)
  have "f * b1 = (f * ek1) * r0 + f * r3 + q1 * (f * c1) + q0 * q1 * (f * k3) + P * (f * m3)"
    unfolding b1' by (simp add: algebra_simps)
  also have "\<dots> = (g * r0 + f * r3) + q1 * (f * c1) + q0 * q1 * (k1 * r0 + f * k3) + P * (m1 * r0 + f * m3)"
    unfolding td' by (simp add: algebra_simps)
  finally have fb: "f * b1 = (g * r0 + f * r3) + q1 * (f * c1) + q0 * q1 * (k1 * r0 + f * k3) + P * (m1 * r0 + f * m3)" .
  obtain t u where d: "dec (f * b1) = f * c1 + q0 * t + P * u"
    using dec[OF sm, of "f * c1" "k1 * r0 + f * k3" "m1 * r0 + f * m3"] unfolding fb by blast
  have "finv * dec (f * b1) - c1 = (f * finv) * c1 - c1 + q0 * (finv * t) + P * (finv * u)"
    unfolding d by (simp add: algebra_simps)
  also have "\<dots> = q0 * (t2 * c1 + finv * t) + P * (u2 * c1 + finv * u)"
    unfolding inv' by (simp add: algebra_simps)
  finally show ?thesis unfolding cong0_def by blast
qed

text \<open>Hence two sender inputs whose \<open>c\<^sub>1\<close> differ in \<open>R\<^bsub>q0\<^esub>\<close> are told apart.\<close>

corollary trapdoor_separates:
  assumes td: "congQ (f * ek1) g"
    and inv: "cong0 (f * finv) 1"
    and b1: "congQ b1 (ek1 * r0 + r3 + q1 * c1)"
    and sm: "small (g * r0 + f * r3)"
    and ne: "\<not> cong0 c1 c1'"
  shows "\<not> cong0 (finv * dec (f * b1)) c1'"
  using trapdoor_recovers[OF td inv b1 sm] ne cong0_sym cong0_trans by blast

text \<open>Any \<open>ek\<^sub>1\<close> passes the encryption-key clause \<open>ek\<^sub>0 + s ek\<^sub>1 = e\<^bsub>ek\<^esub>\<close> of the relation
  \<open>R\<^sub>C\<^sub>K\<^sub>K\<^sub>S\<close>: the receiver sets \<open>ek\<^sub>0 = e\<^bsub>ek\<^esub> - s ek\<^sub>1\<close>.  The norm bounds of the relation
  concern only \<open>s\<close> and \<open>e\<^bsub>ek\<^esub>\<close>.\<close>

lemma any_ek1_passes: "(e_ek - s * ek1) + s * ek1 = (e_ek :: 'r)"
  by simp

end

end
