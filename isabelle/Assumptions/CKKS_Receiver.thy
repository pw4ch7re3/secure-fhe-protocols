(*  Title:      CKKS_Receiver.thy
    The receiver's keys of Hwang--Min--Seo--Song (Sec. 3.3): encryption key ek, relinearisation
    key rlk (encrypts s^2), rotation key rtk (encrypts phi(s)) and conjugation key cjk
    (encrypts psi(s)), each key-switching key a list over the gadget vector.

    Main theorem: IND-CPA of Enc_sk with (ek, rtk, cjk, rlk) public is bounded by
      Galois-key circular advantage + relinearisation-key circular advantage + RLWE advantage.
    The two circular terms are explicit assumptions (user decision 2026-12-13); RLWE is the
    standard hardness assumption.  Nothing else is assumed.
*)

theory CKKS_Receiver
  imports RLWE_Receiver
begin

locale ckks_keys = rlwe_sk chi_s chi_e valid_plain
  for chi_s :: "'r :: {comm_ring_1, finite} spmf" and chi_e and valid_plain +
  fixes phi :: "'r \<Rightarrow> 'r"   \<comment> \<open>rotation automorphism X \<mapsto> X^5\<close>
    and psi :: "'r \<Rightarrow> 'r"   \<comment> \<open>conjugation automorphism X \<mapsto> X^-1\<close>
    and gad :: "'r list"     \<comment> \<open>gadget vector (Q_L/q_0, ..., Q_L/q_{L-1})\<close>
begin

text \<open>Key-switching key from \<open>w\<close> to \<open>s\<close>: entries \<open>(-s u_j + w g_j + e_j, u_j)\<close>.\<close>

primrec ksk :: "'r list \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> ('r \<times> 'r) list spmf" where
  "ksk [] w s = return_spmf []"
| "ksk (g # gs) w s = do {
     u \<leftarrow> U; e \<leftarrow> chi_e; rest \<leftarrow> ksk gs w s;
     return_spmf ((- (s * u) + w * g + e, u) # rest) }"

text \<open>Its simulation: the same number of uniform pairs.\<close>

primrec usim :: "'r list \<Rightarrow> ('r \<times> 'r) list spmf" where
  "usim [] = return_spmf []"
| "usim (g # gs) = do { c \<leftarrow> pair_spmf U U; rest \<leftarrow> usim gs; return_spmf (c # rest) }"

lemma lossless_usim [simp]: "lossless_spmf (usim gs)"
  by (induction gs) simp_all

definition rlk :: "'r \<Rightarrow> ('r \<times> 'r) list spmf" where "rlk s = ksk gad (s * s) s"
definition rtk :: "'r \<Rightarrow> ('r \<times> 'r) list spmf" where "rtk s = ksk gad (phi s) s"
definition cjk :: "'r \<Rightarrow> ('r \<times> 'r) list spmf" where "cjk s = ksk gad (psi s) s"

text \<open>Evaluation keys \<open>((rtk, cjk), rlk)\<close>: the Galois keys first, the quadratic key second.\<close>

sublocale ev: evk_sk_split key_gen
  "\<lambda>_ s. pair_spmf (rtk s) (cjk s)" "\<lambda>_. pair_spmf (usim gad) (usim gad)"
  "\<lambda>_ s. rlk s" "\<lambda>_. usim gad" enc valid_plain .

lemma sk_lossless_strip:
  assumes "sk_lossless \<A>"
  shows "sk_lossless (ev.both.strip_sk \<A>)"
  using assms by (unfold ev.both.strip_sk_def sk_lossless_def) (auto simp add: pair_spmf_alt_def)

theorem ckks_receiver_ind_cpa:
  assumes "sk_lossless \<A>"
  shows "ev.both.sk_adv ev.both.key_gen_evk \<A> \<le>
           ev.c1.evk_adv_sk (ev.D1 (ev.both.red_sk \<A>))     \<comment> \<open>Galois keys rtk, cjk\<close>
         + ev.c2.evk_adv_sk (ev.D2 (ev.both.red_sk \<A>))     \<comment> \<open>rlk, given rtk and cjk\<close>
         + rlwe_adv (rlwe_red (ev.both.strip_sk \<A>))"     \<comment> \<open>RLWE\<close>
proof -
  have "ev.both.sk_adv key_gen (ev.both.strip_sk \<A>) = rlwe_adv (rlwe_red (ev.both.strip_sk \<A>))"
    using sk_cpa_from_rlwe[OF sk_lossless_strip[OF assms]]
    by (simp add: ev.both.sk_adv_def sk.sk_adv_def ev.both.sk_cpa_def sk.sk_cpa_def
        ev.both.body_def sk.body_def ev.both.enc_oracle_def sk.enc_oracle_def)
  with ev.sk_ind_cpa_with_split_evk[of \<A>] show ?thesis by linarith
qed

end

end
