(*  Title:      Hint_Instance.thy
    The repaired CKKS protocol of CKKS_Sender_Privacy with the hardness assumption
    replaced by RLWE: the distributions chi0 .. chi3 are images of spherical discrete
    Gaussians, and the adaptive Hint-RLWE advantage of the reduction is bounded by
    Theorem 1 (FHE_HintRLWE, Hint_Ring.thm1_ring).  The only hardness assumption left
    in the sender-privacy bound is the RLWE advantage of an explicit adversary.
*)

theory Hint_Instance
  imports FHE_DPHE.CKKS_Sender_Privacy FHE_HintRLWE.Hint_Ring
begin

locale ckks_dphe_rlwe = ring_hint embz sig ss sf se sg Bs Be t lift ok
  for embz :: "('n::finite \<Rightarrow> int) \<Rightarrow> 'r::{comm_ring_1, finite}"
    and sig ss sf se sg Bs Be t :: real
    and lift :: "'r \<Rightarrow> nat \<Rightarrow> int" and ok :: "'r \<Rightarrow> 'r \<Rightarrow> bool" +
  fixes N :: nat
    and \<tau> \<epsilon> :: real
    and q1 :: 'r
    and emb :: "int list \<Rightarrow> 'r"
    and rel :: "'r \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and ek0_of :: "'st \<Rightarrow> 'r"
    and sk_of eek_of :: "'w \<Rightarrow> 'r"
    and x_of :: "'w \<Rightarrow> 'x"
    and eval :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'r \<times> 'r"
    and f :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> int list"
    and err :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> int list"
  assumes N: "0 < N" and \<tau>: "0 < \<tau>" and \<epsilon>: "0 < \<epsilon>"
    and rel_ek: "rel a st w \<Longrightarrow> ek0_of st + sk_of w * a = eek_of w"
    and len_f: "length (f \<theta> x) = N"
    and err_bound: "rel a st w \<Longrightarrow> length (err \<theta> st w) = N \<and> linf (err \<theta> st w) \<le> \<tau>"
    and eval_correct: "rel a st w \<Longrightarrow>
       q1 * (fst (eval \<theta> st) + snd (eval \<theta> st) * sk_of w) = q1 * emb (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))"
    and emb_add: "length u = N \<Longrightarrow> length v = N \<Longrightarrow> emb (map2 (+) u v) = emb u + emb v"
    and rel_ok: "rel a st w \<Longrightarrow> ok (eek_of w) (sk_of w)"
begin

text \<open>The locale of the repaired protocol, with \<open>\<chi>\<^sub>i\<close> the Gaussian images; losslessness of
  \<open>\<chi>\<^sub>i\<close> is proved, not assumed.\<close>

sublocale cd: ckks_dphe N \<tau> \<epsilon> q1 emb chi0 chi1 chi2 chi3 rel ek0_of sk_of eek_of x_of eval f err ok
proof (unfold_locales)
  show "0 < N" "0 < \<tau>" "0 < \<epsilon>" by (fact N \<tau> \<epsilon>)+
  show "lossless_spmf chi0" "lossless_spmf chi1" "lossless_spmf chi2" "lossless_spmf chi3"
    by (simp_all add: chi0_def chi1_def chi2_def chi3_def)
  show "ek0_of st + sk_of w * a = eek_of w" if "rel a st w" for a st w by (rule rel_ek[OF that])
  show "length (f \<theta> x) = N" for \<theta> x by (rule len_f)
  show "length (err \<theta> st w) = N \<and> linf (err \<theta> st w) \<le> \<tau>" if "rel a st w" for a st w \<theta>
    by (rule err_bound[OF that])
  show "q1 * (fst (eval \<theta> st) + snd (eval \<theta> st) * sk_of w) = q1 * emb (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))"
    if "rel a st w" for a st w \<theta> by (rule eval_correct[OF that])
  show "emb (map2 (+) u v) = emb u + emb v" if "length u = N" "length v = N" for u v
    by (rule emb_add[OF that])
  show "ok (eek_of w) (sk_of w)" if "rel a st w" for a st w by (rule rel_ok[OF that])
qed

lemma hint_adv_eq: "cd.hint_adv A = rhint_adv A"
  unfolding cd.hint_adv_def rhint_adv_def cd.hint_game_def rhint_game_def cd.clamp_def clamp_def cd.unif_def
  by (rule refl)

theorem sender_private_rlwe:
  "cd.dm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * (rlwe_adv (red (zadv (cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))))"
  unfolding cd.dm.sender_private_def
proof (intro allI exI[where x = "()"] conjI)
  fix Z \<theta>
  have le: "exp \<epsilon> * cd.hint_adv (cd.red \<theta> Z D) \<le> exp \<epsilon> * (rlwe_adv (red (zadv (cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n))))" for D
    unfolding hint_adv_eq by (rule mult_left_mono[OF thm1_ring]) simp
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rlwe_adv (red (zadv (cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))))
          (cd.real_exec \<theta> Z) (cd.dm.ideal_exec \<theta> () Z)"
    by (rule cdp_close_mono[OF cd.repaired_close(1) order_refl le])
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * (rlwe_adv (red (zadv (cd.red \<theta> Z D))) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))))
          (cd.dm.ideal_exec \<theta> () Z) (cd.real_exec \<theta> Z)"
    by (rule cdp_close_mono[OF cd.repaired_close(2) order_refl le])
qed

end

end
