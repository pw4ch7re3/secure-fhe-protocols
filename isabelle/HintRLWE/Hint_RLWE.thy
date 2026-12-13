(*  Title:      Hint_RLWE.thy
    RLWE and (adaptive) Hint-RLWE games and the reduction of Theorem 1 of the reference
    paper ([KLSS23, Thm 1]):

      Adv^{Hint-RLWE}(A) <= Adv^{RLWE}(red A) + 1 - ((1 - eps1 t) / (1 + eps1 t))^(2 N)

    for every t > 0 with 2 t^2 < sigma^2, where N = CARD('n) and
    eps1 t = 2 sum_{m >= 1} exp(-pi t^2 m^2), so that (1 + eps1 t)^N - 1 = rho_{1/t}(Z^N \ 0)
    (the smoothing error of Z^N at t).  The hint matrices may be chosen adaptively, after
    seeing the uniform ring element a, as long as their operator norms are bounded.
*)

theory Hint_RLWE
  imports Hint_Split
begin

definition opbound :: "('n::finite \<Rightarrow> 'n \<Rightarrow> int) \<Rightarrow> real \<Rightarrow> bool" where
  "opbound c B \<longleftrightarrow> (\<forall>x. norm (rmat c *v x) \<le> B * norm x)"

type_synonym 'n imat = "'n \<Rightarrow> 'n \<Rightarrow> int"
type_synonym 'n ivec = "'n \<Rightarrow> int"

type_synonym ('r, 'n, 'st) hint_adversary =
  "('r \<Rightarrow> ('n imat \<times> 'n imat \<times> 'st) spmf) \<times> ('st \<Rightarrow> 'r \<Rightarrow> 'n ivec \<Rightarrow> 'n ivec \<Rightarrow> bool spmf)"

locale hint_rlwe =
  fixes emb :: "('n::finite \<Rightarrow> int) \<Rightarrow> 'r::{comm_ring_1, finite}"
    and sig ss sf se sg :: real
  assumes emb_add: "\<And>x y. emb (\<lambda>i. x i + y i) = emb x + emb y"
    and pos: "0 < sig" "0 < ss" "0 < sf" "0 < se" "0 < sg"
begin

abbreviation U :: "'r spmf" where "U \<equiv> spmf_of_set UNIV"

definition p :: real where "p = 1 / sig\<^sup>2"

abbreviation DGp :: "('n \<Rightarrow> int) spmf" where "DGp \<equiv> dgauss (p *\<^sub>R mat 1) 0"

text \<open>Joint law of (hint, secret) for the secret and for the error, and the reduction's
  samplers (hint, shift).\<close>

definition Js :: "'n imat \<Rightarrow> ('n ivec \<times> 'n ivec) spmf" where
  "Js c = hint_cond.joint (1 / ss\<^sup>2) (1 / sf\<^sup>2) c"
definition Je :: "'n imat \<Rightarrow> ('n ivec \<times> 'n ivec) spmf" where
  "Je c = hint_cond.joint (1 / se\<^sup>2) (1 / sg\<^sup>2) c"
definition Q2s :: "'n imat \<Rightarrow> real^'n^'n" where
  "Q2s c = minv (minv (hint_cond.Qh (1 / ss\<^sup>2) (1 / sf\<^sup>2) c) - (1 / p) *\<^sub>R mat 1)"
definition Q2e :: "'n imat \<Rightarrow> real^'n^'n" where
  "Q2e c = minv (minv (hint_cond.Qh (1 / se\<^sup>2) (1 / sg\<^sup>2) c) - (1 / p) *\<^sub>R mat 1)"
definition RSs :: "'n imat \<Rightarrow> ('n ivec \<times> 'n ivec) spmf" where
  "RSs c = bind_spmf (map_spmf fst (Js c))
     (\<lambda>k. map_spmf (Pair k) (dgauss (Q2s c) (hint_cond.mu (1 / ss\<^sup>2) (1 / sf\<^sup>2) c k)))"
definition RSe :: "'n imat \<Rightarrow> ('n ivec \<times> 'n ivec) spmf" where
  "RSe c = bind_spmf (map_spmf fst (Je c))
     (\<lambda>k. map_spmf (Pair k) (dgauss (Q2e c) (hint_cond.mu (1 / se\<^sup>2) (1 / sg\<^sup>2) c k)))"

definition rlwe_game :: "bool \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "rlwe_game rl B =
     bind_spmf U (\<lambda>a. bind_spmf DGp (\<lambda>s. bind_spmf DGp (\<lambda>e. bind_spmf U (\<lambda>u.
       B a (if rl then a * emb s + emb e else u)))))"

definition rlwe_adv :: "('r \<Rightarrow> 'r \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "rlwe_adv B = \<bar>spmf (rlwe_game True B) True - spmf (rlwe_game False B) True\<bar>"

definition hint_game :: "bool \<Rightarrow> ('r, 'n, 'st) hint_adversary \<Rightarrow> bool spmf" where
  "hint_game rl A =
     bind_spmf U (\<lambda>a. bind_spmf (fst A a) (\<lambda>(cs, ce, st).
     bind_spmf (Js cs) (\<lambda>(hs, s). bind_spmf (Je ce) (\<lambda>(he, e). bind_spmf U (\<lambda>u.
       snd A st (if rl then a * emb s + emb e else u) hs he)))))"

definition hint_adv :: "('r, 'n, 'st) hint_adversary \<Rightarrow> real" where
  "hint_adv A = \<bar>spmf (hint_game True A) True - spmf (hint_game False A) True\<bar>"

definition red :: "('r, 'n, 'st) hint_adversary \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> bool spmf" where
  "red A a b = bind_spmf (fst A a) (\<lambda>(cs, ce, st).
     bind_spmf (RSs cs) (\<lambda>(hs, s1). bind_spmf (RSe ce) (\<lambda>(he, e1).
       snd A st (b + a * emb s1 + emb e1) hs he)))"

lemma lossless_U [simp]: "lossless_spmf U" by simp

lemma drop_U: "bind_spmf U (\<lambda>_. X) = X"
  by (simp add: bind_spmf_const lossless_weight_spmfD)

lemma drop_DGp: "bind_spmf DGp (\<lambda>_. X) = X"
  by (simp add: bind_spmf_const lossless_weight_spmfD)

lemma shift_U: "bind_spmf U (\<lambda>u. f (u + c)) = bind_spmf U f"
proof -
  have "inj ((\<lambda>u. u + c) :: 'r \<Rightarrow> 'r)" by (rule inj_onI) simp
  moreover have "(\<lambda>u. u + c) ` (UNIV :: 'r set) = UNIV"
    by (rule surjI[where f = "\<lambda>u. u - c"]) simp
  ultimately have m: "map_spmf (\<lambda>u. u + c) U = U" by (simp only: map_spmf_of_set_inj_on)
  have "bind_spmf U (\<lambda>u. f (u + c)) = bind_spmf (map_spmf (\<lambda>u. u + c) U) f"
    by (simp only: bind_map_spmf o_def)
  then show ?thesis by (simp only: m)
qed

lemma lossless_Js [simp]: "lossless_spmf (Js c)"
  unfolding Js_def by (rule hint_cond.lossless_joint) (unfold_locales, use pos in simp_all)
lemma lossless_Je [simp]: "lossless_spmf (Je c)"
  unfolding Je_def by (rule hint_cond.lossless_joint) (unfold_locales, use pos in simp_all)

lemma hc_s: "hint_cond (1 / ss\<^sup>2) (1 / sf\<^sup>2)" by unfold_locales (use pos in simp_all)
lemma hc_e: "hint_cond (1 / se\<^sup>2) (1 / sg\<^sup>2)" by unfold_locales (use pos in simp_all)

lemma lossless_RSs [simp]: "lossless_spmf (RSs c)"
  by (simp add: RSs_def)
lemma lossless_RSe [simp]: "lossless_spmf (RSe c)"
  by (simp add: RSe_def)

lemma map_fst_Pair_dgauss: "map_spmf fst (map_spmf (Pair k) (dgauss Q m)) = return_spmf k"
  by (simp add: spmf.map_comp o_def map_spmf_conv_bind_spmf bind_spmf_const lossless_weight_spmfD)

lemma map_fst_RSs: "map_spmf fst (RSs c) = map_spmf fst (Js c)"
  by (simp add: RSs_def map_bind_spmf o_def map_fst_Pair_dgauss)

lemma map_fst_RSe: "map_spmf fst (RSe c) = map_spmf fst (Je c)"
  by (simp add: RSe_def map_bind_spmf o_def map_fst_Pair_dgauss)

section \<open>The uniform side is reproduced exactly\<close>

lemma bind_drop_snd:
  "bind_spmf P (\<lambda>(h, s). f h) = bind_spmf (map_spmf fst P) f"
  by (simp add: bind_map_spmf o_def split_def)

theorem uniform_eq: "rlwe_game False (red A) = hint_game False A"
proof -
  have inner: "bind_spmf U (\<lambda>u. red A a u) =
      bind_spmf (fst A a) (\<lambda>(cs, ce, st). bind_spmf (map_spmf fst (Js cs)) (\<lambda>hs.
        bind_spmf (map_spmf fst (Je ce)) (\<lambda>he. bind_spmf U (\<lambda>u. snd A st u hs he))))" for a
  proof -
    have "bind_spmf U (\<lambda>u. red A a u) =
      bind_spmf (fst A a) (\<lambda>(cs, ce, st). bind_spmf (RSs cs) (\<lambda>(hs, s1). bind_spmf (RSe ce) (\<lambda>(he, e1).
        bind_spmf U (\<lambda>u. snd A st (u + (a * emb s1 + emb e1)) hs he))))"
      unfolding red_def
      by (simp add: bind_commute_spmf[of U] split_def add.assoc)
    also have "\<dots> = bind_spmf (fst A a) (\<lambda>(cs, ce, st). bind_spmf (RSs cs) (\<lambda>(hs, s1). bind_spmf (RSe ce) (\<lambda>(he, e1).
        bind_spmf U (\<lambda>u. snd A st u hs he))))"
      by (simp only: shift_U[of "\<lambda>u. snd A _ u _ _"])
    also have "\<dots> = bind_spmf (fst A a) (\<lambda>(cs, ce, st). bind_spmf (map_spmf fst (Js cs)) (\<lambda>hs.
        bind_spmf (map_spmf fst (Je ce)) (\<lambda>he. bind_spmf U (\<lambda>u. snd A st u hs he))))"
      by (simp only: bind_drop_snd map_fst_RSs map_fst_RSe)
    finally show ?thesis .
  qed
  have "rlwe_game False (red A) = bind_spmf U (\<lambda>a. bind_spmf U (\<lambda>u. red A a u))"
    by (simp add: rlwe_game_def drop_DGp)
  also have "\<dots> = hint_game False A"
    unfolding inner hint_game_def by (simp only: bind_drop_snd if_False)
  finally show ?thesis .
qed

section \<open>The real side: domination\<close>

definition RJs :: "'n imat \<Rightarrow> ('n ivec \<times> 'n ivec) spmf" where
  "RJs c = bind_spmf (RSs c) (\<lambda>(k, y). map_spmf (\<lambda>s0. (k, \<lambda>i. s0 i + y i)) DGp)"
definition RJe :: "'n imat \<Rightarrow> ('n ivec \<times> 'n ivec) spmf" where
  "RJe c = bind_spmf (RSe c) (\<lambda>(k, y). map_spmf (\<lambda>s0. (k, \<lambda>i. s0 i + y i)) DGp)"

lemma lossless_RJs [simp]: "lossless_spmf (RJs c)" by (simp add: RJs_def split_def)
lemma lossless_RJe [simp]: "lossless_spmf (RJe c)" by (simp add: RJe_def split_def)

definition body :: "('r, 'n, 'st) hint_adversary \<Rightarrow> 'r \<Rightarrow> 'st \<Rightarrow>
    ('n ivec \<times> 'n ivec) \<times> ('n ivec \<times> 'n ivec) \<Rightarrow> bool spmf" where
  "body A a st = (\<lambda>((hs, s), (he, e)). snd A st (a * emb s + emb e) hs he)"

lemma real_hint: "hint_game True A =
    bind_spmf U (\<lambda>a. bind_spmf (fst A a) (\<lambda>(cs, ce, st).
      bind_spmf (pair_spmf (Js cs) (Je ce)) (body A a st)))"
  unfolding hint_game_def body_def
  by (simp add: drop_U pair_spmf_alt_def bind_spmf_assoc split_def)

lemma emb_shift: "a * emb (\<lambda>i. s0 i + y i) + emb (\<lambda>i. e0 i + z i) = a * emb s0 + emb e0 + a * emb y + emb z"
  by (simp add: emb_add algebra_simps)

lemma real_red: "rlwe_game True (red A) =
    bind_spmf U (\<lambda>a. bind_spmf (fst A a) (\<lambda>(cs, ce, st).
      bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st)))"
proof -
  have "rlwe_game True (red A) =
      bind_spmf U (\<lambda>a. bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0. red A a (a * emb s0 + emb e0))))"
    by (simp add: rlwe_game_def drop_U)
  also have "\<dots> = bind_spmf U (\<lambda>a. bind_spmf (fst A a) (\<lambda>(cs, ce, st).
      bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st)))"
  proof (rule bind_spmf_cong[OF refl])
    fix a
    have outer: "bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0. red A a (a * emb s0 + emb e0)))
      = bind_spmf (fst A a) (\<lambda>z. bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0.
          (case z of (cs, ce, st) \<Rightarrow> bind_spmf (RSs cs) (\<lambda>(hs, s1). bind_spmf (RSe ce) (\<lambda>(he, e1).
            snd A st (a * emb s0 + emb e0 + a * emb s1 + emb e1) hs he))))))"
      unfolding red_def by (simp only: bind_commute_spmf[of DGp "fst A a"])
    have inner: "bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0.
          bind_spmf (RSs cs) (\<lambda>(hs, s1). bind_spmf (RSe ce) (\<lambda>(he, e1).
            snd A st (a * emb s0 + emb e0 + a * emb s1 + emb e1) hs he))))
        = bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st)" for cs ce st
    proof -
      have l: "bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0.
          bind_spmf (RSs cs) (\<lambda>(hs, s1). bind_spmf (RSe ce) (\<lambda>(he, e1).
            snd A st (a * emb s0 + emb e0 + a * emb s1 + emb e1) hs he))))
        = bind_spmf (RSs cs) (\<lambda>w. bind_spmf (RSe ce) (\<lambda>v. bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0.
            snd A st (a * emb s0 + emb e0 + a * emb (snd w) + emb (snd v)) (fst w) (fst v)))))"
        by (simp only: split_def bind_commute_spmf[of DGp "RSs cs"] bind_commute_spmf[of DGp "RSe ce"])
      have r: "bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st)
        = bind_spmf (RSs cs) (\<lambda>w. bind_spmf (RSe ce) (\<lambda>v. bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0.
            snd A st (a * emb s0 + emb e0 + a * emb (snd w) + emb (snd v)) (fst w) (fst v)))))"
        unfolding RJs_def RJe_def body_def pair_spmf_alt_def
        by (simp add: bind_spmf_assoc bind_map_spmf o_def split_def emb_shift
                      bind_commute_spmf[of DGp "RSe ce"])
      show ?thesis unfolding l r ..
    qed
    show "bind_spmf DGp (\<lambda>s0. bind_spmf DGp (\<lambda>e0. red A a (a * emb s0 + emb e0)))
      = bind_spmf (fst A a) (\<lambda>(cs, ce, st). bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st))"
      unfolding outer
      apply (rule bind_spmf_cong[OF refl])
      subgoal for z by (cases z) (simp only: prod.case inner)
      done
  qed
  finally show ?thesis .
qed

lemma dominates_pair:
  assumes "dominates \<alpha> p1 q1" "dominates \<beta> p2 q2" "0 \<le> \<alpha>" "0 \<le> \<beta>"
  shows "dominates (\<alpha> * \<beta>) (pair_spmf p1 p2) (pair_spmf q1 q2)"
proof -
  have "dominates \<alpha> (pair_spmf p1 p2) (pair_spmf q1 p2)"
    unfolding pair_spmf_alt_def by (rule dominates_bind_left[OF assms(1,3)])
  moreover have "dominates \<beta> (pair_spmf q1 p2) (pair_spmf q1 q2)"
    unfolding pair_spmf_alt_def
    by (intro dominates_bind_right dominates_bind_left assms(2,4))
  ultimately show ?thesis by (rule dominates_trans) (rule assms(3))
qed

end

section \<open>Theorem 1\<close>

locale hint_rlwe_params = hint_rlwe emb sig ss sf se sg
  for emb :: "('n::finite \<Rightarrow> int) \<Rightarrow> 'r::{comm_ring_1, finite}" and sig ss sf se sg :: real +
  fixes Bs Be t :: real
  assumes B0: "0 \<le> Bs" "0 \<le> Be"
    and cond_s: "1 / ss\<^sup>2 + Bs\<^sup>2 / sf\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and cond_e: "1 / se\<^sup>2 + Be\<^sup>2 / sg\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and t: "0 < t" "2 * t\<^sup>2 < sig\<^sup>2" and e: "eps1 t \<le> 1"
begin

definition \<alpha> :: real where "\<alpha> = ((1 - eps1 t) / (1 + eps1 t)) ^ CARD('n)"

lemma alpha: "0 \<le> \<alpha>" "\<alpha> \<le> 1"
  using e eps1_nonneg[OF t(1)] by (simp_all add: \<alpha>_def power_le_one)

lemma pt: "2 * p * t\<^sup>2 < 1"
  using t pos(1) by (simp add: p_def field_simps)

lemma split_s: "opbound c Bs \<Longrightarrow> hint_split (1 / ss\<^sup>2) (1 / sf\<^sup>2) c p Bs"
  unfolding opbound_def
  apply unfold_locales
  using pos B0 cond_s by (simp_all add: p_def hint_cond.Cm_def[OF hc_s] field_simps)

lemma split_e: "opbound c Be \<Longrightarrow> hint_split (1 / se\<^sup>2) (1 / sg\<^sup>2) c p Be"
  unfolding opbound_def
  apply unfold_locales
  using pos B0 cond_e by (simp_all add: p_def hint_cond.Cm_def[OF hc_e] field_simps)

lemma dom_s: "opbound c Bs \<Longrightarrow> dominates \<alpha> (RJs c) (Js c)"
proof -
  assume c: "opbound c Bs"
  have "RJs c = hint_split.red_joint (1 / ss\<^sup>2) (1 / sf\<^sup>2) c p"
    by (simp add: RJs_def RSs_def Q2s_def Js_def hint_split.red_joint_def[OF split_s[OF c]]
      hint_split.red_shift_def[OF split_s[OF c]] hint_split.Q2_def[OF split_s[OF c]]
      hint_split.D_def[OF split_s[OF c]] hint_split.Kh_def[OF split_s[OF c]] hint_cond.hdist_def[OF hc_s])
  then show ?thesis
    using hint_split.split_dominates[OF split_s[OF c] t(1) pt e]
    by (simp add: \<alpha>_def Js_def)
qed

lemma dom_e: "opbound c Be \<Longrightarrow> dominates \<alpha> (RJe c) (Je c)"
proof -
  assume c: "opbound c Be"
  have "RJe c = hint_split.red_joint (1 / se\<^sup>2) (1 / sg\<^sup>2) c p"
    by (simp add: RJe_def RSe_def Q2e_def Je_def hint_split.red_joint_def[OF split_e[OF c]]
      hint_split.red_shift_def[OF split_e[OF c]] hint_split.Q2_def[OF split_e[OF c]]
      hint_split.D_def[OF split_e[OF c]] hint_split.Kh_def[OF split_e[OF c]] hint_cond.hdist_def[OF hc_e])
  then show ?thesis
    using hint_split.split_dominates[OF split_e[OF c] t(1) pt e]
    by (simp add: \<alpha>_def Je_def)
qed

theorem real_close:
  assumes valid: "\<And>a cs ce st. (cs, ce, st) \<in> set_spmf (fst A a) \<Longrightarrow> opbound cs Bs \<and> opbound ce Be"
  shows "\<bar>spmf (hint_game True A) True - spmf (rlwe_game True (red A)) True\<bar> \<le> 1 - \<alpha> * \<alpha>"
proof -
  have a2: "0 \<le> \<alpha> * \<alpha>" "\<alpha> * \<alpha> \<le> 1" using alpha by (simp_all add: mult_le_one)
  show ?thesis
    unfolding real_hint real_red
  proof (rule bind_spmf_diff_le)
    fix a
    show "\<bar>spmf (bind_spmf (fst A a) (\<lambda>(cs, ce, st). bind_spmf (pair_spmf (Js cs) (Je ce)) (body A a st))) True
         - spmf (bind_spmf (fst A a) (\<lambda>(cs, ce, st). bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st))) True\<bar>
         \<le> 1 - \<alpha> * \<alpha>"
    proof (rule bind_spmf_diff_le)
      fix z assume z: "z \<in> set_spmf (fst A a)"
      obtain cs ce st where zz: "z = (cs, ce, st)" by (cases z) auto
      have v: "opbound cs Bs" "opbound ce Be" using valid z zz by auto
      have d: "dominates (\<alpha> * \<alpha>) (pair_spmf (RJs cs) (RJe ce)) (pair_spmf (Js cs) (Je ce))"
        by (rule dominates_pair[OF dom_s[OF v(1)] dom_e[OF v(2)] alpha(1) alpha(1)])
      have "\<bar>spmf (bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st)) True
           - spmf (bind_spmf (pair_spmf (Js cs) (Je ce)) (body A a st)) True\<bar> \<le> 1 - \<alpha> * \<alpha>"
        by (rule dominates_bind_diff[OF _ _ d a2]) (simp_all add: pair_spmf_alt_def)
      then show "\<bar>spmf (case z of (cs, ce, st) \<Rightarrow> bind_spmf (pair_spmf (Js cs) (Je ce)) (body A a st)) True
           - spmf (case z of (cs, ce, st) \<Rightarrow> bind_spmf (pair_spmf (RJs cs) (RJe ce)) (body A a st)) True\<bar>
           \<le> 1 - \<alpha> * \<alpha>"
        by (simp add: zz abs_minus_commute)
    qed (use a2 in simp)
  qed (use a2 in simp)
qed

theorem thm1:
  assumes valid: "\<And>a cs ce st. (cs, ce, st) \<in> set_spmf (fst A a) \<Longrightarrow> opbound cs Bs \<and> opbound ce Be"
  shows "hint_adv A \<le> rlwe_adv (red A) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))"
proof -
  have aa: "\<alpha> * \<alpha> = ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n))"
    by (simp add: \<alpha>_def power_mult_distrib[symmetric] mult_2 power_add)
  have "hint_adv A \<le> \<bar>spmf (hint_game True A) True - spmf (rlwe_game True (red A)) True\<bar>
      + \<bar>spmf (rlwe_game True (red A)) True - spmf (rlwe_game False (red A)) True\<bar>"
    unfolding hint_adv_def uniform_eq[symmetric] by linarith
  also have "\<dots> \<le> (1 - \<alpha> * \<alpha>) + rlwe_adv (red A)"
    using real_close[OF valid] by (simp add: rlwe_adv_def)
  finally show ?thesis by (simp add: aa)
qed

end

end
