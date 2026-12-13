(*  Title:      Hint_Ring.thy
    Theorem 1 for the Hint-RLWE game with hints in the ring R_q, as stated by the DPHE
    formalization (locale ckks_dphe, definition hint_game): the adversary sees the
    uniform a, chooses ring coefficients (c_s, c_e), which the game replaces by (0, 0)
    unless they pass the norm check ok, and receives
      b = r0 a + r3  (or uniform),   c_s r0 + r1,   c_e r3 + r2
    with r0 .. r3 drawn from distributions chi0 .. chi3 on R_q.

    Here chi_i is the image under emb of a spherical discrete Gaussian on coefficient
    vectors, emb is the reduction map Z^N -> R_q (additive, and turning the negacyclic
    product into ring multiplication), and ok bounds the l1 norms of fixed integer lifts
    of the coefficients.  The ring game is then exactly the integer-hint game of
    Hint_RLWE for an adversary that maps its integer hints into R_q, so Theorem 1
    (Hint_Boundary.thm1_l1_closed) applies without loss, including t = sigma / sqrt 2.
*)

theory Hint_Ring
  imports Hint_Boundary
begin

locale ring_hint = hint_rlwe emb sig ss sf se sg
  for emb :: "('n::finite \<Rightarrow> int) \<Rightarrow> 'r::{comm_ring_1, finite}"
    and sig ss sf se sg :: real +
  fixes Bs Be :: real
    and lift :: "'r \<Rightarrow> nat \<Rightarrow> int"
    and ok :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes emb_nc: "\<And>c s. emb (hmul (nc c) s) = emb (\<lambda>i. c (ix i)) * emb s"
    and lift_emb: "\<And>x. emb (\<lambda>i. lift x (ix i)) = x"
    and ok_l1: "\<And>x y. ok x y \<Longrightarrow>
        (\<Sum>k<CARD('n). \<bar>real_of_int (lift x k)\<bar>) \<le> Bs \<and> (\<Sum>k<CARD('n). \<bar>real_of_int (lift y k)\<bar>) \<le> Be"
    and ok0: "ok 0 0"
begin

lemma emb_lift_mul: "emb (hmul (nc (lift x)) s) = x * emb s"
  by (simp only: emb_nc lift_emb)

text \<open>The four ring distributions: secret, hint noise of the secret, hint noise of the
  error, error (the order of the DPHE game).\<close>

definition chi0 :: "'r spmf" where "chi0 = map_spmf emb (dgauss ((1 / ss\<^sup>2) *\<^sub>R mat 1) 0)"
definition chi1 :: "'r spmf" where "chi1 = map_spmf emb (dgauss ((1 / sf\<^sup>2) *\<^sub>R mat 1) 0)"
definition chi2 :: "'r spmf" where "chi2 = map_spmf emb (dgauss ((1 / sg\<^sup>2) *\<^sub>R mat 1) 0)"
definition chi3 :: "'r spmf" where "chi3 = map_spmf emb (dgauss ((1 / se\<^sup>2) *\<^sub>R mat 1) 0)"

definition clamp :: "'r \<times> 'r \<Rightarrow> 'r \<times> 'r" where
  "clamp c = (if ok (fst c) (snd c) then c else (0, 0))"

lemma ok_clamp: "ok (fst (clamp c)) (snd (clamp c))"
  by (simp add: clamp_def ok0)

text \<open>The game, written exactly as \<open>ckks_dphe.hint_game\<close>.\<close>

definition rhint_game :: "bool \<Rightarrow> ('r \<Rightarrow> (('r \<times> 'r) \<times> 'st) spmf) \<times> ('st \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> bool spmf)
    \<Rightarrow> bool spmf" where
  "rhint_game rl A =
     bind_spmf U (\<lambda>a. bind_spmf (fst A a) (\<lambda>(c, \<sigma>).
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf U (\<lambda>u.
       snd A \<sigma> (if rl then r0 * a + r3 else u)
         (fst (clamp c) * r0 + r1) (snd (clamp c) * r3 + r2))))))))"

definition rhint_adv :: "('r \<Rightarrow> (('r \<times> 'r) \<times> 'st) spmf) \<times> ('st \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "rhint_adv A = \<bar>spmf (rhint_game True A) True - spmf (rhint_game False A) True\<bar>"

text \<open>The integer-hint adversary: it lifts the (clamped) coefficients and maps the
  integer hints into the ring.\<close>

definition zadv :: "('r \<Rightarrow> (('r \<times> 'r) \<times> 'st) spmf) \<times> ('st \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> bool spmf)
    \<Rightarrow> ('r, 'n, 'st) hint_adversary" where
  "zadv A = (\<lambda>a. map_spmf (\<lambda>(c, \<sigma>). (nc (lift (fst (clamp c))), nc (lift (snd (clamp c))), \<sigma>)) (fst A a),
             \<lambda>\<sigma> b hs he. snd A \<sigma> b (emb hs) (emb he))"

lemma inner_eq:
  "bind_spmf (Js (nc (lift x))) (\<lambda>(hs, s). bind_spmf (Je (nc (lift y))) (\<lambda>(he, e). bind_spmf U (\<lambda>u.
       B (if rl then a * emb s + emb e else u) (emb hs) (emb he))))
   = bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf U (\<lambda>u. B (if rl then r0 * a + r3 else u) (x * r0 + r1) (y * r3 + r2))))))"
proof -
  let ?Ds = "dgauss ((1 / ss\<^sup>2) *\<^sub>R mat 1) 0 :: ('n \<Rightarrow> int) spmf"
  let ?Df = "dgauss ((1 / sf\<^sup>2) *\<^sub>R mat 1) 0 :: ('n \<Rightarrow> int) spmf"
  let ?De = "dgauss ((1 / se\<^sup>2) *\<^sub>R mat 1) 0 :: ('n \<Rightarrow> int) spmf"
  let ?Dg = "dgauss ((1 / sg\<^sup>2) *\<^sub>R mat 1) 0 :: ('n \<Rightarrow> int) spmf"
  have js: "Js c = map_spmf (\<lambda>(s, f). (\<lambda>i. hmul c s i + f i, s)) (pair_spmf ?Ds ?Df)" for c
    unfolding Js_def hint_cond.joint_def[OF hc_s] hint_cond.Ds_def[OF hc_s] hint_cond.Df_def[OF hc_s] ..
  have je: "Je c = map_spmf (\<lambda>(e, g). (\<lambda>i. hmul c e i + g i, e)) (pair_spmf ?De ?Dg)" for c
    unfolding Je_def hint_cond.joint_def[OF hc_e] hint_cond.Ds_def[OF hc_e] hint_cond.Df_def[OF hc_e] ..
  have ea: "emb (\<lambda>i. hmul (nc (lift z)) s i + f i) = z * emb s + emb f" for z s f
    by (simp only: emb_add[of "hmul (nc (lift z)) s" f] emb_lift_mul)
  have "bind_spmf (Js (nc (lift x))) (\<lambda>(hs, s). bind_spmf (Je (nc (lift y))) (\<lambda>(he, e). bind_spmf U (\<lambda>u.
       B (if rl then a * emb s + emb e else u) (emb hs) (emb he))))
     = bind_spmf ?Ds (\<lambda>s. bind_spmf ?Df (\<lambda>f. bind_spmf ?De (\<lambda>e. bind_spmf ?Dg (\<lambda>g. bind_spmf U (\<lambda>u.
       B (if rl then a * emb s + emb e else u) (x * emb s + emb f) (y * emb e + emb g))))))"
    by (simp add: js je bind_map_spmf pair_spmf_alt_def ea o_def)
  also have "\<dots> = bind_spmf ?Ds (\<lambda>s. bind_spmf ?Df (\<lambda>f. bind_spmf ?Dg (\<lambda>g. bind_spmf ?De (\<lambda>e. bind_spmf U (\<lambda>u.
       B (if rl then a * emb s + emb e else u) (x * emb s + emb f) (y * emb e + emb g))))))"
    by (subst bind_commute_spmf[of ?De]) (rule refl)
  also have "\<dots> = bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf U (\<lambda>u. B (if rl then r0 * a + r3 else u) (x * r0 + r1) (y * r3 + r2))))))"
    by (simp add: chi0_def chi1_def chi2_def chi3_def bind_map_spmf o_def) (subst mult.commute[of _ a], rule refl)
  finally show ?thesis .
qed

theorem game_eq: "rhint_game rl A = hint_game rl (zadv A)"
  unfolding rhint_game_def hint_game_def zadv_def
  by (simp add: bind_map_spmf o_def split_def inner_eq[unfolded split_def])

text \<open>Theorem 1 for the ring game, with the closed condition 2 t^2 <= sigma^2.\<close>

theorem thm1_ring:
  fixes t :: real
  assumes B0: "0 \<le> Bs" "0 \<le> Be"
    and cond_s: "1 / ss\<^sup>2 + Bs\<^sup>2 / sf\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and cond_e: "1 / se\<^sup>2 + Be\<^sup>2 / sg\<^sup>2 \<le> 1 / (2 * sig\<^sup>2)"
    and t: "0 < t" "2 * t\<^sup>2 \<le> sig\<^sup>2" and e: "eps1 t \<le> 1"
  shows "rhint_adv A \<le> rlwe_adv (red (zadv A)) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))"
proof -
  have "hint_adv (zadv A) \<le> rlwe_adv (red (zadv A)) + (1 - ((1 - eps1 t) / (1 + eps1 t)) ^ (2 * CARD('n)))"
  proof (rule thm1_l1_closed[OF B0 cond_s cond_e t e])
    fix a cs ce st assume "(cs, ce, st) \<in> set_spmf (fst (zadv A) a)"
    then obtain c where c: "cs = nc (lift (fst (clamp c)))" "ce = nc (lift (snd (clamp c)))"
      by (auto simp: zadv_def)
    show "(\<exists>c. cs = nc c \<and> (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Bs) \<and>
          (\<exists>c. ce = nc c \<and> (\<Sum>k<CARD('n). \<bar>real_of_int (c k)\<bar>) \<le> Be)"
      using ok_l1[OF ok_clamp[of c]] c by blast
  qed
  then show ?thesis by (simp add: rhint_adv_def hint_adv_def game_eq)
qed

end

end
