(*  Title:      CKKS_Sender_Privacy.thy
    Sender's privacy of the DPHE compiler Pi_CKKS (Fig. 7 of the reference paper),
    repaired: the second component ek1 of the receiver's encryption key is taken from
    a uniformly random common reference string instead of being chosen by the
    receiver.  Proved for the dummy adversary in the F_ZKAoK-hybrid model, under an
    (adaptive) Hint-RLWE assumption stated as an explicit game.
*)

theory CKKS_Sender_Privacy
  imports Laplace_DPHE
begin

section \<open>Setting\<close>

text \<open>
  \<open>'r\<close> is the ring \<open>R\<^sub>Q\<^sub>1 = \<int>\<^sub>Q\<^sub>1[X]/(X\<^sup>N + 1)\<close>; only its ring structure and finiteness are
  used.  \<open>emb\<close> maps a coefficient vector (an element of \<open>R\<close>) into \<open>R\<^sub>Q\<^sub>1\<close>.  The sender
  computes, for the receiver's statement \<open>st\<close> (public key and ciphertexts), the
  homomorphic evaluation \<open>(c\<^sub>0, c\<^sub>1) = Eval(f(\<theta>; \<cdot>), st)\<close>, lifted to \<open>R\<^sub>Q\<^sub>1\<close>.

  Assumptions (the locale):
  \<^item> \<open>rel_ek\<close>: the relation \<open>R\<^sub>C\<^sub>K\<^sub>K\<^sub>S\<close> checked by \<open>F\<^sub>Z\<^sub>K\<^sub>A\<^sub>o\<^sub>K\<close> contains
    \<open>ek\<^sub>0 + s \<cdot> ek\<^sub>1 = e\<^sub>e\<^sub>k\<close> (Fig. 8);
  \<^item> \<open>eval_correct\<close>, \<open>err_bound\<close>: for statements in the relation, decrypting the evaluation
    result gives \<open>f(\<theta>, x) + e\<^sub>E\<^sub>v\<^sub>a\<^sub>l\<close> with \<open>\<parallel>e\<^sub>E\<^sub>v\<^sub>a\<^sub>l\<parallel>\<^sub>\<infinity> \<le> \<tau>\<close>; this is the paper's error estimation
    (Theorem 2 with \<open>\<tau> = max Estim\<close>), multiplied by \<open>q\<^sub>1\<close> so that it holds in \<open>R\<^sub>Q\<^sub>1\<close>;
  \<^item> \<open>emb\<close> is additive on vectors of length \<open>N\<close>.
\<close>

locale ckks_dphe =
  fixes N :: nat
    and \<tau> \<epsilon> :: real
    and q1 :: "'r :: {comm_ring_1, finite}"
    and emb :: "int list \<Rightarrow> 'r"
    and chi0 chi1 chi2 chi3 :: "'r spmf"
    and rel :: "'r \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> bool"
    and ek0_of :: "'st \<Rightarrow> 'r"
    and sk_of eek_of :: "'w \<Rightarrow> 'r"
    and x_of :: "'w \<Rightarrow> 'x"
    and eval :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'r \<times> 'r"
    and f :: "'\<theta> \<Rightarrow> 'x \<Rightarrow> int list"
    and err :: "'\<theta> \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> int list"
    and ok :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes N: "0 < N" and \<tau>: "0 < \<tau>" and \<epsilon>: "0 < \<epsilon>"
    and lossless_chi: "lossless_spmf chi0" "lossless_spmf chi1" "lossless_spmf chi2" "lossless_spmf chi3"
    and rel_ek: "rel a st w \<Longrightarrow> ek0_of st + sk_of w * a = eek_of w"
    and len_f: "length (f \<theta> x) = N"
    and err_bound: "rel a st w \<Longrightarrow> length (err \<theta> st w) = N \<and> linf (err \<theta> st w) \<le> \<tau>"
    and eval_correct: "rel a st w \<Longrightarrow>
       q1 * (fst (eval \<theta> st) + snd (eval \<theta> st) * sk_of w) = q1 * emb (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))"
    and emb_add: "length u = N \<Longrightarrow> length v = N \<Longrightarrow> emb (map2 (+) u v) = emb u + emb v"
    and rel_ok: "rel a st w \<Longrightarrow> ok (eek_of w) (sk_of w)"
begin

definition b :: real where "b = real N * \<tau> / \<epsilon>"

lemma b_pos: "0 < b"
  using N \<tau> \<epsilon> by (simp add: b_def)

definition unif :: "'r spmf" where "unif = spmf_of_set UNIV"

lemma lossless_unif [simp]: "lossless_spmf unif"
  by (simp add: unif_def)

lemma map_unif_shift: "map_spmf (\<lambda>u. u + c) unif = unif"
proof -
  have i: "inj_on (\<lambda>u. u + c) UNIV" by (simp add: inj_on_def)
  have s: "(\<lambda>u. u + c) ` UNIV = (UNIV :: 'r set)"
    by (rule surjI[of "\<lambda>u. u + c" "\<lambda>x. x - c"]) (simp only: diff_add_cancel)
  show ?thesis unfolding unif_def by (simp only: map_spmf_of_set_inj_on[OF i] s)
qed

lemma bind_unif_shift: "bind_spmf unif (\<lambda>u. g (u + c)) = bind_spmf unif g"
  by (subst map_unif_shift[symmetric, of c]) (simp add: bind_map_spmf o_def)

section \<open>The repaired protocol and the simulator\<close>

text \<open>Step 3 of Fig. 7 with \<open>ek = (ek\<^sub>0, a)\<close>, \<open>a\<close> the common reference string.\<close>

definition sender_out :: "'\<theta> \<Rightarrow> 'r \<Rightarrow> 'st \<Rightarrow> ('r \<times> 'r) spmf" where
  "sender_out \<theta> a st = do {
     r0 \<leftarrow> chi0; r1 \<leftarrow> chi1; r2 \<leftarrow> chi2; r3 \<leftarrow> chi3;
     t \<leftarrow> lap_noise b N;
     let (c0, c1) = eval \<theta> st;
     return_spmf (r0 * ek0_of st + r1 + r2 + q1 * (c0 + emb t), r0 * a + r3 + q1 * c1) }"

text \<open>The ciphertext shape used in the paper's proof:
  \<open>(-a' s + (e\<^sub>e\<^sub>k r\<^sub>0 + r\<^sub>1) + (s r\<^sub>3 + r\<^sub>2) + q\<^sub>1 y, a')\<close>.\<close>

definition shape :: "'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> 'r \<Rightarrow> int list \<Rightarrow> 'r \<times> 'r" where
  "shape s a' h1 h2 y = (- a' * s + h1 + h2 + q1 * emb y, a')"

text \<open>The simulator of the paper (proof of Theorem 8), given the witness and the
  output \<open>y'\<close> of \<open>F\<^sub>\<theta>\<close>.\<close>

definition sim_out :: "'w \<Rightarrow> int list \<Rightarrow> ('r \<times> 'r) spmf" where
  "sim_out w y =
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf unif (\<lambda>a'.
       return_spmf (shape (sk_of w) a' (eek_of w * r0 + r1) (sk_of w * r3 + r2) y))))))"

lemma shape_ring_identity:
  fixes E S A Ek Q C0 C1 Y R0 R1 R2 R3 T :: "'a :: comm_ring_1"
  assumes h1: "E + S * A = Ek" and h2: "Q * (C0 + C1 * S) = Q * Y"
  shows "R0 * E + R1 + R2 + Q * (C0 + T)
         = - (R0 * A + R3 + Q * C1) * S + (Ek * R0 + R1) + (S * R3 + R2) + Q * (Y + T)"
proof -
  have "(R0 * E + R1 + R2 + Q * (C0 + T))
        - (- (R0 * A + R3 + Q * C1) * S + (Ek * R0 + R1) + (S * R3 + R2) + Q * (Y + T))
        = R0 * (E + S * A - Ek) + (Q * (C0 + C1 * S) - Q * Y)"
    by (simp add: algebra_simps)
  also have "\<dots> = 0" using h1 h2 by simp
  finally show ?thesis by (simp only: right_minus_eq)
qed

lemma sender_out_shape:
  fixes \<theta> :: '\<theta>
  assumes r: "rel a st w" and t: "length t = N"
  defines "c1 \<equiv> snd (eval \<theta> st)"
  shows "(r0 * ek0_of st + r1 + r2 + q1 * (fst (eval \<theta> st) + emb t), r0 * a + r3 + q1 * c1)
         = shape (sk_of w) (r0 * a + r3 + q1 * c1) (eek_of w * r0 + r1) (sk_of w * r3 + r2)
             (map2 (+) (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)) t)"
proof -
  let ?s = "sk_of w" and ?c0 = "fst (eval \<theta> st)" and ?y = "map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)"
  have ly: "length ?y = N" using err_bound[OF r, of \<theta>] len_f by simp
  have e: "emb (map2 (+) ?y t) = emb ?y + emb t" by (rule emb_add[OF ly t])
  have fe: "r0 * ek0_of st + r1 + r2 + q1 * (?c0 + emb t)
            = - (r0 * a + r3 + q1 * c1) * ?s + (eek_of w * r0 + r1) + (?s * r3 + r2) + q1 * (emb ?y + emb t)"
    by (rule shape_ring_identity[OF rel_ek[OF r] eval_correct[OF r, of \<theta>, folded c1_def]])
  show ?thesis
    by (simp only: shape_def e fe)
qed

section \<open>Executions with the dummy adversary\<close>

text \<open>
  With the dummy adversary, the environment itself plays the receiver: \<open>Z1\<close> sees the
  common reference string and sends the statement and the witness to \<open>F\<^sub>Z\<^sub>K\<^sub>A\<^sub>o\<^sub>K\<close>; \<open>Z2\<close>
  receives the sender's ciphertext (or \<open>None\<close> if the sender aborts) and produces the
  environment's output.
\<close>

type_synonym ('a, 'b, 'c, 'zs, 'out) env = "('a \<Rightarrow> ('b \<times> 'c \<times> 'zs) spmf) \<times> ('zs \<Rightarrow> ('a \<times> 'a) option \<Rightarrow> 'out spmf)"

definition real_exec :: "'\<theta> \<Rightarrow> ('r, 'st, 'w, 'zs, 'out) env \<Rightarrow> 'out spmf" where
  "real_exec \<theta> Z = do {
     a \<leftarrow> unif;
     (st, w, zs) \<leftarrow> fst Z a;
     if rel a st w then bind_spmf (sender_out \<theta> a st) (\<lambda>ct. snd Z zs (Some ct))
     else snd Z zs None }"

definition ideal_pre :: "('r, 'st, 'w, 'zs, 'out) env \<Rightarrow> ('x \<times> ('r \<times> 'st \<times> 'w \<times> 'zs)) spmf" where
  "ideal_pre Z = do {
     a \<leftarrow> unif;
     (st, w, zs) \<leftarrow> fst Z a;
     return_spmf (x_of w, (a, st, w, zs)) }"

definition ideal_post :: "('r, 'st, 'w, 'zs, 'out) env \<Rightarrow> 'r \<times> 'st \<times> 'w \<times> 'zs \<Rightarrow> int list \<Rightarrow> 'out spmf" where
  "ideal_post Z = (\<lambda>(a, st, w, zs) y.
     if rel a st w then bind_spmf (sim_out w y) (\<lambda>ct. snd Z zs (Some ct)) else snd Z zs None)"

sublocale dm: dphe_model "\<lambda>_ _. True" "lap_M N \<tau> \<epsilon> f" "\<lambda>\<theta> (_ :: unit) Z. real_exec \<theta> Z"
  "\<lambda>(_ :: unit) Z. ideal_pre Z" "\<lambda>(_ :: unit) Z. ideal_post Z" .

text \<open>The hybrid: like the simulator, but with the real output \<open>f + e\<^sub>E\<^sub>v\<^sub>a\<^sub>l + round(t)\<close>.\<close>

definition hybrid_exec :: "'\<theta> \<Rightarrow> ('r, 'st, 'w, 'zs, 'out) env \<Rightarrow> 'out spmf" where
  "hybrid_exec \<theta> Z = do {
     (x, (a, st, w, zs)) \<leftarrow> ideal_pre Z;
     y \<leftarrow> lap_mech b (map2 (+) (f \<theta> x) (err \<theta> st w));
     ideal_post Z (a, st, w, zs) y }"

section \<open>Adaptive Hint-RLWE with bounded coefficients\<close>

text \<open>
  Definition 2 of the paper, in the adaptive form needed here: the adversary sees the
  uniform \<open>a\<close> first and then chooses the hint coefficients \<open>(c\<^sub>s, c\<^sub>e)\<close>, because the
  receiver chooses its secret key and key error after seeing the reference string.  The
  secret is \<open>r\<^sub>0 \<leftarrow> \<chi>\<^sub>0\<close>, the error \<open>r\<^sub>3 \<leftarrow> \<chi>\<^sub>3\<close>, the hints are \<open>c\<^sub>s r\<^sub>0 + r\<^sub>1\<close> and \<open>c\<^sub>e r\<^sub>3 + r\<^sub>2\<close>.
  The coefficients must satisfy the norm bound \<open>ok\<close> (Hint-RLWE is false for unbounded
  coefficients); the game replaces coefficients outside the bound by \<open>0\<close>.
\<close>

type_synonym ('a, '\<sigma>) hint_adversary = "('a \<Rightarrow> (('a \<times> 'a) \<times> '\<sigma>) spmf) \<times> ('\<sigma> \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool spmf)"

definition clamp :: "'r \<times> 'r \<Rightarrow> 'r \<times> 'r" where
  "clamp c = (if ok (fst c) (snd c) then c else (0, 0))"

text \<open>For coefficients outside the bound the adversary gets \<open>r\<^sub>1, r\<^sub>2\<close>, which do not depend on the
  secret; so the game only reveals hints with admissible coefficients.\<close>

lemma clamp_cases: "clamp c = c \<and> ok (fst c) (snd c) \<or> clamp c = (0, 0)"
  by (simp add: clamp_def)

definition hint_game :: "bool \<Rightarrow> ('r, '\<sigma>) hint_adversary \<Rightarrow> bool spmf" where
  "hint_game rl \<A> =
     bind_spmf unif (\<lambda>a. bind_spmf (fst \<A> a) (\<lambda>(c, \<sigma>).
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf unif (\<lambda>u.
       snd \<A> \<sigma> (if rl then r0 * a + r3 else u)
         (fst (clamp c) * r0 + r1) (snd (clamp c) * r3 + r2))))))))"

definition hint_adv :: "('r, '\<sigma>) hint_adversary \<Rightarrow> real" where
  "hint_adv \<A> = \<bar>spmf (hint_game True \<A>) True - spmf (hint_game False \<A>) True\<bar>"

text \<open>The reduction: it runs the environment, embeds the challenge in the second
  component of the ciphertext and computes the rest itself (it knows \<open>\<theta>\<close>).\<close>

definition red :: "'\<theta> \<Rightarrow> ('r, 'st, 'w, 'zs, 'out) env \<Rightarrow> ('out \<Rightarrow> bool spmf)
                   \<Rightarrow> ('r, 'r \<times> 'st \<times> 'w \<times> 'zs) hint_adversary" where
  "red \<theta> Z D =
    (\<lambda>a. map_spmf (\<lambda>(st, w, zs). ((eek_of w, sk_of w), (a, st, w, zs))) (fst Z a),
     \<lambda>(a, st, w, zs) v h1 h2.
       if rel a st w then
         bind_spmf (lap_noise b N) (\<lambda>t.
           bind_spmf (snd Z zs (Some (shape (sk_of w) (v + q1 * snd (eval \<theta> st)) h1 h2
                       (map2 (+) (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)) t)))) D)
       else bind_spmf (snd Z zs None) D)"

lemma red_fst: "fst (red \<theta> Z D) a = map_spmf (\<lambda>(st, w, zs). ((eek_of w, sk_of w), (a, st, w, zs))) (fst Z a)"
  by (simp add: red_def)

lemma red_snd: "snd (red \<theta> Z D) (a, st, w, zs) v h1 h2 =
       (if rel a st w then
         bind_spmf (lap_noise b N) (\<lambda>t.
           bind_spmf (snd Z zs (Some (shape (sk_of w) (v + q1 * snd (eval \<theta> st)) h1 h2
                       (map2 (+) (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)) t)))) D)
       else bind_spmf (snd Z zs None) D)"
  by (simp add: red_def)

text \<open>The game run on the reduction, for fixed reference string and receiver message.\<close>

definition body :: "bool \<Rightarrow> '\<theta> \<Rightarrow> ('r, 'st, 'w, 'zs, 'out) env \<Rightarrow> ('out \<Rightarrow> bool spmf)
                    \<Rightarrow> 'r \<Rightarrow> 'st \<Rightarrow> 'w \<Rightarrow> 'zs \<Rightarrow> bool spmf" where
  "body rl \<theta> Z D a st w zs =
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf unif (\<lambda>u.
       snd (red \<theta> Z D) (a, st, w, zs) (if rl then r0 * a + r3 else u)
         (fst (clamp (eek_of w, sk_of w)) * r0 + r1) (snd (clamp (eek_of w, sk_of w)) * r3 + r2))))))"

lemma game_expand:
  "hint_game rl (red \<theta> Z D) = bind_spmf unif (\<lambda>a. bind_spmf (fst Z a) (\<lambda>(st, w, zs). body rl \<theta> Z D a st w zs))"
  unfolding hint_game_def body_def red_fst
  by (simp add: map_spmf_conv_bind_spmf bind_spmf_assoc split_def)

section \<open>Real versus hybrid: the Hint-RLWE step\<close>

lemma lossless_sender_out [simp]: "lossless_spmf (sender_out \<theta> a st)"
  using lossless_chi by (simp add: sender_out_def split_def Let_def)

lemma lossless_sim_out [simp]: "lossless_spmf (sim_out w y)"
  using lossless_chi by (simp add: sim_out_def)

lemma body_not_rel:
  assumes "\<not> rel a st w"
  shows "body rl \<theta> Z D a st w zs = bind_spmf (snd Z zs None) D"
  using assms lossless_chi by (simp add: body_def red_snd bind_spmf_const lossless_weight_spmfD)

lemma body_rel:
  fixes D :: "'out \<Rightarrow> bool spmf"
  assumes r: "rel a st w"
  shows "body rl \<theta> Z D a st w zs =
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf unif (\<lambda>u. bind_spmf (lap_noise b N) (\<lambda>t.
       bind_spmf (snd Z zs (Some (shape (sk_of w) ((if rl then r0 * a + r3 else u) + q1 * snd (eval \<theta> st))
            (eek_of w * r0 + r1) (sk_of w * r3 + r2)
            (map2 (+) (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)) t)))) D))))))"
proof -
  have cl: "clamp (eek_of w, sk_of w) = (eek_of w, sk_of w)" using rel_ok[OF r] by (simp add: clamp_def)
  show ?thesis unfolding body_def cl red_snd using r by (simp only: fst_conv snd_conv if_True)
qed

lemma real_body:
  fixes D :: "'out \<Rightarrow> bool spmf"
  shows "bind_spmf (if rel a st w then bind_spmf (sender_out \<theta> a st) (\<lambda>ct. snd Z zs (Some ct))
                    else snd Z zs None) D = body True \<theta> Z D a st w zs"
proof (cases "rel a st w")
  case True
  have "body True \<theta> Z D a st w zs =
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
       bind_spmf (lap_noise b N) (\<lambda>t.
       bind_spmf (snd Z zs (Some (shape (sk_of w) (r0 * a + r3 + q1 * snd (eval \<theta> st))
            (eek_of w * r0 + r1) (sk_of w * r3 + r2)
            (map2 (+) (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)) t)))) D)))))"
    unfolding body_rel[OF True] by (simp add: bind_spmf_const lossless_weight_spmfD)
  also have "\<dots> = bind_spmf (sender_out \<theta> a st) (\<lambda>ct. bind_spmf (snd Z zs (Some ct)) D)"
    unfolding sender_out_def
    by (simp add: bind_spmf_assoc split_def Let_def sender_out_shape[OF True] length_set_lap_noise
        cong: bind_spmf_cong)
  finally show ?thesis using True by (simp add: bind_spmf_assoc)
next
  case False
  then show ?thesis by (simp add: body_not_rel)
qed

lemma real_eq_game: "accept (real_exec \<theta> Z) D = spmf (hint_game True (red \<theta> Z D)) True"
proof -
  have rb: "bind_spmf (case x of (st, w, zs) \<Rightarrow>
              if rel a st w then bind_spmf (sender_out \<theta> a st) (\<lambda>ct. snd Z zs (Some ct)) else snd Z zs None) D
            = (case x of (st, w, zs) \<Rightarrow> body True \<theta> Z D a st w zs)" for a x
    by (cases x) (simp only: prod.case real_body)
  have "bind_spmf (real_exec \<theta> Z) D = hint_game True (red \<theta> Z D)"
    unfolding real_exec_def game_expand bind_spmf_assoc rb ..
  then show ?thesis by (simp add: accept_def)
qed

lemma hybrid_body:
  fixes D :: "'out \<Rightarrow> bool spmf"
  shows "bind_spmf (bind_spmf (lap_mech b (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))) (ideal_post Z (a, st, w, zs))) D
         = body False \<theta> Z D a st w zs"
proof (cases "rel a st w")
  case True
  let ?y = "map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)"
  have len: "length ?y = N" using err_bound[OF True, of \<theta>] len_f by simp
  define G where "G r0 r1 r2 r3 u = bind_spmf (lap_noise b N) (\<lambda>t.
       bind_spmf (snd Z zs (Some (shape (sk_of w) u (eek_of w * r0 + r1) (sk_of w * r3 + r2)
            (map2 (+) ?y t)))) D)" for r0 r1 r2 r3 u
  have sh: "bind_spmf unif (\<lambda>u. G r0 r1 r2 r3 (u + q1 * snd (eval \<theta> st))) = bind_spmf unif (G r0 r1 r2 r3)"
    for r0 r1 r2 r3
    by (rule bind_unif_shift)
  have "body False \<theta> Z D a st w zs =
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf unif (\<lambda>u. G r0 r1 r2 r3 (u + q1 * snd (eval \<theta> st)))))))"
    unfolding body_rel[OF True] G_def by (simp only: if_False)
  also have "\<dots> = bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf unif (G r0 r1 r2 r3)))))"
    by (simp only: sh)
  also have "\<dots> = bind_spmf (lap_noise b N) (\<lambda>t.
     bind_spmf chi0 (\<lambda>r0. bind_spmf chi1 (\<lambda>r1. bind_spmf chi2 (\<lambda>r2. bind_spmf chi3 (\<lambda>r3.
     bind_spmf unif (\<lambda>u.
       bind_spmf (snd Z zs (Some (shape (sk_of w) u (eek_of w * r0 + r1) (sk_of w * r3 + r2)
            (map2 (+) ?y t)))) D))))))"
    unfolding G_def by (simp only: bind_commute_spmf[of "lap_noise b N"])
  also have "\<dots> = bind_spmf (bind_spmf (lap_mech b ?y) (ideal_post Z (a, st, w, zs))) D"
    using True len
    by (simp add: lap_mech_conv_lap_noise ideal_post_def sim_out_def bind_spmf_assoc bind_map_spmf o_def)
  finally show ?thesis by simp
next
  case False
  have "ideal_post Z (a, st, w, zs) y = snd Z zs None" for y using False by (simp add: ideal_post_def)
  then show ?thesis
    using False by (simp add: body_not_rel bind_spmf_const lossless_weight_spmfD)
qed

lemma hybrid_eq_game: "accept (hybrid_exec \<theta> Z) D = spmf (hint_game False (red \<theta> Z D)) True"
proof -
  have hb: "bind_spmf (case x of (st, w, zs) \<Rightarrow>
              bind_spmf (lap_mech b (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))) (ideal_post Z (a, st, w, zs))) D
            = (case x of (st, w, zs) \<Rightarrow> body False \<theta> Z D a st w zs)" for a x
    by (cases x) (simp only: prod.case hybrid_body)
  have hy: "hybrid_exec \<theta> Z = bind_spmf unif (\<lambda>a. bind_spmf (fst Z a) (\<lambda>(st, w, zs).
              bind_spmf (lap_mech b (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))) (ideal_post Z (a, st, w, zs))))"
    unfolding hybrid_exec_def ideal_pre_def by (simp add: bind_spmf_assoc split_def)
  have "bind_spmf (hybrid_exec \<theta> Z) D = hint_game False (red \<theta> Z D)"
    unfolding hy game_expand bind_spmf_assoc hb ..
  then show ?thesis by (simp add: accept_def)
qed

lemma real_hybrid:
  shows "cdp_close 0 (\<lambda>D. hint_adv (red \<theta> Z D)) (real_exec \<theta> Z) (hybrid_exec \<theta> Z)"
    and "cdp_close 0 (\<lambda>D. hint_adv (red \<theta> Z D)) (hybrid_exec \<theta> Z) (real_exec \<theta> Z)"
  unfolding cdp_close_def hint_adv_def real_eq_game hybrid_eq_game by auto

section \<open>Hybrid versus ideal: the Laplace mechanism\<close>

lemma hybrid_ideal_dp:
  shows "dp_close \<epsilon> 0 (hybrid_exec \<theta> Z) (dm.ideal_exec \<theta> () Z)"
    and "dp_close \<epsilon> 0 (dm.ideal_exec \<theta> () Z) (hybrid_exec \<theta> Z)"
proof -
  have per: "dp_close \<epsilon> 0 (lap_mech b (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w))) (lap_mech b (f \<theta> (x_of w)))
           \<and> dp_close \<epsilon> 0 (lap_mech b (f \<theta> (x_of w))) (lap_mech b (map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)))"
    if r: "rel a st w" for a st w
  proof -
    let ?u = "map2 (+) (f \<theta> (x_of w)) (err \<theta> st w)" and ?v = "f \<theta> (x_of w)"
    have le: "length (err \<theta> st w) = N" "linf (err \<theta> st w) \<le> \<tau>" using err_bound[OF r] by simp_all
    have lu: "length ?u = N" "length ?v = N" using le len_f by simp_all
    have l1: "l1_dist ?u ?v \<le> real N * \<tau>" "l1_dist ?v ?u \<le> real N * \<tau>"
    proof -
      have d: "\<bar>real_of_int (?u ! i - ?v ! i)\<bar> \<le> \<tau>" "\<bar>real_of_int (?v ! i - ?u ! i)\<bar> \<le> \<tau>" if "i < N" for i
      proof -
        have "err \<theta> st w ! i \<in> set (err \<theta> st w)" using that le(1) by simp
        then have "\<bar>real_of_int (err \<theta> st w ! i)\<bar> \<le> \<tau>" using abs_le_linf le(2) by (meson order_trans)
        then show "\<bar>real_of_int (?u ! i - ?v ! i)\<bar> \<le> \<tau>" "\<bar>real_of_int (?v ! i - ?u ! i)\<bar> \<le> \<tau>"
          using that le(1) len_f by simp_all
      qed
      show "l1_dist ?u ?v \<le> real N * \<tau>" using l1_dist_le_linf[of ?u ?v \<tau>] lu d(1) by simp
      show "l1_dist ?v ?u \<le> real N * \<tau>" using l1_dist_le_linf[of ?v ?u \<tau>] lu d(2) by simp
    qed
    have eb: "real N * \<tau> / b = \<epsilon>" using N \<tau> \<epsilon> by (simp add: b_def field_simps)
    have "l1_dist ?u ?v / b \<le> \<epsilon>" "l1_dist ?v ?u / b \<le> \<epsilon>"
      using l1 b_pos eb by (simp_all add: divide_right_mono[of _ _ b, THEN order_trans])
    then show ?thesis
      using lap_mech_dp[OF b_pos, of ?u ?v] lap_mech_dp[OF b_pos, of ?v ?u] lu
      by (auto elim: dp_close_mono)
  qed
  have shape_eq: "hybrid_exec \<theta> Z = bind_spmf (ideal_pre Z) (\<lambda>(x, (a, st, w, zs)).
           bind_spmf (lap_mech b (map2 (+) (f \<theta> x) (err \<theta> st w))) (ideal_post Z (a, st, w, zs)))"
    by (simp add: hybrid_exec_def)
  have ideal_eq: "dm.ideal_exec \<theta> () Z = bind_spmf (ideal_pre Z) (\<lambda>(x, (a, st, w, zs)).
           bind_spmf (lap_mech b (f \<theta> x)) (ideal_post Z (a, st, w, zs)))"
    by (simp add: dm.ideal_exec_def lap_M_def b_def split_def)
  have xw: "x = x_of w" if "(x, (a, st, w, zs)) \<in> set_spmf (ideal_pre Z)" for x a st w zs
    using that by (auto simp: ideal_pre_def)
  have post_rel: "ideal_post Z (a, st, w, zs) = (\<lambda>_. snd Z zs None)" if "\<not> rel a st w" for a st w zs
    using that by (simp add: ideal_post_def)
  have cont: "dp_close \<epsilon> 0 (bind_spmf p (ideal_post Z (a, st, w, zs))) (bind_spmf q (ideal_post Z (a, st, w, zs)))"
    if "rel a st w \<Longrightarrow> dp_close \<epsilon> 0 p q" "lossless_spmf p" "lossless_spmf q" for p q a st w zs
  proof (cases "rel a st w")
    case True then show ?thesis using that dp_close_bind by blast
  next
    case False
    then show ?thesis
      using that by (simp add: post_rel bind_spmf_const lossless_weight_spmfD dp_close_refl \<epsilon> less_imp_le)
  qed
  show "dp_close \<epsilon> 0 (hybrid_exec \<theta> Z) (dm.ideal_exec \<theta> () Z)"
    unfolding shape_eq ideal_eq
    by (rule dp_close_bind_cont) (auto dest: xw intro!: cont simp: per)
  show "dp_close \<epsilon> 0 (dm.ideal_exec \<theta> () Z) (hybrid_exec \<theta> Z)"
    unfolding shape_eq ideal_eq
    by (rule dp_close_bind_cont) (auto dest: xw intro!: cont simp: per)
qed

section \<open>Sender's privacy of the repaired protocol\<close>

theorem sender_privacy_dummy:
  shows "cdp_close \<epsilon> (\<lambda>D. hint_adv (red \<theta> Z D)) (real_exec \<theta> Z) (dm.ideal_exec \<theta> () Z)"
    and "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> Z D)) (dm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
proof -
  have h1: "cdp_close \<epsilon> (\<lambda>_. 0) (hybrid_exec \<theta> Z) (dm.ideal_exec \<theta> () Z)"
    and h2: "cdp_close \<epsilon> (\<lambda>_. 0) (dm.ideal_exec \<theta> () Z) (hybrid_exec \<theta> Z)"
    using hybrid_ideal_dp by (simp_all add: cdp_close_const_iff)
  show "cdp_close \<epsilon> (\<lambda>D. hint_adv (red \<theta> Z D)) (real_exec \<theta> Z) (dm.ideal_exec \<theta> () Z)"
    using cdp_close_trans[OF real_hybrid(1) h1] by simp
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> Z D)) (dm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
    using cdp_close_trans[OF h2 real_hybrid(2)] by simp
qed

text \<open>In the form of Definition 11 (for the dummy adversary; Theorem 6 of the paper
  extends this to all adversaries).\<close>

lemma repaired_close:
  shows "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> Z D)) (real_exec \<theta> Z) (dm.ideal_exec \<theta> () Z)"
    and "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> Z D)) (dm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
proof -
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> Z D)) (real_exec \<theta> Z) (dm.ideal_exec \<theta> () Z)"
    by (rule cdp_close_mono[OF sender_privacy_dummy(1)])
       (simp_all add: hint_adv_def mult_le_cancel_right1 less_imp_le[OF \<epsilon>])
  show "cdp_close \<epsilon> (\<lambda>D. exp \<epsilon> * hint_adv (red \<theta> Z D)) (dm.ideal_exec \<theta> () Z) (real_exec \<theta> Z)"
    by (rule sender_privacy_dummy(2))
qed

corollary sender_private_repaired:
  "dm.sender_private \<epsilon> (\<lambda>_ Z \<theta> D. exp \<epsilon> * hint_adv (red \<theta> Z D))"
  unfolding dm.sender_private_def
  by (intro allI exI[where x = "()"] conjI repaired_close)

end

end
