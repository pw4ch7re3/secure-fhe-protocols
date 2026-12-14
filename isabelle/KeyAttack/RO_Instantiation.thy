(*  Title:      RO_Instantiation.thy
    S6: the public element a (= ek1) taken from a random oracle.

    A single-instance game: a uniform, the adversary's first stage outputs a query and a
    state, the challenger answers depending on the hidden bit, the second stage guesses.
    (Adaptive Hint-RLWE and the repaired sender-privacy game have this shape.)

    1. The receiver chooses which oracle output to use (a = H(seed)): the table T of
       candidates is uniform and the adversary picks an index.  Guessing the index gives
       advantage_q = (number of candidates) * advantage_1 for an explicit reduction.
    2. The sender chooses the oracle input (a = H(n), n the sender's uniform nonce, sent
       before the receiver's message): the game equals the single-instance game for an
       explicit reduction, even if the adversary knows the whole table in advance.
*)

theory RO_Instantiation
  imports FHE_Base.Prob_Distance
begin

section \<open>Re-programming one entry of a uniform table\<close>

lemma map_upd_unif:
  fixes j :: "'i :: finite"
  shows "map_spmf (\<lambda>(a, T). T(j := a))
           (pair_spmf (spmf_of_set (UNIV :: 'a :: finite set)) (spmf_of_set (UNIV :: ('i \<Rightarrow> 'a) set)))
         = spmf_of_set UNIV"
proof -
  let ?phi = "\<lambda>(a :: 'a, T :: 'i \<Rightarrow> 'a). (T j, T(j := a))"
  let ?P = "pair_spmf (spmf_of_set (UNIV :: 'a set)) (spmf_of_set (UNIV :: ('i \<Rightarrow> 'a) set))"
  have inv: "?phi (?phi x) = x" for x by (cases x) simp
  have inj: "inj ?phi" by (rule inj_on_inverseI[where g = ?phi]) (rule inv)
  have surj: "surj ?phi" by (rule surjI[where f = ?phi]) (rule inv)
  have P: "?P = spmf_of_set UNIV" by (simp add: pair_spmf_of_set)
  have "map_spmf ?phi ?P = spmf_of_set (?phi ` UNIV)"
    unfolding P by (rule map_spmf_of_set_inj_on[OF inj])
  then have phi: "map_spmf ?phi ?P = ?P" unfolding surj P .
  have "map_spmf (\<lambda>(a, T). T(j := a)) ?P = map_spmf snd (map_spmf ?phi ?P)"
    by (simp add: spmf.map_comp o_def split_def)
  also have "\<dots> = map_spmf snd ?P" unfolding phi ..
  also have "\<dots> = spmf_of_set UNIV" by (simp add: map_snd_pair_spmf)
  finally show ?thesis .
qed

lemma bind_upd_unif:
  fixes j :: "'i :: finite" and K :: "('i \<Rightarrow> 'a :: finite) \<Rightarrow> 'b spmf"
  shows "bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (spmf_of_set UNIV) (\<lambda>T. K (T(j := a))))
         = bind_spmf (spmf_of_set UNIV) K"
proof -
  have "bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (spmf_of_set UNIV) (\<lambda>T. K (T(j := a))))
        = bind_spmf (pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV)) (\<lambda>(a, T). K (T(j := a)))"
    by (simp add: pair_spmf_alt_def)
  also have "\<dots> = bind_spmf (map_spmf (\<lambda>(a, T). T(j := a))
                       (pair_spmf (spmf_of_set UNIV) (spmf_of_set UNIV))) K"
    by (simp add: bind_map_spmf o_def split_def)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) K" by (simp only: map_upd_unif)
  finally show ?thesis .
qed

lemma spmf_bind_scale:
  assumes "\<And>x. spmf (f x) y = spmf (g x) y / c"
  shows "spmf (bind_spmf p f) y = spmf (bind_spmf p g) y / c"
  by (simp add: spmf_bind assms)

section \<open>The games\<close>

locale ro_inst =
  fixes Ch :: "bool \<Rightarrow> 'a :: finite \<Rightarrow> 'q \<Rightarrow> 'x spmf"
begin

definition G1 :: "bool \<Rightarrow> ('a \<Rightarrow> ('q \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "G1 b A1 A2 = bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (A1 a) (\<lambda>(qr, st).
                  bind_spmf (Ch b a qr) (A2 st)))"

definition adv1 :: "('a \<Rightarrow> ('q \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "adv1 A1 A2 = \<bar>spmf (G1 True A1 A2) True - spmf (G1 False A1 A2) True\<bar>"

subsection \<open>Receiver-chosen oracle input\<close>

definition Gq :: "bool \<Rightarrow> (('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> 'q \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf)
                  \<Rightarrow> bool spmf" where
  "Gq b A1 A2 = bind_spmf (spmf_of_set UNIV) (\<lambda>T. bind_spmf (A1 T) (\<lambda>(i, qr, st).
                  bind_spmf (Ch b (T i) qr) (A2 st)))"

definition advq :: "(('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> 'q \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> real" where
  "advq A1 A2 = \<bar>spmf (Gq True A1 A2) True - spmf (Gq False A1 A2) True\<bar>"

text \<open>The reduction guesses the index, programs its challenge there and outputs \<open>False\<close>
  on a wrong guess.\<close>

definition B1 :: "(('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> 'q \<times> 'st) spmf) \<Rightarrow> 'a \<Rightarrow> ('q \<times> bool \<times> 'st) spmf" where
  "B1 A1 a = bind_spmf (spmf_of_set UNIV) (\<lambda>j. bind_spmf (spmf_of_set UNIV) (\<lambda>T.
               bind_spmf (A1 (T(j := a))) (\<lambda>(i, qr, st). return_spmf (qr, i = j, st))))"

definition B2 :: "('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> bool \<times> 'st \<Rightarrow> 'x \<Rightarrow> bool spmf" where
  "B2 A2 = (\<lambda>(ok, st) x. if ok then A2 st x else return_spmf False)"

definition K :: "bool \<Rightarrow> (('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> 'q \<times> 'st) spmf) \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf)
                 \<Rightarrow> 'i \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> bool spmf" where
  "K b A1 A2 j T = bind_spmf (A1 T) (\<lambda>(i, qr, st). bind_spmf (Ch b (T j) qr)
                     (\<lambda>x. if i = j then A2 st x else return_spmf False))"

lemma G1_B:
  fixes A1 :: "('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> 'q \<times> 'st) spmf"
  shows "G1 b (B1 A1) (B2 A2)
         = bind_spmf (spmf_of_set UNIV) (\<lambda>T. bind_spmf (spmf_of_set UNIV) (\<lambda>j. K b A1 A2 j T))"
proof -
  have "G1 b (B1 A1) (B2 A2)
        = bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (spmf_of_set UNIV) (\<lambda>j.
            bind_spmf (spmf_of_set UNIV) (\<lambda>T. K b A1 A2 j (T(j := a)))))"
    by (simp add: G1_def B1_def B2_def K_def split_def cong: if_cong)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>j. bind_spmf (spmf_of_set UNIV) (\<lambda>a.
            bind_spmf (spmf_of_set UNIV) (\<lambda>T. K b A1 A2 j (T(j := a)))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>j. bind_spmf (spmf_of_set UNIV) (K b A1 A2 j))"
    by (simp only: bind_upd_unif)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>T. bind_spmf (spmf_of_set UNIV) (\<lambda>j. K b A1 A2 j T))"
    by (rule bind_commute_spmf)
  finally show ?thesis .
qed

lemma guess_inner:
  fixes i :: "'i :: finite"
  shows "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>j. bind_spmf (Ch b (T j) qr)
                 (\<lambda>x. if i = j then A2 st x else return_spmf False))) True
         = spmf (bind_spmf (Ch b (T i) qr) (A2 st)) True / real CARD('i)"
proof -
  let ?F = "\<lambda>j. bind_spmf (Ch b (T j) qr) (\<lambda>x. if i = j then A2 st x else return_spmf False)"
  have F: "spmf (?F j) True = (if j = i then spmf (bind_spmf (Ch b (T i) qr) (A2 st)) True else 0)" for j
  proof (cases "j = i")
    case True
    then show ?thesis by simp
  next
    case False
    then have "?F j = bind_spmf (Ch b (T j) qr) (\<lambda>x. return_spmf False)" by simp
    then have "spmf (?F j) True = 0" by (simp add: spmf_bind)
    then show ?thesis using False by simp
  qed
  have "spmf (bind_spmf (spmf_of_set UNIV) ?F) True = (\<Sum>j\<in>UNIV. spmf (?F j) True) / real CARD('i)"
    by (simp add: spmf_bind integral_spmf_of_set)
  also have "(\<Sum>j\<in>UNIV. spmf (?F j) True) = spmf (bind_spmf (Ch b (T i) qr) (A2 st)) True"
    unfolding F by (simp add: sum.delta)
  finally show ?thesis .
qed

theorem guess_index:
  fixes A1 :: "('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> 'q \<times> 'st) spmf"
  shows "spmf (G1 b (B1 A1) (B2 A2)) True = spmf (Gq b A1 A2) True / real CARD('i)"
  unfolding G1_B Gq_def
proof (rule spmf_bind_scale)
  fix T :: "'i \<Rightarrow> 'a"
  have "bind_spmf (spmf_of_set UNIV) (\<lambda>j. K b A1 A2 j T)
        = bind_spmf (A1 T) (\<lambda>r. bind_spmf (spmf_of_set UNIV) (\<lambda>j. case r of (i, qr, st) \<Rightarrow>
            bind_spmf (Ch b (T j) qr) (\<lambda>x. if i = j then A2 st x else return_spmf False)))"
    unfolding K_def by (rule bind_commute_spmf)
  moreover have "spmf (bind_spmf (A1 T) (\<lambda>r. bind_spmf (spmf_of_set UNIV) (\<lambda>j. case r of (i, qr, st) \<Rightarrow>
            bind_spmf (Ch b (T j) qr) (\<lambda>x. if i = j then A2 st x else return_spmf False)))) True
        = spmf (bind_spmf (A1 T) (\<lambda>(i, qr, st). bind_spmf (Ch b (T i) qr) (A2 st))) True / real CARD('i)"
  proof (rule spmf_bind_scale)
    fix r :: "'i \<times> 'q \<times> 'st"
    obtain i qr st where r: "r = (i, qr, st)" by (cases r)
    show "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>j. case r of (i, qr, st) \<Rightarrow>
            bind_spmf (Ch b (T j) qr) (\<lambda>x. if i = j then A2 st x else return_spmf False))) True
          = spmf (case r of (i, qr, st) \<Rightarrow> bind_spmf (Ch b (T i) qr) (A2 st)) True / real CARD('i)"
      unfolding r by (simp add: guess_inner)
  qed
  ultimately show "spmf (bind_spmf (spmf_of_set UNIV) (\<lambda>j. K b A1 A2 j T)) True
        = spmf (bind_spmf (A1 T) (\<lambda>(i, qr, st). bind_spmf (Ch b (T i) qr) (A2 st))) True / real CARD('i)"
    by simp
qed

corollary guess_index_adv:
  fixes A1 :: "('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> 'q \<times> 'st) spmf"
  shows "advq A1 A2 = real CARD('i) * adv1 (B1 A1) (B2 A2)"
proof -
  have n: "0 < real CARD('i)" by simp
  have "adv1 (B1 A1) (B2 A2)
        = \<bar>(spmf (Gq True A1 A2) True - spmf (Gq False A1 A2) True) / real CARD('i)\<bar>"
    unfolding adv1_def guess_index by (simp add: diff_divide_distrib)
  also have "\<dots> = advq A1 A2 / real CARD('i)"
    unfolding advq_def by (simp add: abs_divide)
  finally show ?thesis using n by simp
qed

subsection \<open>Sender-chosen oracle input\<close>

text \<open>The adversary sees the whole table (\<open>A0\<close>), then the sender's uniform nonce \<open>n\<close>;
  the public element is \<open>T n\<close>.\<close>

definition Gn :: "bool \<Rightarrow> (('n :: finite \<Rightarrow> 'a) \<Rightarrow> 's0 spmf) \<Rightarrow> ('s0 \<Rightarrow> 'n \<Rightarrow> ('q \<times> 'st) spmf)
                  \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> bool spmf" where
  "Gn b A0 A1 A2 = bind_spmf (spmf_of_set UNIV) (\<lambda>T. bind_spmf (A0 T) (\<lambda>s0.
                     bind_spmf (spmf_of_set UNIV) (\<lambda>n. bind_spmf (A1 s0 n) (\<lambda>(qr, st).
                       bind_spmf (Ch b (T n) qr) (A2 st)))))"

definition C1 :: "(('n :: finite \<Rightarrow> 'a) \<Rightarrow> 's0 spmf) \<Rightarrow> ('s0 \<Rightarrow> 'n \<Rightarrow> ('q \<times> 'st) spmf) \<Rightarrow> 'a \<Rightarrow> ('q \<times> 'st) spmf" where
  "C1 A0 A1 a = bind_spmf (spmf_of_set UNIV) (\<lambda>n. bind_spmf (spmf_of_set UNIV) (\<lambda>T.
                  bind_spmf (A0 (T(n := a))) (\<lambda>s0. A1 s0 n)))"

definition Kn :: "bool \<Rightarrow> (('n :: finite \<Rightarrow> 'a) \<Rightarrow> 's0 spmf) \<Rightarrow> ('s0 \<Rightarrow> 'n \<Rightarrow> ('q \<times> 'st) spmf)
                  \<Rightarrow> ('st \<Rightarrow> 'x \<Rightarrow> bool spmf) \<Rightarrow> 'n \<Rightarrow> ('n \<Rightarrow> 'a) \<Rightarrow> bool spmf" where
  "Kn b A0 A1 A2 n T = bind_spmf (A0 T) (\<lambda>s0. bind_spmf (A1 s0 n) (\<lambda>(qr, st).
                         bind_spmf (Ch b (T n) qr) (A2 st)))"

theorem sender_nonce_lossless:
  fixes A0 :: "('n :: finite \<Rightarrow> 'a) \<Rightarrow> 's0 spmf" and A1 :: "'s0 \<Rightarrow> 'n \<Rightarrow> ('q \<times> 'st) spmf"
  shows "G1 b (C1 A0 A1) A2 = Gn b A0 A1 A2"
proof -
  have "G1 b (C1 A0 A1) A2
        = bind_spmf (spmf_of_set UNIV) (\<lambda>a. bind_spmf (spmf_of_set UNIV) (\<lambda>n.
            bind_spmf (spmf_of_set UNIV) (\<lambda>T. Kn b A0 A1 A2 n (T(n := a)))))"
    by (simp add: G1_def C1_def Kn_def)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>n. bind_spmf (spmf_of_set UNIV) (\<lambda>a.
            bind_spmf (spmf_of_set UNIV) (\<lambda>T. Kn b A0 A1 A2 n (T(n := a)))))"
    by (rule bind_commute_spmf)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>n. bind_spmf (spmf_of_set UNIV) (Kn b A0 A1 A2 n))"
    by (simp only: bind_upd_unif)
  also have "\<dots> = bind_spmf (spmf_of_set UNIV) (\<lambda>T. bind_spmf (spmf_of_set UNIV) (\<lambda>n. Kn b A0 A1 A2 n T))"
    by (rule bind_commute_spmf)
  also have "\<dots> = Gn b A0 A1 A2"
    unfolding Gn_def Kn_def by (rule bind_spmf_cong[OF refl]) (rule bind_commute_spmf)
  finally show ?thesis .
qed

corollary sender_nonce_adv:
  fixes A0 :: "('n :: finite \<Rightarrow> 'a) \<Rightarrow> 's0 spmf" and A1 :: "'s0 \<Rightarrow> 'n \<Rightarrow> ('q \<times> 'st) spmf"
  shows "\<bar>spmf (Gn True A0 A1 A2) True - spmf (Gn False A0 A1 A2) True\<bar> = adv1 (C1 A0 A1) A2"
  unfolding adv1_def sender_nonce_lossless ..

end

end
