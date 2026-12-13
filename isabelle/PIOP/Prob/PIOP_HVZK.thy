theory PIOP_HVZK
  imports PIOP_Sound "FHE_PIOP_Alg.PIOP_Encoding" "FHE_PIOP_Alg.PIOP_Circuit"
begin

section \<open>Honest-verifier zero knowledge of \<open>\<Pi>\<^sub>A\<^sub>C\<close> (Thm 14) and \<open>\<Pi>\<^sub>I\<^sub>P\<close> (Thm 3)\<close>

text \<open>Perfect HVZK: for every challenge the honest verifier can draw, the verifier's view
  (its challenges, the prover's scalar messages and all oracle answers) has exactly the
  same distribution as a simulator's output that does not see the witness.\<close>

subsection \<open>Uniform polynomials of bounded degree\<close>

definition polys_lt :: "nat \<Rightarrow> 'a::zero poly set" where
  "polys_lt n = {p. \<forall>i\<ge>n. coeff p i = 0}"

lemma in_polys_lt: "p \<in> polys_lt n \<longleftrightarrow> p = 0 \<or> degree p < n"
proof
  assume p: "p \<in> polys_lt n"
  show "p = 0 \<or> degree p < n"
  proof (cases "p = 0")
    case False
    then have cz: "coeff p (degree p) \<noteq> 0" by simp
    have "degree p < n"
    proof (rule ccontr)
      assume "\<not> degree p < n"
      then have "coeff p (degree p) = 0" using p by (simp add: polys_lt_def)
      then show False using cz by simp
    qed
    then show ?thesis by simp
  qed simp
qed (auto simp: polys_lt_def coeff_eq_0)

lemma polys_lt_0: "polys_lt 0 = {0}"
  by (auto simp: polys_lt_def poly_eq_iff)

lemma polys_lt_Suc: "polys_lt (Suc n) = (\<lambda>(x, p). pCons x p) ` (UNIV \<times> polys_lt n)"
proof (intro equalityI subsetI)
  fix p :: "'a poly" assume p: "p \<in> polys_lt (Suc n)"
  obtain x q where pq: "p = pCons x q" by (cases p)
  have "q \<in> polys_lt n" using p by (auto simp: polys_lt_def pq)
  then show "p \<in> (\<lambda>(x, p). pCons x p) ` (UNIV \<times> polys_lt n)" using pq by auto
next
  fix p :: "'a poly" assume "p \<in> (\<lambda>(x, p). pCons x p) ` (UNIV \<times> polys_lt n)"
  then show "p \<in> polys_lt (Suc n)" by (auto simp: polys_lt_def coeff_pCons split: nat.split)
qed

lemma finite_polys_lt: "finite (polys_lt n :: 'a::{finite,zero} poly set)"
  by (induction n) (simp_all add: polys_lt_0 polys_lt_Suc)

lemma polys_lt_ne: "polys_lt n \<noteq> {}"
  by (auto simp: polys_lt_def intro: exI[of _ 0])

definition upoly :: "nat \<Rightarrow> 'a::{finite,zero} poly pmf" where
  "upoly n = pmf_of_set (polys_lt n)"

abbreviation U :: "'a::finite pmf" where "U \<equiv> pmf_of_set UNIV"

lemma pair_pmf_of_set:
  assumes "finite A" "A \<noteq> {}" "finite B" "B \<noteq> {}"
  shows "pair_pmf (pmf_of_set A) (pmf_of_set B) = pmf_of_set (A \<times> B)"
proof (rule pmf_eqI)
  fix x :: "'a \<times> 'b"
  obtain a b where x: "x = (a, b)" by (cases x)
  show "pmf (pair_pmf (pmf_of_set A) (pmf_of_set B)) x = pmf (pmf_of_set (A \<times> B)) x"
    using assms by (simp add: x pmf_pair card_cartesian_product indicator_def)
qed

lemma upoly_Suc:
  "upoly (Suc n) = map_pmf (\<lambda>(x, p). pCons x p) (pair_pmf U (upoly n :: 'a::{finite,zero} poly pmf))"
proof -
  have "map_pmf (\<lambda>(x, p). pCons x p) (pmf_of_set (UNIV \<times> polys_lt n))
          = pmf_of_set ((\<lambda>(x, p). pCons x p) ` (UNIV \<times> (polys_lt n :: 'a poly set)))"
    by (rule map_pmf_of_set_inj) (auto intro: inj_onI simp: finite_polys_lt polys_lt_ne)
  then show ?thesis
    by (simp add: upoly_def polys_lt_Suc pair_pmf_of_set finite_polys_lt polys_lt_ne)
qed

lemma shift_U: "map_pmf (\<lambda>x. x + c) U = (U :: 'a::{finite,ab_group_add} pmf)"
proof -
  have "map_pmf (\<lambda>x. x + c) U = pmf_of_set ((\<lambda>x. x + c) ` (UNIV :: 'a set))"
    by (rule map_pmf_of_set_inj) (auto intro: inj_onI)
  also have "(\<lambda>x. x + c) ` (UNIV :: 'a set) = UNIV"
    by (auto simp: image_iff intro: exI[of _ "_ - c"])
  finally show ?thesis .
qed

lemma affine_U:
  assumes "a \<noteq> 0" shows "map_pmf (\<lambda>x. a * x + c) U = (U :: 'a::{finite,field} pmf)"
proof -
  have "map_pmf (\<lambda>x. a * x + c) U = pmf_of_set ((\<lambda>x. a * x + c) ` (UNIV :: 'a set))"
    by (rule map_pmf_of_set_inj) (use assms in \<open>auto intro: inj_onI\<close>)
  also have "(\<lambda>x. a * x + c) ` (UNIV :: 'a set) = UNIV"
  proof (intro equalityI subsetI)
    fix y :: 'a
    have "y = a * ((y - c) / a) + c" using assms by (simp add: field_simps)
    then show "y \<in> (\<lambda>x. a * x + c) ` UNIV" by blast
  qed auto
  finally show ?thesis .
qed

lemma map_pair_fst_indep:
  "map_pmf f (pair_pmf A B) = bind_pmf B (\<lambda>y. map_pmf (\<lambda>x. f (x, y)) A)"
  unfolding pair_pmf_def map_bind_pmf
  by (subst bind_commute_pmf) (simp add: map_pmf_def bind_return_pmf)

lemma eval_upoly:
  assumes "0 < n"
  shows "map_pmf (\<lambda>p. poly p \<alpha>) (upoly n) = (U :: 'a::{finite,field} pmf)"
proof -
  obtain m where n: "n = Suc m" using assms by (cases n) auto
  have "map_pmf (\<lambda>p. poly p \<alpha>) (upoly n)
          = map_pmf (\<lambda>(x, p). x + \<alpha> * poly p \<alpha>) (pair_pmf U (upoly m))"
    by (simp add: n upoly_Suc pmf.map_comp case_prod_unfold comp_def)
  also have "\<dots> = bind_pmf (upoly m) (\<lambda>p. map_pmf (\<lambda>x. x + \<alpha> * poly p \<alpha>) U)"
    by (simp add: map_pair_fst_indep)
  also have "\<dots> = U" by (simp add: shift_U)
  finally show ?thesis .
qed

lemma shift_upoly:
  assumes "e \<in> polys_lt n"
  shows "map_pmf (\<lambda>p. p + e) (upoly n) = (upoly n :: 'a::{finite,ab_group_add} poly pmf)"
proof -
  have "map_pmf (\<lambda>p. p + e) (upoly n) = pmf_of_set ((\<lambda>p. p + e) ` polys_lt n)"
    unfolding upoly_def by (rule map_pmf_of_set_inj) (auto intro: inj_onI simp: finite_polys_lt polys_lt_ne)
  also have "(\<lambda>p. p + e) ` polys_lt n = polys_lt n"
  proof (intro equalityI subsetI)
    fix p :: "'a poly" assume "p \<in> (\<lambda>p. p + e) ` polys_lt n"
    then show "p \<in> polys_lt n" using assms by (auto simp: polys_lt_def)
  next
    fix p :: "'a poly" assume "p \<in> polys_lt n"
    then have "p - e \<in> polys_lt n" using assms by (auto simp: polys_lt_def)
    then show "p \<in> (\<lambda>p. p + e) ` polys_lt n" by (auto simp: image_iff intro: bexI[of _ "p - e"])
  qed
  finally show ?thesis by (simp add: upoly_def)
qed

lemma map_rep_idx:
  assumes "\<And>i. map_pmf (F i) P = Q"
  shows "map_pmf (\<lambda>xs. map (\<lambda>i. F (j + i) (xs ! i)) [0..<n]) (replicate_pmf n P) = replicate_pmf n Q"
proof (induction n arbitrary: j)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have m: "map (\<lambda>i. F (j + i) ((x # xs) ! i)) [0..<Suc n]
             = F j x # map (\<lambda>i. F (Suc j + i) (xs ! i)) [0..<n]" for x xs
    by (simp add: map_upt_Suc del: upt_Suc)
  have "map_pmf (\<lambda>xs. map (\<lambda>i. F (j + i) (xs ! i)) [0..<Suc n]) (replicate_pmf (Suc n) P)
          = bind_pmf P (\<lambda>x. bind_pmf (replicate_pmf n P) (\<lambda>xs.
              return_pmf (F j x # map (\<lambda>i. F (Suc j + i) (xs ! i)) [0..<n])))"
    by (simp add: map_bind_pmf m del: upt_Suc)
  also have "\<dots> = bind_pmf (map_pmf (F j) P) (\<lambda>y. bind_pmf
                    (map_pmf (\<lambda>xs. map (\<lambda>i. F (Suc j + i) (xs ! i)) [0..<n]) (replicate_pmf n P))
                    (\<lambda>ys. return_pmf (y # ys)))"
    by (simp add: bind_map_pmf)
  also have "\<dots> = replicate_pmf (Suc n) Q" using Suc[of "Suc j"] assms[of j] by simp
  finally show ?case .
qed

corollary map_rep_idx0:
  assumes "\<And>i. map_pmf (F i) P = Q"
  shows "map_pmf (\<lambda>xs. map (\<lambda>i. F i (xs ! i)) [0..<n]) (replicate_pmf n P) = replicate_pmf n Q"
  using map_rep_idx[of F P Q 0 n] assms by simp

lemma evalV_cong:
  assumes "\<And>m i. m \<in> set C \<Longrightarrow> i \<in> set (snd m) \<Longrightarrow> v i x = v' i x"
  shows "evalV C v x = evalV C v' x"
proof -
  have "(\<Prod>i\<leftarrow>snd m. v i x) = (\<Prod>i\<leftarrow>snd m. v' i x)" if "m \<in> set C" for m
    using assms[OF that] by (induction "snd m") (auto intro: arg_cong[where f = prod_list] map_cong)
  then show ?thesis unfolding evalV_def by (intro arg_cong[where f = sum_list] map_cong) auto
qed

context piop_field
begin

subsection \<open>Randomised encodings evaluate to independent uniform values\<close>

definition renc :: "('a \<Rightarrow> 'a) \<Rightarrow> 'a poly \<Rightarrow> 'a poly" where
  "renc w \<rho> = Ecd w + zH * \<rho>"

lemma eval_renc:
  assumes "\<alpha> \<in> chal"
  shows "map_pmf (\<lambda>\<rho>. poly (renc w \<rho>) \<alpha>) (upoly N) = U"
proof -
  have "map_pmf (\<lambda>\<rho>. poly (renc w \<rho>) \<alpha>) (upoly N)
          = map_pmf (\<lambda>y. poly zH \<alpha> * y + poly (Ecd w) \<alpha>) (map_pmf (\<lambda>\<rho>. poly \<rho> \<alpha>) (upoly N))"
    by (simp add: pmf.map_comp comp_def renc_def algebra_simps)
  also have "\<dots> = U" using N_pos zH_chal[OF assms] by (simp add: eval_upoly affine_U)
  finally show ?thesis .
qed

lemma eval_rencs:
  assumes "\<alpha> \<in> chal"
  shows "map_pmf (\<lambda>\<rho>s. map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k]) (replicate_pmf k (upoly N))
           = replicate_pmf k U"
  by (rule map_rep_idx0) (rule eval_renc[OF assms])

definition vars_lt :: "'a circ \<Rightarrow> nat \<Rightarrow> bool" where
  "vars_lt C k \<longleftrightarrow> (\<forall>m\<in>set C. \<forall>i\<in>set (snd m). i < k)"

lemma renc_on_H:
  assumes "vars_lt C k" "h \<in> H"
  shows "poly (evalP C (\<lambda>i. renc (a i) (\<rho>s ! i))) h = evalV C a h"
  unfolding poly_evalP
  by (rule evalV_cong) (use assms in \<open>auto simp: renc_def poly_Ecd zH_root vars_lt_def\<close>)

lemma evalV_list:
  assumes "vars_lt C k"
  shows "evalV C (\<lambda>i. poly (f i)) \<alpha> = evalV C (\<lambda>i _. map (\<lambda>i. poly (f i) \<alpha>) [0..<k] ! i) \<alpha>"
  by (rule evalV_cong) (use assms in \<open>auto simp: vars_lt_def\<close>)

subsection \<open>\<open>\<Pi>\<^sub>A\<^sub>C\<close>\<close>

text \<open>The view at challenge \<open>\<alpha>\<close>: the oracle answers \<open>\<^bold>a\<^sub>i(\<alpha>)\<close> and \<open>q(\<alpha>)\<close>, where the honest prover
  sends \<open>q = C(\<^bold>a) / z\<^sub>H\<close>.\<close>

definition ac_view :: "'a circ \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> 'a \<Rightarrow> ('a list \<times> 'a) pmf" where
  "ac_view C k a \<alpha> = map_pmf (\<lambda>\<rho>s.
     let ah = (\<lambda>i. renc (a i) (\<rho>s ! i))
     in (map (\<lambda>i. poly (ah i) \<alpha>) [0..<k], poly (evalP C ah div zH) \<alpha>)) (replicate_pmf k (upoly N))"

definition ac_sim :: "'a circ \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> ('a list \<times> 'a) pmf" where
  "ac_sim C k \<alpha> = map_pmf (\<lambda>es. (es, evalV C (\<lambda>i _. es ! i) \<alpha> / poly zH \<alpha>)) (replicate_pmf k U)"

theorem ac_hvzk:
  assumes true: "\<forall>h\<in>H. evalV C a h = 0" and vars: "vars_lt C k" and \<alpha>: "\<alpha> \<in> chal"
  shows "ac_view C k a \<alpha> = ac_sim C k \<alpha>"
proof -
  have q: "poly (evalP C (\<lambda>i. renc (a i) (\<rho>s ! i)) div zH) \<alpha>
             = evalV C (\<lambda>i _. map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k] ! i) \<alpha> / poly zH \<alpha>"
    for \<rho>s
  proof -
    let ?c = "evalP C (\<lambda>i. renc (a i) (\<rho>s ! i))"
    have "\<forall>h\<in>H. poly ?c h = 0" using true renc_on_H[OF vars] by simp
    then have "zH dvd ?c" using zero_test by blast
    then have "?c = zH * (?c div zH)" by simp
    then have "poly ?c \<alpha> = poly zH \<alpha> * poly (?c div zH) \<alpha>" by (metis poly_mult)
    then have "poly (?c div zH) \<alpha> = poly ?c \<alpha> / poly zH \<alpha>" using zH_chal[OF \<alpha>] by (simp add: field_simps)
    then show ?thesis by (simp add: poly_evalP evalV_list[OF vars])
  qed
  have "ac_view C k a \<alpha> = map_pmf (\<lambda>es. (es, evalV C (\<lambda>i _. es ! i) \<alpha> / poly zH \<alpha>))
          (map_pmf (\<lambda>\<rho>s. map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k]) (replicate_pmf k (upoly N)))"
    by (simp add: ac_view_def pmf.map_comp comp_def q Let_def)
  also have "\<dots> = ac_sim C k \<alpha>" by (simp add: eval_rencs[OF \<alpha>] ac_sim_def)
  finally show ?thesis .
qed

subsection \<open>Division by \<open>z\<^sub>H\<close> as a bijection of uniform polynomials\<close>

lemma divmod_bij: "bij_betw (\<lambda>(q, r). q * zH + r) (polys_lt m \<times> polys_lt N) (polys_lt (m + N))"
proof (rule bij_betw_imageI)
  show "inj_on (\<lambda>(q, r). q * zH + r) (polys_lt m \<times> polys_lt N)"
  proof (rule inj_onI, clarify)
    fix q r q' r' :: "'a poly" assume r: "r \<in> polys_lt N" "r' \<in> polys_lt N" and eq: "q * zH + r = q' * zH + r'"
    have eq': "(q - q') * zH = r' - r" using eq by (simp add: algebra_simps)
    have rr: "r' - r \<in> polys_lt N" using r by (auto simp: polys_lt_def)
    have "q - q' = 0"
    proof (rule ccontr)
      assume ne: "q - q' \<noteq> 0"
      have "degree ((q - q') * zH) = degree (q - q') + N"
        using ne zH_nonzero by (simp add: degree_mult_eq degree_zH)
      moreover have "(q - q') * zH \<noteq> 0" using ne zH_nonzero by simp
      ultimately show False using eq' rr by (auto simp: in_polys_lt)
    qed
    then show "q = q' \<and> r = r'" using eq by simp
  qed
  show "(\<lambda>(q, r). q * zH + r) ` (polys_lt m \<times> polys_lt N) = polys_lt (m + N)"
  proof (intro equalityI subsetI)
    fix g :: "'a poly" assume "g \<in> (\<lambda>(q, r). q * zH + r) ` (polys_lt m \<times> polys_lt N)"
    then obtain q r where g: "g = q * zH + r" "q \<in> polys_lt m" "r \<in> polys_lt N" by auto
    have qz: "q * zH = 0 \<or> degree (q * zH) < m + N"
    proof (cases "q = 0")
      case False
      then have "degree q < m" using g(2) by (simp add: in_polys_lt)
      then show ?thesis using False zH_nonzero by (simp add: degree_mult_eq degree_zH)
    qed simp
    have rr: "degree r < m + N" using g(3) N_pos by (auto simp: in_polys_lt)
    show "g \<in> polys_lt (m + N)"
      unfolding g(1) in_polys_lt
    proof (cases "q * zH = 0")
      case True
      then show "q * zH + r = 0 \<or> degree (q * zH + r) < m + N" using rr by (metis add_0_left)
    next
      case False
      then have "degree (q * zH) < m + N" using qz by simp
      then show "q * zH + r = 0 \<or> degree (q * zH + r) < m + N" using rr by (simp add: degree_add_less)
    qed
  next
    fix g :: "'a poly" assume g: "g \<in> polys_lt (m + N)"
    have "g mod zH \<in> polys_lt N"
      using degree_mod_less[OF zH_nonzero, of g] by (auto simp: in_polys_lt degree_zH)
    moreover have "g div zH \<in> polys_lt m"
    proof (cases "g div zH = 0")
      case False
      have "g div zH * zH = g - g mod zH" by (metis add_diff_cancel_right' div_mult_mod_eq)
      then have "degree (g div zH * zH) = degree (g - g mod zH)" by (rule arg_cong)
      also have "\<dots> < m + N"
      proof (rule degree_diff_less)
        show "degree g < m + N" using g N_pos by (auto simp: in_polys_lt)
        show "degree (g mod zH) < m + N" using \<open>g mod zH \<in> polys_lt N\<close> N_pos by (auto simp: in_polys_lt)
      qed
      finally show ?thesis using False zH_nonzero by (simp add: in_polys_lt degree_mult_eq degree_zH)
    qed (simp add: in_polys_lt)
    ultimately show "g \<in> (\<lambda>(q, r). q * zH + r) ` (polys_lt m \<times> polys_lt N)"
      by - (rule image_eqI[where x="(g div zH, g mod zH)"], simp_all)
  qed
qed

lemma upoly_divmod:
  "upoly (m + N) = map_pmf (\<lambda>(q, r). q * zH + r) (pair_pmf (upoly m) (upoly N))"
proof -
  have "map_pmf (\<lambda>(q, r). q * zH + r) (pmf_of_set (polys_lt m \<times> polys_lt N))
          = pmf_of_set ((\<lambda>(q, r). q * zH + r) ` (polys_lt m \<times> polys_lt N))"
    by (rule map_pmf_of_set_inj)
       (use divmod_bij in \<open>auto simp: bij_betw_def finite_polys_lt polys_lt_ne\<close>)
  then show ?thesis
    using divmod_bij by (simp add: upoly_def pair_pmf_of_set finite_polys_lt polys_lt_ne bij_betw_def)
qed

lemma mod_eval_law:
  assumes "0 < m" "\<alpha> \<in> chal"
  shows "map_pmf (\<lambda>g. (g mod zH, poly g \<alpha>)) (upoly (m + N)) = pair_pmf (upoly N) U"
proof -
  have mdr: "r mod zH = r" if "r \<in> polys_lt N" for r :: "'a poly"
    using that by (cases "r = 0") (auto simp: in_polys_lt degree_zH intro!: mod_poly_less)
  have md: "(q * zH + r) mod zH = r" if "r \<in> polys_lt N" for q r :: "'a poly"
    using mdr[OF that] by (simp add: mod_mult_self4)
  have "map_pmf (\<lambda>g. (g mod zH, poly g \<alpha>)) (upoly (m + N))
          = map_pmf (\<lambda>(q, r). (r, poly zH \<alpha> * poly q \<alpha> + poly r \<alpha>)) (pair_pmf (upoly m) (upoly N))"
  proof -
    have "map_pmf (\<lambda>g. (g mod zH, poly g \<alpha>)) (upoly (m + N))
            = map_pmf ((\<lambda>g. (g mod zH, poly g \<alpha>)) \<circ> (\<lambda>(q, r). q * zH + r)) (pair_pmf (upoly m) (upoly N))"
      by (simp only: upoly_divmod pmf.map_comp)
    also have "\<dots> = map_pmf (\<lambda>(q, r). (r, poly zH \<alpha> * poly q \<alpha> + poly r \<alpha>)) (pair_pmf (upoly m) (upoly N))"
    proof (rule pmf.map_cong[OF refl])
      fix x :: "'a poly \<times> 'a poly" assume "x \<in> set_pmf (pair_pmf (upoly m) (upoly N))"
      then obtain q r where x: "x = (q, r)" "r \<in> polys_lt N"
        by (cases x) (auto simp: upoly_def finite_polys_lt polys_lt_ne)
      show "((\<lambda>g. (g mod zH, poly g \<alpha>)) \<circ> (\<lambda>(q, r). q * zH + r)) x
              = (\<lambda>(q, r). (r, poly zH \<alpha> * poly q \<alpha> + poly r \<alpha>)) x"
        using md[OF x(2), of q] by (simp add: x algebra_simps)
    qed
    finally show ?thesis .
  qed
  also have "\<dots> = bind_pmf (upoly N) (\<lambda>r. map_pmf (\<lambda>q. (r, poly zH \<alpha> * poly q \<alpha> + poly r \<alpha>)) (upoly m))"
    by (simp add: map_pair_fst_indep)
  also have "\<dots> = bind_pmf (upoly N) (\<lambda>r. map_pmf (Pair r) U)"
  proof -
    have "map_pmf (\<lambda>q. (r, poly zH \<alpha> * poly q \<alpha> + poly r \<alpha>)) (upoly m)
            = map_pmf (Pair r) (map_pmf (\<lambda>y. poly zH \<alpha> * y + poly r \<alpha>) (map_pmf (\<lambda>q. poly q \<alpha>) (upoly m)))"
      for r by (simp add: pmf.map_comp comp_def)
    then show ?thesis using assms zH_chal by (simp add: eval_upoly affine_U)
  qed
  also have "\<dots> = pair_pmf (upoly N) U" by (simp add: pair_pmf_def map_pmf_def)
  finally show ?thesis .
qed

subsection \<open>\<open>\<Pi>\<^sub>I\<^sub>P\<close>\<close>

text \<open>Honest prover of Fig. 4: \<open>g\<close> uniform of degree \<open>\<le> D\<close>, \<open>\<mu> = \<Sum>\<^sub>h g(h)\<close>, and \<open>q, r\<close> from
  dividing \<open>f = g + \<beta> C(\<^bold>a)\<close> by \<open>z\<^sub>H\<close> (the remainder is \<open>r X + \<mu>/N\<close>).  The view at
  \<open>(\<beta>, \<alpha>)\<close> is \<open>(\<mu>, \<^bold>a\<^sub>i(\<alpha>), g(\<alpha>), q(\<alpha>), r(\<alpha>))\<close>.\<close>

definition ip_view :: "'a circ \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a
    \<Rightarrow> ('a \<times> 'a list \<times> 'a \<times> 'a \<times> 'a) pmf" where
  "ip_view C k a D \<beta> \<alpha> = bind_pmf (replicate_pmf k (upoly N)) (\<lambda>\<rho>s. map_pmf (\<lambda>g.
     let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C ah)
     in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>) [0..<k], poly g \<alpha>,
         poly (f div zH) \<alpha>, poly (f mod zH div [:0, 1:]) \<alpha>)) (upoly (Suc D)))"

definition ip_sim :: "'a circ \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> ('a \<times> 'a list \<times> 'a \<times> 'a \<times> 'a) pmf" where
  "ip_sim C k D \<beta> \<alpha> = bind_pmf (replicate_pmf k U) (\<lambda>es. map_pmf (\<lambda>(R, y).
     let \<mu> = of_nat N * coeff R 0; r = R div [:0, 1:]
     in (\<mu>, es, y, (y + \<beta> * evalV C (\<lambda>i _. es ! i) \<alpha> - poly r \<alpha> * \<alpha> - \<mu> / of_nat N) / poly zH \<alpha>,
         poly r \<alpha>)) (pair_pmf (upoly N) U))"

lemma pCons_div_X: "pCons a p div [:0, 1:] = (p :: 'a poly)"
proof -
  have "pCons a p = [:a:] + p * [:0, 1:]" by (simp add: mult_pCons_right)
  moreover have "[:a:] div [:0, 1:] = (0 :: 'a poly)" by (rule div_poly_less) simp
  moreover have "([:a:] + p * [:0, 1:]) div [:0, 1:] = p + [:a:] div [:0, 1:]"
    by (rule div_mult_self1) simp
  ultimately show ?thesis by simp
qed

definition ip_sim_inner :: "'a circ \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a list \<Rightarrow> ('a \<times> 'a list \<times> 'a \<times> 'a \<times> 'a) pmf" where
  "ip_sim_inner C \<beta> \<alpha> es = map_pmf (\<lambda>(R, y).
     let \<mu> = of_nat N * coeff R 0; r = R div [:0, 1:]
     in (\<mu>, es, y, (y + \<beta> * evalV C (\<lambda>i _. es ! i) \<alpha> - poly r \<alpha> * \<alpha> - \<mu> / of_nat N) / poly zH \<alpha>,
         poly r \<alpha>)) (pair_pmf (upoly N) U)"

lemma ip_sim_alt: "ip_sim C k D \<beta> \<alpha> = bind_pmf (replicate_pmf k U) (ip_sim_inner C \<beta> \<alpha>)"
  unfolding ip_sim_def ip_sim_inner_def by (rule refl)

text \<open>For fixed encodings, the \<open>\<Pi>\<^sub>I\<^sub>P\<close> view depends on the witness only through the
  oracle answers at \<open>\<alpha>\<close>.\<close>

lemma ip_inner:
  assumes true: "(\<Sum>h\<in>H. evalV C a h) = 0" and vars: "vars_lt C k"
    and DN: "N \<le> D" and \<alpha>: "\<alpha> \<in> chal"
  shows "map_pmf (\<lambda>g. let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C ah)
     in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>) [0..<k], poly g \<alpha>,
         poly (f div zH) \<alpha>, poly (f mod zH div [:0, 1:]) \<alpha>)) (upoly (Suc D))
     = ip_sim_inner C \<beta> \<alpha> (map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k])"
proof -
  define E where "E = Ecd (evalV C a)"
  have E0: "coeff E 0 = 0"
  proof -
    have "(\<Sum>h\<in>H. poly E h) = (\<Sum>h\<in>H. evalV C a h)" by (simp add: E_def poly_Ecd)
    then have "of_nat N * coeff E 0 = 0" using true sum_poly_small[of E] degree_Ecd by (simp add: E_def)
    then show ?thesis using N_nonzero by simp
  qed
  have Elt: "E \<in> polys_lt N" using degree_Ecd by (simp add: E_def in_polys_lt)
  text \<open>For fixed encodings, everything in the view is a function of \<open>(g mod z\<^sub>H, g(\<alpha>))\<close>.\<close>
  have view: "(let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C ah)
     in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>) [0..<k], poly g \<alpha>,
         poly (f div zH) \<alpha>, poly (f mod zH div [:0, 1:]) \<alpha>))
     = (let es = map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k]; R = g mod zH + smult \<beta> E;
            y = poly g \<alpha>; \<mu> = of_nat N * coeff R 0; r = R div [:0, 1:]
        in (\<mu>, es, y, (y + \<beta> * evalV C (\<lambda>i _. es ! i) \<alpha> - poly r \<alpha> * \<alpha> - \<mu> / of_nat N) / poly zH \<alpha>,
            poly r \<alpha>))" for g
  proof -
    let ?ah = "\<lambda>i. renc (a i) (\<rho>s ! i)"
    let ?c = "evalP C ?ah" and ?f = "g + smult \<beta> (evalP C ?ah)"
    have cmod: "?c mod zH = E"
    proof -
      have "degree (?c mod zH) < N \<or> ?c mod zH = 0"
        using degree_mod_less[OF zH_nonzero, of ?c] by (auto simp: degree_zH)
      then have "degree (?c mod zH) < N" using N_pos by auto
      moreover have "poly (?c mod zH) h = evalV C a h" if "h \<in> H" for h
      proof -
        have "?c = ?c div zH * zH + ?c mod zH" by (rule div_mult_mod_eq[symmetric])
        then have "poly ?c h = poly (?c mod zH) h" using zH_root[OF that] by (metis add_0 mult_zero_right poly_add poly_mult)
        then show ?thesis using renc_on_H[OF vars that] by simp
      qed
      ultimately show ?thesis unfolding E_def by (rule Ecd_unique)
    qed
    have gmod_deg: "degree (g mod zH) < N"
      using degree_mod_less[OF zH_nonzero, of g] N_pos by (cases "g mod zH = 0") (auto simp: degree_zH)
    have fmod: "?f mod zH = g mod zH + smult \<beta> E"
    proof -
      have "?f mod zH = (g mod zH + smult \<beta> ?c mod zH) mod zH" by (simp only: mod_add_eq)
      also have "smult \<beta> ?c mod zH = smult \<beta> E" by (simp only: mod_smult_left cmod)
      also have "(g mod zH + smult \<beta> E) mod zH = g mod zH + smult \<beta> E"
      proof (rule mod_poly_less)
        have "degree (smult \<beta> E) < N"
          using degree_Ecd[of "evalV C a"] degree_smult_le[of \<beta> E] unfolding E_def by linarith
        then show "degree (g mod zH + smult \<beta> E) < degree zH"
          using gmod_deg by (simp add: degree_zH degree_add_less)
      qed
      finally show ?thesis .
    qed
    have mu: "(\<Sum>h\<in>H. poly g h) = of_nat N * coeff (g mod zH + smult \<beta> E) 0"
    proof -
      have "(\<Sum>h\<in>H. poly g h) = (\<Sum>h\<in>H. poly (g mod zH) h)"
      proof (rule sum.cong[OF refl])
        fix h assume "h \<in> H"
        have "g = g div zH * zH + g mod zH" by simp
        then show "poly g h = poly (g mod zH) h" using zH_root[OF \<open>h \<in> H\<close>]
          by (metis add_0 mult_zero_right poly_add poly_mult)
      qed
      also have "\<dots> = of_nat N * coeff (g mod zH) 0" by (rule sum_poly_small[OF gmod_deg])
      finally show ?thesis using E0 by simp
    qed
    let ?R = "g mod zH + smult \<beta> E"
    have Rsplit: "poly ?R \<alpha> = poly (?R div [:0, 1:]) \<alpha> * \<alpha> + coeff ?R 0"
    proof -
      obtain x p where "?R = pCons x p" by (cases ?R)
      then show ?thesis by (simp add: pCons_div_X)
    qed
    have qa: "poly (?f div zH) \<alpha> = (poly ?f \<alpha> - poly ?R \<alpha>) / poly zH \<alpha>"
    proof -
      have "?f = ?f div zH * zH + ?R" using fmod by (metis div_mult_mod_eq)
      then have "poly ?f \<alpha> = poly (?f div zH) \<alpha> * poly zH \<alpha> + poly ?R \<alpha>" by (metis poly_add poly_mult)
      then show ?thesis using zH_chal[OF \<alpha>] by (simp add: field_simps)
    qed
    have cev: "poly ?c \<alpha> = evalV C (\<lambda>i _. map (\<lambda>i. poly (?ah i) \<alpha>) [0..<k] ! i) \<alpha>"
      by (simp add: poly_evalP evalV_list[OF vars])
    have muN: "of_nat N * coeff ?R 0 / of_nat N = coeff ?R 0" using N_nonzero by simp
    have fev: "poly ?f \<alpha> = poly g \<alpha> + \<beta> * poly ?c \<alpha>" by simp
    have num: "poly ?f \<alpha> - poly ?R \<alpha> = poly g \<alpha> + \<beta> * evalV C (\<lambda>i _. map (\<lambda>i. poly (?ah i) \<alpha>) [0..<k] ! i) \<alpha>
        - poly (?R div [:0, 1:]) \<alpha> * \<alpha> - of_nat N * coeff ?R 0 / of_nat N"
      unfolding fev cev muN Rsplit by simp
    have q4: "poly (?f div zH) \<alpha> = (poly g \<alpha> + \<beta> * evalV C (\<lambda>i _. map (\<lambda>i. poly (?ah i) \<alpha>) [0..<k] ! i) \<alpha>
        - poly (?R div [:0, 1:]) \<alpha> * \<alpha> - of_nat N * coeff ?R 0 / of_nat N) / poly zH \<alpha>"
      unfolding qa num ..
    show ?thesis unfolding Let_def mu fmod q4 by (rule refl)
  qed
  have "map_pmf (\<lambda>g. let ah = (\<lambda>i. renc (a i) (\<rho>s ! i)); f = g + smult \<beta> (evalP C ah)
     in ((\<Sum>h\<in>H. poly g h), map (\<lambda>i. poly (ah i) \<alpha>) [0..<k], poly g \<alpha>,
         poly (f div zH) \<alpha>, poly (f mod zH div [:0, 1:]) \<alpha>)) (upoly (Suc D))
        = map_pmf (\<lambda>(R, y). let es = map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k];
            \<mu> = of_nat N * coeff R 0; r = R div [:0, 1:]
            in (\<mu>, es, y, (y + \<beta> * evalV C (\<lambda>i _. es ! i) \<alpha> - poly r \<alpha> * \<alpha> - \<mu> / of_nat N) / poly zH \<alpha>,
                poly r \<alpha>))
          (map_pmf (\<lambda>(R, y). (R + smult \<beta> E, y)) (map_pmf (\<lambda>g. (g mod zH, poly g \<alpha>)) (upoly (Suc D))))"
    unfolding view by (simp add: pmf.map_comp comp_def Let_def)
  also have "map_pmf (\<lambda>g. (g mod zH, poly g \<alpha>)) (upoly (Suc D)) = pair_pmf (upoly N) U"
  proof -
    have "Suc D = (Suc D - N) + N" using DN by simp
    then show ?thesis using mod_eval_law[of "Suc D - N" \<alpha>] DN \<alpha> by simp
  qed
  also have "map_pmf (\<lambda>(R, y). (R + smult \<beta> E, y)) (pair_pmf (upoly N) U) = pair_pmf (upoly N) U"
  proof -
    have "smult \<beta> E \<in> polys_lt N" using Elt by (auto simp: polys_lt_def)
    moreover have "(\<lambda>(R, y). (R + smult \<beta> E, y)) = map_prod (\<lambda>p. p + smult \<beta> E) id" by auto
    ultimately show ?thesis by (simp add: map_pair shift_upoly)
  qed
  also have "map_pmf (\<lambda>(R, y). let es = map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k];
            \<mu> = of_nat N * coeff R 0; r = R div [:0, 1:]
            in (\<mu>, es, y, (y + \<beta> * evalV C (\<lambda>i _. es ! i) \<alpha> - poly r \<alpha> * \<alpha> - \<mu> / of_nat N) / poly zH \<alpha>,
                poly r \<alpha>)) (pair_pmf (upoly N) U)
        = ip_sim_inner C \<beta> \<alpha> (map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k])"
    by (simp add: ip_sim_inner_def Let_def)
  finally show ?thesis .
qed

theorem ip_hvzk:
  assumes true: "(\<Sum>h\<in>H. evalV C a h) = 0" and vars: "vars_lt C k"
    and DN: "N \<le> D" and \<alpha>: "\<alpha> \<in> chal"
  shows "ip_view C k a D \<beta> \<alpha> = ip_sim C k D \<beta> \<alpha>"
proof -
  have "ip_view C k a D \<beta> \<alpha> = bind_pmf (replicate_pmf k (upoly N))
          (\<lambda>\<rho>s. ip_sim_inner C \<beta> \<alpha> (map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k]))"
    unfolding ip_view_def ip_inner[OF true vars DN \<alpha>] by (rule refl)
  also have "\<dots> = bind_pmf (map_pmf (\<lambda>\<rho>s. map (\<lambda>i. poly (renc (a i) (\<rho>s ! i)) \<alpha>) [0..<k])
          (replicate_pmf k (upoly N))) (ip_sim_inner C \<beta> \<alpha>)"
    by (simp add: bind_map_pmf)
  also have "\<dots> = ip_sim C k D \<beta> \<alpha>" by (simp add: eval_rencs[OF \<alpha>] ip_sim_alt)
  finally show ?thesis .
qed

end

end
