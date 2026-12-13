theory PIOP_Sound
  imports "FHE_PIOP_Alg.Univariate_Checks" "HOL-Probability.Probability_Mass_Function"
begin

section \<open>Completeness and soundness of \<open>\<Pi>\<^sub>I\<^sub>P\<close> (Thm 3) and \<open>\<Pi>\<^sub>A\<^sub>C\<close> (Thm 14)\<close>

text \<open>Polynomial oracles are modelled by the polynomials themselves together with the
  degree bound the PIOP model enforces; the verifier only uses their evaluations at its
  challenge point.  A (malicious) prover is any strategy obeying the oracle degree bounds;
  its later messages may depend on earlier challenges.  Randomised provers are handled at
  the end as distributions over such strategies.\<close>

locale piop_field = mult_subgroup H N for H :: "'a::{finite,field} set" and N
begin

definition chal :: "'a set" where "chal = UNIV - H"

lemma chal_fin: "finite chal"
  by (simp add: chal_def)

lemma zero_chal: "0 \<in> chal"
  using nz by (simp add: chal_def)

lemma chal_ne: "chal \<noteq> {}"
  using zero_chal by auto

lemma card_chal: "card chal = CARD('a) - N"
  by (simp add: chal_def card_Diff_subset fin card_H)

lemma card_chal_pos: "0 < card chal"
  using chal_fin chal_ne by (simp add: card_gt_0_iff)

lemma zH_chal: "\<alpha> \<in> chal \<Longrightarrow> poly zH \<alpha> \<noteq> 0"
proof
  assume "\<alpha> \<in> chal" "poly zH \<alpha> = 0"
  then have "poly (\<Prod>h\<in>H. [:- h, 1:]) \<alpha> = 0" by (simp add: zH_prod)
  then have "\<exists>h\<in>H. poly [:- h, 1:] \<alpha> = 0" by (simp only: poly_prod_0[OF fin])
  then have "\<alpha> \<in> H" by auto
  with \<open>\<alpha> \<in> chal\<close> show False by (simp add: chal_def)
qed

subsection \<open>Counting arguments for one and two public-coin rounds\<close>

definition one_round :: "('a \<Rightarrow> bool) \<Rightarrow> bool pmf" where
  "one_round acc = map_pmf acc (pmf_of_set chal)"

definition two_round :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> bool pmf" where
  "two_round acc = bind_pmf (pmf_of_set chal) (\<lambda>\<beta>. one_round (acc \<beta>))"

lemma one_round_prob: "pmf (one_round acc) True = real (card {\<alpha>\<in>chal. acc \<alpha>}) / real (card chal)"
proof -
  have "pmf (one_round acc) True = measure (pmf_of_set chal) (acc -` {True})"
    by (simp add: one_round_def pmf_map)
  also have "\<dots> = real (card (chal \<inter> acc -` {True})) / real (card chal)"
    by (rule measure_pmf_of_set[OF chal_ne chal_fin])
  also have "chal \<inter> acc -` {True} = {\<alpha>\<in>chal. acc \<alpha>}" by auto
  finally show ?thesis .
qed

lemma two_round_prob:
  "pmf (two_round acc) True = (\<Sum>\<beta>\<in>chal. real (card {\<alpha>\<in>chal. acc \<beta> \<alpha>})) / real (card chal) ^ 2"
proof -
  have "pmf (two_round acc) True = (\<integral>\<beta>. pmf (one_round (acc \<beta>)) True \<partial>measure_pmf (pmf_of_set chal))"
    by (simp add: two_round_def pmf_bind)
  also have "\<dots> = (\<Sum>\<beta>\<in>chal. pmf (one_round (acc \<beta>)) True) / real (card chal)"
    by (rule integral_pmf_of_set[OF chal_ne chal_fin])
  also have "\<dots> = (\<Sum>\<beta>\<in>chal. real (card {\<alpha>\<in>chal. acc \<beta> \<alpha>})) / real (card chal) ^ 2"
    by (simp add: one_round_prob sum_divide_distrib[symmetric] power2_eq_square)
  finally show ?thesis .
qed

lemma one_round_bound:
  assumes "card {\<alpha>\<in>chal. acc \<alpha>} \<le> D"
  shows "pmf (one_round acc) True \<le> real D / real (card chal)"
  using assms card_chal_pos by (simp add: one_round_prob divide_right_mono)

lemma two_round_bound:
  assumes good: "\<And>\<beta>. \<beta> \<in> chal \<Longrightarrow> \<beta> \<noteq> bz \<Longrightarrow> card {\<alpha>\<in>chal. acc \<beta> \<alpha>} \<le> D"
  shows "pmf (two_round acc) True \<le> (1 + real D) / real (card chal)"
proof -
  let ?c = "real (card chal)"
  have le: "real (card {\<alpha>\<in>chal. acc \<beta> \<alpha>}) \<le> (if \<beta> = bz then ?c else 0) + real D"
    if "\<beta> \<in> chal" for \<beta>
  proof (cases "\<beta> = bz")
    case True
    have "card {\<alpha>\<in>chal. acc \<beta> \<alpha>} \<le> card chal" by (rule card_mono[OF chal_fin]) auto
    then show ?thesis using True by simp
  next
    case False
    then show ?thesis using good[OF that] by simp
  qed
  have "(\<Sum>\<beta>\<in>chal. real (card {\<alpha>\<in>chal. acc \<beta> \<alpha>}))
          \<le> (\<Sum>\<beta>\<in>chal. (if \<beta> = bz then ?c else 0) + real D)"
    by (rule sum_mono[OF le])
  also have "\<dots> = (if bz \<in> chal then ?c else 0) + ?c * real D"
    by (simp add: sum.distrib chal_fin)
  also have "\<dots> \<le> ?c * (1 + real D)" by (simp add: algebra_simps)
  finally have "(\<Sum>\<beta>\<in>chal. real (card {\<alpha>\<in>chal. acc \<beta> \<alpha>})) / ?c ^ 2 \<le> ?c * (1 + real D) / ?c ^ 2"
    by (rule divide_right_mono) simp
  also have "\<dots> = (1 + real D) / ?c" using card_chal_pos by (simp add: power2_eq_square)
  finally show ?thesis by (simp add: two_round_prob)
qed

lemma roots_in_chal:
  assumes "p \<noteq> 0" "degree p \<le> D"
  shows "card {\<alpha>\<in>chal. poly p \<alpha> = 0} \<le> D"
proof -
  have "card {\<alpha>\<in>chal. poly p \<alpha> = 0} \<le> card {x. poly p x = 0}"
    by (rule card_mono[OF poly_roots_finite[OF assms(1)]]) auto
  also have "\<dots> \<le> degree p" by (rule poly_roots_degree[OF assms(1)])
  finally show ?thesis using assms(2) by simp
qed

subsection \<open>\<open>\<Pi>\<^sub>I\<^sub>P\<close>: the generalised univariate sum check (Fig. 4)\<close>

text \<open>\<open>c\<close> is the verifier-computable polynomial \<open>C(\<^bold>a\<^sub>0, \<dots>, \<^bold>a\<^sub>k\<^sub>-\<^sub>1)\<close>; the prover's
  messages are \<open>(g, \<mu>)\<close> and, after \<open>\<beta>\<close>, \<open>(q \<beta>, r \<beta>)\<close>.  Oracle bounds: \<open>deg g \<le> D\<close>,
  \<open>deg q \<le> D - N\<close>, \<open>deg r < N - 1\<close>.\<close>

definition ip_accept :: "'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a \<Rightarrow> 'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "ip_accept c g \<mu> q r \<beta> \<alpha> \<longleftrightarrow>
     poly q \<alpha> * poly zH \<alpha> + poly r \<alpha> * \<alpha> + \<mu> / of_nat N = poly g \<alpha> + \<beta> * poly c \<alpha>"

definition ip_diff :: "'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a \<Rightarrow> 'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a \<Rightarrow> 'a poly" where
  "ip_diff c g \<mu> q r \<beta> = q * zH + r * [:0, 1:] + [:\<mu> / of_nat N:] - (g + smult \<beta> c)"

lemma ip_accept_diff: "ip_accept c g \<mu> q r \<beta> \<alpha> \<longleftrightarrow> poly (ip_diff c g \<mu> q r \<beta>) \<alpha> = 0"
  by (simp add: ip_accept_def ip_diff_def algebra_simps)

lemma degree_r_X:
  assumes "\<forall>i\<ge>N - 1. coeff r i = 0" shows "degree (r * [:0, 1:]) \<le> N - 1"
proof (rule degree_le, intro allI impI)
  fix i assume "N - 1 < i"
  then obtain j where "i = Suc j" "N - 1 \<le> j" by (cases i) auto
  then show "coeff (r * [:0, 1:]) i = 0" using assms by (simp add: mult_pCons_right)
qed

lemma degree_ip_diff:
  assumes "N \<le> D" "degree c \<le> D" "degree g \<le> D" "degree q \<le> D - N"
    "\<forall>i\<ge>N - 1. coeff r i = 0"
  shows "degree (ip_diff c g \<mu> q r \<beta>) \<le> D"
proof -
  have "degree (q * zH) \<le> D"
    using degree_mult_le[of q zH] assms(1,4) by (simp add: degree_zH)
  moreover have "degree (r * [:0, 1:]) \<le> D" using degree_r_X[OF assms(5)] assms(1) by simp
  moreover have "degree (smult \<beta> c) \<le> D" using assms(2) by simp
  ultimately show ?thesis using assms(3) unfolding ip_diff_def
    by (intro degree_diff_le degree_add_le) auto
qed

theorem ip_complete:
  assumes valid: "(\<Sum>h\<in>H. poly c h) = 0" and "N \<le> D" "degree c \<le> D" "degree g \<le> D"
  shows "\<exists>q r. degree q \<le> D - N \<and> (\<forall>i\<ge>N - 1. coeff r i = 0) \<and>
               (\<forall>\<alpha>. ip_accept c g (\<Sum>h\<in>H. poly g h) q r \<beta> \<alpha>)"
proof -
  let ?f = "g + smult \<beta> c"
  have "(\<Sum>h\<in>H. poly ?f h) = (\<Sum>h\<in>H. poly g h)"
    using valid by (simp add: sum.distrib sum_distrib_left[symmetric])
  then obtain q r where r: "\<forall>i\<ge>N - 1. coeff r i = 0"
    and f: "?f = q * zH + r * [:0, 1:] + [:(\<Sum>h\<in>H. poly g h) / of_nat N:]"
    using sum_check by blast
  have "degree (q * zH) \<le> D"
  proof -
    have "q * zH = ?f - r * [:0, 1:] - [:(\<Sum>h\<in>H. poly g h) / of_nat N:]" using f by simp
    moreover have "degree ?f \<le> D" using assms(3,4) by (intro degree_add_le) auto
    moreover have "degree (r * [:0, 1:]) \<le> D" using degree_r_X[OF r] assms(2) by linarith
    moreover have "degree [:(\<Sum>h\<in>H. poly g h) / of_nat N:] \<le> D" by simp
    ultimately show ?thesis by (simp only:) (intro degree_diff_le)
  qed
  then have "degree q \<le> D - N"
    using zH_nonzero by (cases "q = 0") (auto simp: degree_mult_eq degree_zH)
  moreover have "\<forall>\<alpha>. ip_accept c g (\<Sum>h\<in>H. poly g h) q r \<beta> \<alpha>"
    using f by (simp add: ip_accept_diff ip_diff_def)
  ultimately show ?thesis using r by blast
qed

theorem ip_sound:
  fixes q r :: "'a \<Rightarrow> 'a poly"
  assumes false: "(\<Sum>h\<in>H. poly c h) \<noteq> 0"
    and DN: "N \<le> D" and dc: "degree c \<le> D" and dg: "degree g \<le> D"
    and dq: "\<And>\<beta>. degree (q \<beta>) \<le> D - N" and dr: "\<And>\<beta>. \<forall>i\<ge>N - 1. coeff (r \<beta>) i = 0"
  shows "pmf (two_round (\<lambda>\<beta> \<alpha>. ip_accept c g \<mu> (q \<beta>) (r \<beta>) \<beta> \<alpha>)) True
           \<le> (1 + real D) / real (card chal)"
proof (rule two_round_bound[where bz = "(\<mu> - (\<Sum>h\<in>H. poly g h)) / (\<Sum>h\<in>H. poly c h)"])
  fix \<beta> assume "\<beta> \<in> chal" and ne: "\<beta> \<noteq> (\<mu> - (\<Sum>h\<in>H. poly g h)) / (\<Sum>h\<in>H. poly c h)"
  let ?d = "ip_diff c g \<mu> (q \<beta>) (r \<beta>) \<beta>"
  have "?d \<noteq> 0"
  proof
    assume "?d = 0"
    then have "g + smult \<beta> c = q \<beta> * zH + r \<beta> * [:0, 1:] + [:\<mu> / of_nat N:]"
      by (simp add: ip_diff_def)
    then have "(\<Sum>h\<in>H. poly (g + smult \<beta> c) h) = \<mu>" using sum_check dr by blast
    then have "(\<Sum>h\<in>H. poly g h) + \<beta> * (\<Sum>h\<in>H. poly c h) = \<mu>"
      by (simp add: sum.distrib sum_distrib_left)
    then show False using ne false by (simp add: field_simps)
  qed
  then show "card {\<alpha>\<in>chal. ip_accept c g \<mu> (q \<beta>) (r \<beta>) \<beta> \<alpha>} \<le> D"
    using roots_in_chal[of ?d D] degree_ip_diff[OF DN dc dg dq dr] by (simp add: ip_accept_diff)
qed

subsection \<open>\<open>\<Pi>\<^sub>A\<^sub>C\<close>: arithmetic constraints via the zero test (Fig. 11)\<close>

definition ac_accept :: "'a poly \<Rightarrow> 'a poly \<Rightarrow> 'a \<Rightarrow> bool" where
  "ac_accept c q \<alpha> \<longleftrightarrow> poly q \<alpha> * poly zH \<alpha> = poly c \<alpha>"

theorem ac_complete:
  assumes "\<forall>h\<in>H. poly c h = 0" "degree c \<le> D"
  shows "\<exists>q. degree q \<le> D - N \<and> (\<forall>\<alpha>. ac_accept c q \<alpha>)"
proof -
  have "zH dvd c" using zero_test assms(1) by blast
  then obtain q where c: "c = zH * q" by (rule dvdE)
  have "degree q \<le> D - N"
    using assms(2) zH_nonzero by (cases "q = 0") (auto simp: c degree_mult_eq degree_zH)
  then show ?thesis by (auto simp: ac_accept_def c mult.commute)
qed

theorem ac_sound:
  assumes false: "\<exists>h\<in>H. poly c h \<noteq> 0"
    and DN: "N \<le> D" and dc: "degree c \<le> D" and dq: "degree q \<le> D - N"
  shows "pmf (one_round (ac_accept c q)) True \<le> real D / real (card chal)"
proof (rule one_round_bound)
  let ?d = "q * zH - c"
  have "?d \<noteq> 0"
  proof
    assume "?d = 0"
    then have "c = q * zH" by simp
    then have "zH dvd c" by (metis dvd_triv_right)
    then show False using zero_test false by blast
  qed
  moreover have "degree ?d \<le> D"
    using degree_mult_le[of q zH] dq DN dc by (intro degree_diff_le) (auto simp: degree_zH)
  ultimately show "card {\<alpha>\<in>chal. ac_accept c q \<alpha>} \<le> D"
    using roots_in_chal[of ?d D] by (simp add: ac_accept_def)
qed

subsection \<open>Randomised provers\<close>

lemma randomised_bound:
  assumes "\<And>s. s \<in> set_pmf S \<Longrightarrow> pmf (G s) True \<le> e"
  shows "pmf (bind_pmf S G) True \<le> e"
proof -
  have "pmf (bind_pmf S G) True = (\<integral>s. pmf (G s) True \<partial>measure_pmf S)" by (rule pmf_bind)
  also have "\<dots> \<le> e"
  proof (rule measure_pmf.integral_le_const)
    show "integrable (measure_pmf S) (\<lambda>s. pmf (G s) True)"
      by (rule measure_pmf.integrable_const_bound[where B = 1]) (auto simp: pmf_le_1)
    show "AE s in measure_pmf S. pmf (G s) True \<le> e"
      using assms by (simp add: AE_measure_pmf_iff)
  qed
  finally show ?thesis .
qed

end

end
