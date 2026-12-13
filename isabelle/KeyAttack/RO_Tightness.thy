(*  Title:      RO_Tightness.thy
    S6: the factor "number of candidates" of guess_index_adv cannot be removed in general.

    Game: the challenge reveals the hidden bit exactly when the public element lies in a
    set W of "weak" elements.  With one uniform element every adversary has advantage at
    most |W| / |A|.  With a table of candidates to choose from, an adversary reaches
    1 - (1 - |W| / |A|)^n.
*)

theory RO_Tightness
  imports RO_Instantiation
begin

lemma spmf_bind_unif_diff:
  fixes f g :: "'a :: finite \<Rightarrow> bool spmf"
  assumes eq: "\<And>a. a \<notin> W \<Longrightarrow> f a = g a"
  shows "\<bar>spmf (bind_spmf (spmf_of_set UNIV) f) True - spmf (bind_spmf (spmf_of_set UNIV) g) True\<bar>
         \<le> real (card W) / real CARD('a)"
proof -
  let ?d = "\<lambda>a. spmf (f a) True - spmf (g a) True"
  have d: "\<bar>?d a\<bar> \<le> (if a \<in> W then 1 else 0)" for a
  proof (cases "a \<in> W")
    case True
    have "\<bar>spmf (f a) True - spmf (g a) True\<bar> \<le> 1"
      using pmf_nonneg[of "f a" "Some True"] pmf_le_1[of "f a" "Some True"]
        pmf_nonneg[of "g a" "Some True"] pmf_le_1[of "g a" "Some True"] by linarith
    then show ?thesis using True by simp
  next
    case False
    then show ?thesis using eq[OF False] by simp
  qed
  have e: "spmf (bind_spmf (spmf_of_set UNIV) f) True - spmf (bind_spmf (spmf_of_set UNIV) g) True
        = (\<Sum>a\<in>UNIV. ?d a) / real CARD('a)"
    by (simp add: spmf_bind integral_spmf_of_set sum_subtractf diff_divide_distrib)
  have "\<bar>\<Sum>a\<in>UNIV. ?d a\<bar> \<le> (\<Sum>a\<in>UNIV. \<bar>?d a\<bar>)" by (rule sum_abs)
  also have "\<dots> \<le> (\<Sum>a\<in>UNIV. (if a \<in> W then 1 else 0))"
    by (rule sum_mono) (rule d)
  also have "\<dots> = real (card W)"
    by (simp add: sum.If_cases)
  finally have "\<bar>\<Sum>a\<in>UNIV. ?d a\<bar> / real CARD('a) \<le> real (card W) / real CARD('a)"
    by (rule divide_right_mono) simp
  then show ?thesis unfolding e by (simp only: abs_divide abs_of_nat)
qed

lemma card_avoid:
  "card {T :: 'i :: finite \<Rightarrow> 'a :: finite. \<forall>i. T i \<in> B} = card B ^ CARD('i)"
proof -
  have "{T :: 'i \<Rightarrow> 'a. \<forall>i. T i \<in> B} = PiE UNIV (\<lambda>_. B)" by (auto simp: PiE_def Pi_def)
  then show ?thesis by (simp add: card_PiE)
qed

lemma prob_hit:
  "prob (spmf_of_set (UNIV :: ('i :: finite \<Rightarrow> 'a :: finite) set)) {T. \<exists>i. T i \<in> W}
   = 1 - (real (card (- W)) / real CARD('a)) ^ CARD('i)"
proof -
  let ?N = "{T :: 'i \<Rightarrow> 'a. \<forall>i. T i \<in> - W}"
  have c: "{T :: 'i \<Rightarrow> 'a. \<exists>i. T i \<in> W} = - ?N" by auto
  have all: "CARD('i \<Rightarrow> 'a) = CARD('a) ^ CARD('i)" by (simp add: card_fun)
  have le: "card ?N \<le> CARD('i \<Rightarrow> 'a)" by (rule card_mono) simp_all
  have "real (card (- ?N)) = real CARD('i \<Rightarrow> 'a) - real (card ?N)"
    using le by (simp add: Compl_eq_Diff_UNIV card_Diff_subset of_nat_diff)
  then have "prob (spmf_of_set (UNIV :: ('i \<Rightarrow> 'a) set)) (- ?N)
             = (real CARD('i \<Rightarrow> 'a) - real (card ?N)) / real CARD('i \<Rightarrow> 'a)"
    by (simp add: measure_spmf_of_set)
  also have "\<dots> = 1 - real (card ?N) / real CARD('i \<Rightarrow> 'a)"
    by (simp add: diff_divide_distrib)
  also have "real (card ?N) / real CARD('i \<Rightarrow> 'a) = (real (card (- W)) / real CARD('a)) ^ CARD('i)"
    unfolding all card_avoid by (simp add: power_divide)
  finally show ?thesis unfolding c .
qed

locale weak_set =
  fixes W :: "'a :: finite set"
begin

definition Chw :: "bool \<Rightarrow> 'a \<Rightarrow> unit \<Rightarrow> bool spmf" where
  "Chw b a qr = return_spmf (b \<and> a \<in> W)"

sublocale ro_inst Chw .

theorem single_instance_le:
  "adv1 A1 A2 \<le> real (card W) / real CARD('a)"
  unfolding adv1_def G1_def by (rule spmf_bind_unif_diff) (simp add: Chw_def)

definition Aw1 :: "('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> unit \<times> unit) spmf" where
  "Aw1 T = return_spmf (SOME i. T i \<in> W, (), ())"

definition Aw2 :: "unit \<Rightarrow> bool \<Rightarrow> bool spmf" where
  "Aw2 st x = return_spmf x"

theorem candidates_attack:
  "advq (Aw1 :: ('i :: finite \<Rightarrow> 'a) \<Rightarrow> ('i \<times> unit \<times> unit) spmf) Aw2
   = 1 - (real (card (- W)) / real CARD('a)) ^ CARD('i)"
proof -
  have t: "Gq True (Aw1 :: ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<times> unit \<times> unit) spmf) Aw2
           = map_spmf (\<lambda>T :: 'i \<Rightarrow> 'a. \<exists>i. T i \<in> W) (spmf_of_set UNIV)"
    by (simp add: Gq_def Aw1_def Aw2_def Chw_def map_spmf_conv_bind_spmf some_eq_ex[of "\<lambda>i. _ i \<in> W"])
  have f: "Gq False (Aw1 :: ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<times> unit \<times> unit) spmf) Aw2
           = bind_spmf (spmf_of_set UNIV) (\<lambda>T :: 'i \<Rightarrow> 'a. return_spmf False)"
    by (simp add: Gq_def Aw1_def Aw2_def Chw_def)
  have pre: "(\<lambda>T :: 'i \<Rightarrow> 'a. \<exists>i. T i \<in> W) -` {True} = {T. \<exists>i. T i \<in> W}" by auto
  have "spmf (Gq True (Aw1 :: ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<times> unit \<times> unit) spmf) Aw2) True
        = 1 - (real (card (- W)) / real CARD('a)) ^ CARD('i)"
    unfolding t by (simp add: spmf_map pre prob_hit)
  moreover have "spmf (Gq False (Aw1 :: ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<times> unit \<times> unit) spmf) Aw2) True = 0"
    unfolding f by (simp add: spmf_bind)
  moreover have "0 \<le> 1 - (real (card (- W)) / real CARD('a)) ^ CARD('i)"
  proof -
    have "real (card (- W)) / real CARD('a) \<le> 1"
      by (simp add: card_mono divide_le_eq_1)
    then have "(real (card (- W)) / real CARD('a)) ^ CARD('i) \<le> 1"
      by (intro power_le_one) simp_all
    then show ?thesis by simp
  qed
  ultimately show ?thesis by (simp add: advq_def)
qed

end

end
