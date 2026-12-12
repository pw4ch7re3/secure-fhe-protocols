(*  Title:      Smudging.thy
    Smudging (noise flooding) lemma for uniform noise on an integer interval:
    shifting U[-S, S] by e moves it by at most |e| / (2S + 1) in statistical distance.
*)

theory Smudging
  imports Prob_Distance
begin

section \<open>Smudging with uniform noise\<close>

lemma sd_close_spmf_of_set:
  assumes fin: "finite X" "finite Y" and card: "card Y = card X" and pos: "0 < card X"
  shows "sd_close (real (card (Y - X)) / real (card X)) (spmf_of_set Y) (spmf_of_set X)"
  unfolding sd_close_def
proof
  fix A
  have d: "card (X - Y) = card (Y - X)"
    using card card_Diff_subset_Int[of "X \<inter> Y" X] card_Diff_subset_Int[of "Y \<inter> X" Y] fin
    by (simp add: Diff_Int2 Int_commute Diff_Int_distrib2 card_Diff_subset_Int Int_lower1 finite_Int)
  have 1: "card (Y \<inter> A) \<le> card (X \<inter> A) + card (Y - X)"
  proof -
    have "Y \<inter> A \<subseteq> (X \<inter> A) \<union> (Y - X)" by blast
    then have "card (Y \<inter> A) \<le> card ((X \<inter> A) \<union> (Y - X))"
      using fin by (intro card_mono) auto
    also have "\<dots> \<le> card (X \<inter> A) + card (Y - X)" by (rule card_Un_le)
    finally show ?thesis .
  qed
  have 2: "card (X \<inter> A) \<le> card (Y \<inter> A) + card (Y - X)"
  proof -
    have "X \<inter> A \<subseteq> (Y \<inter> A) \<union> (X - Y)" by blast
    then have "card (X \<inter> A) \<le> card ((Y \<inter> A) \<union> (X - Y))"
      using fin by (intro card_mono) auto
    also have "\<dots> \<le> card (Y \<inter> A) + card (X - Y)" by (rule card_Un_le)
    finally show ?thesis using d by simp
  qed
  have N: "0 < real (card X)" using pos by simp
  have "\<bar>real (card (Y \<inter> A)) - real (card (X \<inter> A))\<bar> \<le> real (card (Y - X))"
    using 1 2 by linarith
  then have "\<bar>real (card (Y \<inter> A)) - real (card (X \<inter> A))\<bar> / real (card X) \<le> real (card (Y - X)) / real (card X)"
    using N by (intro divide_right_mono) simp_all
  then show "\<bar>prob (spmf_of_set Y) A - prob (spmf_of_set X) A\<bar> \<le> real (card (Y - X)) / real (card X)"
    using N by (simp add: measure_spmf_of_set card diff_divide_distrib[symmetric])
qed

definition uniform_noise :: "int \<Rightarrow> int spmf" where
  "uniform_noise S = spmf_of_set {- S..S}"

lemma lossless_uniform_noise [simp]: "0 \<le> S \<Longrightarrow> lossless_spmf (uniform_noise S)"
  by (simp add: uniform_noise_def)

lemma card_shift_diff:
  fixes a b e :: int
  shows "card ({a + e..b + e} - {a..b}) \<le> nat \<bar>e\<bar>"
proof (cases "0 \<le> e")
  case True
  have "{a + e..b + e} - {a..b} \<subseteq> {b + 1..b + e}" using True by auto
  then have "card ({a + e..b + e} - {a..b}) \<le> card {b + 1..b + e}" by (intro card_mono) simp_all
  then show ?thesis using True by simp
next
  case False
  have "{a + e..b + e} - {a..b} \<subseteq> {a + e..a - 1}" using False by auto
  then have "card ({a + e..b + e} - {a..b}) \<le> card {a + e..a - 1}" by (intro card_mono) simp_all
  then show ?thesis using False by simp
qed

theorem smudging_uniform:
  assumes S: "0 \<le> S"
  shows "sd_close (real_of_int \<bar>e\<bar> / real_of_int (2 * S + 1))
           (map_spmf (\<lambda>u. e + u) (uniform_noise S)) (uniform_noise S)"
proof -
  let ?X = "{- S..S}" and ?Y = "{- S + e..S + e}"
  have img: "map_spmf (\<lambda>u. e + u) (uniform_noise S) = spmf_of_set ?Y"
    unfolding uniform_noise_def by (simp add: add.commute)
  have cX: "card ?X = nat (2 * S + 1)" by simp
  have cY: "card ?Y = card ?X" by simp
  have sd: "sd_close (real (card (?Y - ?X)) / real (card ?X)) (spmf_of_set ?Y) (spmf_of_set ?X)"
    by (rule sd_close_spmf_of_set) (use S in simp_all)
  have "real (card (?Y - ?X)) / real (card ?X) \<le> real_of_int \<bar>e\<bar> / real_of_int (2 * S + 1)"
  proof -
    have le: "real (card (?Y - ?X)) \<le> real_of_int \<bar>e\<bar>"
      using card_shift_diff[of "- S" e S] by linarith
    have cXr: "real (card ?X) = real_of_int (2 * S + 1)" using S by simp
    show ?thesis unfolding cXr using le S by (intro divide_right_mono) simp_all
  qed
  then have "sd_close (real_of_int \<bar>e\<bar> / real_of_int (2 * S + 1)) (spmf_of_set ?Y) (spmf_of_set ?X)"
    by (rule sd_close_mono[OF sd])
  then show ?thesis
    unfolding img unfolding uniform_noise_def .
qed

end
