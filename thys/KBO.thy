theory KBO
  imports Simplification_Orders
begin

section \<open>Knuth-Bendix orders\<close>

text \<open>Baader \& Nipkow, Section 5.4.4. Since our terms are not restricted to a signature, a
  function symbol of the book corresponds to a pair \<open>(f, n)\<close> of a symbol and an arity: the
  precedence \<open>pr\<close> and the weight \<open>w\<close> are defined on such pairs, and the root symbol of
  \<open>Fun f ts\<close> is \<open>(f, length ts)\<close>. All variables have the weight \<open>w\<^sub>0\<close>.\<close>

subsection \<open>Weights and variable occurrences\<close>

fun vcount :: "'v \<Rightarrow> ('f, 'v) term \<Rightarrow> nat" where
  "vcount x (Var y) = (if x = y then 1 else 0)"
| "vcount x (Fun f ts) = sum_list (map (vcount x) ts)"

fun weight :: "('f \<times> nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> ('f, 'v) term \<Rightarrow> real" where
  "weight w w0 (Var x) = w0"
| "weight w w0 (Fun f ts) = w (f, length ts) + sum_list (map (weight w w0) ts)"

lemma sum_list_pos_nat: "0 < sum_list (map g xs) \<longleftrightarrow> (\<exists>x \<in> set xs. 0 < g x)"
  for g :: "'a \<Rightarrow> nat"
  by (induct xs) auto

lemma sum_list_member_le: "u \<in> set ts \<Longrightarrow> (\<And>t. t \<in> set ts \<Longrightarrow> 0 \<le> g t) \<Longrightarrow> g u \<le> sum_list (map g ts)"
  for g :: "'a \<Rightarrow> real"
proof (induct ts)
  case (Cons t ts)
  have "0 \<le> g t" using Cons.prems(2) by simp
  have "0 \<le> sum_list (map g ts)" using Cons.prems(2) by (intro sum_list_nonneg) auto
  show ?case
  proof (cases "u = t")
    case True
    with \<open>0 \<le> sum_list (map g ts)\<close> show ?thesis by simp
  next
    case False
    with Cons have "g u \<le> sum_list (map g ts)" by auto
    with \<open>0 \<le> g t\<close> show ?thesis by simp
  qed
qed simp

lemma vcount_pos_iff: "0 < vcount x t \<longleftrightarrow> x \<in> vars t"
  by (induct t) (auto simp: sum_list_pos_nat)

text \<open>A sum over a list of sums over a finite set.\<close>

lemma sum_list_sum_swap:
  "sum_list (map (\<lambda>t. \<Sum>x \<in> V. g x t) ts) = (\<Sum>x \<in> V. sum_list (map (g x) ts))"
  for g :: "'a \<Rightarrow> 'b \<Rightarrow> 'c :: comm_monoid_add"
  by (induct ts) (simp_all add: sum.distrib)

text \<open>A function that adds up a contribution of every symbol changes under a substitution
  by the occurrences of the variables. This covers both \<open>w(t)\<close> and \<open>|t|\<^sub>x\<close>.\<close>

lemma additive_subst:
  fixes h :: "('f, 'v) term \<Rightarrow> 'a :: comm_ring_1"
  assumes h: "\<And>f ts. h (Fun f ts) = c f (length ts) + sum_list (map h ts)"
    and V: "vars s \<subseteq> V" "finite V"
  shows "h (\<sigma> \<cdot> s) = h s + (\<Sum>x \<in> V. of_nat (vcount x s) * (h (\<sigma> x) - h (Var x)))"
  using V(1)
proof (induct s)
  case (Var y)
  then have "y \<in> V" by simp
  then show ?case
    using V(2) by (simp add: if_distrib[of "\<lambda>a. of_nat a * _"] cong: if_cong)
next
  case (Fun f ts)
  let ?D = "\<lambda>x. h (\<sigma> x) - h (Var x)"
  have "sum_list (map (\<lambda>t. h (\<sigma> \<cdot> t)) ts) =
      sum_list (map (\<lambda>t. h t + (\<Sum>x \<in> V. of_nat (vcount x t) * ?D x)) ts)"
    using Fun by (intro arg_cong[where f = sum_list] map_cong) auto
  also have "\<dots> = sum_list (map h ts) + (\<Sum>x \<in> V. of_nat (vcount x (Fun f ts)) * ?D x)"
    by (simp add: sum_list_addf sum_list_sum_swap sum_list_of_nat[symmetric] sum_list_mult_const
        comp_def)
  finally show ?case by (simp add: h comp_def algebra_simps)
qed

lemma vcount_subst:
  assumes "vars s \<subseteq> V" and "finite V"
  shows "vcount y (\<sigma> \<cdot> s) = (\<Sum>x \<in> V. vcount x s * vcount y (\<sigma> x))"
  using assms
proof (induct s)
  case (Var z)
  then show ?case by (simp add: if_distrib[of "\<lambda>a. a * _"] cong: if_cong)
next
  case (Fun f ts)
  have "sum_list (map (\<lambda>t. vcount y (\<sigma> \<cdot> t)) ts) =
      sum_list (map (\<lambda>t. \<Sum>x \<in> V. vcount x t * vcount y (\<sigma> x)) ts)"
    using Fun by (intro arg_cong[where f = sum_list] map_cong) auto
  then show ?case by (simp add: comp_def sum_list_sum_swap sum_list_mult_const)
qed

subsection \<open>The order\<close>

text \<open>The variable condition \<open>|s|\<^sub>x \<ge> |t|\<^sub>x\<close> for all variables \<open>x\<close>.\<close>

definition vc :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" where
  "vc s t \<longleftrightarrow> (\<forall>x. vcount x t \<le> vcount x s)"

text \<open>\<open>f\<^sup>n(t)\<close>.\<close>

definition iter :: "'f \<Rightarrow> nat \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term" where
  "iter f n = (\<lambda>u. Fun f [u]) ^^ n"

lemma iter_0 [simp]: "iter f 0 t = t"
  and iter_Suc: "iter f (Suc n) t = Fun f [iter f n t]"
  by (simp_all add: iter_def)

lemma iter_Suc': "iter f (Suc n) t = iter f n (Fun f [t])"
  by (induct n) (simp_all add: iter_Suc)

text \<open>Definition 5.4.18, for a precedence \<open>pr\<close>, a weight function \<open>w\<close> on symbols and the
  weight \<open>w\<^sub>0\<close> of variables.\<close>

inductive kbo_gt :: "('f \<times> nat) rel \<Rightarrow> ('f \<times> nat \<Rightarrow> real) \<Rightarrow> real \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool"
  for pr w w0 where
  kbo1: "vc s t \<Longrightarrow> weight w w0 t < weight w w0 s \<Longrightarrow> kbo_gt pr w w0 s t"
| kbo2a: "w (f, 1) = 0 \<Longrightarrow> 0 < n \<Longrightarrow> vc (iter f n (Var x)) (Var x) \<Longrightarrow>
    weight w w0 (iter f n (Var x)) = weight w w0 (Var x) \<Longrightarrow> kbo_gt pr w w0 (iter f n (Var x)) (Var x)"
| kbo2b: "vc (Fun f ss) (Fun g ts) \<Longrightarrow> weight w w0 (Fun f ss) = weight w w0 (Fun g ts) \<Longrightarrow>
    ((f, length ss), (g, length ts)) \<in> pr \<Longrightarrow> kbo_gt pr w w0 (Fun f ss) (Fun g ts)"
| kbo2c: "vc (Fun f ss) (Fun f ts) \<Longrightarrow> weight w w0 (Fun f ss) = weight w w0 (Fun f ts) \<Longrightarrow>
    length ss = length ts \<Longrightarrow> i < length ss \<Longrightarrow> \<forall>j < i. ss ! j = ts ! j \<Longrightarrow>
    kbo_gt pr w w0 (ss ! i) (ts ! i) \<Longrightarrow> kbo_gt pr w w0 (Fun f ss) (Fun f ts)"

text \<open>The weight function is admissible for the precedence \<open>pr\<close> if (1) variables have a
  positive weight \<open>w\<^sub>0\<close>, constants weigh at least \<open>w\<^sub>0\<close>, and all weights are non-negative,
  and (2) a unary symbol of weight \<open>0\<close> is greater than all other symbols.\<close>

locale kbo =
  fixes pr :: "('f \<times> nat) rel" and w :: "'f \<times> nat \<Rightarrow> real" and w0 :: real
  assumes po: "partial_ordering pr"
    and w0_pos: "0 < w0"
    and w_nonneg: "\<And>g. 0 \<le> w g"
    and w_const: "\<And>c. w0 \<le> w (c, 0)"
    and w_unary: "\<And>f g. w (f, 1) = 0 \<Longrightarrow> g \<noteq> (f, 1) \<Longrightarrow> ((f, 1), g) \<in> pr"
begin

abbreviation wt :: "('f, 'v) term \<Rightarrow> real" where
  "wt \<equiv> weight w w0"

abbreviation gt :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<succ>\<close> 50) where
  "s \<succ> t \<equiv> kbo_gt pr w w0 s t"

definition kbo_rel :: "('f, 'v) term rel" where
  "kbo_rel = {(s, t). s \<succ> t}"

lemma pr_irrefl: "(g, g) \<notin> pr"
  using po by (cases g) (simp add: partial_ordering_def irrefl_def)

lemma pr_trans: "(f, g) \<in> pr \<Longrightarrow> (g, h) \<in> pr \<Longrightarrow> (f, h) \<in> pr"
  using po by (auto simp: partial_ordering_def dest: transD)

lemma pr_asym: "(f, g) \<in> pr \<Longrightarrow> (g, f) \<notin> pr"
  using pr_irrefl pr_trans by blast

lemma vc_refl [simp]: "vc s s"
  by (simp add: vc_def)

lemma vc_trans: "vc r s \<Longrightarrow> vc s t \<Longrightarrow> vc r t"
  unfolding vc_def using le_trans by blast

lemma gt_vc: "s \<succ> t \<Longrightarrow> vc s t"
  by (induct rule: kbo_gt.induct) simp_all

lemma gt_wt: "s \<succ> t \<Longrightarrow> wt t \<le> wt s"
  by (induct rule: kbo_gt.induct) simp_all

subsection \<open>Lemma 5.4.21\<close>

text \<open>(1) Every term weighs at least \<open>w\<^sub>0 > 0\<close>.\<close>

lemma wt_ge_w0: "w0 \<le> wt t"
proof (induct t)
  case (Fun f ts)
  show ?case
  proof (cases ts)
    case Nil
    then show ?thesis using w_const[of f] by simp
  next
    case (Cons t ts')
    have "0 \<le> sum_list (map wt ts')"
      using Fun w0_pos by (intro sum_list_nonneg) (fastforce simp: Cons)
    then show ?thesis using Fun[of t] w_nonneg[of "(f, length ts)"] by (simp add: Cons)
  qed
qed simp

lemma wt_pos: "0 < wt t"
  using wt_ge_w0[of t] w0_pos by linarith

lemma wt_arg: "u \<in> set ts \<Longrightarrow> wt u \<le> wt (Fun f ts)"
proof -
  assume "u \<in> set ts"
  then have "wt u \<le> sum_list (map wt ts)"
    by (rule sum_list_member_le) (auto intro: less_imp_le wt_pos)
  then show ?thesis using w_nonneg[of "(f, length ts)"] by simp
qed

lemma supteq_wt: "s \<unrhd> t \<Longrightarrow> wt t \<le> wt s"
proof (induct s)
  case (Fun f ss)
  show ?case
  proof (cases "Fun f ss = t")
    case False
    with Fun.prems obtain u where u: "u \<in> set ss" "u \<unrhd> t"
      by (auto simp: supteq_iff_supt_or_eq Fun_supt_iff)
    with Fun.hyps have "wt t \<le> wt u" by blast
    also have "\<dots> \<le> wt (Fun f ss)" using u(1) by (rule wt_arg)
    finally show ?thesis .
  qed simp
qed simp

lemma vcount_arg: "u \<in> set ts \<Longrightarrow> vcount x u \<le> vcount x (Fun f ts)"
  by (simp add: member_le_sum_list)

lemma supteq_vc: "s \<unrhd> t \<Longrightarrow> vc s t"
proof (induct s)
  case (Fun f ss)
  show ?case
  proof (cases "Fun f ss = t")
    case False
    with Fun.prems obtain u where u: "u \<in> set ss" "u \<unrhd> t"
      by (auto simp: supteq_iff_supt_or_eq Fun_supt_iff)
    with Fun.hyps have "vc u t" by blast
    moreover have "vcount x u \<le> vcount x (Fun f ss)" for x using u(1) by (rule vcount_arg)
    ultimately show ?thesis unfolding vc_def using le_trans by blast
  qed simp
qed simp

text \<open>(2) If \<open>w(s) = w(t)\<close> for a proper subterm \<open>t\<close> of \<open>s\<close>, then \<open>s = f\<^sup>k(t)\<close> for the unique
  unary symbol \<open>f\<close> of weight \<open>0\<close>.\<close>

lemma unique_unary_zero: "w (f, 1) = 0 \<Longrightarrow> w (g, 1) = 0 \<Longrightarrow> f = g"
proof (rule ccontr)
  assume "w (f, 1) = 0" "w (g, 1) = 0" "f \<noteq> g"
  then have "((f, 1), (g, 1)) \<in> pr" "((g, 1), (f, 1)) \<in> pr"
    using w_unary[of f "(g, 1)"] w_unary[of g "(f, 1)"] by auto
  then show False using pr_asym by blast
qed

lemma wt_supt_eq:
  assumes "s \<rhd> t" and "wt s = wt t"
  shows "\<exists>f k. w (f, 1) = 0 \<and> 0 < k \<and> s = iter f k t"
  using assms
proof (induct s)
  case (Fun f ss)
  then obtain u where u: "u \<in> set ss" "u \<unrhd> t" by (auto simp: Fun_supt_iff)
  have "wt t \<le> wt u" using supteq_wt[OF u(2)] .
  have one: "ss = [u]" and wf: "w (f, 1) = 0"
  proof -
    obtain i where i: "i < length ss" "ss ! i = u" using u(1) by (auto simp: in_set_conv_nth)
    have "wt (Fun f ss) = w (f, length ss) + sum_list (map wt ss)" by simp
    also have "sum_list (map wt ss) = wt u + sum_list (map wt (take i ss @ drop (Suc i) ss))"
      using i by (subst id_take_nth_drop[OF i(1)]) (simp add: algebra_simps)
    finally have eq: "wt (Fun f ss) = w (f, length ss) + wt u + sum_list (map wt (take i ss @ drop (Suc i) ss))"
      by simp
    have rest: "0 \<le> sum_list (map wt (take i ss @ drop (Suc i) ss))"
      by (intro sum_list_nonneg) (auto intro: less_imp_le wt_pos)
    have "take i ss @ drop (Suc i) ss = []"
    proof (rule ccontr)
      assume "take i ss @ drop (Suc i) ss \<noteq> []"
      then obtain v where "v \<in> set (take i ss @ drop (Suc i) ss)" by (meson list.set_sel(1))
      then have "wt v \<le> sum_list (map wt (take i ss @ drop (Suc i) ss))"
        by (rule sum_list_member_le) (auto intro: less_imp_le wt_pos)
      then have "wt u < wt (Fun f ss)" using eq wt_pos[of v] w_nonneg[of "(f, length ss)"] by simp
      with Fun.prems \<open>wt t \<le> wt u\<close> show False by simp
    qed
    then have "length ss = 1" using i(1) by (cases ss) auto
    then show "ss = [u]" using u(1) by (cases ss) auto
    then show "w (f, 1) = 0"
      using eq rest Fun.prems \<open>wt t \<le> wt u\<close> w_nonneg[of "(f, 1)"] \<open>take i ss @ drop (Suc i) ss = []\<close>
      by simp
  qed
  show ?case
  proof (cases "u = t")
    case True
    then show ?thesis using one wf by (intro exI[of _ f] exI[of _ 1]) (simp add: iter_def)
  next
    case False
    with u have "u \<rhd> t" by (simp add: supteq_iff_supt_or_eq)
    moreover have "wt u = wt t" using Fun.prems one wf by simp
    ultimately obtain g k where "w (g, 1) = 0" "0 < k" "u = iter g k t"
      using Fun.hyps[OF u(1)] by blast
    moreover have "g = f" using unique_unary_zero[OF \<open>w (g, 1) = 0\<close> wf] .
    ultimately show ?thesis using one wf
      by (intro exI[of _ f] exI[of _ "Suc k"]) (simp add: iter_Suc)
  qed
qed simp

lemma vc_iter: "vc (iter f k t) t" and wt_iter: "w (f, 1) = 0 \<Longrightarrow> wt (iter f k t) = wt t"
  by (induct k) (simp_all add: iter_Suc vc_def)

lemma iter_Var: "0 < k \<Longrightarrow> iter f k t \<noteq> t"
proof
  assume "0 < k" "iter f k t = t"
  have "term_size (iter f k t) = term_size t + k" by (induct k) (simp_all add: iter_Suc)
  with \<open>0 < k\<close> \<open>iter f k t = t\<close> show False by simp
qed

text \<open>\<open>f\<^sup>k(t) \<succ> t\<close> for the unary symbol \<open>f\<close> of weight \<open>0\<close>; this is the inductive argument in the
  first case of the proof of Lemma 5.4.24.\<close>

lemma gt_iter: "w (f, 1) = 0 \<Longrightarrow> 0 < k \<Longrightarrow> iter f k t \<succ> t"
proof (induct t arbitrary: k)
  case (Var x)
  then show ?case by (intro kbo2a vc_iter wt_iter)
next
  case (Fun g ts)
  have vc: "vc (iter f k (Fun g ts)) (Fun g ts)" and wt: "wt (iter f k (Fun g ts)) = wt (Fun g ts)"
    using vc_iter wt_iter[OF Fun.prems(1)] by blast+
  obtain k' where k: "k = Suc k'" using Fun.prems(2) by (cases k) auto
  show ?case
  proof (cases "(g, length ts) = (f, 1)")
    case False
    then have "((f, 1), (g, length ts)) \<in> pr" using w_unary[OF Fun.prems(1)] by blast
    then show ?thesis using vc wt by (simp add: k iter_Suc kbo2b)
  next
    case True
    then obtain t' where ts: "ts = [t']" "g = f" by (cases ts) auto
    have "iter f (Suc k') t' \<succ> t'" using Fun.hyps[of t' "Suc k'"] Fun.prems ts by simp
    then have "[iter f k' (Fun f [t'])] ! 0 \<succ> ts ! 0" by (simp add: ts iter_Suc')
    then show ?thesis using vc wt unfolding k iter_Suc ts(2)
      by (intro kbo2c[where i = 0]) (simp_all add: ts)
  qed
qed

text \<open>The subterm property, from (1) and (2).\<close>

lemma gt_supt: "s \<rhd> t \<Longrightarrow> s \<succ> t"
proof -
  assume st: "s \<rhd> t"
  then have vc: "vc s t" and "wt t \<le> wt s"
    using supteq_vc supteq_wt supt_imp_supteq by blast+
  then consider "wt t < wt s" | "wt s = wt t" by linarith
  then show "s \<succ> t"
  proof cases
    case 1
    then show ?thesis using vc by (rule kbo_gt.kbo1[rotated])
  next
    case 2
    then obtain f k where "w (f, 1) = 0" "0 < k" "s = iter f k t"
      using wt_supt_eq[OF st] by blast
    then show ?thesis using gt_iter by blast
  qed
qed

text \<open>(3) A variable is not greater than any term.\<close>

lemma not_Var_gt: "\<not> Var x \<succ> s"
proof
  assume "Var x \<succ> s"
  then show False
  proof (cases rule: kbo_gt.cases)
    case kbo1
    then show False using wt_ge_w0[of s] by simp
  next
    case (kbo2a f n y)
    then show False by (cases n) (auto simp: iter_Suc)
  qed
qed

text \<open>(4) A term \<open>s \<noteq> x\<close> containing \<open>x\<close> is greater than \<open>x\<close>.\<close>

lemma gt_Var: "x \<in> vars s \<Longrightarrow> s \<noteq> Var x \<Longrightarrow> s \<succ> Var x"
  using supteq_Var_vars[of x s] gt_supt[of s "Var x"] by (auto simp: supteq_iff_supt_or_eq)

subsection \<open>Lemma 5.4.22: \<open>\<succ>\<close> is a strict order\<close>

lemma gt_irrefl: "\<not> s \<succ> s"
proof (induct s)
  case (Var x)
  then show ?case by (simp add: not_Var_gt)
next
  case (Fun f ss)
  show ?case
  proof
    assume "Fun f ss \<succ> Fun f ss"
    then show False
      by (cases rule: kbo_gt.cases) (auto simp: pr_irrefl dest: Fun[OF nth_mem])
  qed
qed

lemma gt_trans: "r \<succ> s \<Longrightarrow> s \<succ> t \<Longrightarrow> r \<succ> t"
proof (induct r arbitrary: s t)
  case (Var x)
  then show ?case by (simp add: not_Var_gt)
next
  case (Fun f rs)
  note IH = Fun.hyps and rs = Fun.prems(1) and st = Fun.prems(2)
  have vc: "vc (Fun f rs) t" using vc_trans gt_vc rs st by blast
  have wts: "wt s \<le> wt (Fun f rs)" "wt t \<le> wt s" using gt_wt rs st by blast+
  show ?case
  proof (cases "wt t < wt (Fun f rs)")
    case True
    then show ?thesis using vc by (rule kbo_gt.kbo1[rotated])
  next
    case False
    with wts have eq1: "wt (Fun f rs) = wt s" and eq2: "wt s = wt t" by linarith+
    show ?thesis
    proof (cases t)
      case (Var x)
      \<comment> \<open>\<open>s \<succ> t\<close> is an instance of (KBO2a), or of (KBO1) with equal weights: in any case \<open>x\<close>
        occurs in \<open>r\<close> and \<open>r \<noteq> x\<close>.\<close>
      have "x \<in> vars s" using gt_vc[OF st] Var vcount_pos_iff[of x] unfolding vc_def
        by (metis vcount.simps(1) less_le_trans zero_less_one)
      then have "x \<in> vars (Fun f rs)" using gt_vc[OF rs] vcount_pos_iff[of x] unfolding vc_def
        by (metis less_le_trans)
      then show ?thesis using Var by (simp add: gt_Var)
    next
      case (Fun h ts)
      obtain g ss where s: "s = Fun g ss" by (cases s) (use st in \<open>auto simp: not_Var_gt\<close>)
      \<comment> \<open>Both steps are instances of (KBO2b) or (KBO2c).\<close>
      have rs': "((f, length rs), (g, length ss)) \<in> pr \<or> (f = g \<and> length rs = length ss \<and>
          (\<exists>i < length rs. (\<forall>j < i. rs ! j = ss ! j) \<and> rs ! i \<succ> ss ! i))"
        using rs eq1 unfolding s by (cases rule: kbo_gt.cases) auto
      have st': "((g, length ss), (h, length ts)) \<in> pr \<or> (g = h \<and> length ss = length ts \<and>
          (\<exists>i < length ss. (\<forall>j < i. ss ! j = ts ! j) \<and> ss ! i \<succ> ts ! i))"
        using st eq2 unfolding s Fun by (cases rule: kbo_gt.cases) auto
      show ?thesis
      proof (cases "((f, length rs), (h, length ts)) \<in> pr")
        case True
        then show ?thesis using vc eq1 eq2 unfolding Fun by (intro kbo2b) auto
      next
        case False
        with rs' st' pr_trans have fgh: "f = g" "g = h" "length rs = length ss" "length ss = length ts"
          by metis+
        from rs' st' False obtain i k where i: "i < length rs" "\<forall>j < i. rs ! j = ss ! j" "rs ! i \<succ> ss ! i"
          and k: "k < length ss" "\<forall>j < k. ss ! j = ts ! j" "ss ! k \<succ> ts ! k"
          using fgh by (auto simp: pr_irrefl)
        have fh: "f = h" using fgh by simp
        have vc': "vc (Fun h rs) (Fun h ts)" and eq': "wt (Fun h rs) = wt (Fun h ts)"
          using vc eq1 eq2 unfolding Fun fh by simp_all
        consider "i < k" | "k < i" | "i = k" by linarith
        then show ?thesis
        proof cases
          case 1
          with i k fgh show ?thesis using vc' eq' unfolding Fun fh
            by (intro kbo_gt.kbo2c[where i = i]) auto
        next
          case 2
          with i k fgh show ?thesis using vc' eq' unfolding Fun fh
            by (intro kbo_gt.kbo2c[where i = k]) auto
        next
          case 3
          have "rs ! i \<succ> ts ! i" using IH[of "rs ! i" "ss ! i" "ts ! i"] i k 3 by auto
          with i k 3 fgh show ?thesis using vc' eq' unfolding Fun fh
            by (intro kbo_gt.kbo2c[where i = i]) auto
        qed
      qed
    qed
  qed
qed

subsection \<open>Lemma 5.4.23: compatibility with \<open>\<Sigma>\<close>-operations\<close>

lemma gt_ops: "s \<succ> t \<Longrightarrow> Fun f (us @ s # vs) \<succ> Fun f (us @ t # vs)"
proof -
  assume st: "s \<succ> t"
  have vc: "vc (Fun f (us @ s # vs)) (Fun f (us @ t # vs))"
    using gt_vc[OF st] by (simp add: vc_def)
  show ?thesis
  proof (cases "wt t < wt s")
    case True
    then show ?thesis using vc by (intro kbo_gt.kbo1) auto
  next
    case False
    then have "wt s = wt t" using gt_wt[OF st] by linarith
    then show ?thesis using vc st
      by (intro kbo2c[where i = "length us"]) (auto simp: nth_append)
  qed
qed

subsection \<open>Lemma 5.4.24: closure under substitutions\<close>

lemma vc_subst: "vc s t \<Longrightarrow> vc (\<sigma> \<cdot> s) (\<sigma> \<cdot> t)"
proof -
  assume vc: "vc s t"
  let ?V = "vars s \<union> vars t"
  have "vcount y (\<sigma> \<cdot> t) \<le> vcount y (\<sigma> \<cdot> s)" for y
  proof -
    have "vcount y (\<sigma> \<cdot> t) = (\<Sum>x \<in> ?V. vcount x t * vcount y (\<sigma> x))"
      by (rule vcount_subst) auto
    also have "\<dots> \<le> (\<Sum>x \<in> ?V. vcount x s * vcount y (\<sigma> x))"
      using vc by (intro sum_mono mult_right_mono) (auto simp: vc_def)
    also have "\<dots> = vcount y (\<sigma> \<cdot> s)"
      by (rule vcount_subst[symmetric]) auto
    finally show ?thesis .
  qed
  then show ?thesis by (simp add: vc_def)
qed

lemma wt_subst:
  assumes "vc s t"
  shows "wt (\<sigma> \<cdot> s) - wt (\<sigma> \<cdot> t) \<ge> wt s - wt t"
proof -
  let ?V = "vars s \<union> vars t"
  have h: "\<And>f ts. wt (Fun f ts) = w (f, length ts) + sum_list (map wt ts)" by simp
  have "wt (\<sigma> \<cdot> s) - wt (\<sigma> \<cdot> t) = wt s - wt t +
      (\<Sum>x \<in> ?V. (real (vcount x s) - real (vcount x t)) * (wt (\<sigma> x) - w0))"
    by (simp add: additive_subst[OF h, of s ?V] additive_subst[OF h, of t ?V]
        sum_subtractf[symmetric] algebra_simps)
  moreover have "0 \<le> (\<Sum>x \<in> ?V. (real (vcount x s) - real (vcount x t)) * (wt (\<sigma> x) - w0))"
    using assms wt_ge_w0 by (intro sum_nonneg mult_nonneg_nonneg) (auto simp: vc_def)
  ultimately show ?thesis by linarith
qed

lemma gt_subst: "s \<succ> t \<Longrightarrow> \<sigma> \<cdot> s \<succ> \<sigma> \<cdot> t"
proof (induct rule: kbo_gt.induct)
  case (kbo1 s t)
  then show ?case using wt_subst[OF kbo1(1), of \<sigma>] vc_subst[OF kbo1(1)]
    by (intro kbo_gt.kbo1) auto
next
  case (kbo2a f n x)
  have "\<sigma> \<cdot> iter f n (Var x) = iter f n (\<sigma> x)"
    by (induct n) (simp_all add: iter_Suc)
  then show ?case using gt_iter[OF kbo2a(1,2)] by simp
next
  case (kbo2b f ss g ts)
  have vc: "vc (\<sigma> \<cdot> Fun f ss) (\<sigma> \<cdot> Fun g ts)" using vc_subst[OF kbo2b(1)] .
  have "wt (\<sigma> \<cdot> Fun g ts) \<le> wt (\<sigma> \<cdot> Fun f ss)" using wt_subst[OF kbo2b(1), of \<sigma>] kbo2b(2) by simp
  then consider "wt (\<sigma> \<cdot> Fun g ts) < wt (\<sigma> \<cdot> Fun f ss)" | "wt (\<sigma> \<cdot> Fun f ss) = wt (\<sigma> \<cdot> Fun g ts)"
    by linarith
  then show ?case
  proof cases
    case 1
    then show ?thesis using vc by (rule kbo_gt.kbo1[rotated])
  next
    case 2
    then show ?thesis using vc kbo2b(3) unfolding subst_apply.simps by (intro kbo_gt.kbo2b) auto
  qed
next
  case (kbo2c f ss ts i)
  have vc: "vc (\<sigma> \<cdot> Fun f ss) (\<sigma> \<cdot> Fun f ts)" using vc_subst[OF kbo2c(1)] .
  have "wt (\<sigma> \<cdot> Fun f ts) \<le> wt (\<sigma> \<cdot> Fun f ss)" using wt_subst[OF kbo2c(1), of \<sigma>] kbo2c(2) by simp
  then consider "wt (\<sigma> \<cdot> Fun f ts) < wt (\<sigma> \<cdot> Fun f ss)" | "wt (\<sigma> \<cdot> Fun f ss) = wt (\<sigma> \<cdot> Fun f ts)"
    by linarith
  then show ?case
  proof cases
    case 1
    then show ?thesis using vc by (rule kbo_gt.kbo1[rotated])
  next
    case 2
    then show ?thesis using vc kbo2c unfolding subst_apply.simps
      by (intro kbo_gt.kbo2c[where i = i]) auto
  qed
qed

subsection \<open>Theorem 5.4.20\<close>

theorem kbo_simplification_order: "simplification_order kbo_rel"
  unfolding simplification_order_def rewrite_order_def partial_ordering_def rewrite_relation_def
    subterm_property_def compatible_ops_def closed_subst_def kbo_rel_def
  by (auto simp: irrefl_def trans_def gt_irrefl intro: gt_trans gt_ops gt_subst gt_supt)

end

subsection \<open>Proposition 5.4.19\<close>

text \<open>Without condition (2) of admissibility, the Knuth-Bendix order does not have the
  subterm property. We state this for the relation of Definition 5.4.18 with an arbitrary
  weight function: if \<open>w(f) = 0\<close> for a unary \<open>f\<close> and \<open>f\<close> is not greater than \<open>g\<close>, then \<open>f(t) \<succ> t\<close> fails for every
  term \<open>t\<close> with root \<open>g\<close>.\<close>

proposition kbo_no_subterm_property:
  fixes pr :: "('f \<times> nat) rel" and w :: "'f \<times> nat \<Rightarrow> real"
  assumes "w (f, 1) = 0" and "(g, length ts) \<noteq> (f, 1)" and "((f, 1), (g, length ts)) \<notin> pr"
  shows "\<not> kbo_gt pr w w0 (Fun f [Fun g ts]) (Fun g ts)"
proof
  assume "kbo_gt pr w w0 (Fun f [Fun g ts]) (Fun g ts)"
  then show False
    using assms by (cases rule: kbo_gt.cases) auto
qed

subsection \<open>Example 5.4.25\<close>

text \<open>The system below has reductions whose length cannot be bounded by a primitive
  recursive function, so no polynomial order shows its termination. The Knuth-Bendix order
  with \<open>s > +\<close>, \<open>w(s) = w(+) = 0\<close> and \<open>w\<^sub>0 = 1\<close> does. As before, the symbols at other arities
  must be weighted too: they get weight \<open>1\<close>, and \<open>s\<close> (unary) is greater than every other
  symbol.\<close>

datatype sym_5_4_25 = Plus | Succ

definition w_5_4_25 :: "sym_5_4_25 \<times> nat \<Rightarrow> real" where
  "w_5_4_25 g = (if g = (Succ, 1) \<or> g = (Plus, 2) then 0 else 1)"

definition pr_5_4_25 :: "(sym_5_4_25 \<times> nat) rel" where
  "pr_5_4_25 = {((Succ, 1), g) | g. g \<noteq> (Succ, 1)}"

interpretation kbo_5_4_25: kbo pr_5_4_25 w_5_4_25 1
proof
  show "partial_ordering pr_5_4_25"
    by (auto simp: partial_ordering_def pr_5_4_25_def irrefl_def trans_def)
  show "w_5_4_25 (f, 1) = 0 \<Longrightarrow> g \<noteq> (f, 1) \<Longrightarrow> ((f, 1), g) \<in> pr_5_4_25" for f g
    by (cases f; cases g) (auto simp: w_5_4_25_def pr_5_4_25_def)
qed (auto simp: w_5_4_25_def)

text \<open>\<open>s(x) + (y + z) \<rightarrow> x + (s(y) + z)\<close> and \<open>s(x\<^sub>1) + (x\<^sub>2 + (x\<^sub>3 + x\<^sub>4)) \<rightarrow> x\<^sub>1 + (x\<^sub>3 + (x\<^sub>2 + x\<^sub>4))\<close>.\<close>

definition R_5_4_25 :: "(sym_5_4_25, nat) term rel" where
  "R_5_4_25 = {
    (Fun Plus [Fun Succ [Var 1], Fun Plus [Var 2, Var 3]],
     Fun Plus [Var 1, Fun Plus [Fun Succ [Var 2], Var 3]]),
    (Fun Plus [Fun Succ [Var 1], Fun Plus [Var 2, Fun Plus [Var 3, Var 4]]],
     Fun Plus [Var 1, Fun Plus [Var 3, Fun Plus [Var 2, Var 4]]])}"

lemma R_5_4_25_kbo: "R_5_4_25 \<subseteq> kbo_5_4_25.kbo_rel"
proof -
  have s: "kbo_gt pr_5_4_25 w_5_4_25 1 (Fun Succ [Var 1]) (Var 1)"
    by (rule kbo_5_4_25.gt_supt) (simp add: Fun_supt_iff)
  have "kbo_gt pr_5_4_25 w_5_4_25 1 (Fun Plus [Fun Succ [Var 1], Fun Plus [Var 2, Var 3]])
      (Fun Plus [Var 1, Fun Plus [Fun Succ [Var 2], Var 3]])"
    using s by (intro kbo_gt.kbo2c[where i = 0]) (auto simp: vc_def w_5_4_25_def)
  moreover have "kbo_gt pr_5_4_25 w_5_4_25 1
      (Fun Plus [Fun Succ [Var 1], Fun Plus [Var 2, Fun Plus [Var 3, Var 4]]])
      (Fun Plus [Var 1, Fun Plus [Var 3, Fun Plus [Var 2, Var 4]]])"
    using s by (intro kbo_gt.kbo2c[where i = 0]) (auto simp: vc_def w_5_4_25_def)
  ultimately show ?thesis unfolding R_5_4_25_def kbo_5_4_25.kbo_rel_def by blast
qed

interpretation trs_5_4_25: TRS R_5_4_25
  by unfold_locales (auto simp: R_5_4_25_def rewrite_rule_def)

theorem R_5_4_25_terminating: "ARS.is_terminating (rstep R_5_4_25)"
  using trs_5_4_25.simplification_order_terminating[OF _ kbo_5_4_25.kbo_simplification_order
      R_5_4_25_kbo]
  by (simp add: R_5_4_25_def)

end
