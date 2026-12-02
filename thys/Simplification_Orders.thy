theory Simplification_Orders
  imports Kruskal Interpretation_Method "HOL.Real"
begin

section \<open>Simplification orders\<close>

text \<open>Baader \& Nipkow, Section 5.4, up to Section 5.4.1.\<close>

subsection \<open>Definition and the subterm property\<close>

text \<open>Definition 5.4.1: a simplification order is a rewrite order with the subterm property.\<close>

definition subterm_property :: "('f, 'v) term rel \<Rightarrow> bool" where
  "subterm_property r \<longleftrightarrow> (\<forall>s t. s \<rhd> t \<longrightarrow> s \<succ>\<^sub>r t)"

definition simplification_order :: "('f, 'v) term rel \<Rightarrow> bool" where
  "simplification_order r \<longleftrightarrow> rewrite_order r \<and> subterm_property r"

lemma simplification_order_rewrite_order: "simplification_order r \<Longrightarrow> rewrite_order r"
  by (simp add: simplification_order_def)

lemma simplification_order_supt: "simplification_order r \<Longrightarrow> s \<rhd> t \<Longrightarrow> s \<succ>\<^sub>r t"
  by (simp add: simplification_order_def subterm_property_def)

text \<open>Exercise 5.13: for a rewrite order, the subterm property follows from
  \<open>f(x\<^sub>1, \<dots>, x\<^sub>n) > x\<^sub>i\<close> for distinct variables \<open>x\<^sub>1, \<dots>, x\<^sub>n\<close>, provided there are infinitely
  many variables.\<close>

lemma subterm_propertyI:
  assumes ro: "rewrite_order r" and inf: "infinite (UNIV :: 'v set)"
    and var: "\<And>f (xs :: 'v list) i. distinct xs \<Longrightarrow> i < length xs \<Longrightarrow>
      Fun f (map Var xs) \<succ>\<^sub>r Var (xs ! i)"
  shows "subterm_property (r :: ('f, 'v) term rel)"
proof -
  have arg: "Fun f ts \<succ>\<^sub>r ts ! i" if "i < length ts" for f ts i
  proof -
    obtain B :: "'v set" where "finite B" "card B = length ts"
      using infinite_arbitrarily_large[OF inf] by blast
    then obtain xs :: "'v list" where xs: "distinct xs" "length xs = length ts"
      by (metis distinct_card finite_distinct_list)
    define \<sigma> :: "('f, 'v) subst" where "\<sigma> x = (case map_of (zip xs ts) x of Some t \<Rightarrow> t | None \<Rightarrow> Var x)" for x
    have \<sigma>: "\<sigma> (xs ! j) = ts ! j" if "j < length ts" for j
      using that xs by (simp add: \<sigma>_def map_of_zip_nth)
    have eq1: "\<sigma> \<cdot> Fun f (map Var xs) = Fun f ts"
      using xs \<sigma> by (auto intro: nth_equalityI)
    have eq2: "\<sigma> \<cdot> Var (xs ! i) = ts ! i" using \<sigma> that by simp
    from var[of xs i f] xs that have "Fun f (map Var xs) \<succ>\<^sub>r Var (xs ! i)" by simp
    then have "\<sigma> \<cdot> Fun f (map Var xs) \<succ>\<^sub>r \<sigma> \<cdot> Var (xs ! i)" by (rule rewrite_order_subst[OF ro])
    then show ?thesis unfolding eq1 eq2 .
  qed
  have "s \<succ>\<^sub>r t" if "s \<rhd> t" for s t
    using that
  proof (induct s)
    case (Fun f ts)
    then obtain u where u: "u \<in> set ts" "u \<unrhd> t" by (auto simp: Fun_supt_iff)
    then obtain i where i: "i < length ts" "u = ts ! i" by (auto simp: in_set_conv_nth)
    with arg have "Fun f ts \<succ>\<^sub>r u" by blast
    with u Fun.hyps show ?case
      by (auto simp: supteq_iff_supt_or_eq intro: rewrite_order_trans[OF ro])
  qed simp
  then show ?thesis by (simp add: subterm_property_def)
qed

subsection \<open>Lemma 5.4.7\<close>

text \<open>A rewrite order is compatible with arguments compared by its reflexive closure.\<close>

lemma rewrite_order_args:
  assumes ro: "rewrite_order r" and "list_all2 (\<lambda>s t. (s, t) \<in> r\<^sup>=) ss ts"
  shows "(Fun f (us @ ss), Fun f (us @ ts)) \<in> r\<^sup>="
  using assms(2)
proof (induct arbitrary: us rule: list_all2_induct)
  case (Cons x xs y ys)
  have "(Fun f (us @ x # xs), Fun f (us @ y # xs)) \<in> r\<^sup>="
    using Cons(1) rewrite_order_ops[OF ro] by auto
  moreover have "(Fun f ((us @ [y]) @ xs), Fun f ((us @ [y]) @ ys)) \<in> r\<^sup>=" by (rule Cons(3))
  ultimately show ?case
    using rewrite_order_trans[OF ro] by auto
qed simp

lemma simplification_order_emb:
  assumes so: "simplification_order r" and "s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t"
  shows "(s, t) \<in> r\<^sup>="
  using assms(2)
proof (induct rule: emb.induct)
  case (emb_Fun ss ts f)
  then have "list_all2 (\<lambda>s t. (s, t) \<in> r\<^sup>=) ss ts" by (auto elim: list_all2_mono)
  from rewrite_order_args[OF simplification_order_rewrite_order[OF so] this, of f "[]"]
  show ?case by simp
next
  case (emb_arg s ss t f)
  then have "Fun f ss \<succ>\<^sub>r s" by (auto intro: simplification_order_supt[OF so])
  with emb_arg(3) show ?case
    using rewrite_order_trans[OF simplification_order_rewrite_order[OF so]] by auto
qed simp

subsection \<open>Theorem 5.4.8: simplification orders are well-founded\<close>

text \<open>The terms over a signature are described by their function symbols with arities.\<close>

fun funas_term :: "('f, 'v) term \<Rightarrow> 'f signature" where
  "funas_term (Var x) = {}"
| "funas_term (Fun f ts) = insert (f, length ts) (\<Union>t \<in> set ts. funas_term t)"

lemma terms_iff: "t \<in> terms \<Sigma> X \<longleftrightarrow> funas_term t \<subseteq> \<Sigma> \<and> vars t \<subseteq> X"
proof
  show "t \<in> terms \<Sigma> X \<Longrightarrow> funas_term t \<subseteq> \<Sigma> \<and> vars t \<subseteq> X"
    by (induct rule: terms.induct) auto
  show "funas_term t \<subseteq> \<Sigma> \<and> vars t \<subseteq> X \<Longrightarrow> t \<in> terms \<Sigma> X"
    by (induct t) (auto intro!: terms.intros simp: UN_subset_iff)
qed

lemma finite_funas_term [simp]: "finite (funas_term t)"
  by (induct t) auto

text \<open>In an infinite chain \<open>t\<^sub>0 > t\<^sub>1 > \<dots>\<close> of a simplification order, no new variables
  appear: if \<open>x \<in> Var(t\<^sub>i\<^sub>+\<^sub>1) - Var(t\<^sub>i)\<close>, then \<open>\<sigma> = {x \<mapsto> t\<^sub>i}\<close> gives
  \<open>t\<^sub>i = \<sigma>(t\<^sub>i) > \<sigma>(t\<^sub>i\<^sub>+\<^sub>1) \<unrhd> t\<^sub>i\<close>.\<close>

lemma simplification_order_vars:
  assumes so: "simplification_order r" and st: "s \<succ>\<^sub>r t"
  shows "vars t \<subseteq> vars s"
proof
  fix x assume x: "x \<in> vars t"
  show "x \<in> vars s"
  proof (rule ccontr)
    assume nx: "x \<notin> vars s"
    let ?\<sigma> = "Var(x := s)"
    have ro: "rewrite_order r" using so by (rule simplification_order_rewrite_order)
    have "?\<sigma> \<cdot> s = s" using nx by (auto intro: trans[OF subst_apply_cong subst_apply_Var])
    then have "s \<succ>\<^sub>r ?\<sigma> \<cdot> t" using rewrite_order_subst[OF ro st, of ?\<sigma>] by simp
    moreover have "?\<sigma> \<cdot> t \<unrhd> s"
      using supteq_subst[OF supteq_Var_vars[OF x], of ?\<sigma>] by simp
    ultimately have "s \<succ>\<^sub>r s"
      using simplification_order_supt[OF so] rewrite_order_trans[OF ro]
      by (auto simp: supteq_iff_supt_or_eq)
    then show False using rewrite_order_irrefl[OF ro] by blast
  qed
qed

lemma terms_UNIV_vars: "t \<in> terms \<Sigma> UNIV \<Longrightarrow> vars t \<subseteq> X \<Longrightarrow> t \<in> terms \<Sigma> X"
  by (simp add: terms_iff)

text \<open>Theorem 5.4.8. As our terms are not restricted to a signature, we state
  well-foundedness for chains of terms over a finite signature \<open>\<Sigma>\<close>.\<close>

theorem simplification_order_no_chain:
  fixes r :: "('f, 'v) term rel" and \<Sigma> :: "'f signature"
  assumes so: "simplification_order r" and "finite \<Sigma>"
    and T: "\<And>i. f i \<in> terms \<Sigma> UNIV"
  shows "\<not> (\<forall>i. f i \<succ>\<^sub>r f (Suc i))"
proof
  assume chain: "\<forall>i. f i \<succ>\<^sub>r f (Suc i)"
  have ro: "rewrite_order r" using so by (rule simplification_order_rewrite_order)
  \<comment> \<open>(1) \<open>Var(t\<^sub>0) \<supseteq> Var(t\<^sub>1) \<supseteq> \<dots>\<close>\<close>
  have vars: "vars (f i) \<subseteq> vars (f 0)" for i
  proof (induct i)
    case (Suc i)
    then show ?case using simplification_order_vars[OF so chain[rule_format, of i]] by blast
  qed simp
  have "f i \<in> terms \<Sigma> (vars (f 0))" for i using T vars by (rule terms_UNIV_vars)
  \<comment> \<open>(2) by Kruskal's theorem, \<open>t\<^sub>i \<unlhd>\<^sub>e\<^sub>m\<^sub>b t\<^sub>j\<close> for some \<open>i < j\<close>.\<close>
  then have "good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) f"
    using kruskal[OF \<open>finite \<Sigma>\<close> finite_vars] by (auto intro: almost_full_onD)
  then obtain i j where ij: "i < j" "f j \<unrhd>\<^sub>e\<^sub>m\<^sub>b f i" by (auto simp: good_def)
  have "f i \<succ>\<^sub>r f j"
    using \<open>i < j\<close>
  proof (induct j)
    case (Suc j)
    then show ?case
      using chain rewrite_order_trans[OF ro] by (cases "i = j") (auto simp: less_Suc_eq)
  qed simp
  moreover have "(f j, f i) \<in> r\<^sup>=" using simplification_order_emb[OF so ij(2)] .
  ultimately have "f i \<succ>\<^sub>r f i" using rewrite_order_trans[OF ro] by auto
  then show False using rewrite_order_irrefl[OF ro] by blast
qed

text \<open>As a consequence, a finite TRS terminates if all its rules are oriented by a
  simplification order: every reduction starting from \<open>t\<close> stays among the terms over the
  (finite) set of function symbols occurring in \<open>t\<close> or in \<open>R\<close>.\<close>

lemma funas_subst: "funas_term (\<sigma> \<cdot> t) = funas_term t \<union> (\<Union>x \<in> vars t. funas_term (\<sigma> x))"
  by (induct t) auto

lemma funas_subt_at: "p \<in> poss s \<Longrightarrow> funas_term (s |_ p) \<subseteq> funas_term s"
proof (induct p arbitrary: s)
  case (Cons i p)
  then show ?case by (cases s) (fastforce intro: nth_mem)+
qed simp

lemma funas_replace_at:
  "p \<in> poss s \<Longrightarrow> funas_term (s\<lbrakk>p \<leftarrow> t\<rbrakk>) \<subseteq> funas_term s \<union> funas_term t"
proof (induct p arbitrary: s)
  case (Cons i p)
  then obtain f ss where s: "s = Fun f ss" "i < length ss" "p \<in> poss (ss ! i)" by (cases s) auto
  with Cons.hyps have "funas_term ((ss ! i)\<lbrakk>p \<leftarrow> t\<rbrakk>) \<subseteq> funas_term s \<union> funas_term t"
    using nth_mem by fastforce
  with s show ?case by (auto dest!: set_update_subset_insert[THEN subsetD])
qed simp

lemma rstep_funas:
  assumes "(s, t) \<in> rstep R" and "\<forall>(l, r) \<in> R. vars r \<subseteq> vars l \<and> funas_term r \<subseteq> F"
    and "funas_term s \<subseteq> F"
  shows "funas_term t \<subseteq> F"
proof -
  from assms(1) obtain l r p \<sigma> where lr: "(l, r) \<in> R" and p: "p \<in> poss s"
    and lhs: "s |_ p = \<sigma> \<cdot> l" and t: "t = s\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>" by (rule rstepE)
  have "funas_term (\<sigma> \<cdot> l) \<subseteq> F" using funas_subt_at[OF p] lhs assms(3) by auto
  then have "funas_term (\<sigma> x) \<subseteq> F" if "x \<in> vars l" for x using that by (auto simp: funas_subst)
  moreover have "vars r \<subseteq> vars l" "funas_term r \<subseteq> F" using lr assms(2) by auto
  ultimately have "funas_term (\<sigma> \<cdot> r) \<subseteq> F" by (auto simp: funas_subst)
  then show ?thesis using funas_replace_at[OF p, of "\<sigma> \<cdot> r"] t assms(3) by auto
qed

context TRS
begin

theorem simplification_order_terminating:
  assumes "finite R" and so: "simplification_order ord" and "R \<subseteq> ord"
  shows "is_terminating"
proof -
  have "terminating_from (rstep R) t" for t
  proof (rule ccontr)
    assume "\<not> terminating_from (rstep R) t"
    then obtain g where g0: "g 0 = t" and g: "\<forall>i. (g i, g (Suc i)) \<in> rstep R"
      by (auto simp: terminating_from_def)
    define F where "F = funas_term t \<union> (\<Union>(l, r) \<in> R. funas_term r)"
    have "finite F" using \<open>finite R\<close> by (auto simp: F_def)
    have rules: "\<forall>(l, r) \<in> R. vars r \<subseteq> vars l \<and> funas_term r \<subseteq> F"
      using rewrite_rules by (auto simp: F_def rewrite_rule_def)
    have "funas_term (g i) \<subseteq> F" for i
    proof (induct i)
      case 0
      then show ?case by (simp add: g0 F_def)
    next
      case (Suc i)
      then show ?case using rstep_funas[OF g[rule_format] rules] by blast
    qed
    then have "g i \<in> terms F UNIV" for i by (simp add: terms_iff)
    moreover have "rstep R \<subseteq> ord"
      using \<open>R \<subseteq> ord\<close> so by (intro rstep_least) (auto simp: simplification_order_def rewrite_order_def)
    ultimately show False
      using simplification_order_no_chain[OF so \<open>finite F\<close>] g by blast
  qed
  then show ?thesis by (simp add: is_terminating_iff_terminating_from)
qed

end

subsection \<open>Example 5.4.9\<close>

text \<open>The system \<open>f(f(x)) \<rightarrow> f(g(f(x)))\<close> cannot be shown terminating with a simplification
  order: \<open>f(g(f(x))) \<unrhd>\<^sub>e\<^sub>m\<^sub>b f(f(x))\<close>, so Lemma 5.4.7 would give \<open>f(g(f(x))) \<ge> f(f(x))\<close>.\<close>

lemma no_simplification_order_5_4_9:
  fixes f g :: 'f and x :: 'v
  assumes so: "simplification_order r"
  shows "\<not> Fun f [Fun f [Var x]] \<succ>\<^sub>r Fun f [Fun g [Fun f [Var x]]]"
proof
  let ?l = "Fun f [Fun f [Var x]]" and ?r = "Fun f [Fun g [Fun f [Var x]]]"
  assume lr: "?l \<succ>\<^sub>r ?r"
  have "?r \<unrhd>\<^sub>e\<^sub>m\<^sub>b ?l" by (rule emb_Fun) (simp add: emb_arg)
  then have "(?r, ?l) \<in> r\<^sup>=" by (rule simplification_order_emb[OF so])
  with lr have "?l \<succ>\<^sub>r ?l"
    using rewrite_order_trans[OF simplification_order_rewrite_order[OF so], of ?l ?r ?l]
    by (cases "?r = ?l") auto
  then show False using rewrite_order_irrefl[OF simplification_order_rewrite_order[OF so]] by blast
qed

subsection \<open>Proposition 5.4.10\<close>

lemma ground_subt_at: "ground t \<Longrightarrow> p \<in> poss t \<Longrightarrow> ground (t |_ p)"
proof (induct p arbitrary: t)
  case (Cons i p)
  then show ?case by (cases t) (auto intro: nth_mem)
qed simp

text \<open>A reduction order that is total on ground terms has the subterm property on ground
  terms: otherwise \<open>t|\<^sub>p > t = t[t|\<^sub>p]\<^sub>p > t[t]\<^sub>p > t[t[t]\<^sub>p]\<^sub>p > \<dots>\<close>.\<close>

proposition total_reduction_order_ground_subterm:
  assumes red: "reduction_order r" and tot: "total_on_ground r"
    and "ground t" and p: "p \<in> poss t" "p \<noteq> []"
  shows "t \<succ>\<^sub>r t |_ p"
proof (rule ccontr)
  assume nr: "\<not> t \<succ>\<^sub>r t |_ p"
  have ro: "rewrite_order r" using red by (rule reduction_order_rewrite_order)
  have "t \<rhd> t |_ p" using p by (auto simp: supt_def)
  then have "t \<noteq> t |_ p" by auto
  then have tp: "t |_ p \<succ>\<^sub>r t"
    using tot nr \<open>ground t\<close> ground_subt_at[OF \<open>ground t\<close> p(1)] by (auto simp: total_on_ground_def)
  define a where "a = rec_nat t (\<lambda>_ u. t\<lbrakk>p \<leftarrow> u\<rbrakk>)"
  have "a n \<succ>\<^sub>r a (Suc n)" for n
  proof (induct n)
    case 0
    show ?case using rewrite_order_ctxt[OF ro tp p(1)] p(1) by (simp add: a_def)
  next
    case (Suc n)
    then show ?case using rewrite_order_ctxt[OF ro Suc p(1)] by (simp add: a_def)
  qed
  moreover have "wf (r\<inverse>)" using red by (rule reduction_order_wf)
  ultimately show False
    unfolding wf_iff_no_infinite_down_chain by auto
qed

subsection \<open>Polynomial simplification orders\<close>

text \<open>Definition 5.4.11, Section 5.4.1. Interpretations over the reals need not be
  well-founded; instead they satisfy the subterm condition 3 (\<open>P\<^sub>f(\<dots>, a, \<dots>) > a\<close>). Then the
  induced order is a simplification order, hence well-founded on terms over a finite
  signature by Theorem 5.4.8. The proof does not use that the interpretations are
  polynomials, so we state it for arbitrary functions on a set \<open>A \<subseteq> \<real>\<close>.\<close>

definition real_gt :: "real rel" where
  "real_gt = {(a, b). a > b}"

definition subterm_algebra :: "('f, 'a) algebra \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "subterm_algebra \<A> gt \<longleftrightarrow>
    (\<forall>f as a. set as \<subseteq> carrier \<A> \<longrightarrow> a \<in> set as \<longrightarrow> interp \<A> f as \<succ>\<^sub>gt a)"

theorem interp_order_simplification_order:
  fixes \<A> :: "('f, 'a) algebra" and gt :: "'a rel"
  assumes alg: "full_algebra \<A>" and ne: "carrier \<A> \<noteq> {}"
    and po: "partial_ordering gt" and mono: "monotone_algebra \<A> gt"
    and sub: "subterm_algebra \<A> gt"
  shows "simplification_order (interp_order \<A> gt :: ('f, 'v) term rel)"
proof -
  have "eval_term \<A> \<alpha> s \<succ>\<^sub>gt eval_term \<A> \<alpha> t"
    if "s \<rhd> t" "valuation \<A> \<alpha>" for s t :: "('f, 'v) term" and \<alpha>
    using that(1)
  proof (induct s)
    case (Fun f ts)
    then obtain u where u: "u \<in> set ts" "u \<unrhd> t" by (auto simp: Fun_supt_iff)
    have C: "eval_term \<A> \<alpha> v \<in> carrier \<A>" for v by (rule eval_term_carrier[OF alg that(2)])
    have "set (map (eval_term \<A> \<alpha>) ts) \<subseteq> carrier \<A>" using C by auto
    moreover have "eval_term \<A> \<alpha> u \<in> set (map (eval_term \<A> \<alpha>) ts)" using u(1) by simp
    ultimately have "eval_term \<A> \<alpha> (Fun f ts) \<succ>\<^sub>gt eval_term \<A> \<alpha> u"
      using sub unfolding subterm_algebra_def by simp
    with u Fun.hyps show ?case
      by (auto simp: supteq_iff_supt_or_eq intro: succ_trans[OF po])
  qed simp
  then have "subterm_property (interp_order \<A> gt :: ('f, 'v) term rel)"
    by (auto simp: subterm_property_def interp_order_def)
  with interp_order_rewrite_order[OF alg ne po mono] show ?thesis
    by (simp add: simplification_order_def)
qed

text \<open>The polynomial simplification order of Definition 5.4.11.\<close>

corollary real_interp_simplification_order:
  fixes \<A> :: "('f, real) algebra"
  assumes "full_algebra \<A>" and "carrier \<A> \<noteq> {}"
    and "monotone_algebra \<A> real_gt" and "subterm_algebra \<A> real_gt"
  shows "simplification_order (interp_order \<A> real_gt :: ('f, 'v) term rel)"
  using assms
  by (intro interp_order_simplification_order)
    (auto simp: partial_ordering_def real_gt_def irrefl_def trans_def)

subsection \<open>Lexicographic extension to lists\<close>

text \<open>Both the lexicographic path order (Section 5.4.2) and the Knuth--Bendix order
  (Section 5.4.4) compare equal-length argument lists \<open>(s\<^sub>1, \<dots>, s\<^sub>m)\<close> and \<open>(t\<^sub>1, \<dots>, t\<^sub>m)\<close>
  lexicographically.\<close>

fun lex_ext :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "lex_ext gt (x # xs) (y # ys) \<longleftrightarrow>
    (length xs = length ys \<and> gt x y) \<or> (x = y \<and> lex_ext gt xs ys)"
| "lex_ext gt _ _ \<longleftrightarrow> False"

lemma lex_ext_mono [mono]:
  assumes "P \<le> Q"
  shows "lex_ext P xs ys \<longrightarrow> lex_ext Q xs ys"
proof (induct xs arbitrary: ys)
  case (Cons x xs)
  then show ?case using assms by (cases ys) (auto simp: le_fun_def)
qed simp

lemma lex_ext_length: "lex_ext gt xs ys \<Longrightarrow> length xs = length ys"
  by (induct gt xs ys rule: lex_ext.induct) auto

lemma lex_ext_iff_nth:
  "lex_ext gt xs ys \<longleftrightarrow>
    length xs = length ys \<and> (\<exists>i < length xs. (\<forall>j < i. xs ! j = ys ! j) \<and> gt (xs ! i) (ys ! i))"
proof (induct gt xs ys rule: lex_ext.induct)
  case (1 gt x xs y ys)
  show ?case
  proof
    assume "lex_ext gt (x # xs) (y # ys)"
    then consider "length xs = length ys" "gt x y" | "x = y" "lex_ext gt xs ys" by auto
    then show "length (x # xs) = length (y # ys) \<and>
        (\<exists>i < length (x # xs). (\<forall>j < i. (x # xs) ! j = (y # ys) ! j) \<and> gt ((x # xs) ! i) ((y # ys) ! i))"
    proof cases
      case 1
      then show ?thesis by (auto intro: exI[of _ 0])
    next
      case 2
      with 1 obtain i where "length xs = length ys" "i < length xs"
        "\<forall>j < i. xs ! j = ys ! j" "gt (xs ! i) (ys ! i)" by auto
      with \<open>x = y\<close> show ?thesis
        by (auto intro!: exI[of _ "Suc i"] simp: nth_Cons')
    qed
  next
    assume "length (x # xs) = length (y # ys) \<and>
      (\<exists>i < length (x # xs). (\<forall>j < i. (x # xs) ! j = (y # ys) ! j) \<and> gt ((x # xs) ! i) ((y # ys) ! i))"
    then obtain i where len: "length xs = length ys" and i: "i < Suc (length xs)"
      and eq: "\<forall>j < i. (x # xs) ! j = (y # ys) ! j" and gt: "gt ((x # xs) ! i) ((y # ys) ! i)"
      by auto
    show "lex_ext gt (x # xs) (y # ys)"
    proof (cases i)
      case 0
      with len gt show ?thesis by simp
    next
      case (Suc k)
      with eq have "x = y" and "\<forall>j < k. xs ! j = ys ! j" by force+
      with 1 len i gt Suc show ?thesis by auto
    qed
  qed
qed auto

lemma lex_ext_irrefl:
  assumes "\<And>x. x \<in> set xs \<Longrightarrow> \<not> gt x x"
  shows "\<not> lex_ext gt xs xs"
  using assms by (induct xs) auto

lemma lex_ext_trans:
  assumes tr: "\<And>x y z. x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow> z \<in> set zs \<Longrightarrow> gt x y \<Longrightarrow> gt y z \<Longrightarrow> gt x z"
    and xy: "lex_ext gt xs ys" and yz: "lex_ext gt ys zs"
  shows "lex_ext gt xs zs"
  using xy yz tr
proof (induct gt xs ys arbitrary: zs rule: lex_ext.induct)
  case (1 gt x xs y ys)
  from "1.prems"(2) obtain z zs' where [simp]: "zs = z # zs'" by (cases zs) auto
  have len: "length xs = length ys" "length ys = length zs'"
    using lex_ext_length[OF "1.prems"(1)] lex_ext_length[OF "1.prems"(2)] by simp_all
  from "1.prems"(1,2) "1.hyps" "1.prems"(3) len show ?case by auto
qed simp_all

lemma lex_ext_map:
  assumes "lex_ext gt xs ys"
    and "\<And>x y. x \<in> set xs \<Longrightarrow> y \<in> set ys \<Longrightarrow> gt x y \<Longrightarrow> gt' (h x) (h y)"
  shows "lex_ext gt' (map h xs) (map h ys)"
  using assms by (induct gt xs ys rule: lex_ext.induct) auto

lemma lex_ext_append_Cons:
  "gt s t \<Longrightarrow> lex_ext gt (us @ s # vs) (us @ t # vs)"
  by (induct us) auto

end
