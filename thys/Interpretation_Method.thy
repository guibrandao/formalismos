theory Interpretation_Method
  imports Termination Universal_Algebra
begin

section \<open>The interpretation method\<close>

text \<open>Baader \& Nipkow, Section 5.3. A reduction order is obtained by interpreting terms in a
  \<open>\<Sigma>\<close>-algebra equipped with a well-founded order. As in \<open>Term_Rewriting\<close>, terms are not
  restricted to a signature, so the algebra must interpret every function symbol at every
  arity: it is an algebra for the signature \<open>UNIV\<close>.\<close>

abbreviation eval_term :: "('f, 'a) algebra \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> ('f, 'v) term \<Rightarrow> 'a" where
  "eval_term \<equiv> universal_algebra.eval"

abbreviation full_algebra :: "('f, 'a) algebra \<Rightarrow> bool" where
  "full_algebra \<equiv> universal_algebra.algebra UNIV"

lemmas eval_term_simps [simp] = universal_algebra.eval.simps

text \<open>A valuation of the variables in \<open>\<A>\<close>. By Theorem 3.4.2 (\<open>term_algebra_free\<close>) and
  Lemma 3.3.1 (\<open>hom_term_algebra_eval\<close>), the homomorphisms \<open>\<pi> : T(\<Sigma>, V) \<rightarrow> \<A>\<close> of the book
  are exactly the evaluations under such valuations.\<close>

definition valuation :: "('f, 'a) algebra \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> bool" where
  "valuation \<A> \<alpha> \<longleftrightarrow> (\<forall>x. \<alpha> x \<in> carrier \<A>)"

lemma eval_term_carrier:
  assumes "full_algebra \<A>" and "valuation \<A> \<alpha>"
  shows "eval_term \<A> \<alpha> t \<in> carrier \<A>"
proof (induct t)
  case (Var x)
  then show ?case using assms(2) by (simp add: valuation_def)
next
  case (Fun f ts)
  then show ?case
    using universal_algebra.algebraD[OF assms(1), of f "map (eval_term \<A> \<alpha>) ts"]
    by (auto simp: in_lists_conv_set)
qed

lemma eval_term_subst: "eval_term \<A> \<alpha> (\<sigma> \<cdot> t) = eval_term \<A> (\<lambda>x. eval_term \<A> \<alpha> (\<sigma> x)) t"
  by (induct t) (simp_all add: comp_def cong: map_cong)

subsection \<open>Interpretation orders\<close>

text \<open>Definition 5.3.1: \<open>s >\<^sub>\<A> t\<close> iff \<open>\<pi>(s) > \<pi>(t)\<close> for every valuation \<open>\<pi>\<close>.\<close>

definition interp_order :: "('f, 'a) algebra \<Rightarrow> 'a rel \<Rightarrow> ('f, 'v) term rel" where
  "interp_order \<A> gt =
    {(s, t). \<forall>\<alpha>. valuation \<A> \<alpha> \<longrightarrow> eval_term \<A> \<alpha> s \<succ>\<^sub>gt eval_term \<A> \<alpha> t}"

text \<open>Definition 5.3.2: the interpretation of every function symbol is monotone in each
  argument.\<close>

definition monotone_algebra :: "('f, 'a) algebra \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "monotone_algebra \<A> gt \<longleftrightarrow>
    (\<forall>f us a b vs. set us \<subseteq> carrier \<A> \<longrightarrow> set vs \<subseteq> carrier \<A> \<longrightarrow>
      a \<in> carrier \<A> \<longrightarrow> b \<in> carrier \<A> \<longrightarrow> a \<succ>\<^sub>gt b \<longrightarrow>
      interp \<A> f (us @ a # vs) \<succ>\<^sub>gt interp \<A> f (us @ b # vs))"

text \<open>Theorem 5.3.3. We first show that \<open>>\<^sub>\<A>\<close> is a rewrite order; this part does not use
  well-foundedness and is reused for polynomial simplification orders (Section 5.4.1).\<close>

lemma interp_order_rewrite_order:
  fixes \<A> :: "('f, 'a) algebra" and gt :: "'a rel"
  assumes alg: "full_algebra \<A>" and ne: "carrier \<A> \<noteq> {}"
    and po: "partial_ordering gt" and mono: "monotone_algebra \<A> gt"
  shows "rewrite_order (interp_order \<A> gt :: ('f, 'v) term rel)"
proof -
  let ?gt = "interp_order \<A> gt :: ('f, 'v) term rel"
  from ne obtain a where a: "a \<in> carrier \<A>" by blast
  have val_a: "valuation \<A> (\<lambda>x. a)" using a by (simp add: valuation_def)
  have irrefl: "irrefl ?gt"
    using val_a succ_irrefl[OF po] by (auto simp: irrefl_def interp_order_def)
  have trans: "trans ?gt"
    using succ_trans[OF po] by (auto simp: trans_def interp_order_def)
  have ops: "compatible_ops ?gt"
    unfolding compatible_ops_def
  proof (intro allI impI)
    fix f us s t vs
    assume st: "s \<succ>\<^sub>?gt t"
    show "Fun f (us @ s # vs) \<succ>\<^sub>?gt Fun f (us @ t # vs)"
      unfolding interp_order_def
    proof (intro CollectI case_prodI allI impI)
      fix \<alpha> :: "'v \<Rightarrow> 'a" assume \<alpha>: "valuation \<A> \<alpha>"
      have gt: "eval_term \<A> \<alpha> s \<succ>\<^sub>gt eval_term \<A> \<alpha> t"
        using st \<alpha> by (auto simp: interp_order_def)
      have C: "\<And>u. eval_term \<A> \<alpha> u \<in> carrier \<A>"
        by (rule eval_term_carrier[OF alg \<alpha>])
      show "eval_term \<A> \<alpha> (Fun f (us @ s # vs)) \<succ>\<^sub>gt eval_term \<A> \<alpha> (Fun f (us @ t # vs))"
        unfolding eval_term_simps map_append list.map
        by (rule mono[unfolded monotone_algebra_def, rule_format]) (use C gt in auto)
    qed
  qed
  have subst: "closed_subst ?gt"
    unfolding closed_subst_def
  proof (intro allI impI)
    fix s t \<sigma>
    assume st: "s \<succ>\<^sub>?gt t"
    show "\<sigma> \<cdot> s \<succ>\<^sub>?gt \<sigma> \<cdot> t"
      unfolding interp_order_def
    proof (intro CollectI case_prodI allI impI)
      fix \<alpha> :: "'v \<Rightarrow> 'a" assume \<alpha>: "valuation \<A> \<alpha>"
      then have "valuation \<A> (\<lambda>x. eval_term \<A> \<alpha> (\<sigma> x))"
        using eval_term_carrier[OF alg \<alpha>] by (simp add: valuation_def)
      with st show "eval_term \<A> \<alpha> (\<sigma> \<cdot> s) \<succ>\<^sub>gt eval_term \<A> \<alpha> (\<sigma> \<cdot> t)"
        by (simp add: interp_order_def eval_term_subst)
    qed
  qed
  show ?thesis
    using irrefl trans ops subst
    by (simp add: rewrite_order_def partial_ordering_def rewrite_relation_def)
qed

theorem interp_order_reduction_order:
  fixes \<A> :: "('f, 'a) algebra" and gt :: "'a rel"
  assumes alg: "full_algebra \<A>" and ne: "carrier \<A> \<noteq> {}"
    and po: "partial_ordering gt" and wf: "well_founded gt"
    and mono: "monotone_algebra \<A> gt"
  shows "reduction_order (interp_order \<A> gt :: ('f, 'v) term rel)"
proof -
  from ne obtain a where a: "a \<in> carrier \<A>" by blast
  have "wf (gt\<inverse>)" using wf by (simp add: well_founded_iff_wf)
  then have "wf (inv_image (gt\<inverse>) (eval_term \<A> (\<lambda>x. a)))" by (rule wf_inv_image)
  moreover have "(interp_order \<A> gt :: ('f, 'v) term rel)\<inverse> \<subseteq> inv_image (gt\<inverse>) (eval_term \<A> (\<lambda>x. a))"
    using a by (auto simp: interp_order_def valuation_def)
  ultimately have "wf ((interp_order \<A> gt :: ('f, 'v) term rel)\<inverse>)" by (rule wf_subset)
  then show ?thesis
    using interp_order_rewrite_order[OF alg ne po mono]
    by (simp add: reduction_order_def well_founded_iff_wf)
qed

subsection \<open>Polynomial orders\<close>

text \<open>Polynomials with coefficients in \<open>\<nat>\<close> are represented by expressions built from
  indeterminates \<open>X\<^sub>i\<close>, constants, sums and products. Every polynomial in \<open>\<nat>[X\<^sub>0, X\<^sub>1, \<dots>]\<close>
  is the value of such an expression. Since there is no subtraction, nothing cancels, so the
  syntactic conditions \<open>nonzero\<close> and \<open>depends\<close> below describe the polynomial itself.\<close>

datatype poly =
    PVar nat
  | PConst nat
  | PAdd poly poly (infixl \<open>+\<^sub>p\<close> 65)
  | PMul poly poly (infixl \<open>*\<^sub>p\<close> 70)

primrec peval :: "poly \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "peval (PVar i) a = a i"
| "peval (PConst c) a = c"
| "peval (p +\<^sub>p q) a = peval p a + peval q a"
| "peval (p *\<^sub>p q) a = peval p a * peval q a"

text \<open>\<open>nonzero p\<close>: \<open>p\<close> is not the zero polynomial. \<open>depends p i\<close>: \<open>p\<close> has a monomial with
  non-zero coefficient in which \<open>X\<^sub>i\<close> occurs, i.e.\ \<open>p\<close> depends on \<open>X\<^sub>i\<close> (Definition 5.3.6).\<close>

primrec nonzero :: "poly \<Rightarrow> bool" where
  "nonzero (PVar i) = True"
| "nonzero (PConst c) = (c > 0)"
| "nonzero (p +\<^sub>p q) = (nonzero p \<or> nonzero q)"
| "nonzero (p *\<^sub>p q) = (nonzero p \<and> nonzero q)"

primrec depends :: "poly \<Rightarrow> nat \<Rightarrow> bool" where
  "depends (PVar j) i = (i = j)"
| "depends (PConst c) i = False"
| "depends (p +\<^sub>p q) i = (depends p i \<or> depends q i)"
| "depends (p *\<^sub>p q) i = (depends p i \<and> nonzero q \<or> nonzero p \<and> depends q i)"

lemma peval_pos: "(\<And>i. a i > 0) \<Longrightarrow> nonzero p \<Longrightarrow> peval p a > 0"
  by (induct p) auto

lemma peval_mono: "(\<And>i. a i \<ge> b i) \<Longrightarrow> peval p a \<ge> peval p b"
  by (induct p) (auto intro: add_mono mult_le_mono)

text \<open>The core of Lemma 5.3.7: on positive arguments, a polynomial is strictly monotone in
  every indeterminate it depends on.\<close>

lemma peval_strict_mono:
  assumes "depends p i" and pos: "\<And>j. b j > 0" and "a i > b i" and "\<And>j. j \<noteq> i \<Longrightarrow> a j = b j"
  shows "peval p a > peval p b"
  using assms(1)
proof (induct p)
  have ba: "\<And>j. b j \<le> a j" using assms(3,4) by (metis less_imp_le order_refl)
  case (PAdd p q)
  then show ?case using peval_mono[OF ba] by (auto intro: add_less_le_mono add_le_less_mono)
next
  have ba: "\<And>j. b j \<le> a j" using assms(3,4) by (metis less_imp_le order_refl)
  case (PMul p q)
  then consider "depends p i" "nonzero q" | "nonzero p" "depends q i" by auto
  then show ?case
  proof cases
    case 1
    with PMul have "peval p b < peval p a" by blast
    moreover have "0 < peval q b" using peval_pos[OF pos 1(2)] .
    ultimately show ?thesis using peval_mono[OF ba, of q]
      by (simp add: mult_less_le_imp_less)
  next
    case 2
    with PMul have "peval q b < peval q a" by blast
    moreover have "0 < peval p b" using peval_pos[OF pos 2(1)] .
    ultimately show ?thesis using peval_mono[OF ba, of p]
      by (simp add: mult_le_less_imp_less)
  qed
qed (use assms in auto)

text \<open>Definition 5.3.4. A polynomial interpretation associates with every symbol \<open>f\<close> of
  arity \<open>n\<close> a polynomial \<open>P f n\<close> in \<open>X\<^sub>0, \<dots>, X\<^sub>n\<^sub>-\<^sub>1\<close>, and has as carrier a nonempty set
  \<open>A\<close> of positive integers closed under the polynomials. (Arguments beyond the arity are
  set to \<open>1\<close>; they do not occur in \<open>P f n\<close> in practice.)\<close>

definition poly_algebra :: "nat set \<Rightarrow> ('f \<Rightarrow> nat \<Rightarrow> poly) \<Rightarrow> ('f, nat) algebra" where
  "poly_algebra A P =
    Algebra A (\<lambda>f as. peval (P f (length as)) (\<lambda>i. if i < length as then as ! i else 1))"

definition poly_interpretation :: "nat set \<Rightarrow> ('f \<Rightarrow> nat \<Rightarrow> poly) \<Rightarrow> bool" where
  "poly_interpretation A P \<longleftrightarrow> A \<noteq> {} \<and> A \<subseteq> {n. n > 0} \<and>
    (\<forall>f as. set as \<subseteq> A \<longrightarrow> interp (poly_algebra A P) f as \<in> A)"

text \<open>Definition 5.3.6: in a monotone polynomial interpretation every \<open>P f n\<close> depends on
  all its indeterminates.\<close>

definition monotone_poly_interpretation :: "nat set \<Rightarrow> ('f \<Rightarrow> nat \<Rightarrow> poly) \<Rightarrow> bool" where
  "monotone_poly_interpretation A P \<longleftrightarrow>
    poly_interpretation A P \<and> (\<forall>f n i. i < n \<longrightarrow> depends (P f n) i)"

lemma carrier_poly_algebra [simp]: "carrier (poly_algebra A P) = A"
  and interp_poly_algebra:
    "interp (poly_algebra A P) f as =
      peval (P f (length as)) (\<lambda>i. if i < length as then as ! i else 1)"
  by (simp_all add: poly_algebra_def)

lemma full_algebra_poly_algebra: "poly_interpretation A P \<Longrightarrow> full_algebra (poly_algebra A P)"
  by (rule universal_algebra.algebraI)
    (simp only: poly_interpretation_def carrier_poly_algebra in_lists_conv_set subset_iff, blast)

text \<open>The usual strict order \<open>>\<close> on \<open>\<nat>\<close>.\<close>

definition nat_gt :: "nat rel" where
  "nat_gt = {(a, b). a > b}"

lemma partial_ordering_nat_gt: "partial_ordering nat_gt"
  by (auto simp: partial_ordering_def nat_gt_def irrefl_def trans_def)

lemma well_founded_nat_gt: "well_founded nat_gt"
  by (simp add: well_founded_iff_wf nat_gt_def converse_unfold wf_less)

text \<open>Lemma 5.3.7: the functions \<open>f\<^sup>\<A>\<close> of a monotone polynomial interpretation are
  monotone.\<close>

lemma monotone_algebra_poly_algebra:
  assumes "monotone_poly_interpretation A P"
  shows "monotone_algebra (poly_algebra A P) nat_gt"
  unfolding monotone_algebra_def
proof (intro allI impI)
  fix f us a b vs
  assume us: "set us \<subseteq> carrier (poly_algebra A P)" and vs: "set vs \<subseteq> carrier (poly_algebra A P)"
    and a: "a \<in> carrier (poly_algebra A P)" and b: "b \<in> carrier (poly_algebra A P)"
    and ab: "a \<succ>\<^sub>nat_gt b"
  let ?n = "length (us @ b # vs)" and ?i = "length us"
  let ?\<beta> = "\<lambda>j. if j < ?n then (us @ b # vs) ! j else 1"
  let ?\<alpha> = "\<lambda>j. if j < ?n then (us @ a # vs) ! j else 1"
  have pos: "A \<subseteq> {n. n > 0}" using assms
    by (simp add: monotone_poly_interpretation_def poly_interpretation_def)
  have "peval (P f ?n) ?\<alpha> > peval (P f ?n) ?\<beta>"
  proof (rule peval_strict_mono)
    show "depends (P f ?n) ?i"
      using assms by (simp add: monotone_poly_interpretation_def)
    show "?\<beta> j > 0" for j
      using us vs b pos by (auto simp: nth_append nth_Cons' subset_iff dest!: nth_mem)
    show "?\<alpha> ?i > ?\<beta> ?i" using ab by (simp add: nat_gt_def nth_append)
    show "?\<alpha> j = ?\<beta> j" if "j \<noteq> ?i" for j
      using that by (cases "j < length us") (auto simp: nth_append nth_Cons')
  qed
  then show "interp (poly_algebra A P) f (us @ a # vs) \<succ>\<^sub>nat_gt
      interp (poly_algebra A P) f (us @ b # vs)"
    by (simp add: interp_poly_algebra nat_gt_def)
qed

text \<open>Together with Theorem 5.3.3, Lemma 5.3.7 shows that a monotone polynomial
  interpretation induces a reduction order, a polynomial order.\<close>

theorem poly_order_reduction_order:
  assumes "monotone_poly_interpretation A P"
  shows "reduction_order (interp_order (poly_algebra A P) nat_gt :: ('f, 'v) term rel)"
proof (rule interp_order_reduction_order)
  show "full_algebra (poly_algebra A P)"
    using assms by (simp add: monotone_poly_interpretation_def full_algebra_poly_algebra)
  show "carrier (poly_algebra A P) \<noteq> {}"
    using assms by (simp add: monotone_poly_interpretation_def poly_interpretation_def)
qed (use assms in \<open>simp_all add: partial_ordering_nat_gt well_founded_nat_gt
    monotone_algebra_poly_algebra\<close>)

subsection \<open>Example 5.3.9\<close>

text \<open>The symbols \<open>\<oplus>\<close> and \<open>\<odot>\<close> of Example 5.3.5, interpreted over \<open>A = \<nat> - {0, 1}\<close> by
  \<open>P\<^sub>\<oplus> = 2X\<^sub>0 + X\<^sub>1 + 1\<close> and \<open>P\<^sub>\<odot> = X\<^sub>0X\<^sub>1\<close>. Since our terms are untyped, we must also interpret
  the symbols at other arities; we use \<open>X\<^sub>0 + \<dots> + X\<^sub>n\<^sub>-\<^sub>1 + 2\<close>.\<close>

datatype ex_sym = Plus | Times

primrec psum :: "nat \<Rightarrow> poly" where
  "psum 0 = PConst 2"
| "psum (Suc n) = PVar n +\<^sub>p psum n"

lemma depends_psum: "depends (psum n) i \<longleftrightarrow> i < n"
  by (induct n) auto

lemma peval_psum: "peval (psum n) a \<ge> 2"
  by (induct n) auto

context
begin

private abbreviation X\<^sub>0 :: poly where "X\<^sub>0 \<equiv> PVar 0"
private abbreviation X\<^sub>1 :: poly where "X\<^sub>1 \<equiv> PVar 1"

definition ex_P :: "ex_sym \<Rightarrow> nat \<Rightarrow> poly" where
  "ex_P f n = (if n = 2 then (case f of
      Plus \<Rightarrow> PConst 2 *\<^sub>p X\<^sub>0 +\<^sub>p X\<^sub>1 +\<^sub>p PConst 1
    | Times \<Rightarrow> X\<^sub>0 *\<^sub>p X\<^sub>1)
    else psum n)"

definition ex_A :: "nat set" where
  "ex_A = {n. n \<ge> 2}"

lemma interp_ex_binary [simp]:
  "interp (poly_algebra ex_A ex_P) Plus [a, b] = 2 * a + b + 1"
  "interp (poly_algebra ex_A ex_P) Times [a, b] = a * b"
  by (simp_all add: interp_poly_algebra ex_P_def)

lemma monotone_ex: "monotone_poly_interpretation ex_A ex_P"
  unfolding monotone_poly_interpretation_def poly_interpretation_def
proof (intro conjI allI impI)
  show "ex_A \<noteq> {}" by (auto simp: ex_A_def)
  show "ex_A \<subseteq> {n. n > 0}" by (auto simp: ex_A_def)
  show "interp (poly_algebra ex_A ex_P) f as \<in> ex_A" if "set as \<subseteq> ex_A" for f as
  proof (cases "length as = 2")
    case True
    then obtain a b where "as = [a, b]"
      by (metis (no_types) One_nat_def Suc_1 length_0_conv length_Suc_conv)
    with that have "2 \<le> a" "2 \<le> b" by (auto simp: ex_A_def)
    then have "2 \<le> a * b" using mult_le_mono[of 2 a 1 b] by simp
    with \<open>as = [a, b]\<close> \<open>2 \<le> a\<close> show ?thesis by (cases f) (simp_all, simp_all add: ex_A_def)
  next
    case False
    then show ?thesis using peval_psum by (simp add: interp_poly_algebra ex_P_def ex_A_def)
  qed
  show "depends (ex_P f n) i" if "i < n" for f n i
    using that by (cases f) (auto simp: ex_P_def depends_psum)
qed

text \<open>The rules \<open>x \<odot> (y \<oplus> z) \<rightarrow> (x \<odot> y) \<oplus> (x \<odot> z)\<close> and \<open>(x \<oplus> y) \<oplus> z \<rightarrow> x \<oplus> (y \<oplus> z)\<close>, with the
  variables \<open>x, y, z\<close> represented by \<open>0, 1, 2\<close>.\<close>

private abbreviation plus_t (infixl \<open>\<oplus>\<close> 65) where "s \<oplus> t \<equiv> Fun Plus [s, t]"
private abbreviation times_t (infixl \<open>\<odot>\<close> 70) where "s \<odot> t \<equiv> Fun Times [s, t]"
private abbreviation x :: "(ex_sym, nat) term" where "x \<equiv> Var 0"
private abbreviation y :: "(ex_sym, nat) term" where "y \<equiv> Var 1"
private abbreviation z :: "(ex_sym, nat) term" where "z \<equiv> Var 2"

definition R_5_3_9 :: "(ex_sym, nat) term rel" where
  "R_5_3_9 = {
    (x \<odot> (y \<oplus> z), (x \<odot> y) \<oplus> (x \<odot> z)),
    ((x \<oplus> y) \<oplus> z, x \<oplus> (y \<oplus> z))}"

lemma R_5_3_9_oriented: "R_5_3_9 \<subseteq> interp_order (poly_algebra ex_A ex_P) nat_gt"
proof -
  have "a * (2 * b + c + 1) > 2 * (a * b) + a * c + 1" if "a \<ge> 2" for a b c :: nat
    using that by (simp add: algebra_simps)
  moreover have "2 * (2 * a + b + 1) + c + 1 > 2 * a + (2 * b + c + 1) + 1" for a b c :: nat
    by simp
  ultimately show ?thesis
    by (auto simp: R_5_3_9_def interp_order_def nat_gt_def valuation_def) (auto simp: ex_A_def)
qed

theorem R_5_3_9_terminating: "terminating_trs R_5_3_9"
  using terminating_trs_iff_reduction_order poly_order_reduction_order[OF monotone_ex]
    R_5_3_9_oriented by blast

no_notation plus_t (infixl \<open>\<oplus>\<close> 65) and times_t (infixl \<open>\<odot>\<close> 70)

end

end
