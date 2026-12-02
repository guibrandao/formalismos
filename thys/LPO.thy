theory LPO
  imports Simplification_Orders
begin

section \<open>Lexicographic path orders\<close>

text \<open>Baader \& Nipkow, Section 5.4.2.\<close>

subsection \<open>Definition\<close>

text \<open>Definition 5.4.12. The precedence \<open>pr\<close> is a strict order on function symbols, with
  \<open>f \<succ>\<^sub>pr g\<close> meaning \<open>f > g\<close>. The book defines \<open>>\<^sub>l\<^sub>p\<^sub>o\<close> by recursion on \<open>|s| + |t|\<close>; we
  define it inductively, which yields the same relation. In (LPO2a) \<open>t\<close> need not be a
  \<open>Fun\<close>-term: when \<open>t\<close> is a variable, (LPO2a) implies (LPO1). In (LPO2c) the equal-length
  argument lists are compared lexicographically by \<open>lex_ext\<close>.\<close>

inductive lpo :: "'f rel \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" for pr where
  lpo1: "x \<in> vars s \<Longrightarrow> s \<noteq> Var x \<Longrightarrow> lpo pr s (Var x)"
| lpo2a: "s\<^sub>i \<in> set ss \<Longrightarrow> s\<^sub>i = t \<or> lpo pr s\<^sub>i t \<Longrightarrow> lpo pr (Fun f ss) t"
| lpo2b: "f \<succ>\<^sub>pr g \<Longrightarrow> \<forall>t\<^sub>j \<in> set ts. lpo pr (Fun f ss) t\<^sub>j \<Longrightarrow> lpo pr (Fun f ss) (Fun g ts)"
| lpo2c: "\<forall>t\<^sub>j \<in> set ts. lpo pr (Fun f ss) t\<^sub>j \<Longrightarrow> lex_ext (lpo pr) ss ts \<Longrightarrow>
    lpo pr (Fun f ss) (Fun f ts)"

definition lpo_rel :: "'f rel \<Rightarrow> ('f, 'v) term rel" where
  "lpo_rel pr = {(s, t). lpo pr s t}"

subsection \<open>Theorem 5.4.14: the LPO is a simplification order\<close>

context
  fixes pr :: "'f rel"
  assumes po: "partial_ordering pr"
begin

abbreviation lpo_gt :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>>\<^sub>l\<^sub>p\<^sub>o\<close> 50) where
  "s >\<^sub>l\<^sub>p\<^sub>o t \<equiv> lpo pr s t"

abbreviation lpo_ge :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<ge>\<^sub>l\<^sub>p\<^sub>o\<close> 50) where
  "s \<ge>\<^sub>l\<^sub>p\<^sub>o t \<equiv> s = t \<or> s >\<^sub>l\<^sub>p\<^sub>o t"

lemma pr_irrefl: "\<not> f \<succ>\<^sub>pr f"
  using po by (simp add: partial_ordering_def irrefl_def)

lemma pr_trans: "f \<succ>\<^sub>pr g \<Longrightarrow> g \<succ>\<^sub>pr h \<Longrightarrow> f \<succ>\<^sub>pr h"
  using po by (auto simp: partial_ordering_def dest: transD)

lemma lpo_Var_left [simp]: "\<not> Var x >\<^sub>l\<^sub>p\<^sub>o t"
  by (auto elim: lpo.cases)

text \<open>(1) \<open>s >\<^sub>l\<^sub>p\<^sub>o t\<close> implies \<open>Var(s) \<supseteq> Var(t)\<close>.\<close>

lemma lpo_vars: "s >\<^sub>l\<^sub>p\<^sub>o t \<Longrightarrow> vars t \<subseteq> vars s"
proof (induct rule: lpo.induct)
  case (lpo2a s\<^sub>i ss t f)
  then show ?case by auto
qed fastforce+

lemma lpo_size: "s\<^sub>i \<in> set ss \<Longrightarrow> size s\<^sub>i < size (Fun f ss)"
  by (simp add: le_imp_less_Suc size_list_estimation')

text \<open>(3) The subterm property.\<close>

lemma lpo_arg: "s\<^sub>i \<in> set ss \<Longrightarrow> Fun f ss >\<^sub>l\<^sub>p\<^sub>o s\<^sub>i"
  by (blast intro: lpo2a)

lemma lpo_supt: "s \<rhd> t \<Longrightarrow> s >\<^sub>l\<^sub>p\<^sub>o t"
proof (induct s)
  case (Fun f ss)
  then obtain u where "u \<in> set ss" "u \<unrhd> t" by (auto simp: Fun_supt_iff)
  with Fun.hyps show ?case by (auto simp: supteq_iff_supt_or_eq intro: lpo2a)
qed simp

text \<open>(2) Transitivity, by induction on \<open>|r| + |s| + |t|\<close>.\<close>

lemma lpo_trans: "r >\<^sub>l\<^sub>p\<^sub>o s \<Longrightarrow> s >\<^sub>l\<^sub>p\<^sub>o t \<Longrightarrow> r >\<^sub>l\<^sub>p\<^sub>o t"
proof (induct "size r + size s + size t" arbitrary: r s t rule: less_induct)
  case less
  note IH = less.hyps and rs = less.prems(1) and st = less.prems(2)
  show ?case
  proof (cases t)
    case (Var x)
    have "x \<in> vars r" using lpo_vars[OF rs] lpo_vars[OF st] Var by auto
    moreover have "r \<noteq> Var x" using rs by auto
    ultimately show ?thesis using Var by (auto intro: lpo1)
  next
    case (Fun h ts)
    obtain g ss where s: "s = Fun g ss" using st by (cases s) auto
    obtain f rs' where r: "r = Fun f rs'" using rs by (cases r) auto
    \<comment> \<open>\<open>r\<close> is greater than every argument of \<open>s\<close> unless \<open>r >\<^sub>l\<^sub>p\<^sub>o s\<close> is due to (LPO2a).\<close>
    show ?thesis
    proof (cases "\<exists>r\<^sub>i \<in> set rs'. r\<^sub>i \<ge>\<^sub>l\<^sub>p\<^sub>o s")
      case True
      then obtain r\<^sub>i where ri: "r\<^sub>i \<in> set rs'" "r\<^sub>i \<ge>\<^sub>l\<^sub>p\<^sub>o s" by blast
      have "r\<^sub>i \<ge>\<^sub>l\<^sub>p\<^sub>o t"
        using ri(2)
      proof
        assume "r\<^sub>i >\<^sub>l\<^sub>p\<^sub>o s"
        then show ?thesis using IH[of r\<^sub>i s t] st lpo_size[OF ri(1)] r by auto
      qed (use st in auto)
      with ri(1) show ?thesis unfolding r by (blast intro: lpo2a)
    next
      case not_2a: False
      have r_gt_ss: "\<forall>u \<in> set ss. r >\<^sub>l\<^sub>p\<^sub>o u" and fg: "f \<succ>\<^sub>pr g \<or> f = g"
        using rs not_2a unfolding r s by (cases rule: lpo.cases; simp)+
      show ?thesis
      proof (cases "\<exists>s\<^sub>i \<in> set ss. s\<^sub>i \<ge>\<^sub>l\<^sub>p\<^sub>o t")
        case True
        then obtain s\<^sub>i where si: "s\<^sub>i \<in> set ss" "s\<^sub>i \<ge>\<^sub>l\<^sub>p\<^sub>o t" by blast
        then show ?thesis
          using r_gt_ss IH[of r s\<^sub>i t] lpo_size[OF si(1)] s by auto
      next
        case no_si: False
        have s_gt_ts: "\<forall>u \<in> set ts. s >\<^sub>l\<^sub>p\<^sub>o u" and gh: "g \<succ>\<^sub>pr h \<or> g = h"
          using st no_si unfolding s Fun by (cases rule: lpo.cases; simp)+
        have r_gt_ts: "\<forall>u \<in> set ts. r >\<^sub>l\<^sub>p\<^sub>o u"
          using s_gt_ts IH[of r s] rs Fun lpo_size by fastforce
        show ?thesis
        proof (cases "f \<succ>\<^sub>pr h")
          case True
          then show ?thesis using r_gt_ts unfolding r Fun by (blast intro: lpo2b)
        next
          case False
          with fg gh have fgh: "f = g" "g = h" using pr_trans pr_irrefl by blast+
          have lex1: "lex_ext (lpo pr) rs' ss"
            using rs not_2a unfolding r s fgh by (cases rule: lpo.cases) (auto simp: pr_irrefl)
          have lex2: "lex_ext (lpo pr) ss ts"
            using st no_si unfolding s Fun fgh by (cases rule: lpo.cases) (auto simp: pr_irrefl)
          have "lex_ext (lpo pr) rs' ts"
          proof (rule lex_ext_trans[OF _ lex1 lex2])
            fix u v w assume u: "u \<in> set rs'" and v: "v \<in> set ss" and w: "w \<in> set ts"
              and "u >\<^sub>l\<^sub>p\<^sub>o v" and "v >\<^sub>l\<^sub>p\<^sub>o w"
            with IH[of u v w] lpo_size[OF u, of f] lpo_size[OF v, of g] lpo_size[OF w, of h]
            show "u >\<^sub>l\<^sub>p\<^sub>o w" unfolding r s Fun by auto
          qed
          with r_gt_ts show ?thesis unfolding r Fun fgh by (rule lpo2c)
        qed
      qed
    qed
  qed
qed

text \<open>(4) Closure under substitutions.\<close>

lemma lpo_subst: "s >\<^sub>l\<^sub>p\<^sub>o t \<Longrightarrow> \<sigma> \<cdot> s >\<^sub>l\<^sub>p\<^sub>o \<sigma> \<cdot> t"
proof (induct rule: lpo.induct)
  case (lpo1 x s)
  then have "s \<rhd> Var x" using supteq_Var_vars[OF lpo1(1)] by (auto simp: supteq_iff_supt_or_eq)
  then have "\<sigma> \<cdot> s \<rhd> \<sigma> \<cdot> Var x" by (rule supt_subst)
  then have "\<sigma> \<cdot> s >\<^sub>l\<^sub>p\<^sub>o \<sigma> \<cdot> Var x" by (rule lpo_supt)
  then show ?case by simp
next
  case (lpo2a s\<^sub>i ss t f)
  then have "\<sigma> \<cdot> s\<^sub>i \<in> set (map ((\<cdot>) \<sigma>) ss)" "\<sigma> \<cdot> s\<^sub>i \<ge>\<^sub>l\<^sub>p\<^sub>o \<sigma> \<cdot> t" by auto
  then show ?case unfolding subst_apply.simps(2) by (rule lpo.lpo2a)
next
  case (lpo2b f g ts ss)
  then show ?case unfolding subst_apply.simps(2) by (intro lpo.lpo2b) auto
next
  case (lpo2c ts f ss)
  then have "lex_ext (lpo pr) (map ((\<cdot>) \<sigma>) ss) (map ((\<cdot>) \<sigma>) ts)"
    by (auto intro: lex_ext_map[of "(\<lambda>u v. u >\<^sub>l\<^sub>p\<^sub>o \<sigma> \<cdot> v \<and> \<sigma> \<cdot> u >\<^sub>l\<^sub>p\<^sub>o \<sigma> \<cdot> v)"] elim!: lex_ext_map)
  with lpo2c show ?case unfolding subst_apply.simps(2) by (intro lpo.lpo2c) auto
qed

text \<open>(5) Compatibility with \<open>\<Sigma>\<close>-operations.\<close>

lemma lpo_ops: "s >\<^sub>l\<^sub>p\<^sub>o t \<Longrightarrow> Fun f (us @ s # vs) >\<^sub>l\<^sub>p\<^sub>o Fun f (us @ t # vs)"
proof -
  assume st: "s >\<^sub>l\<^sub>p\<^sub>o t"
  let ?s = "Fun f (us @ s # vs)"
  have "?s >\<^sub>l\<^sub>p\<^sub>o u" if "u \<in> set (us @ t # vs)" for u
  proof (cases "u = t")
    case True
    have "?s >\<^sub>l\<^sub>p\<^sub>o s" by (rule lpo_arg) simp
    with st True show ?thesis by (blast intro: lpo_trans)
  next
    case False
    with that show ?thesis by (auto intro: lpo_arg)
  qed
  then show ?thesis
    using lex_ext_append_Cons[of "lpo pr" s t] st by (blast intro: lpo2c)
qed

text \<open>(6) Irreflexivity.\<close>

lemma lpo_irrefl: "\<not> s >\<^sub>l\<^sub>p\<^sub>o s"
proof (induct s)
  case (Var x)
  then show ?case by simp
next
  case (Fun f ss)
  have "\<not> lex_ext (lpo pr) ss ss"
    using Fun by (rule lex_ext_irrefl)
  show ?case
  proof
    assume "Fun f ss >\<^sub>l\<^sub>p\<^sub>o Fun f ss"
    then show False
    proof (cases rule: lpo.cases)
      case (lpo2a s\<^sub>i)
      have "s\<^sub>i \<noteq> Fun f ss" using lpo_size[OF lpo2a(1)] by auto
      with lpo2a have "s\<^sub>i >\<^sub>l\<^sub>p\<^sub>o Fun f ss" by blast
      then have "s\<^sub>i >\<^sub>l\<^sub>p\<^sub>o s\<^sub>i" using lpo_arg[OF lpo2a(1)] by (blast intro: lpo_trans)
      with Fun lpo2a(1) show False by blast
    next
      case lpo2b
      then show False by (simp add: pr_irrefl)
    next
      case lpo2c
      with \<open>\<not> lex_ext (lpo pr) ss ss\<close> show False by blast
    qed
  qed
qed

theorem lpo_simplification_order: "simplification_order (lpo_rel pr)"
  unfolding simplification_order_def rewrite_order_def partial_ordering_def rewrite_relation_def
    subterm_property_def compatible_ops_def closed_subst_def lpo_rel_def
  by (auto simp: irrefl_def trans_def lpo_irrefl intro: lpo_trans lpo_ops lpo_subst lpo_supt)

end

subsection \<open>Examples\<close>

subsubsection \<open>Example 5.4.13\<close>

text \<open>\<open>\<Sigma> = {f, i, e}\<close> with \<open>f\<close> binary, \<open>i\<close> unary, \<open>e\<close> a constant, and \<open>i > f > e\<close>. The
  variables \<open>x, y, z\<close> are \<open>0, 1, 2\<close>.\<close>

datatype sym_5_4_13 = F | I | E

definition pr_5_4_13 :: "sym_5_4_13 rel" where
  "pr_5_4_13 = {(I, F), (F, E), (I, E)}"

lemma po_5_4_13: "partial_ordering pr_5_4_13"
  by (auto simp: partial_ordering_def pr_5_4_13_def irrefl_def trans_def)

context
begin

private abbreviation gt_ex1 (infix \<open>>\<^sub>l\<^sub>p\<^sub>o\<close> 50) where "u >\<^sub>l\<^sub>p\<^sub>o v \<equiv> lpo pr_5_4_13 u v"
private abbreviation x :: "('f, nat) term" where "x \<equiv> Var 0"
private abbreviation y :: "('f, nat) term" where "y \<equiv> Var 1"
private abbreviation z :: "('f, nat) term" where "z \<equiv> Var 2"
private abbreviation f_t where "f_t u v \<equiv> Fun F [u, v]"
private abbreviation i_t where "i_t u \<equiv> Fun I [u]"
private abbreviation e_t :: "(sym_5_4_13, nat) term" where "e_t \<equiv> Fun E []"

lemma example_5_4_13_1: "f_t e_t x >\<^sub>l\<^sub>p\<^sub>o x"
  by (rule lpo1) auto

lemma example_5_4_13_2: "i_t e_t >\<^sub>l\<^sub>p\<^sub>o e_t"
  by (rule lpo2a[where s\<^sub>i = e_t]) auto

lemma example_5_4_13_3: "i_t (f_t x y) >\<^sub>l\<^sub>p\<^sub>o f_t (i_t y) (i_t x)"
proof -
  have sub: "i_t (f_t x y) >\<^sub>l\<^sub>p\<^sub>o Var v" if "v \<in> {0, 1}" for v
    using that by (intro lpo_supt[OF po_5_4_13]) (auto simp: Fun_supt_iff supteq_iff_supt_or_eq)
  have "i_t (f_t x y) >\<^sub>l\<^sub>p\<^sub>o i_t (Var v)" if "v \<in> {0, 1}" for v
    using sub[OF that] that by (intro lpo2c) (auto intro!: lpo1)
  then show ?thesis by (intro lpo2b) (auto simp: pr_5_4_13_def)
qed

lemma example_5_4_13_4: "f_t (f_t x y) z >\<^sub>l\<^sub>p\<^sub>o f_t x (f_t y z)"
proof -
  have sub: "f_t (f_t x y) z >\<^sub>l\<^sub>p\<^sub>o Var v" if "v \<in> {0, 1, 2}" for v
    using that by (intro lpo_supt[OF po_5_4_13]) (auto simp: Fun_supt_iff supteq_iff_supt_or_eq)
  have step1: "f_t x y >\<^sub>l\<^sub>p\<^sub>o x" and step2: "f_t x y >\<^sub>l\<^sub>p\<^sub>o y"
    by (intro lpo1; simp)+
  have "f_t (f_t x y) z >\<^sub>l\<^sub>p\<^sub>o f_t y z"
    using sub step2 by (intro lpo2c) simp_all
  with sub step1 show ?thesis by (intro lpo2c) simp_all
qed

no_notation gt_ex1 (infix \<open>>\<^sub>l\<^sub>p\<^sub>o\<close> 50)

end

subsubsection \<open>Example 5.4.15: Ackermann's function\<close>

text \<open>The system \<open>R\<^sub>A\<^sub>c\<^sub>k\<close> of Example 5.3.11 terminates, as shown by the lexicographic path
  order induced by \<open>a > s\<close>. Its reductions cannot be bounded by a primitive recursive
  function, so no polynomial order shows its termination.\<close>

datatype sym_ack = A | S | Z

definition pr_ack :: "sym_ack rel" where
  "pr_ack = {(A, S)}"

lemma po_ack: "partial_ordering pr_ack"
  by (auto simp: partial_ordering_def pr_ack_def irrefl_def trans_def)

context
begin

private abbreviation gt_ack (infix \<open>>\<^sub>l\<^sub>p\<^sub>o\<close> 50) where "u >\<^sub>l\<^sub>p\<^sub>o v \<equiv> lpo pr_ack u v"
private abbreviation ack where "ack u v \<equiv> Fun A [u, v]"
private abbreviation suc where "suc u \<equiv> Fun S [u]"
private abbreviation zero :: "(sym_ack, nat) term" where "zero \<equiv> Fun Z []"
private abbreviation vx :: "(sym_ack, nat) term" where "vx \<equiv> Var 0"
private abbreviation vy :: "(sym_ack, nat) term" where "vy \<equiv> Var 1"

definition R_ack :: "(sym_ack, nat) term rel" where
  "R_ack = {
    (ack zero vy, suc vy),
    (ack (suc vx) zero, ack vx (suc zero)),
    (ack (suc vx) (suc vy), ack vx (ack (suc vx) vy))}"

lemma R_ack_lpo: "R_ack \<subseteq> lpo_rel pr_ack"
proof -
  have sub: "u >\<^sub>l\<^sub>p\<^sub>o v" if "u \<rhd> v" for u v :: "(sym_ack, nat) term"
    using that by (rule lpo_supt[OF po_ack])
  have AS: "A \<succ>\<^sub>pr_ack S" by (simp add: pr_ack_def)
  note supt_simps = Fun_supt_iff supteq_iff_supt_or_eq
  \<comment> \<open>\<open>a(0, y) > s(y)\<close> by (LPO2b).\<close>
  have 1: "ack zero vy >\<^sub>l\<^sub>p\<^sub>o suc vy"
    by (intro lpo2b AS) (auto intro!: sub simp: supt_simps)
  \<comment> \<open>\<open>a(s(x), 0) > a(x, s(0))\<close> by (LPO2c), since \<open>s(x) > x\<close>.\<close>
  have "ack (suc vx) zero >\<^sub>l\<^sub>p\<^sub>o suc zero"
    by (intro lpo2b AS) (auto intro!: sub simp: supt_simps)
  moreover have "ack (suc vx) zero >\<^sub>l\<^sub>p\<^sub>o vx" "suc vx >\<^sub>l\<^sub>p\<^sub>o vx"
    by (intro sub; simp add: supt_simps)+
  ultimately have 2: "ack (suc vx) zero >\<^sub>l\<^sub>p\<^sub>o ack vx (suc zero)"
    by (intro lpo2c) simp_all
  \<comment> \<open>\<open>a(s(x), s(y)) > a(x, a(s(x), y))\<close> by (LPO2c) twice.\<close>
  have "ack (suc vx) (suc vy) >\<^sub>l\<^sub>p\<^sub>o suc vx" "ack (suc vx) (suc vy) >\<^sub>l\<^sub>p\<^sub>o vy" "suc vy >\<^sub>l\<^sub>p\<^sub>o vy"
    "ack (suc vx) (suc vy) >\<^sub>l\<^sub>p\<^sub>o vx" "suc vx >\<^sub>l\<^sub>p\<^sub>o vx"
    by (intro sub; simp add: supt_simps)+
  moreover from this have "ack (suc vx) (suc vy) >\<^sub>l\<^sub>p\<^sub>o ack (suc vx) vy"
    by (intro lpo2c) simp_all
  ultimately have 3: "ack (suc vx) (suc vy) >\<^sub>l\<^sub>p\<^sub>o ack vx (ack (suc vx) vy)"
    by (intro lpo2c) simp_all
  from 1 2 3 show ?thesis by (auto simp: R_ack_def lpo_rel_def)
qed

no_notation gt_ack (infix \<open>>\<^sub>l\<^sub>p\<^sub>o\<close> 50)

end

interpretation ack: TRS R_ack
  by unfold_locales (auto simp: R_ack_def rewrite_rule_def)

theorem R_ack_terminating: "terminating_trs R_ack"
  using ack.simplification_order_terminating[OF _ lpo_simplification_order[OF po_ack] R_ack_lpo]
  by (simp add: R_ack_def)

end
