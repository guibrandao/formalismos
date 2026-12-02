theory LPO
  imports Simplification_Orders
begin

section \<open>Lexicographic path orders\<close>

text \<open>Baader \& Nipkow, Section 5.4.2.\<close>

subsection \<open>Definition\<close>

text \<open>Definition 5.4.12. The precedence \<open>pr\<close> is a strict order on function symbols, with
  \<open>(f, g) \<in> pr\<close> meaning \<open>f > g\<close>. The book defines \<open>>\<^sub>l\<^sub>p\<^sub>o\<close> by recursion on \<open>|s| + |t|\<close>; we
  define it inductively, which yields the same relation. In (LPO2c) the arguments are
  compared lexicographically: they agree up to position \<open>i\<close>, where \<open>s\<^sub>i >\<^sub>l\<^sub>p\<^sub>o t\<^sub>i\<close>.\<close>

inductive lpo :: "'f rel \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" for pr where
  lpo1: "x \<in> vars s \<Longrightarrow> s \<noteq> Var x \<Longrightarrow> lpo pr s (Var x)"
| lpo2a: "si \<in> set ss \<Longrightarrow> si = t \<or> lpo pr si t \<Longrightarrow> lpo pr (Fun f ss) t"
| lpo2b: "(f, g) \<in> pr \<Longrightarrow> \<forall>t \<in> set ts. lpo pr (Fun f ss) t \<Longrightarrow> lpo pr (Fun f ss) (Fun g ts)"
| lpo2c: "\<forall>t \<in> set ts. lpo pr (Fun f ss) t \<Longrightarrow> i < length ss \<Longrightarrow> i < length ts \<Longrightarrow>
    \<forall>j < i. ss ! j = ts ! j \<Longrightarrow> lpo pr (ss ! i) (ts ! i) \<Longrightarrow> lpo pr (Fun f ss) (Fun f ts)"

definition lpo_rel :: "'f rel \<Rightarrow> ('f, 'v) term rel" where
  "lpo_rel pr = {(s, t). lpo pr s t}"

subsection \<open>Theorem 5.4.14: the LPO is a simplification order\<close>

context
  fixes pr :: "'f rel"
  assumes po: "partial_ordering pr"
begin

lemma pr_irrefl: "(f, f) \<notin> pr"
  using po by (simp add: partial_ordering_def irrefl_def)

lemma pr_trans: "(f, g) \<in> pr \<Longrightarrow> (g, h) \<in> pr \<Longrightarrow> (f, h) \<in> pr"
  using po by (auto simp: partial_ordering_def dest: transD)

lemma lpo_Var_left [simp]: "\<not> lpo pr (Var x) t"
  by (auto elim: lpo.cases)

text \<open>(1) \<open>s >\<^sub>l\<^sub>p\<^sub>o t\<close> implies \<open>Var(s) \<supseteq> Var(t)\<close>.\<close>

lemma lpo_vars: "lpo pr s t \<Longrightarrow> vars t \<subseteq> vars s"
proof (induct rule: lpo.induct)
  case (lpo2a si ss t f)
  then show ?case by auto
qed fastforce+

lemma lpo_size: "si \<in> set ss \<Longrightarrow> size si < size (Fun f ss)"
  by (simp add: le_imp_less_Suc size_list_estimation')

text \<open>(3) The subterm property.\<close>

lemma lpo_arg: "si \<in> set ss \<Longrightarrow> lpo pr (Fun f ss) si"
  by (blast intro: lpo2a)

lemma lpo_supt: "s \<rhd> t \<Longrightarrow> lpo pr s t"
proof (induct s)
  case (Fun f ss)
  then obtain u where "u \<in> set ss" "u \<unrhd> t" by (auto simp: Fun_supt_iff)
  with Fun.hyps show ?case by (auto simp: supteq_iff_supt_or_eq intro: lpo2a)
qed simp

text \<open>(2) Transitivity, by induction on \<open>|r| + |s| + |t|\<close>.\<close>

lemma lpo_trans: "lpo pr r s \<Longrightarrow> lpo pr s t \<Longrightarrow> lpo pr r t"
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
    proof (cases "\<exists>ri \<in> set rs'. ri = s \<or> lpo pr ri s")
      case True
      then obtain ri where ri: "ri \<in> set rs'" "ri = s \<or> lpo pr ri s" by blast
      have "ri = t \<or> lpo pr ri t"
        using ri(2)
      proof
        assume "lpo pr ri s"
        then show ?thesis using IH[of ri s t] st lpo_size[OF ri(1)] r by auto
      qed (use st in auto)
      with ri(1) show ?thesis unfolding r by (blast intro: lpo2a)
    next
      case not_2a: False
      have r_gt_ss: "\<forall>u \<in> set ss. lpo pr r u" and fg: "(f, g) \<in> pr \<or> f = g"
        using rs not_2a unfolding r s by (cases rule: lpo.cases; simp)+
      show ?thesis
      proof (cases "\<exists>si \<in> set ss. si = t \<or> lpo pr si t")
        case True
        then obtain si where si: "si \<in> set ss" "si = t \<or> lpo pr si t" by blast
        then show ?thesis
          using r_gt_ss IH[of r si t] lpo_size[OF si(1)] s by auto
      next
        case no_si: False
        have s_gt_ts: "\<forall>u \<in> set ts. lpo pr s u" and gh: "(g, h) \<in> pr \<or> g = h"
          using st no_si unfolding s Fun by (cases rule: lpo.cases; simp)+
        have r_gt_ts: "\<forall>u \<in> set ts. lpo pr r u"
          using s_gt_ts IH[of r s] rs Fun lpo_size by fastforce
        show ?thesis
        proof (cases "(f, h) \<in> pr")
          case True
          then show ?thesis using r_gt_ts unfolding r Fun by (blast intro: lpo2b)
        next
          case False
          with fg gh have fgh: "f = g" "g = h" using pr_trans pr_irrefl by blast+
          from rs not_2a obtain i where i: "i < length rs'" "i < length ss"
            "\<forall>j < i. rs' ! j = ss ! j" "lpo pr (rs' ! i) (ss ! i)"
            unfolding r s fgh by (cases rule: lpo.cases) (auto simp: pr_irrefl)
          from st no_si obtain k where k: "k < length ss" "k < length ts"
            "\<forall>j < k. ss ! j = ts ! j" "lpo pr (ss ! k) (ts ! k)"
            unfolding s Fun fgh by (cases rule: lpo.cases) (auto simp: pr_irrefl)
          consider "i < k" | "k < i" | "i = k" by linarith
          then show ?thesis
          proof cases
            case 1
            with i k have "lpo pr (rs' ! i) (ts ! i)" "\<forall>j < i. rs' ! j = ts ! j" by auto
            with i k 1 r_gt_ts show ?thesis unfolding r Fun fgh by (intro lpo2c[where i = i]) auto
          next
            case 2
            with i k have "lpo pr (rs' ! k) (ts ! k)" "\<forall>j < k. rs' ! j = ts ! j" by auto
            with i k 2 r_gt_ts show ?thesis unfolding r Fun fgh by (intro lpo2c[where i = k]) auto
          next
            case 3
            have sz1: "size (rs' ! i) < size r" unfolding r using i(1) by (intro lpo_size nth_mem)
            have sz2: "size (ss ! i) < size s" unfolding s using i(2) by (intro lpo_size nth_mem)
            have sz3: "size (ts ! i) < size t" unfolding Fun using k(2) 3 by (intro lpo_size nth_mem) simp
            have "lpo pr (rs' ! i) (ts ! i)"
              by (intro IH[of "rs' ! i" "ss ! i" "ts ! i"]) (use sz1 sz2 sz3 i(4) k(4) 3 in auto)
            with i k 3 r_gt_ts show ?thesis unfolding r Fun fgh by (intro lpo2c[where i = i]) auto
          qed
        qed
      qed
    qed
  qed
qed

text \<open>(4) Closure under substitutions.\<close>

lemma lpo_subst: "lpo pr s t \<Longrightarrow> lpo pr (\<sigma> \<cdot> s) (\<sigma> \<cdot> t)"
proof (induct rule: lpo.induct)
  case (lpo1 x s)
  then have "s \<rhd> Var x" using supteq_Var_vars[OF lpo1(1)] by (auto simp: supteq_iff_supt_or_eq)
  then have "\<sigma> \<cdot> s \<rhd> \<sigma> \<cdot> Var x" by (rule supt_subst)
  then have "lpo pr (\<sigma> \<cdot> s) (\<sigma> \<cdot> Var x)" by (rule lpo_supt)
  then show ?case by simp
next
  case (lpo2a si ss t f)
  then have "\<sigma> \<cdot> si \<in> set (map ((\<cdot>) \<sigma>) ss)" "\<sigma> \<cdot> si = \<sigma> \<cdot> t \<or> lpo pr (\<sigma> \<cdot> si) (\<sigma> \<cdot> t)" by auto
  then show ?case unfolding subst_apply.simps(2) by (rule lpo.lpo2a)
next
  case (lpo2b f g ts ss)
  then show ?case unfolding subst_apply.simps(2) by (intro lpo.lpo2b) auto
next
  case (lpo2c ts f ss i)
  then show ?case unfolding subst_apply.simps(2) by (intro lpo.lpo2c[where i = i]) auto
qed

text \<open>(5) Compatibility with \<open>\<Sigma>\<close>-operations.\<close>

lemma lpo_ops: "lpo pr s t \<Longrightarrow> lpo pr (Fun f (us @ s # vs)) (Fun f (us @ t # vs))"
proof -
  assume st: "lpo pr s t"
  let ?s = "Fun f (us @ s # vs)"
  have "lpo pr ?s u" if "u \<in> set (us @ t # vs)" for u
  proof (cases "u = t")
    case True
    have "lpo pr ?s s" by (rule lpo_arg) simp
    with st True show ?thesis by (blast intro: lpo_trans)
  next
    case False
    with that show ?thesis by (auto intro: lpo_arg)
  qed
  moreover have "\<forall>j < length us. (us @ s # vs) ! j = (us @ t # vs) ! j"
    by (simp add: nth_append)
  ultimately show ?thesis using st lpo2c[where ts = "us @ t # vs" and f = f and ss = "us @ s # vs" and i = "length us"] by simp
qed

text \<open>(6) Irreflexivity.\<close>

lemma lpo_irrefl: "\<not> lpo pr s s"
proof (induct s)
  case (Var x)
  then show ?case by simp
next
  case (Fun f ss)
  show ?case
  proof
    assume "lpo pr (Fun f ss) (Fun f ss)"
    then show False
    proof (cases rule: lpo.cases)
      case (lpo2a si)
      have "si \<noteq> Fun f ss" using lpo_size[OF lpo2a(1)] by auto
      with lpo2a have "lpo pr si (Fun f ss)" by blast
      then have "lpo pr si si" using lpo_arg[OF lpo2a(1)] by (blast intro: lpo_trans)
      with Fun lpo2a(1) show False by blast
    next
      case lpo2b
      then show False by (simp add: pr_irrefl)
    next
      case (lpo2c i)
      with Fun show False by (meson nth_mem)
    qed
  qed
qed

theorem lpo_simplification_order: "simplification_order (lpo_rel pr)"
  unfolding simplification_order_def rewrite_order_def partial_ordering_def rewrite_relation_def
    subterm_property_def compatible_ops_def closed_subst_def lpo_rel_def
  by (auto simp: irrefl_def trans_def lpo_irrefl intro: lpo_trans lpo_ops lpo_subst lpo_supt)

end

subsection \<open>Examples\<close>

text \<open>Simple comparisons follow from the subterm property.\<close>

lemma lpo_supt_concrete: "partial_ordering pr \<Longrightarrow> s \<rhd> t \<Longrightarrow> lpo pr s t"
  by (rule lpo_supt)

subsubsection \<open>Example 5.4.13\<close>

text \<open>\<open>\<Sigma> = {f, i, e}\<close> with \<open>f\<close> binary, \<open>i\<close> unary, \<open>e\<close> a constant, and \<open>i > f > e\<close>. The
  variables \<open>x, y, z\<close> are \<open>0, 1, 2\<close>.\<close>

datatype sym_5_4_13 = F | I | E

definition pr_5_4_13 :: "sym_5_4_13 rel" where
  "pr_5_4_13 = {(I, F), (F, E), (I, E)}"

lemma po_5_4_13: "partial_ordering pr_5_4_13"
  by (auto simp: partial_ordering_def pr_5_4_13_def irrefl_def trans_def)

abbreviation lpo_5_4_13 :: "(sym_5_4_13, nat) term \<Rightarrow> (sym_5_4_13, nat) term \<Rightarrow> bool" where
  "lpo_5_4_13 \<equiv> lpo pr_5_4_13"

lemma example_5_4_13_1: "lpo_5_4_13 (Fun F [Fun E [], Var 0]) (Var 0)"
  by (rule lpo1) auto

lemma example_5_4_13_2: "lpo_5_4_13 (Fun I [Fun E []]) (Fun E [])"
  by (rule lpo2a[where si = "Fun E []"]) auto

lemma example_5_4_13_3:
  "lpo_5_4_13 (Fun I [Fun F [Var 0, Var 1]]) (Fun F [Fun I [Var 1], Fun I [Var 0]])"
proof -
  let ?s = "Fun I [Fun F [Var 0, Var 1]]"
  have sub: "lpo_5_4_13 ?s (Var x)" if "x \<in> {0, 1}" for x
    using that by (intro lpo_supt[OF po_5_4_13]) (auto simp: Fun_supt_iff supteq_iff_supt_or_eq)
  have "lpo_5_4_13 ?s (Fun I [Var x])" if "x \<in> {0, 1}" for x
  proof (rule lpo2c[where i = 0])
    show "lpo_5_4_13 ([Fun F [Var 0, Var 1]] ! 0) ([Var x] ! 0)"
      using that by (auto intro: lpo1)
  qed (use sub that in auto)
  then show ?thesis by (intro lpo2b) (auto simp: pr_5_4_13_def)
qed

lemma example_5_4_13_4:
  "lpo_5_4_13 (Fun F [Fun F [Var 0, Var 1], Var 2]) (Fun F [Var 0, Fun F [Var 1, Var 2]])"
proof -
  let ?s = "Fun F [Fun F [Var 0, Var 1], Var 2]"
  have sub: "lpo_5_4_13 ?s (Var x)" if "x \<in> {0, 1, 2}" for x
    using that by (intro lpo_supt[OF po_5_4_13]) (auto simp: Fun_supt_iff supteq_iff_supt_or_eq)
  have "lpo_5_4_13 ?s (Fun F [Var 1, Var 2])"
  proof (rule lpo2c[where i = 0])
    show "lpo_5_4_13 ([Fun F [Var 0, Var 1], Var 2] ! 0) ([Var 1, Var 2] ! 0)"
      by (auto intro: lpo1)
  qed (use sub in auto)
  moreover have "lpo_5_4_13 ([Fun F [Var 0, Var 1], Var 2] ! 0) ([Var 0, Fun F [Var 1, Var 2]] ! 0)"
    by (auto intro: lpo1)
  ultimately show ?thesis using sub by (intro lpo2c[where i = 0]) auto
qed

subsubsection \<open>Example 5.4.15: Ackermann's function\<close>

text \<open>The system \<open>R\<^sub>A\<^sub>c\<^sub>k\<close> of Example 5.3.11 terminates, as shown by the lexicographic path
  order induced by \<open>a > s\<close>. Its reductions cannot be bounded by a primitive recursive
  function, so no polynomial order shows its termination.\<close>

datatype sym_ack = A | S | Z

definition pr_ack :: "sym_ack rel" where
  "pr_ack = {(A, S)}"

lemma po_ack: "partial_ordering pr_ack"
  by (auto simp: partial_ordering_def pr_ack_def irrefl_def trans_def)

definition R_ack :: "(sym_ack, nat) term rel" where
  "R_ack = {
    (Fun A [Fun Z [], Var 1], Fun S [Var 1]),
    (Fun A [Fun S [Var 0], Fun Z []], Fun A [Var 0, Fun S [Fun Z []]]),
    (Fun A [Fun S [Var 0], Fun S [Var 1]], Fun A [Var 0, Fun A [Fun S [Var 0], Var 1]])}"

lemma R_ack_lpo: "R_ack \<subseteq> lpo_rel pr_ack"
proof -
  have sub: "lpo pr_ack s t" if "s \<rhd> t" for s t :: "(sym_ack, nat) term"
    using that by (rule lpo_supt[OF po_ack])
  have AS: "(A, S) \<in> pr_ack" by (simp add: pr_ack_def)
  note supt_simps = Fun_supt_iff supteq_iff_supt_or_eq
  let ?x = "Var 0 :: (sym_ack, nat) term" and ?y = "Var 1 :: (sym_ack, nat) term"
  let ?l1 = "Fun A [Fun Z [], ?y]" and ?l2 = "Fun A [Fun S [?x], Fun Z []]"
    and ?l3 = "Fun A [Fun S [?x], Fun S [?y]]"
  \<comment> \<open>\<open>a(0, y) > s(y)\<close> by (LPO2b).\<close>
  have 1: "lpo pr_ack ?l1 (Fun S [?y])"
    by (intro lpo2b AS) (auto intro!: sub simp: supt_simps)
  \<comment> \<open>\<open>a(s(x), 0) > a(x, s(0))\<close> by (LPO2c), since \<open>s(x) > x\<close>.\<close>
  have "lpo pr_ack ?l2 (Fun S [Fun Z []])"
    by (intro lpo2b AS) (auto intro!: sub simp: supt_simps)
  moreover have "lpo pr_ack ?l2 ?x" "lpo pr_ack (Fun S [?x]) ?x"
    by (intro sub; simp add: supt_simps)+
  ultimately have 2: "lpo pr_ack ?l2 (Fun A [?x, Fun S [Fun Z []]])"
    by (intro lpo2c[where i = 0]) auto
  \<comment> \<open>\<open>a(s(x), s(y)) > a(x, a(s(x), y))\<close> by (LPO2c) twice.\<close>
  have "lpo pr_ack ?l3 (Fun S [?x])" "lpo pr_ack ?l3 ?y" "lpo pr_ack (Fun S [?y]) ?y"
    "lpo pr_ack ?l3 ?x" "lpo pr_ack (Fun S [?x]) ?x"
    by (intro sub; simp add: supt_simps)+
  moreover from this have "lpo pr_ack ?l3 (Fun A [Fun S [?x], ?y])"
    by (intro lpo2c[where i = 1]) (auto simp: less_Suc_eq)
  ultimately have 3: "lpo pr_ack ?l3 (Fun A [?x, Fun A [Fun S [?x], ?y]])"
    by (intro lpo2c[where i = 0]) auto
  from 1 2 3 show ?thesis by (auto simp: R_ack_def lpo_rel_def)
qed

interpretation ack: TRS R_ack
  by unfold_locales (auto simp: R_ack_def rewrite_rule_def)

theorem R_ack_terminating: "ARS.is_terminating (rstep R_ack)"
  using ack.simplification_order_terminating[OF _ lpo_simplification_order[OF po_ack] R_ack_lpo]
  by (simp add: R_ack_def)

end
