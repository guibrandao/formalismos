theory Termination
  imports Term_Rewriting Partial_Orders
begin

section \<open>Termination\<close>

text \<open>Baader \& Nipkow, Chapter 5. This theory covers the decidable case of right-ground
  systems (Section 5.1.2) and reduction orders (Section 5.2). The undecidability of
  termination (Section 5.1.1), which goes through Turing machines, is not formalized.\<close>

subsection \<open>Subterms\<close>

text \<open>\<open>s \<unrhd> t\<close> (or \<open>t \<unlhd> s\<close>): \<open>t\<close> is a subterm of \<open>s\<close>;
  \<open>s \<rhd> t\<close> (or \<open>t \<lhd> s\<close>): \<open>t\<close> is a proper subterm of \<open>s\<close>.\<close>

definition supteq :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<unrhd>\<close> 50) where
  "s \<unrhd> t \<longleftrightarrow> (\<exists>p \<in> poss s. s |_ p = t)"

definition supt :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<rhd>\<close> 50) where
  "s \<rhd> t \<longleftrightarrow> (\<exists>p \<in> poss s. p \<noteq> [] \<and> s |_ p = t)"

abbreviation subteq :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<unlhd>\<close> 50) where
  "t \<unlhd> s \<equiv> s \<unrhd> t"

abbreviation subt :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<lhd>\<close> 50) where
  "t \<lhd> s \<equiv> s \<rhd> t"

lemma supteq_refl [simp]: "s \<unrhd> s"
  unfolding supteq_def by (auto intro: bexI[of _ "[]"])

lemma supteq_iff_supt_or_eq: "s \<unrhd> t \<longleftrightarrow> s \<rhd> t \<or> s = t"
  unfolding supteq_def supt_def by (metis Nil_in_poss subt_at.simps(1))

lemma supt_imp_supteq: "s \<rhd> t \<Longrightarrow> s \<unrhd> t"
  by (simp add: supteq_iff_supt_or_eq)

lemma Fun_supt_iff: "Fun f ts \<rhd> t \<longleftrightarrow> (\<exists>u \<in> set ts. u \<unrhd> t)"
proof
  assume "Fun f ts \<rhd> t"
  then obtain p where "p \<in> poss (Fun f ts)" "p \<noteq> []" "Fun f ts |_ p = t"
    unfolding supt_def by blast
  then obtain i q where "p = i # q" "i < length ts" "q \<in> poss (ts ! i)" "ts ! i |_ q = t"
    by (cases p) auto
  then show "\<exists>u \<in> set ts. u \<unrhd> t"
    unfolding supteq_def by (auto intro: nth_mem)
next
  assume "\<exists>u \<in> set ts. u \<unrhd> t"
  then obtain i q where "i < length ts" "q \<in> poss (ts ! i)" "ts ! i |_ q = t"
    unfolding supteq_def by (auto simp: in_set_conv_nth)
  then show "Fun f ts \<rhd> t"
    unfolding supt_def by (auto intro!: bexI[of _ "i # q"])
qed

lemma Fun_supt [intro]: "u \<in> set ts \<Longrightarrow> Fun f ts \<rhd> u"
  unfolding Fun_supt_iff by (blast intro: supteq_refl)

lemma Var_not_supt [simp]: "\<not> Var x \<rhd> t"
  unfolding supt_def by auto

lemma supteq_Var_iff [simp]: "Var x \<unrhd> t \<longleftrightarrow> t = Var x"
  by (auto simp: supteq_iff_supt_or_eq)

lemma supteq_trans: "s \<unrhd> t \<Longrightarrow> t \<unrhd> u \<Longrightarrow> s \<unrhd> u"
  unfolding supteq_def by (metis poss_subt_at subt_at_append)

lemma supt_size: "s \<rhd> t \<Longrightarrow> size t < size s"
proof (induct s)
  case (Fun f ts)
  then obtain u where u: "u \<in> set ts" "u \<unrhd> t" by (auto simp: Fun_supt_iff)
  then have "size u < size (Fun f ts)"
    by (simp add: le_imp_less_Suc size_list_estimation')
  with Fun.hyps[OF u(1)] u(2) show ?case
    by (auto simp: supteq_iff_supt_or_eq)
qed simp

lemma supt_irrefl [simp]: "\<not> t \<rhd> t"
  using supt_size by blast

lemma supteq_supt_trans: "s \<unrhd> t \<Longrightarrow> t \<rhd> u \<Longrightarrow> s \<rhd> u"
  by (metis supteq_iff_supt_or_eq supteq_trans supt_irrefl supt_size order_less_asym)

lemma supt_supteq_trans: "s \<rhd> t \<Longrightarrow> t \<unrhd> u \<Longrightarrow> s \<rhd> u"
  by (metis supteq_iff_supt_or_eq supteq_trans supt_irrefl supt_size order_less_asym)

lemma supt_trans: "s \<rhd> t \<Longrightarrow> t \<rhd> u \<Longrightarrow> s \<rhd> u"
  by (blast intro: supt_supteq_trans supt_imp_supteq)

lemma supteq_subst: "s \<unrhd> t \<Longrightarrow> \<sigma> \<cdot> s \<unrhd> \<sigma> \<cdot> t"
  unfolding supteq_def by (metis poss_subst_apply subt_at_subst_apply)

lemma supt_subst: "s \<rhd> t \<Longrightarrow> \<sigma> \<cdot> s \<rhd> \<sigma> \<cdot> t"
  unfolding supt_def by (metis poss_subst_apply subt_at_subst_apply)

lemma replace_at_supteq: "p \<in> poss s \<Longrightarrow> s\<lbrakk>p \<leftarrow> t\<rbrakk> \<unrhd> t"
  unfolding supteq_def
  by (metis Nil_in_poss append_Nil2 poss_replace_at subt_at.simps(1) subt_at_replace_at_append)

lemma supteq_Var_vars: "x \<in> vars s \<Longrightarrow> s \<unrhd> Var x"
  unfolding supteq_def by (auto simp: vars_poss)

subsection \<open>Termination of a single element\<close>

text \<open>An element \<open>a\<close> terminates w.r.t.\ \<open>r\<close> if there is no infinite reduction
  \<open>a = a\<^sub>0 \<rightarrow> a\<^sub>1 \<rightarrow> a\<^sub>2 \<rightarrow> \<dots>\<close> starting from \<open>a\<close>. This coincides with membership in the
  accessible part of \<open>r\<inverse>\<close>, which provides well-founded induction along reductions.\<close>

definition terminating_from :: "'a rel \<Rightarrow> 'a \<Rightarrow> bool" where
  "terminating_from r a \<longleftrightarrow> (\<nexists>f. f 0 = a \<and> (\<forall>n. (f n, f (Suc n)) \<in> r))"

lemma is_terminating_iff_terminating_from:
  "ARS.is_terminating r \<longleftrightarrow> (\<forall>a. terminating_from r a)"
  unfolding ARS.is_terminating_def terminating_from_def by auto

lemma is_terminating_iff_wf: "ARS.is_terminating r \<longleftrightarrow> wf (r\<inverse>)"
proof -
  interpret ARS r .
  show ?thesis unfolding wf_terminating_equiv[symmetric] my_wf_eq ..
qed

lemma terminating_from_iff_acc:
  "terminating_from r a \<longleftrightarrow> a \<in> Wellfounded.acc (r\<inverse>)"
proof
  assume no_chain: "terminating_from r a"
  show "a \<in> Wellfounded.acc (r\<inverse>)"
  proof (rule ccontr)
    assume a: "a \<notin> Wellfounded.acc (r\<inverse>)"
    have "\<exists>f. \<forall>n. (f n \<notin> Wellfounded.acc (r\<inverse>) \<and> (n = 0 \<longrightarrow> f n = a)) \<and> (f n, f (Suc n)) \<in> r"
    proof (rule dependent_nat_choice)
      show "\<exists>x. x \<notin> Wellfounded.acc (r\<inverse>) \<and> (0 = (0 :: nat) \<longrightarrow> x = a)"
        using a by blast
    next
      fix x and n :: nat
      assume "x \<notin> Wellfounded.acc (r\<inverse>) \<and> (n = 0 \<longrightarrow> x = a)"
      then obtain y where "(x, y) \<in> r" and "y \<notin> Wellfounded.acc (r\<inverse>)"
        by (blast intro: accI)
      then show "\<exists>y. (y \<notin> Wellfounded.acc (r\<inverse>) \<and> (Suc n = 0 \<longrightarrow> y = a)) \<and> (x, y) \<in> r"
        by blast
    qed
    with no_chain show False
      unfolding terminating_from_def by blast
  qed
next
  assume "a \<in> Wellfounded.acc (r\<inverse>)"
  then show "terminating_from r a"
  proof (induct a rule: acc.induct)
    case (accI x)
    show ?case
      unfolding terminating_from_def
    proof
      assume "\<exists>f. f 0 = x \<and> (\<forall>n. (f n, f (Suc n)) \<in> r)"
      then obtain f where "f 0 = x" and f: "\<forall>n. (f n, f (Suc n)) \<in> r" by blast
      then have "(f 1, x) \<in> r\<inverse>" by (metis One_nat_def converseI)
      moreover have "\<exists>g. g 0 = f 1 \<and> (\<forall>n. (g n, g (Suc n)) \<in> r)"
        using f by (intro exI[of _ "\<lambda>n. f (Suc n)"]) simp
      ultimately show False
        using accI.hyps(2) unfolding terminating_from_def by blast
    qed
  qed
qed

lemma terminating_from_induct [consumes 1, case_names less]:
  assumes "terminating_from r a"
    and "\<And>x. terminating_from r x \<Longrightarrow> (\<And>y. (x, y) \<in> r \<Longrightarrow> P y) \<Longrightarrow> P x"
  shows "P a"
  using assms(1) unfolding terminating_from_iff_acc
proof (induct a rule: acc.induct)
  case (accI x)
  have "terminating_from r x"
    unfolding terminating_from_iff_acc using accI.hyps(1) by (rule Wellfounded.accI)
  then show ?case using assms(2) accI.hyps(2) by blast
qed

lemma terminating_from_step: "terminating_from r a \<Longrightarrow> (a, b) \<in> r \<Longrightarrow> terminating_from r b"
  unfolding terminating_from_iff_acc by (blast intro: acc_downward)

lemma terminating_from_rtrancl:
  assumes "terminating_from r a" and "(a, b) \<in> r\<^sup>*"
  shows "terminating_from r b"
  using assms(2,1) by (induct rule: rtrancl_induct) (auto intro: terminating_from_step)

lemma not_terminating_from_step:
  assumes "\<not> terminating_from r a"
  obtains b where "(a, b) \<in> r" and "\<not> terminating_from r b"
  using assms unfolding terminating_from_iff_acc by (blast intro: accI)

lemma chain_trancl:
  assumes "\<forall>n. (f n, f (Suc n)) \<in> r"
  shows "(f 0, f (Suc n)) \<in> r\<^sup>+"
  by (induct n) (use assms in \<open>auto intro: trancl_into_trancl\<close>)

abbreviation terminating_trs :: "('f, 'v) term rel \<Rightarrow> bool" where
  "terminating_trs R \<equiv> ARS.is_terminating (rstep R)"

subsection \<open>Termination and argument steps\<close>

text \<open>A step on a list of arguments rewrites exactly one of them. If every argument
  terminates, so does the list.\<close>

definition arg_step :: "'a rel \<Rightarrow> 'a list rel" where
  "arg_step r = {(us @ s # vs, us @ t # vs) | us s t vs. (s, t) \<in> r}"

lemma terminating_from_arg_step:
  assumes "\<forall>s \<in> set ss. terminating_from r s"
  shows "terminating_from (arg_step r) ss"
  using assms
proof (induct ss)
  case Nil
  show ?case unfolding terminating_from_iff_acc by (rule accI) (auto simp: arg_step_def)
next
  case (Cons s ss)
  then have "s \<in> Wellfounded.acc (r\<inverse>)" and "ss \<in> Wellfounded.acc ((arg_step r)\<inverse>)"
    by (auto simp: terminating_from_iff_acc)
  then show ?case unfolding terminating_from_iff_acc
  proof (induct s arbitrary: ss rule: acc.induct)
    case (accI s)
    note outer = accI.hyps(2)
    from accI.prems show ?case
    proof (induct ss rule: acc.induct)
      case (accI ss)
      have ss: "ss \<in> Wellfounded.acc ((arg_step r)\<inverse>)" using accI.hyps(1) by (rule Wellfounded.accI)
      show ?case
      proof (rule Wellfounded.accI)
        fix y assume "(y, s # ss) \<in> (arg_step r)\<inverse>"
        then obtain us a b vs where eq: "s # ss = us @ a # vs" and y: "y = us @ b # vs"
          and ab: "(a, b) \<in> r" by (auto simp: arg_step_def)
        show "y \<in> Wellfounded.acc ((arg_step r)\<inverse>)"
        proof (cases us)
          case Nil
          with eq y ab have "(b, s) \<in> r\<inverse>" and "y = b # ss" by auto
          with outer ss show ?thesis by blast
        next
          case (Cons u us')
          with eq y ab have "(us' @ b # vs, ss) \<in> (arg_step r)\<inverse>" and "y = s # us' @ b # vs"
            by (auto simp: arg_step_def)
          with accI.hyps(2) show ?thesis by blast
        qed
      qed
    qed
  qed
qed

lemma arg_step_list_update:
  assumes "i < length ts" and "(ts ! i, t) \<in> r"
  shows "(ts, ts[i := t]) \<in> arg_step r"
proof -
  have "ts = take i ts @ ts ! i # drop (Suc i) ts"
    using assms(1) by (rule id_take_nth_drop)
  moreover have "ts[i := t] = take i ts @ t # drop (Suc i) ts"
    using assms(1) by (rule upd_conv_take_nth_drop)
  ultimately show ?thesis
    using assms(2) unfolding arg_step_def by blast
qed

text \<open>If a term does not terminate, then some instance of a right-hand side does not
  terminate: take a minimal non-terminating subterm; since its arguments terminate,
  every infinite reduction from it must eventually perform a root step.\<close>

lemma nonterminating_rhs_instance:
  fixes R :: "('f, 'v) term rel"
  assumes "\<not> terminating_from (rstep R) t"
  shows "\<exists>(l, r) \<in> R. \<exists>\<sigma>. \<not> terminating_from (rstep R) (\<sigma> \<cdot> r)"
  using assms
proof (induct t)
  case (Var x)
  then obtain u where step: "(Var x, u) \<in> rstep R" and u: "\<not> terminating_from (rstep R) u"
    by (rule not_terminating_from_step)
  from step obtain l r p \<sigma> where "(l, r) \<in> R" "p \<in> poss (Var x :: ('f, 'v) term)"
    and "u = (Var x)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>"
    by (elim rstepE) blast
  with u show ?case by auto
next
  case (Fun f ts)
  show ?case
  proof (cases "\<forall>s \<in> set ts. terminating_from (rstep R) s")
    case False
    with Fun.hyps show ?thesis by blast
  next
    case True
    then have "terminating_from (arg_step (rstep R)) ts"
      by (rule terminating_from_arg_step)
    then show ?thesis using Fun.prems True
    proof (induct ts rule: terminating_from_induct)
      case (less ts)
      obtain u where step: "(Fun f ts, u) \<in> rstep R" and u: "\<not> terminating_from (rstep R) u"
        using less.prems(1) by (rule not_terminating_from_step)
      from step obtain l r p \<sigma> where lr: "(l, r) \<in> R" and p: "p \<in> poss (Fun f ts)"
        and lhs: "Fun f ts |_ p = \<sigma> \<cdot> l" and u_eq: "u = (Fun f ts)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>"
        by (rule rstepE)
      show ?case
      proof (cases p)
        case Nil
        with lr u u_eq show ?thesis by auto
      next
        case (Cons i q)
        let ?t = "(ts ! i)\<lbrakk>q \<leftarrow> \<sigma> \<cdot> r\<rbrakk>"
        from p lhs Cons have i: "i < length ts" and q: "q \<in> poss (ts ! i)"
          and "ts ! i |_ q = \<sigma> \<cdot> l" by auto
        with lr have arg: "(ts ! i, ?t) \<in> rstep R" by (auto intro: rstepI)
        have u': "u = Fun f (ts[i := ?t])" using u_eq Cons by simp
        have "\<forall>s \<in> set (ts[i := ?t]). terminating_from (rstep R) s"
          using less.prems(2) terminating_from_step[OF _ arg] i
          by (auto dest!: set_update_subset_insert[THEN subsetD] intro: nth_mem)
        with less.hyps(2)[OF arg_step_list_update[OF i arg]] u u' show ?thesis by blast
      qed
    qed
  qed
qed

subsection \<open>A decidable subcase: right-ground systems\<close>

text \<open>Section 5.1.2. \<open>R\<close> is right-ground if all its right-hand sides are ground.\<close>

definition right_ground :: "('f, 'v) term rel \<Rightarrow> bool" where
  "right_ground R \<longleftrightarrow> (\<forall>(l, r) \<in> R. ground r)"

lemma right_ground_subset: "right_ground R \<Longrightarrow> S \<subseteq> R \<Longrightarrow> right_ground S"
  unfolding right_ground_def by blast

text \<open>The direction (1) \<open>\<Rightarrow>\<close> (2) of Lemma 5.1.8, by induction on the size of \<open>R\<close>.\<close>

lemma right_ground_nonterminating_imp:
  assumes "finite R" and "right_ground R" and "\<not> terminating_trs R"
  shows "\<exists>(l, r) \<in> R. \<exists>t. (r, t) \<in> (rstep R)\<^sup>+ \<and> t \<unrhd> r"
  using assms
proof (induct R rule: finite_psubset_induct)
  case (psubset R)
  obtain t where "\<not> terminating_from (rstep R) t"
    using psubset.prems(2) by (auto simp: is_terminating_iff_terminating_from)
  then obtain l r \<sigma> where lr: "(l, r) \<in> R" and "\<not> terminating_from (rstep R) (\<sigma> \<cdot> r)"
    using nonterminating_rhs_instance by blast
  moreover have gr: "ground r" using psubset.prems(1) lr by (auto simp: right_ground_def)
  ultimately obtain g where g0: "g 0 = r" and g: "\<forall>n. (g n, g (Suc n)) \<in> rstep R"
    by (auto simp: terminating_from_def)
  let ?R' = "R - {(l, r)}"
  show ?case
  proof (cases "\<forall>n. (g n, g (Suc n)) \<in> rstep ?R'")
    case True
    \<comment> \<open>Case a: the rule \<open>l \<rightarrow> r\<close> is not used; apply the induction hypothesis to \<open>R - {l \<rightarrow> r}\<close>.\<close>
    then have nt: "\<not> terminating_trs ?R'"
      by (auto simp: is_terminating_iff_terminating_from terminating_from_def)
    have sub: "?R' \<subset> R" using lr by blast
    obtain l' r' t where "(l', r') \<in> ?R'" "(r', t) \<in> (rstep ?R')\<^sup>+" "t \<unrhd> r'"
      using psubset.hyps(2)[OF sub right_ground_subset[OF psubset.prems(1) Diff_subset[of R "{(l, r)}"]] nt]
      by blast
    moreover have "(rstep ?R')\<^sup>+ \<subseteq> (rstep R)\<^sup>+"
      by (intro trancl_mono_subset rstep_mono) blast
    ultimately show ?thesis by blast
  next
    case False
    \<comment> \<open>Case b: the rule \<open>l \<rightarrow> r\<close> is used, so \<open>r\<close> occurs in the result.\<close>
    then obtain n where n: "(g n, g (Suc n)) \<notin> rstep ?R'" by blast
    have "rstep R = rstep ?R' \<union> rstep {(l, r)}"
      using lr by (metis Un_insert_right insert_Diff rstep_Un sup_bot.right_neutral)
    with g n have "(g n, g (Suc n)) \<in> rstep {(l, r)}" by blast
    then obtain p \<tau> where "p \<in> poss (g n)" and "g (Suc n) = (g n)\<lbrakk>p \<leftarrow> \<tau> \<cdot> r\<rbrakk>"
      by (auto elim: rstepE)
    with gr have "g (Suc n) \<unrhd> r" by (simp add: replace_at_supteq)
    moreover have "(r, g (Suc n)) \<in> (rstep R)\<^sup>+" using chain_trancl[OF g] g0 by metis
    ultimately show ?thesis using lr by blast
  qed
qed

text \<open>If \<open>r \<rightarrow>\<^sup>+ t\<close> and \<open>t\<close> contains \<open>r\<close>, then \<open>r \<rightarrow>\<^sup>+ t = t[r]\<^sub>p \<rightarrow>\<^sup>+ t[t]\<^sub>p \<rightarrow>\<^sup>+ \<dots>\<close> is
  infinite. We argue with well-foundedness: no term containing \<open>r\<close> is minimal.\<close>

lemma trancl_supteq_imp_nonterminating:
  assumes "(r, t) \<in> (rstep R)\<^sup>+" and "t \<unrhd> r"
  shows "\<not> terminating_trs R"
proof
  assume "terminating_trs R"
  then have "wf (((rstep R)\<^sup>+)\<inverse>)"
    by (simp add: is_terminating_iff_wf trancl_converse[symmetric] wf_trancl)
  moreover have "r \<in> {u. u \<unrhd> r}" by simp
  ultimately obtain z where z: "z \<unrhd> r" and min: "\<And>y. (y, z) \<in> ((rstep R)\<^sup>+)\<inverse> \<Longrightarrow> \<not> y \<unrhd> r"
    unfolding wf_eq_minimal by (metis mem_Collect_eq)
  from z obtain q where q: "q \<in> poss z" "z |_ q = r" by (auto simp: supteq_def)
  from \<open>t \<unrhd> r\<close> obtain p where p: "p \<in> poss t" "t |_ p = r" by (auto simp: supteq_def)
  have ctxt: "compatible_ctxt ((rstep R)\<^sup>+)"
    using compatible_ops_trancl[OF compatible_ops_rstep] by (simp add: compatible_ops_iff_ctxt)
  have "(z, z\<lbrakk>q \<leftarrow> t\<rbrakk>) \<in> (rstep R)\<^sup>+"
    using compatible_ctxtD[OF ctxt assms(1) q(1)] q by (metis replace_at_subt_at)
  moreover have "z\<lbrakk>q \<leftarrow> t\<rbrakk> \<unrhd> r"
    using q p unfolding supteq_def
    by (metis poss_replace_at subt_at_replace_at_append)
  ultimately show False using min by blast
qed

text \<open>Lemma 5.1.8.\<close>

context TRS
begin

lemma right_ground_nonterminating_iff:
  assumes "finite R" and "right_ground R"
  shows "\<not> is_terminating \<longleftrightarrow> (\<exists>(l, r) \<in> R. \<exists>t. r \<rightarrow>\<^sup>+ t \<and> t \<unrhd> r)"
  using right_ground_nonterminating_imp[OF assms] trancl_supteq_imp_nonterminating by blast

end

text \<open>Theorem 5.1.9 (termination of finite right-ground systems is decidable) follows from
  Lemma 5.1.8 by enumerating the reductions starting from the right-hand sides. Statements
  about decidability are outside the scope of this formalization.\<close>

subsection \<open>The size of a term\<close>

text \<open>The size \<open>|t|\<close> of a term is the number of its positions (\<open>term_size\<close>). It satisfies the
  usual recursive equations.\<close>

lemma term_size_Var [simp]: "term_size (Var x) = 1"
  by (simp add: term_size_def)

lemma term_size_Fun [simp]: "term_size (Fun f ts) = Suc (sum_list (map term_size ts))"
proof -
  let ?A = "\<lambda>i. (\<lambda>p. i # p) ` poss (ts ! i)"
  have poss: "poss (Fun f ts) = insert [] (\<Union>i<length ts. ?A i)"
    by (simp add: poss.simps(2))
  have "card (\<Union>i<length ts. ?A i) = (\<Sum>i<length ts. card (?A i))"
    by (rule card_UN_disjoint) auto
  also have "\<dots> = (\<Sum>i<length ts. term_size (ts ! i))"
    by (simp add: card_image term_size_def)
  also have "\<dots> = sum_list (map term_size ts)"
    by (simp add: sum_list_sum_nth atLeast0LessThan)
  finally show ?thesis
    unfolding term_size_def poss by (subst card_insert_disjoint) auto
qed

lemma term_size_pos: "0 < term_size t"
  by (cases t) auto

subsection \<open>Reduction orders\<close>

text \<open>Definition 5.2.1. A rewrite order is a strict order that is a rewrite relation, i.e.\
  compatible with \<open>\<Sigma>\<close>-operations and closed under substitutions. A reduction order is a
  well-founded rewrite order. By \<open>compatible_ops_iff_ctxt\<close>, compatibility is equivalent to
  condition 1' of the book (closure under contexts).\<close>

definition rewrite_order :: "('f, 'v) term rel \<Rightarrow> bool" where
  "rewrite_order r \<longleftrightarrow> partial_ordering r \<and> rewrite_relation r"

definition reduction_order :: "('f, 'v) term rel \<Rightarrow> bool" where
  "reduction_order r \<longleftrightarrow> rewrite_order r \<and> well_founded r"

lemma rewrite_order_irrefl: "rewrite_order r \<Longrightarrow> \<not> s \<succ>\<^sub>r s"
  unfolding rewrite_order_def partial_ordering_def irrefl_def by blast

lemma rewrite_order_trans: "rewrite_order r \<Longrightarrow> s \<succ>\<^sub>r t \<Longrightarrow> t \<succ>\<^sub>r u \<Longrightarrow> s \<succ>\<^sub>r u"
  unfolding rewrite_order_def partial_ordering_def by (blast dest: transD)

lemma rewrite_order_subst: "rewrite_order r \<Longrightarrow> s \<succ>\<^sub>r t \<Longrightarrow> \<sigma> \<cdot> s \<succ>\<^sub>r \<sigma> \<cdot> t"
  unfolding rewrite_order_def rewrite_relation_def by (blast dest: closed_substD)

lemma rewrite_order_ops:
  "rewrite_order r \<Longrightarrow> s \<succ>\<^sub>r t \<Longrightarrow> Fun f (us @ s # vs) \<succ>\<^sub>r Fun f (us @ t # vs)"
  unfolding rewrite_order_def rewrite_relation_def by (blast dest: compatible_opsD)

lemma rewrite_order_ctxt:
  "rewrite_order r \<Longrightarrow> s \<succ>\<^sub>r t \<Longrightarrow> p \<in> poss u \<Longrightarrow> u\<lbrakk>p \<leftarrow> s\<rbrakk> \<succ>\<^sub>r u\<lbrakk>p \<leftarrow> t\<rbrakk>"
  unfolding rewrite_order_def rewrite_relation_def compatible_ops_iff_ctxt
  by (blast dest: compatible_ctxtD)

lemma reduction_order_rewrite_order: "reduction_order r \<Longrightarrow> rewrite_order r"
  unfolding reduction_order_def by blast

lemma reduction_order_wf: "reduction_order r \<Longrightarrow> wf (r\<inverse>)"
  unfolding reduction_order_def by (simp add: well_founded_iff_wf)

text \<open>Theorem 5.2.3: a term rewriting system terminates iff some reduction order orients all
  its rules. For the direction from right to left, \<open>\<rightarrow>\<^sub>R\<close> is the least rewrite relation
  containing \<open>R\<close> (Exercise 4.5, \<open>rstep_least\<close>), so it is contained in the reduction order.\<close>

lemma terminating_trs_iff_reduction_order:
  "terminating_trs R \<longleftrightarrow> (\<exists>ord. reduction_order ord \<and> R \<subseteq> ord)"
proof
  assume "terminating_trs R"
  then have wf: "wf (((rstep R)\<^sup>+)\<inverse>)"
    by (simp add: is_terminating_iff_wf trancl_converse[symmetric] wf_trancl)
  have "reduction_order ((rstep R)\<^sup>+)"
    unfolding reduction_order_def rewrite_order_def partial_ordering_def
  proof (intro conjI)
    show "irrefl ((rstep R)\<^sup>+)"
      using wf_not_refl[OF wf] by (auto simp: irrefl_def)
    show "trans ((rstep R)\<^sup>+)" by (rule trans_trancl)
    show "rewrite_relation ((rstep R)\<^sup>+)"
      by (rule rewrite_relation_trancl[OF rewrite_relation_rstep])
    show "well_founded ((rstep R)\<^sup>+)"
      using wf by (simp add: well_founded_iff_wf)
  qed
  moreover have "R \<subseteq> (rstep R)\<^sup>+" using subset_rstep[of R] r_into_trancl' by blast
  ultimately show "\<exists>ord. reduction_order ord \<and> R \<subseteq> ord" by blast
next
  assume "\<exists>ord. reduction_order ord \<and> R \<subseteq> ord"
  then obtain ord where red: "reduction_order ord" and R: "R \<subseteq> ord" by blast
  have "rstep R \<subseteq> ord"
    using R red by (intro rstep_least) (auto simp: reduction_order_def rewrite_order_def)
  then show "terminating_trs R"
    using reduction_order_wf[OF red]
    by (simp add: is_terminating_iff_wf) (meson converse_mono wf_subset)
qed

context TRS
begin

theorem terminating_iff_reduction_order:
  "is_terminating \<longleftrightarrow> (\<exists>ord. reduction_order ord \<and> (\<forall>(l, r) \<in> R. l \<succ>\<^sub>ord r))"
  using terminating_trs_iff_reduction_order[of R] by auto

end

text \<open>A reduction order is total on ground terms if any two distinct ground terms are
  comparable.\<close>

definition total_on_ground :: "('f, 'v) term rel \<Rightarrow> bool" where
  "total_on_ground r \<longleftrightarrow> (\<forall>s t. ground s \<longrightarrow> ground t \<longrightarrow> s \<noteq> t \<longrightarrow> s \<succ>\<^sub>r t \<or> t \<succ>\<^sub>r s)"

subsubsection \<open>Example 5.2.2: the size order\<close>

text \<open>Comparing terms by size gives a well-founded order compatible with \<open>\<Sigma>\<close>-operations,
  which is not closed under substitutions, hence not a reduction order.\<close>

definition size_order :: "('f, 'v) term rel" where
  "size_order = {(s, t). term_size s > term_size t}"

lemma wf_size_order: "well_founded size_order"
  unfolding well_founded_iff_wf size_order_def
  by (rule wf_subset[OF wf_measure[of term_size]]) auto

lemma compatible_ops_size_order: "compatible_ops size_order"
  unfolding compatible_ops_def size_order_def by simp

lemma not_closed_subst_size_order:
  fixes x y :: 'v and f :: 'f
  assumes "x \<noteq> y"
  shows "\<not> closed_subst (size_order :: ('f, 'v) term rel)"
proof
  let ?s = "Fun f [Fun f [Var x, Var x], Var y]" and ?t = "Fun f [Var y, Var y]"
  let ?\<sigma> = "Var(y := Fun f [Var x, Var x])"
  assume "closed_subst (size_order :: ('f, 'v) term rel)"
  moreover have "?s \<succ>\<^sub>size_order ?t" by (simp add: size_order_def)
  ultimately have "?\<sigma> \<cdot> ?s \<succ>\<^sub>size_order ?\<sigma> \<cdot> ?t" by (rule closed_substD)
  moreover have "?\<sigma> \<cdot> ?s = ?\<sigma> \<cdot> ?t" using assms by simp
  ultimately show False by (simp add: size_order_def)
qed

end
