theory Reduction_Systems
  imports Main
begin

section \<open>Abstract reduction systems\<close>

text \<open>Baader \& Nipkow, Definition 2.1.1: an abstract reduction system is a pair \<open>(A, \<rightarrow>)\<close>
  of a set \<open>A\<close> and a binary relation \<open>\<rightarrow>\<close> on \<open>A\<close>. In HOL the carrier \<open>A\<close> is the type \<open>'a\<close>,
  so an ARS is just a relation \<open>\<^bold>\<rightarrow> :: 'a rel\<close>. All relational notions (closures,
  inverse, composition, powers, well-foundedness) are the ones of HOL's library:
  \<open>r\<^sup>=\<close>, \<open>r\<^sup>+\<close>, \<open>r\<^sup>*\<close>, \<open>r\<inverse>\<close>, \<open>r O s\<close>, \<open>r ^^ n\<close>, \<open>wf\<close>, \<open>acyclic\<close>.

  A term rewriting system can later be seen as an ARS through its rewrite relation,
  e.g.\ via \<open>sublocale TRS \<subseteq> ARS "rstep R"\<close> or \<open>interpretation\<close>.\<close>

locale ARS =
  fixes R :: "'a rel" (\<open>\<^bold>\<rightarrow>\<close>)
begin

subsection \<open>Notation for reductions\<close>

abbreviation step :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<rightarrow>\<close> 50) where
  "a \<rightarrow> b \<equiv> (a, b) \<in> \<^bold>\<rightarrow>"

abbreviation n_steps :: "'a \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<rightarrow>\<^sup>_ _\<close> [50, 50, 50] 50) where
  "a \<rightarrow>\<^sup>n b \<equiv> (a, b) \<in> \<^bold>\<rightarrow> ^^ n"

abbreviation zero_or_one_step :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<rightarrow>\<^sup>= _\<close> [1000, 1000] 999) where
  "a \<rightarrow>\<^sup>= b \<equiv> (a, b) \<in> \<^bold>\<rightarrow>\<^sup>="

abbreviation finite_nonempty_steps :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<rightarrow>\<^sup>+ _\<close> [1000, 1000] 999) where
  "a \<rightarrow>\<^sup>+ b \<equiv> (a, b) \<in> \<^bold>\<rightarrow>\<^sup>+"

abbreviation finite_steps :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<rightarrow>\<^sup>* _\<close> [1000, 1000] 999) where
  "a \<rightarrow>\<^sup>* b \<equiv> (a, b) \<in> \<^bold>\<rightarrow>\<^sup>*"

abbreviation inv_rel :: "'a rel" (\<open>\<^bold>\<leftarrow>\<close>) where
  "\<^bold>\<leftarrow> \<equiv> \<^bold>\<rightarrow>\<inverse>"

abbreviation inv_step :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<leftarrow> _\<close> [1000, 1000] 999) where
  "a \<leftarrow> b \<equiv> (a, b) \<in> \<^bold>\<leftarrow>"

abbreviation inv_trans_closure :: "'a rel" (\<open>\<^sup>+\<^bold>\<leftarrow>\<close>) where
  "\<^sup>+\<^bold>\<leftarrow> \<equiv> \<^bold>\<leftarrow>\<^sup>+"

abbreviation inv_finite_nonempty_steps :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<^sup>+\<leftarrow> _\<close> [1000, 1000] 999) where
  "a \<^sup>+\<leftarrow> b \<equiv> (a, b) \<in> \<^sup>+\<^bold>\<leftarrow>"

abbreviation inv_refl_trans_closure :: "'a rel" (\<open>\<^sup>*\<^bold>\<leftarrow>\<close>) where
  "\<^sup>*\<^bold>\<leftarrow> \<equiv> \<^bold>\<leftarrow>\<^sup>*"

abbreviation inv_finite_steps :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<^sup>*\<leftarrow> _\<close> [1000, 1000] 999) where
  "a \<^sup>*\<leftarrow> b \<equiv> (a, b) \<in> \<^sup>*\<^bold>\<leftarrow>"

abbreviation symm_closure :: "'a rel" (\<open>\<^bold>\<leftrightarrow>\<close>) where
  "\<^bold>\<leftrightarrow> \<equiv> \<^bold>\<rightarrow> \<union> \<^bold>\<leftarrow>"

abbreviation symm_step :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<leftrightarrow> _\<close> [1000, 1000] 999) where
  "a \<leftrightarrow> b \<equiv> (a, b) \<in> \<^bold>\<leftrightarrow>"

abbreviation symm_n_steps :: "'a \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<leftrightarrow>\<^sup>_ _\<close> [50, 50, 50] 50) where
  "a \<leftrightarrow>\<^sup>n b \<equiv> (a, b) \<in> \<^bold>\<leftrightarrow> ^^ n"

abbreviation symm_finite_nonempty_steps :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<leftrightarrow>\<^sup>+ _\<close> [50, 50] 50) where
  "a \<leftrightarrow>\<^sup>+ b \<equiv> (a, b) \<in> \<^bold>\<leftrightarrow>\<^sup>+"

abbreviation symm_finite_steps :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<leftrightarrow>\<^sup>* _\<close> [50, 50] 50) where
  "a \<leftrightarrow>\<^sup>* b \<equiv> (a, b) \<in> \<^bold>\<leftrightarrow>\<^sup>*"

lemma n_steps_trans:
  assumes "x \<rightarrow>\<^sup>m y" and "y \<rightarrow>\<^sup>n z"
  shows "x \<rightarrow>\<^sup>(m+n) z"
  using assms by (auto simp: relpow_add)

lemma n_steps_imp_refl_trans:
  assumes "x \<rightarrow>\<^sup>n y"
  shows "x \<rightarrow>\<^sup>* y"
  using assms by (rule relpow_imp_rtrancl)

lemma inv_rstar_iff:
  "a \<^sup>*\<leftarrow> b \<longleftrightarrow> b \<rightarrow>\<^sup>* a"
  by (simp add: rtrancl_converse)

lemma rstar_trans:
  assumes "x \<rightarrow>\<^sup>* y" and "y \<rightarrow>\<^sup>* z"
  shows "x \<rightarrow>\<^sup>* z"
  using assms by (rule rtrancl_trans)

lemma rstar_neq_imp_step:
  assumes "x \<rightarrow>\<^sup>* y" and "x \<noteq> y"
  shows "\<exists>a. x \<rightarrow> a \<and> a \<rightarrow>\<^sup>* y"
  using assms by (cases rule: converse_rtranclE) auto

subsection \<open>Normal forms\<close>

definition is_reducible_wrt :: "'a \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "is_reducible_wrt x r \<equiv> \<exists>y. (x, y) \<in> r"

definition is_reducible :: "'a \<Rightarrow> bool" where
  "is_reducible x = is_reducible_wrt x \<^bold>\<rightarrow>"

definition is_in_normal_form :: "'a \<Rightarrow> bool" where
  "is_in_normal_form x \<equiv> \<nexists>y. x \<rightarrow> y"

definition normal_form :: "'a \<Rightarrow> 'a set" (\<open>nf'( _ ')\<close>) where
  "nf(x) \<equiv> {y. x \<rightarrow>\<^sup>* y \<and> (\<nexists>z. y \<rightarrow> z)}"

definition normal_forms_wrt :: "'a rel \<Rightarrow> 'a set" (\<open>NF'(_')\<close>) where
  "NF(r) \<equiv> {x. \<not> is_reducible_wrt x r}"

lemma nf_empty_exists_y:
  assumes "nf(x) = {}"
  shows "\<exists>y. x \<rightarrow> y"
  using assms unfolding normal_form_def by auto

lemma nf_nonempty_exists_y:
  assumes "nf(x) \<noteq> {}"
  shows "\<exists>y. (\<exists>n. x \<rightarrow>\<^sup>n y) \<and> (\<nexists>z. y \<rightarrow> z)"
  using assms rtrancl_imp_relpow unfolding normal_form_def by blast

lemma exists_y_reds_then_nonempty:
  assumes "\<exists>y. (\<exists>n. x \<rightarrow>\<^sup>n y) \<and> (\<nexists>z. y \<rightarrow> z)"
  shows "nf(x) \<noteq> {}"
  using assms relpow_imp_rtrancl unfolding normal_form_def by blast

lemma nf_empty_reachable:
  assumes "nf(x) = {}" and "x \<rightarrow>\<^sup>* y"
  shows "nf(y) = {}"
  using assms unfolding normal_form_def by (blast intro: rtrancl_trans)

lemma nf_star_eq:
  assumes "x \<in> NF(\<^bold>\<rightarrow>)" and "x \<rightarrow>\<^sup>* y"
  shows "x = y"
  using assms(2,1)
  by (cases rule: converse_rtranclE) (auto simp: normal_forms_wrt_def is_reducible_wrt_def)

definition only_normal_form_of :: "'a \<Rightarrow> 'a option" (\<open>_\<down>\<close> [100] 100) where
  "x\<down> \<equiv> (if \<exists>!y. y \<in> nf(x) then Some (THE y. y \<in> nf(x)) else None)"

subsection \<open>Confluence and termination properties\<close>

definition joinable :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (\<open>_ \<down> _\<close> [60, 60] 60) where
  "x \<down> y \<equiv> \<exists>z. x \<rightarrow>\<^sup>* z \<and> z \<^sup>*\<leftarrow> y"

lemma joinable_iff:
  "x \<down> y \<longleftrightarrow> (\<exists>z. x \<rightarrow>\<^sup>* z \<and> y \<rightarrow>\<^sup>* z)"
  unfolding joinable_def inv_rstar_iff ..

abbreviation joinable_set :: "'a rel" (\<open>\<^bold>\<down>\<close>) where
  "\<^bold>\<down> \<equiv> \<^bold>\<rightarrow>\<^sup>* O \<^sup>*\<^bold>\<leftarrow>"

definition is_church_rosser :: bool (\<open>CR\<close>) where
  "is_church_rosser \<equiv> \<forall>x y. x \<leftrightarrow>\<^sup>* y \<longrightarrow> x \<down> y"

lemma church_rosser_equivalence [simp]:
  "is_church_rosser = (\<^bold>\<leftrightarrow>\<^sup>* \<subseteq> \<^bold>\<down>)"
  unfolding joinable_def is_church_rosser_def by auto

definition is_confluent :: bool where
  "is_confluent \<equiv> \<forall>x y\<^sub>1 y\<^sub>2. y\<^sub>1 \<^sup>*\<leftarrow> x \<and> x \<rightarrow>\<^sup>* y\<^sub>2 \<longrightarrow> y\<^sub>1 \<down> y\<^sub>2"

lemma confluent_equivalence [simp]:
  "is_confluent = (\<^sup>*\<^bold>\<leftarrow> O \<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<down>)"
  unfolding joinable_def is_confluent_def relcomp_unfold by blast

definition is_normalizing :: bool where
  "is_normalizing \<equiv> \<forall>x. \<exists>y. y \<in> nf(x)"

definition is_terminating :: bool where
  "is_terminating \<equiv> \<nexists>f. \<forall>n. f n \<rightarrow> f (Suc n)"

definition is_convergent :: bool where
  "is_convergent \<equiv> is_terminating \<and> is_confluent"

definition choose_red :: "'a \<Rightarrow> 'a" where
  "choose_red x = (SOME y. x \<rightarrow> y)"

lemma nf_empty_then_choose_red:
  assumes "nf(x) = {}"
  shows "x \<rightarrow> choose_red x"
proof -
  from nf_empty_exists_y[OF assms] obtain y where "x \<rightarrow> y" ..
  then show "x \<rightarrow> choose_red x"
    unfolding choose_red_def by (rule someI)
qed

fun reduction_seq :: "'a \<Rightarrow> nat \<Rightarrow> 'a" where
  "reduction_seq x 0 = x"
| "reduction_seq x (Suc n) = choose_red (reduction_seq x n)"

lemma reduction_seq_reachable:
  assumes "nf(x) = {}"
  shows "x \<rightarrow>\<^sup>* (reduction_seq x n)"
proof (induct n)
  case 0
  show ?case by simp
next
  case (Suc m)
  then have "nf(reduction_seq x m) = {}"
    using nf_empty_reachable[OF assms] by simp
  then have "reduction_seq x m \<rightarrow> reduction_seq x (Suc m)"
    using nf_empty_then_choose_red by simp
  with Suc show ?case
    by (rule rtrancl_into_rtrancl)
qed

lemma nf_empty_then_infinite_reduction:
  assumes "nf(x) = {}"
  shows "\<exists>f. f 0 = x \<and> (\<forall>n. f n \<rightarrow> f (Suc n))"
proof -
  let ?f = "reduction_seq x"
  have "nf(?f n) = {}" for n
    using nf_empty_reachable[OF assms reduction_seq_reachable[OF assms]] .
  then have "?f n \<rightarrow> ?f (Suc n)" for n
    using nf_empty_then_choose_red by simp
  then show ?thesis
    by (intro exI[of _ ?f]) simp
qed

lemma terminating_is_normalizing:
  assumes is_terminating
  shows is_normalizing
proof (rule ccontr)
  assume "\<not> is_normalizing"
  then obtain x where "nf(x) = {}"
    unfolding is_normalizing_def by blast
  from nf_empty_then_infinite_reduction[OF this] show False
    using assms unfolding is_terminating_def by blast
qed

subsection \<open>Termination and well-foundedness\<close>

definition my_wf :: bool where
  "my_wf \<equiv> \<forall>P. (\<forall>x. (\<forall>y. x \<rightarrow> y \<longrightarrow> P y) \<longrightarrow> P x) \<longrightarrow> (\<forall>x. P x)"

lemma my_wf_eq:
  "my_wf = wf \<^bold>\<leftarrow>"
  unfolding my_wf_def wf_def by simp

lemma my_wf_induct [consumes 1, case_names less, induct pred: my_wf]:
  assumes "my_wf"
    and "\<And>x. (\<And>y. x \<rightarrow> y \<Longrightarrow> P y) \<Longrightarrow> P x"
  shows "P a"
  using assms unfolding my_wf_def by blast

lemmas my_wf_induct_rule = my_wf_induct

lemma wf_is_terminating:
  assumes "my_wf"
  shows "is_terminating"
proof -
  have "\<nexists>f. f 0 = x \<and> (\<forall>n. f n \<rightarrow> f (Suc n))" for x
    using assms
  proof (induct x rule: my_wf_induct)
    case (less x)
    show ?case
    proof
      assume "\<exists>f. f 0 = x \<and> (\<forall>n. f n \<rightarrow> f (Suc n))"
      then obtain f where f0: "f 0 = x" and steps: "\<forall>n. f n \<rightarrow> f (Suc n)"
        by blast
      from f0 steps[rule_format, of 0] have "x \<rightarrow> f 1"
        by simp
      moreover have "\<exists>g. g 0 = f 1 \<and> (\<forall>n. g n \<rightarrow> g (Suc n))"
        using steps by (intro exI[of _ "\<lambda>n. f (Suc n)"]) simp
      ultimately show False
        using less.hyps by blast
    qed
  qed
  then show "is_terminating"
    unfolding is_terminating_def by blast
qed

lemma terminating_is_wf:
  assumes is_terminating
  shows my_wf
proof (rule ccontr)
  assume "\<not> my_wf"
  then obtain P a where ind_hyp: "\<forall>x. (\<forall>y. x \<rightarrow> y \<longrightarrow> P y) \<longrightarrow> P x" and "\<not> P a"
    unfolding my_wf_def by blast
  have "\<exists>f. \<forall>n. \<not> P (f n) \<and> f n \<rightarrow> f (Suc n)"
  proof (rule dependent_nat_choice)
    show "\<exists>x. \<not> P x"
      using \<open>\<not> P a\<close> by blast
    fix x n
    assume "\<not> P x"
    then show "\<exists>y. \<not> P y \<and> x \<rightarrow> y"
      using ind_hyp by blast
  qed
  then show False
    using assms unfolding is_terminating_def by blast
qed

theorem wf_terminating_equiv:
  "my_wf = is_terminating"
  using wf_is_terminating terminating_is_wf by auto

subsection \<open>Reduction trees and K\<o>nig's lemma\<close>

inductive_set reduction_tree :: "'a \<Rightarrow> 'a set" (\<open>\<T>'(_')\<close>) for a :: 'a where
  root [intro!]: "a \<in> \<T>(a)"
| child [intro!]: "\<lbrakk>b \<in> \<T>(a); b \<rightarrow> c\<rbrakk> \<Longrightarrow> c \<in> \<T>(a)"

inductive_cases tree_elims: "c \<in> \<T>(a)"

lemma reduction_tree_iff:
  "b \<in> \<T>(a) \<longleftrightarrow> a \<rightarrow>\<^sup>* b"
proof
  assume "b \<in> \<T>(a)"
  then show "a \<rightarrow>\<^sup>* b"
    by induct (auto intro: rtrancl_into_rtrancl)
next
  assume "a \<rightarrow>\<^sup>* b"
  then show "b \<in> \<T>(a)"
    by (induct rule: rtrancl_induct) blast+
qed

lemma reduction_tree_subset:
  "\<T>(a) \<subseteq> insert a (\<Union>b\<in>{b. a \<rightarrow> b}. \<T>(b))"
proof
  fix x
  assume "x \<in> \<T>(a)"
  then have "a \<rightarrow>\<^sup>* x"
    by (simp add: reduction_tree_iff)
  then show "x \<in> insert a (\<Union>b\<in>{b. a \<rightarrow> b}. \<T>(b))"
    by (cases rule: converse_rtranclE) (auto simp: reduction_tree_iff)
qed

definition finitely_branching :: bool where
  "finitely_branching \<equiv> \<forall>a. finite {b. a \<rightarrow> b}"

lemma reduction_path:
  assumes "\<forall>n. f n \<rightarrow> f (Suc n)" and "i < j"
  shows "(f i) \<rightarrow>\<^sup>+ (f j)"
  using \<open>i < j\<close>
proof (induct j)
  case 0
  then show ?case by simp
next
  case (Suc j)
  then show ?case
    using assms(1) by (auto simp: less_Suc_eq intro: trancl_into_trancl)
qed

lemma infinite_reduction_path:
  assumes steps: "\<forall>n. f n \<rightarrow> f (Suc n)" and acyc: "acyclic \<^bold>\<rightarrow>"
  shows "inj f"
proof (rule injI)
  fix i j
  assume eq: "f i = f j"
  show "i = j"
  proof (rule linorder_cases[of i j])
    assume "i < j"
    then have "(f i) \<rightarrow>\<^sup>+ (f j)" by (rule reduction_path[OF steps])
    with eq acyc show "i = j" unfolding acyclic_def by simp
  next
    assume "j < i"
    then have "(f j) \<rightarrow>\<^sup>+ (f i)" by (rule reduction_path[OF steps])
    with eq acyc show "i = j" unfolding acyclic_def by simp
  qed assumption
qed

lemma Konigs_1:
  assumes "acyclic \<^bold>\<rightarrow>" and "\<forall>a. finite \<T>(a)"
  shows is_terminating
proof (rule ccontr)
  assume "\<not> is_terminating"
  then obtain f where steps: "\<forall>n. f n \<rightarrow> f (Suc n)"
    unfolding is_terminating_def by blast
  have in_tree: "f n \<in> \<T>(f 0)" for n
  proof (induct n)
    case 0
    show ?case by (rule root)
  next
    case (Suc n)
    from Suc steps[rule_format, of n] show ?case by (rule child)
  qed
  have "inj f"
    by (rule infinite_reduction_path[OF steps assms(1)])
  moreover have "range f \<subseteq> \<T>(f 0)"
    by (simp add: image_subset_iff in_tree)
  ultimately have "infinite \<T>(f 0)"
    using infinite_iff_countable_subset by auto
  with assms(2) show False
    by simp
qed

lemma Konigs_2:
  assumes finitely_branching and is_terminating
  shows "\<forall>a. finite \<T>(a)"
proof
  fix a
  from terminating_is_wf[OF assms(2)] show "finite \<T>(a)"
  proof (induct a rule: my_wf_induct)
    case (less x)
    have "finite {y. x \<rightarrow> y}"
      using assms(1) unfolding finitely_branching_def by simp
    with less.hyps have "finite (insert x (\<Union>y\<in>{y. x \<rightarrow> y}. \<T>(y)))"
      by simp
    then show "finite \<T>(x)"
      using reduction_tree_subset[of x] by (rule rev_finite_subset)
  qed
qed

lemma Konig:
  assumes finitely_branching and "acyclic \<^bold>\<rightarrow>"
  shows "is_terminating = (\<forall>a. finite \<T>(a))"
  using assms Konigs_1 Konigs_2 by auto

subsection \<open>The confluence hierarchy\<close>

definition strongly_confluent :: bool (\<open>SC\<close>) where
  "SC \<equiv> \<forall>a b c. b \<leftarrow> a \<and> a \<rightarrow> c \<longrightarrow> (\<exists>d. b \<rightarrow>\<^sup>= d \<and> d \<^sup>*\<leftarrow> c)"

lemma sc_equivalence [simp]:
  "SC = (\<^bold>\<leftarrow> O \<^bold>\<rightarrow> \<subseteq> \<^bold>\<rightarrow>\<^sup>= O \<^sup>*\<^bold>\<leftarrow>)"
  unfolding strongly_confluent_def relcomp_unfold by blast

definition locally_confluent :: bool (\<open>LC\<close>) where
  "LC \<equiv> \<forall>a b c. b \<leftarrow> a \<and> a \<rightarrow> c \<longrightarrow> (\<exists>d. b \<rightarrow>\<^sup>* d \<and> d \<^sup>*\<leftarrow> c)"

lemma lc_equivalence [simp]:
  "LC = (\<^bold>\<leftarrow> O \<^bold>\<rightarrow> \<subseteq> \<^bold>\<rightarrow>\<^sup>* O \<^sup>*\<^bold>\<leftarrow>)"
  unfolding locally_confluent_def relcomp_unfold by blast

abbreviation weakly_church_rosser :: bool (\<open>WCR\<close>) where
  "WCR \<equiv> LC"

definition unique_normal_forms_wrt :: bool (\<open>UNF\<^bold>\<rightarrow>\<close>) where
  "UNF\<^bold>\<rightarrow> \<equiv> \<forall>a b c. b \<^sup>*\<leftarrow> a \<longrightarrow> a \<rightarrow>\<^sup>* c \<longrightarrow> b \<in> NF(\<^bold>\<rightarrow>) \<longrightarrow> c \<in> NF(\<^bold>\<rightarrow>) \<longrightarrow> b = c"

definition has_unique_normal_forms :: bool (\<open>UNF\<close>) where
  "UNF \<equiv> \<forall>a b. a \<leftrightarrow>\<^sup>* b \<longrightarrow> a \<in> NF(\<^bold>\<rightarrow>) \<longrightarrow> b \<in> NF(\<^bold>\<rightarrow>) \<longrightarrow> a = b"

definition has_normal_form_property :: bool (\<open>NFP\<close>) where
  "NFP \<equiv> \<forall>a b. a \<leftrightarrow>\<^sup>* b \<longrightarrow> b \<in> NF(\<^bold>\<rightarrow>) \<longrightarrow> a \<rightarrow>\<^sup>* b"

proposition confluent_iff_CR:
  "is_confluent \<longleftrightarrow> CR"
proof
  assume conf: is_confluent
  show CR
    unfolding is_church_rosser_def
  proof (intro allI impI)
    fix x y
    assume "x \<leftrightarrow>\<^sup>* y"
    then show "x \<down> y"
    proof (induct rule: rtrancl_induct)
      case base
      show ?case by (auto simp: joinable_iff)
    next
      case (step y z)
      from step.hyps(3) obtain d where xd: "x \<rightarrow>\<^sup>* d" and yd: "y \<rightarrow>\<^sup>* d"
        by (auto simp: joinable_iff)
      from step.hyps(2) show ?case
      proof
        assume "y \<rightarrow> z"
        then have "y \<rightarrow>\<^sup>* z" by simp
        with conf yd obtain e where "d \<rightarrow>\<^sup>* e" and "z \<rightarrow>\<^sup>* e"
          unfolding is_confluent_def joinable_iff inv_rstar_iff by blast
        with xd show "x \<down> z"
          by (meson joinable_iff rtrancl_trans)
      next
        assume "y \<leftarrow> z"
        with yd have "z \<rightarrow>\<^sup>* d"
          by (simp add: converse_rtrancl_into_rtrancl)
        with xd show "x \<down> z"
          by (auto simp: joinable_iff)
      qed
    qed
  qed
next
  assume cr: CR
  show is_confluent
    unfolding is_confluent_def
  proof (intro allI impI, elim conjE)
    fix x y\<^sub>1 y\<^sub>2
    assume "y\<^sub>1 \<^sup>*\<leftarrow> x" and "x \<rightarrow>\<^sup>* y\<^sub>2"
    then have "y\<^sub>1 \<leftrightarrow>\<^sup>* x" and "x \<leftrightarrow>\<^sup>* y\<^sub>2"
      using rtrancl_mono[of "\<^bold>\<leftarrow>" "\<^bold>\<leftrightarrow>"] rtrancl_mono[of "\<^bold>\<rightarrow>" "\<^bold>\<leftrightarrow>"] by blast+
    then have "y\<^sub>1 \<leftrightarrow>\<^sup>* y\<^sub>2"
      by (rule rtrancl_trans)
    with cr show "y\<^sub>1 \<down> y\<^sub>2"
      unfolding is_church_rosser_def by blast
  qed
qed

lemma relpow_converse:
  fixes r :: "'b rel"
  shows "(r\<inverse>) ^^ n = (r ^^ n)\<inverse>"
  by (induct n) (simp_all, metis converse_relcomp relpow_commute)

lemma inv_comp:
  fixes r :: "'b rel"
  shows "(x, y) \<in> (r\<inverse>) ^^ n \<longleftrightarrow> (y, x) \<in> r ^^ n"
  by (simp add: relpow_converse)

lemma sc_imp_lc:
  assumes SC
  shows LC
  using assms unfolding strongly_confluent_def locally_confluent_def
  by (metis Un_iff pair_in_Id_conv r_into_rtrancl rtrancl.rtrancl_refl)

lemma lc_imp_wcr:
  assumes LC
  shows WCR
  using assms .

lemma confluent_imp_lc:
  assumes is_confluent
  shows LC
  using assms unfolding is_confluent_def locally_confluent_def joinable_def
  by (meson converse_iff r_into_rtrancl)

lemma church_rosser_imp_nfp:
  assumes CR
  shows NFP
  unfolding has_normal_form_property_def
proof (intro allI impI)
  fix a b
  assume "a \<leftrightarrow>\<^sup>* b" and nf: "b \<in> NF(\<^bold>\<rightarrow>)"
  from assms \<open>a \<leftrightarrow>\<^sup>* b\<close> have "a \<down> b"
    unfolding is_church_rosser_def by blast
  then obtain z where "a \<rightarrow>\<^sup>* z" and "b \<rightarrow>\<^sup>* z"
    by (auto simp: joinable_iff)
  with nf_star_eq[OF nf \<open>b \<rightarrow>\<^sup>* z\<close>] show "a \<rightarrow>\<^sup>* b"
    by simp
qed

lemma nfp_imp_unf:
  assumes NFP
  shows UNF
  unfolding has_unique_normal_forms_def
proof (intro allI impI)
  fix a b
  assume "a \<leftrightarrow>\<^sup>* b" and nfa: "a \<in> NF(\<^bold>\<rightarrow>)" and "b \<in> NF(\<^bold>\<rightarrow>)"
  with assms have "a \<rightarrow>\<^sup>* b"
    unfolding has_normal_form_property_def by blast
  from nf_star_eq[OF nfa this] show "a = b" .
qed

lemma church_rosser_imp_unf:
  assumes CR
  shows UNF
  using church_rosser_imp_nfp[OF assms] nfp_imp_unf by blast

lemma newman_lemma:
  assumes is_terminating and LC
  shows CR
proof -
  have wf: "my_wf"
    using terminating_is_wf[OF assms(1)] .
  have "y\<^sub>1 \<down> y\<^sub>2" if "x \<rightarrow>\<^sup>* y\<^sub>1" and "x \<rightarrow>\<^sup>* y\<^sub>2" for x y\<^sub>1 y\<^sub>2
    using wf that
  proof (induct x arbitrary: y\<^sub>1 y\<^sub>2 rule: my_wf_induct)
    case (less x)
    show ?case
    proof (cases "x = y\<^sub>1 \<or> x = y\<^sub>2")
      case True
      with less.prems show "y\<^sub>1 \<down> y\<^sub>2"
        by (auto simp: joinable_iff)
    next
      case False
      from less.prems(1) False obtain a\<^sub>1 where xa\<^sub>1: "x \<rightarrow> a\<^sub>1" and a\<^sub>1y\<^sub>1: "a\<^sub>1 \<rightarrow>\<^sup>* y\<^sub>1"
        using rstar_neq_imp_step by blast
      from less.prems(2) False obtain a\<^sub>2 where xa\<^sub>2: "x \<rightarrow> a\<^sub>2" and a\<^sub>2y\<^sub>2: "a\<^sub>2 \<rightarrow>\<^sup>* y\<^sub>2"
        using rstar_neq_imp_step by blast
      obtain d where a\<^sub>1d: "a\<^sub>1 \<rightarrow>\<^sup>* d" and a\<^sub>2d: "a\<^sub>2 \<rightarrow>\<^sup>* d"
        using \<open>LC\<close> xa\<^sub>1 xa\<^sub>2 unfolding locally_confluent_def inv_rstar_iff by blast
      obtain e where y\<^sub>1e: "y\<^sub>1 \<rightarrow>\<^sup>* e" and de: "d \<rightarrow>\<^sup>* e"
        using less.hyps[OF xa\<^sub>1 a\<^sub>1y\<^sub>1 a\<^sub>1d] by (auto simp: joinable_iff)
      have a\<^sub>2e: "a\<^sub>2 \<rightarrow>\<^sup>* e"
        using a\<^sub>2d de by (rule rtrancl_trans)
      obtain f where ef: "e \<rightarrow>\<^sup>* f" and y\<^sub>2f: "y\<^sub>2 \<rightarrow>\<^sup>* f"
        using less.hyps[OF xa\<^sub>2 a\<^sub>2e a\<^sub>2y\<^sub>2] by (auto simp: joinable_iff)
      have "y\<^sub>1 \<rightarrow>\<^sup>* f"
        using y\<^sub>1e ef by (rule rtrancl_trans)
      with y\<^sub>2f show "y\<^sub>1 \<down> y\<^sub>2"
        by (auto simp: joinable_iff)
    qed
  qed
  then have "is_confluent"
    unfolding is_confluent_def inv_rstar_iff by blast
  then show CR
    using confluent_iff_CR by blast
qed

proposition hierarchy_of_confluence:
  shows "SC \<Longrightarrow> LC"
    and "LC \<Longrightarrow> WCR"
    and "is_confluent \<Longrightarrow> LC"
    and "is_confluent \<longleftrightarrow> CR"
    and "CR \<Longrightarrow> NFP"
    and "NFP \<Longrightarrow> UNF"
    and "CR \<Longrightarrow> UNF"
    and "is_terminating \<Longrightarrow> LC \<Longrightarrow> CR"
  using sc_imp_lc lc_imp_wcr confluent_imp_lc confluent_iff_CR
        church_rosser_imp_nfp nfp_imp_unf church_rosser_imp_unf newman_lemma by auto

end

end
