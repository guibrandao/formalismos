theory Relations
  imports Main
begin

section \<open>Binary relations and closures\<close>

text \<open>Elementary properties and closures of binary relations developed from scratch.
  Later theories work directly with the relations of \<open>HOL.Relation\<close>.\<close>

type_synonym 'a relation = "('a \<times> 'a) set"

definition composition :: "'a relation \<Rightarrow> 'a relation \<Rightarrow> 'a relation" (infix \<open>\<^bold>\<circ>\<close> 100) where
  "r \<^bold>\<circ> s = {(x, z). \<exists>y. (x, y) \<in> r \<and> (y, z) \<in> s}"

lemma composition_assoc:
  "(r \<^bold>\<circ> s) \<^bold>\<circ> t = r \<^bold>\<circ> (s \<^bold>\<circ> t)"
  unfolding composition_def by auto

subsection \<open>Properties of relations\<close>

type_synonym 'a rel_prop = "'a relation \<Rightarrow> bool"

definition reflexive :: "'a rel_prop" where
  "reflexive r \<equiv> \<forall>x. (x, x) \<in> r"

definition symmetric :: "'a rel_prop" where
  "symmetric r \<equiv> \<forall>x y. (x, y) \<in> r \<longrightarrow> (y, x) \<in> r"

definition transitive :: "'a rel_prop" where
  "transitive r \<equiv> \<forall>x y z. (x, y) \<in> r \<and> (y, z) \<in> r \<longrightarrow> (x, z) \<in> r"

definition irreflexive :: "'a rel_prop" where
  "irreflexive r \<equiv> \<forall>x. (x, x) \<notin> r"

definition asymmetric :: "'a rel_prop" where
  "asymmetric r \<equiv> \<forall>x y. (x, y) \<in> r \<longrightarrow> (y, x) \<notin> r"

definition antisymmetric :: "'a rel_prop" where
  "antisymmetric r \<equiv> \<forall>x y. (x, y) \<in> r \<and> (y, x) \<in> r \<longrightarrow> x = y"

definition total :: "'a rel_prop" where
  "total r \<equiv> \<forall>x y. x \<noteq> y \<longrightarrow> (x, y) \<in> r \<or> (y, x) \<in> r"

definition is_related :: "'a \<Rightarrow> 'a relation \<Rightarrow> bool" where
  "is_related x s \<equiv> \<exists>y. (x, y) \<in> s"

subsection \<open>Abstract closure wrt a property\<close>

definition closure :: "'a relation \<Rightarrow> 'a rel_prop \<Rightarrow> 'a relation" where
  "closure r P = \<Inter>{s. r \<subseteq> s \<and> P s}"

lemma closure_is_minimal:
  assumes "P s" and "r \<subseteq> s"
  shows "closure r P \<subseteq> s"
  using assms unfolding closure_def by auto

lemma r_is_in_closure:
  "r \<subseteq> closure r P"
  unfolding closure_def by auto

lemma refl_closure_is_reflexive:
  "reflexive (closure R reflexive)"
  unfolding closure_def reflexive_def by simp

lemma symm_closure_is_symmetric:
  "symmetric (closure R symmetric)"
  unfolding closure_def symmetric_def by simp

lemma trans_closure_is_transitive:
  "transitive (closure R transitive)"
proof -
  have "(x, z) \<in> closure R transitive"
    if "(x, y) \<in> closure R transitive" and "(y, z) \<in> closure R transitive" for x y z
    using that unfolding closure_def transitive_def by blast
  then show ?thesis
    unfolding transitive_def by blast
qed

lemma closure_reflexive_pair:
  "(a, a) \<in> closure r reflexive"
  using refl_closure_is_reflexive[of r] unfolding reflexive_def by blast

lemma closure_symmetric_pair:
  assumes "(a, b) \<in> closure r symmetric"
  shows "(b, a) \<in> closure r symmetric"
  using symm_closure_is_symmetric[of r] assms unfolding symmetric_def by blast

lemma closure_transitive_pair:
  assumes "(a, b) \<in> closure r transitive" and "(b, c) \<in> closure r transitive"
  shows "(a, c) \<in> closure r transitive"
  using trans_closure_is_transitive[of r] assms unfolding transitive_def by blast

subsection \<open>Powers and explicit closures\<close>

no_notation trancl (\<open>(\<open>notation=\<open>postfix +\<close>\<close>_\<^sup>+)\<close> [1000] 999)
no_notation rtrancl (\<open>(\<open>notation=\<open>postfix *\<close>\<close>_\<^sup>*)\<close> [1000] 999)
no_notation reflcl (\<open>(\<open>notation=\<open>postfix =\<close>\<close>_\<^sup>=)\<close> [1000] 999)

definition Id :: "('a \<times> 'a) set" where
  "Id = {(x, x) | x. True}"

lemma in_Id_iff [simp]:
  "(x, y) \<in> Id \<longleftrightarrow> x = y"
  unfolding Id_def by auto

lemma in_composition_iff:
  "(x, z) \<in> r \<^bold>\<circ> s \<longleftrightarrow> (\<exists>y. (x, y) \<in> r \<and> (y, z) \<in> s)"
  unfolding composition_def by simp

lemma comp_Id_right [simp]:
  "r \<^bold>\<circ> Id = r"
  unfolding composition_def Id_def by auto

lemma comp_Id_left [simp]:
  "Id \<^bold>\<circ> r = r"
  unfolding composition_def Id_def by auto

fun comp :: "'a relation \<Rightarrow> nat \<Rightarrow> 'a relation"
  (\<open>(\<open>notation=\<open>postfix _\<close>\<close>_\<^sup>_)\<close> [1000] 999) where
  "comp r 0 = Id"
| "comp r (Suc i) = r \<^bold>\<circ> comp r i"

lemma r1_is_r [simp]:
  "comp r (Suc 0) = r"
  by simp

lemma comp_zero_iff:
  "(x, y) \<in> comp r 0 \<longleftrightarrow> x = y"
  by simp

lemma comp_suc_iff:
  "(x, y) \<in> comp r (Suc n) \<longleftrightarrow> (\<exists>z. (x, z) \<in> r \<and> (z, y) \<in> comp r n)"
  by (simp add: in_composition_iff)

lemma comp_comp:
  "comp r m \<^bold>\<circ> comp r n = comp r (m + n)"
proof (induction m)
  case 0
  show ?case by simp
next
  case (Suc m)
  have "comp r (Suc m) \<^bold>\<circ> comp r n = (r \<^bold>\<circ> comp r m) \<^bold>\<circ> comp r n"
    by simp
  also have "\<dots> = r \<^bold>\<circ> (comp r m \<^bold>\<circ> comp r n)"
    by (rule composition_assoc)
  also have "\<dots> = r \<^bold>\<circ> comp r (m + n)"
    by (simp only: Suc.IH)
  also have "\<dots> = comp r (Suc m + n)"
    by simp
  finally show ?case .
qed

lemma comp_commutes:
  "comp r m \<^bold>\<circ> comp r n = comp r n \<^bold>\<circ> comp r m"
  by (simp add: comp_comp add.commute)

lemma comp_subset_trans_closure:
  assumes "n > 0"
  shows "comp r n \<subseteq> closure r transitive"
  using assms
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases n)
    case 0
    then show ?thesis
      using r_is_in_closure[of r transitive] by simp
  next
    case (Suc n')
    then have ih: "comp r n \<subseteq> closure r transitive"
      using Suc.IH by simp
    show ?thesis
    proof (rule subrelI)
      fix x z
      assume "(x, z) \<in> comp r (Suc n)"
      then obtain y where "(x, y) \<in> r" and "(y, z) \<in> comp r n"
        by (auto simp: in_composition_iff)
      then have "(x, y) \<in> closure r transitive" and "(y, z) \<in> closure r transitive"
        using r_is_in_closure[of r transitive] ih by auto
      then show "(x, z) \<in> closure r transitive"
        by (rule closure_transitive_pair)
    qed
  qed
qed

lemma comp_imp_path:
  assumes "(x, y) \<in> comp r n"
  shows "\<exists>f. f 0 = x \<and> f n = y \<and> (\<forall>i<n. (f i, f (Suc i)) \<in> r)"
  using assms
proof (induction n arbitrary: x)
  case 0
  then show ?case by auto
next
  case (Suc n)
  from Suc.prems obtain z where xz: "(x, z) \<in> r" and zy: "(z, y) \<in> comp r n"
    by (auto simp: in_composition_iff)
  from Suc.IH[OF zy] obtain f where f0: "f 0 = z" and fn: "f n = y"
    and steps: "\<forall>i<n. (f i, f (Suc i)) \<in> r"
    by blast
  let ?g = "\<lambda>i. if i = 0 then x else f (i - 1)"
  have "?g 0 = x" and "?g (Suc n) = y"
    using fn by simp_all
  moreover have "(?g i, ?g (Suc i)) \<in> r" if "i < Suc n" for i
  proof (cases i)
    case 0
    then show ?thesis using xz f0 by simp
  next
    case (Suc j)
    then show ?thesis using steps that by simp
  qed
  ultimately show ?case
    by (intro exI[of _ ?g]) simp
qed

lemma path_imp_comp:
  assumes "\<forall>i<n. (f i, f (Suc i)) \<in> r"
  shows "(f 0, f n) \<in> comp r n"
  using assms
proof (induction n arbitrary: f)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have "(f 0, f 1) \<in> r"
    using Suc.prems by simp
  moreover have "(f 1, f (Suc n)) \<in> comp r n"
    using Suc.IH[of "\<lambda>i. f (Suc i)"] Suc.prems by simp
  ultimately show ?case
    by (auto simp: in_composition_iff)
qed

subsection \<open>Reflexive, transitive, and reflexive-transitive closures\<close>

definition rel_refl_cl :: "'a relation \<Rightarrow> 'a relation"
  (\<open>(\<open>notation=\<open>postfix =\<close>\<close>_\<^sup>=)\<close> [1000] 999) where
  "r\<^sup>= = r \<union> Id"

lemma refl_cl_is_reflexive_closure:
  "r\<^sup>= = closure r reflexive"
proof (rule antisym)
  show "r\<^sup>= \<subseteq> closure r reflexive"
    unfolding rel_refl_cl_def closure_def reflexive_def Id_def by auto
  have "reflexive (r\<^sup>=)" and "r \<subseteq> r\<^sup>="
    unfolding rel_refl_cl_def reflexive_def Id_def by auto
  then show "closure r reflexive \<subseteq> r\<^sup>="
    by (rule closure_is_minimal)
qed

definition rel_trans_cl :: "'a relation \<Rightarrow> 'a relation"
  (\<open>(\<open>notation=\<open>postfix +\<close>\<close>_\<^sup>+)\<close> [1000] 999) where
  "r\<^sup>+ = (\<Union>i \<in> {n. n > 0}. r\<^sup>i)"

lemma r_is_in_trans_cl:
  "r \<subseteq> r\<^sup>+"
  using r1_is_r unfolding rel_trans_cl_def by blast

lemma rel_trans_cl_is_transitive:
  "transitive (r\<^sup>+)"
  unfolding transitive_def
proof (intro allI impI, elim conjE)
  fix x y z
  assume "(x, y) \<in> r\<^sup>+" and "(y, z) \<in> r\<^sup>+"
  then obtain m n where "m > 0" "(x, y) \<in> comp r m" and "n > 0" "(y, z) \<in> comp r n"
    unfolding rel_trans_cl_def by auto
  then have "(x, z) \<in> comp r (m + n)" and "m + n > 0"
    by (auto simp: comp_comp[symmetric] composition_def)
  then show "(x, z) \<in> r\<^sup>+"
    unfolding rel_trans_cl_def by auto
qed

lemma trans_cl_transitive_pair:
  assumes "(a, b) \<in> r\<^sup>+" and "(b, c) \<in> r\<^sup>+"
  shows "(a, c) \<in> r\<^sup>+"
  using rel_trans_cl_is_transitive[of r] assms unfolding transitive_def by blast

lemma trans_cl_is_transitive_closure:
  "r\<^sup>+ = closure r transitive"
proof (rule antisym)
  show "r\<^sup>+ \<subseteq> closure r transitive"
    using comp_subset_trans_closure unfolding rel_trans_cl_def by blast
  show "closure r transitive \<subseteq> r\<^sup>+"
    using rel_trans_cl_is_transitive r_is_in_trans_cl by (rule closure_is_minimal)
qed

lemma plus_imp_path:
  assumes "(x, y) \<in> r\<^sup>+"
  shows "\<exists>n>0. \<exists>f. f 0 = x \<and> f n = y \<and> (\<forall>i<n. (f i, f (Suc i)) \<in> r)"
proof -
  from assms obtain n where "n > 0" and "(x, y) \<in> comp r n"
    unfolding rel_trans_cl_def by auto
  with comp_imp_path[OF this(2)] show ?thesis
    by blast
qed

definition rel_rtrans_cl :: "'a relation \<Rightarrow> 'a relation"
  (\<open>(\<open>notation=\<open>postfix *\<close>\<close>_\<^sup>*)\<close> [1000] 999) where
  "r\<^sup>* = r\<^sup>+ \<union> r\<^sup>0"

lemma rstarE:
  assumes "(x, y) \<in> r\<^sup>*"
  obtains "(x, y) \<in> r\<^sup>+" | "x = y"
  using assms unfolding rel_rtrans_cl_def by auto

lemma rel_rtrans_cl_reflexive:
  "reflexive (r\<^sup>*)"
  unfolding reflexive_def rel_rtrans_cl_def comp.simps Id_def by auto

lemma rel_rtrans_cl_transitive:
  "transitive (r\<^sup>*)"
  unfolding transitive_def
proof (intro allI impI, elim conjE)
  fix x y z
  assume xy: "(x, y) \<in> r\<^sup>*" and yz: "(y, z) \<in> r\<^sup>*"
  from xy show "(x, z) \<in> r\<^sup>*"
  proof (rule rstarE)
    assume xy': "(x, y) \<in> r\<^sup>+"
    from yz show "(x, z) \<in> r\<^sup>*"
    proof (rule rstarE)
      assume "(y, z) \<in> r\<^sup>+"
      with xy' have "(x, z) \<in> r\<^sup>+"
        by (rule trans_cl_transitive_pair)
      then show "(x, z) \<in> r\<^sup>*"
        unfolding rel_rtrans_cl_def by simp
    next
      assume "y = z"
      with xy show "(x, z) \<in> r\<^sup>*" by simp
    qed
  next
    assume "x = y"
    with yz show "(x, z) \<in> r\<^sup>*" by simp
  qed
qed

lemma r_in_rstar:
  "r \<subseteq> r\<^sup>*"
  using r_is_in_trans_cl unfolding rel_rtrans_cl_def by auto

lemma rplus_in_rstar:
  "r\<^sup>+ \<subseteq> r\<^sup>*"
  unfolding rel_rtrans_cl_def by auto

lemma r_comp_rstar_in_rplus:
  "r \<^bold>\<circ> (r\<^sup>*) \<subseteq> r\<^sup>+"
proof (rule subrelI)
  fix x z
  assume "(x, z) \<in> r \<^bold>\<circ> (r\<^sup>*)"
  then obtain y where xy: "(x, y) \<in> r" and yz: "(y, z) \<in> r\<^sup>*"
    by (auto simp: composition_def)
  from xy have xy': "(x, y) \<in> r\<^sup>+"
    using r_is_in_trans_cl by blast
  from yz show "(x, z) \<in> r\<^sup>+"
  proof (rule rstarE)
    assume "(y, z) \<in> r\<^sup>+"
    with xy' show "(x, z) \<in> r\<^sup>+"
      by (rule trans_cl_transitive_pair)
  next
    assume "y = z"
    with xy' show "(x, z) \<in> r\<^sup>+" by simp
  qed
qed

lemma r_comp_rstar_in_rstar:
  "r \<^bold>\<circ> (r\<^sup>*) \<subseteq> r\<^sup>*"
  using r_comp_rstar_in_rplus rplus_in_rstar by blast

lemma rstar_comp_r_in_rplus:
  "(r\<^sup>*) \<^bold>\<circ> r \<subseteq> r\<^sup>+"
proof (rule subrelI)
  fix x z
  assume "(x, z) \<in> (r\<^sup>*) \<^bold>\<circ> r"
  then obtain y where xy: "(x, y) \<in> r\<^sup>*" and yz: "(y, z) \<in> r"
    by (auto simp: composition_def)
  from yz have yz': "(y, z) \<in> r\<^sup>+"
    using r_is_in_trans_cl by blast
  from xy show "(x, z) \<in> r\<^sup>+"
  proof (rule rstarE)
    assume "(x, y) \<in> r\<^sup>+"
    then show "(x, z) \<in> r\<^sup>+"
      using yz' by (rule trans_cl_transitive_pair)
  next
    assume "x = y"
    with yz' show "(x, z) \<in> r\<^sup>+" by simp
  qed
qed

lemma rstar_comp_r_in_rstar:
  "(r\<^sup>*) \<^bold>\<circ> r \<subseteq> r\<^sup>*"
  using rstar_comp_r_in_rplus rplus_in_rstar by blast

lemma r_star_exists_n:
  assumes "(a, b) \<in> r\<^sup>*"
  shows "\<exists>n. (a, b) \<in> comp r n"
  using assms unfolding rel_rtrans_cl_def rel_trans_cl_def by blast

subsection \<open>Inverse, symmetric closure, and equivalence closure\<close>

definition rel_inv :: "'a relation \<Rightarrow> 'a relation"
  (\<open>(\<open>notation=\<open>postfix -\<close>\<close>_\<^sup>-)\<close> [1000] 999) where
  "r\<^sup>- = {(y, x). (x, y) \<in> r}"

definition rel_symm_cl :: "'a relation \<Rightarrow> 'a relation"
  (\<open>(\<open>notation=\<open>postfix \<s>\<close>\<close>_\<^sup>\<s>)\<close> [1000] 999) where
  "r\<^sup>\<s> = r \<union> r\<^sup>-"

lemma symm_cl_is_symmetric:
  "symmetric (r\<^sup>\<s>)"
  unfolding rel_symm_cl_def rel_inv_def symmetric_def by auto

lemma symm_cl_is_symmetric_closure:
  "r\<^sup>\<s> = closure r symmetric"
proof (rule antisym)
  show "r\<^sup>\<s> \<subseteq> closure r symmetric"
    unfolding rel_symm_cl_def closure_def symmetric_def rel_inv_def by auto
  have "r \<subseteq> r\<^sup>\<s>"
    unfolding rel_symm_cl_def by auto
  with symm_cl_is_symmetric show "closure r symmetric \<subseteq> r\<^sup>\<s>"
    by (rule closure_is_minimal)
qed

lemma irreflexive_symm_cl_iff:
  "irreflexive (r\<^sup>\<s>) \<longleftrightarrow> irreflexive r"
  unfolding irreflexive_def rel_symm_cl_def rel_inv_def by auto

lemma antisymmetric_iff_no_loop_intersection:
  "antisymmetric r \<longleftrightarrow> r \<inter> r\<^sup>- \<subseteq> Id"
  unfolding antisymmetric_def rel_inv_def Id_def by auto

lemma asymmetric_iff:
  "(irreflexive r \<and> antisymmetric r) \<longleftrightarrow> r \<inter> r\<^sup>- = {}"
  unfolding irreflexive_def antisymmetric_def rel_inv_def Id_def by auto

lemma trans_cl_symmetric_pair:
  assumes sym: "symmetric r" and "(x, y) \<in> r\<^sup>+"
  shows "(y, x) \<in> r\<^sup>+"
proof -
  from plus_imp_path[OF \<open>(x, y) \<in> r\<^sup>+\<close>] obtain n f
    where "n > 0" and f0: "f 0 = x" and fn: "f n = y"
      and steps: "\<forall>i<n. (f i, f (Suc i)) \<in> r"
    by blast
  define g where "g i = f (n - i)" for i
  have "(g i, g (Suc i)) \<in> r" if "i < n" for i
  proof -
    have "n - Suc i < n" and "Suc (n - Suc i) = n - i"
      using that by simp_all
    then have "(f (n - Suc i), f (n - i)) \<in> r"
      using steps by metis
    then show ?thesis
      using sym unfolding g_def symmetric_def by blast
  qed
  then have "(g 0, g n) \<in> comp r n"
    by (intro path_imp_comp allI impI)
  then have "(y, x) \<in> comp r n"
    using f0 fn unfolding g_def by simp
  with \<open>n > 0\<close> show ?thesis
    unfolding rel_trans_cl_def by auto
qed

lemma symmetric_imp_trans_cl_symmetric:
  assumes "symmetric r"
  shows "symmetric (r\<^sup>+)"
  unfolding symmetric_def using trans_cl_symmetric_pair[OF assms] by blast

lemma rstar_symmetric_pair:
  assumes sym: "symmetric r" and "(x, y) \<in> r\<^sup>*"
  shows "(y, x) \<in> r\<^sup>*"
  using \<open>(x, y) \<in> r\<^sup>*\<close>
proof (rule rstarE)
  assume "(x, y) \<in> r\<^sup>+"
  then have "(y, x) \<in> r\<^sup>+"
    by (rule trans_cl_symmetric_pair[OF sym])
  then show "(y, x) \<in> r\<^sup>*"
    unfolding rel_rtrans_cl_def by simp
next
  assume "x = y"
  then show "(y, x) \<in> r\<^sup>*"
    using \<open>(x, y) \<in> r\<^sup>*\<close> by simp
qed

lemma symmetric_rstar:
  assumes "symmetric r"
  shows "symmetric (r\<^sup>*)"
  unfolding symmetric_def using rstar_symmetric_pair[OF assms] by blast

definition rel_symm_trans_cl :: "'a relation \<Rightarrow> 'a relation" where
  "rel_symm_trans_cl r = (r\<^sup>\<s>)\<^sup>+"

definition rel_equiv_cl :: "'a relation \<Rightarrow> 'a relation"
  (\<open>(\<open>notation=\<open>postfix \<sim>\<close>\<close>_\<^sup>\<sim>)\<close> [1000] 999) where
  "r\<^sup>\<sim> = (r\<^sup>\<s>)\<^sup>*"

lemma rel_equiv_reflexive:
  "reflexive (r\<^sup>\<sim>)"
  using rel_rtrans_cl_reflexive unfolding rel_equiv_cl_def .

lemma rel_equiv_symmetric:
  "symmetric (r\<^sup>\<sim>)"
  using symmetric_rstar[OF symm_cl_is_symmetric] unfolding rel_equiv_cl_def .

lemma rel_equiv_transitive:
  "transitive (r\<^sup>\<sim>)"
  using rel_rtrans_cl_transitive unfolding rel_equiv_cl_def .

subsection \<open>Pair-level closure helpers\<close>

lemma refl_cl_reflexive_pair:
  "(a, a) \<in> r\<^sup>="
  unfolding rel_refl_cl_def Id_def by simp

lemma rstar_reflexive_pair:
  "(a, a) \<in> r\<^sup>*"
  using rel_rtrans_cl_reflexive[of r] unfolding reflexive_def by blast

lemma rstar_transitive_pair:
  assumes "(a, b) \<in> r\<^sup>*" and "(b, c) \<in> r\<^sup>*"
  shows "(a, c) \<in> r\<^sup>*"
  using rel_rtrans_cl_transitive[of r] assms unfolding transitive_def by blast

lemma symm_cl_symmetric_pair:
  assumes "(a, b) \<in> r\<^sup>\<s>"
  shows "(b, a) \<in> r\<^sup>\<s>"
  using symm_cl_is_symmetric[of r] assms unfolding symmetric_def by blast

lemma rel_symm_trans_cl_symmetric:
  "symmetric (rel_symm_trans_cl r)"
  using symmetric_imp_trans_cl_symmetric[OF symm_cl_is_symmetric]
  unfolding rel_symm_trans_cl_def .

lemma symm_trans_cl_symmetric_pair:
  assumes "(a, b) \<in> rel_symm_trans_cl r"
  shows "(b, a) \<in> rel_symm_trans_cl r"
  using assms unfolding rel_symm_trans_cl_def
  by (rule trans_cl_symmetric_pair[OF symm_cl_is_symmetric])

lemma symm_trans_cl_transitive_pair:
  assumes "(a, b) \<in> rel_symm_trans_cl r" and "(b, c) \<in> rel_symm_trans_cl r"
  shows "(a, c) \<in> rel_symm_trans_cl r"
  using assms unfolding rel_symm_trans_cl_def
  by (rule trans_cl_transitive_pair)

lemma equiv_cl_reflexive_pair:
  "(a, a) \<in> r\<^sup>\<sim>"
  using rel_equiv_reflexive[of r] unfolding reflexive_def by blast

lemma equiv_cl_symmetric_pair:
  assumes "(a, b) \<in> r\<^sup>\<sim>"
  shows "(b, a) \<in> r\<^sup>\<sim>"
  using rel_equiv_symmetric[of r] assms unfolding symmetric_def by blast

lemma equiv_cl_transitive_pair:
  assumes "(a, b) \<in> r\<^sup>\<sim>" and "(b, c) \<in> r\<^sup>\<sim>"
  shows "(a, c) \<in> r\<^sup>\<sim>"
  using rel_equiv_transitive[of r] assms unfolding transitive_def by blast

subsection \<open>Monotonicity and commutation with inverse\<close>

lemma comp_subset_mono:
  assumes "r \<subseteq> s"
  shows "comp r n \<subseteq> comp s n"
proof (induction n)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case
  proof (rule subrelI)
    fix a c
    assume "(a, c) \<in> comp r (Suc n)"
    then obtain b where "(a, b) \<in> r" and "(b, c) \<in> comp r n"
      by (auto simp: in_composition_iff)
    with assms Suc.IH have "(a, b) \<in> s" and "(b, c) \<in> comp s n"
      by auto
    then show "(a, c) \<in> comp s (Suc n)"
      by (auto simp: in_composition_iff)
  qed
qed

lemma rstar_iff_exists_n:
  "(a, b) \<in> r\<^sup>* \<longleftrightarrow> (\<exists>n. (a, b) \<in> comp r n)"
proof
  assume "(a, b) \<in> r\<^sup>*"
  then show "\<exists>n. (a, b) \<in> comp r n"
    by (rule r_star_exists_n)
next
  assume "\<exists>n. (a, b) \<in> comp r n"
  then obtain n where "(a, b) \<in> comp r n" by blast
  then show "(a, b) \<in> r\<^sup>*"
    unfolding rel_rtrans_cl_def rel_trans_cl_def by (cases n) auto
qed

lemma rstar_mono:
  assumes "r \<subseteq> s"
  shows "r\<^sup>* \<subseteq> s\<^sup>*"
proof (rule subrelI)
  fix x y
  assume "(x, y) \<in> r\<^sup>*"
  then obtain n where "(x, y) \<in> comp r n"
    by (auto simp: rstar_iff_exists_n)
  with comp_subset_mono[OF assms, of n] have "(x, y) \<in> comp s n"
    by blast
  then show "(x, y) \<in> s\<^sup>*"
    by (auto simp: rstar_iff_exists_n)
qed

lemma invstar_rstar_in_equiv:
  "(r\<^sup>-)\<^sup>* \<^bold>\<circ> r\<^sup>* \<subseteq> r\<^sup>\<sim>"
proof (rule subrelI)
  fix x z
  assume "(x, z) \<in> (r\<^sup>-)\<^sup>* \<^bold>\<circ> r\<^sup>*"
  then obtain y where xy: "(x, y) \<in> (r\<^sup>-)\<^sup>*" and yz: "(y, z) \<in> r\<^sup>*"
    by (auto simp: composition_def)
  have "r\<^sup>- \<subseteq> r\<^sup>\<s>" and "r \<subseteq> r\<^sup>\<s>"
    unfolding rel_symm_cl_def by auto
  with xy yz have "(x, y) \<in> (r\<^sup>\<s>)\<^sup>*" and "(y, z) \<in> (r\<^sup>\<s>)\<^sup>*"
    using rstar_mono by blast+
  then show "(x, z) \<in> r\<^sup>\<sim>"
    unfolding rel_equiv_cl_def by (rule rstar_transitive_pair)
qed

lemma comp_inv:
  "(comp r n)\<^sup>- = comp (r\<^sup>-) n"
proof (induction n)
  case 0
  show ?case unfolding comp.simps rel_inv_def Id_def by auto
next
  case (Suc n)
  have "(comp r (Suc n))\<^sup>- = (comp r n)\<^sup>- \<^bold>\<circ> r\<^sup>-"
    unfolding comp.simps rel_inv_def composition_def by auto
  also have "\<dots> = comp (r\<^sup>-) n \<^bold>\<circ> comp (r\<^sup>-) (Suc 0)"
    using Suc.IH by simp
  also have "\<dots> = comp (r\<^sup>-) (Suc n)"
    using comp_comp[of "r\<^sup>-" n "Suc 0"] by simp
  finally show ?case .
qed

lemma comp_inv_pair:
  "(x, y) \<in> comp (r\<^sup>-) n \<longleftrightarrow> (y, x) \<in> comp r n"
  using comp_inv[of r n] unfolding rel_inv_def by blast

lemma rel_irtc_is_rtc_irel:
  "(r\<^sup>*)\<^sup>- = (r\<^sup>-)\<^sup>*"
proof (rule set_eqI)
  fix p :: "'a \<times> 'a"
  obtain x y where p: "p = (x, y)" by (cases p)
  have "(x, y) \<in> (r\<^sup>*)\<^sup>- \<longleftrightarrow> (y, x) \<in> r\<^sup>*"
    unfolding rel_inv_def by simp
  also have "\<dots> \<longleftrightarrow> (\<exists>n. (x, y) \<in> comp (r\<^sup>-) n)"
    unfolding rstar_iff_exists_n comp_inv_pair ..
  also have "\<dots> \<longleftrightarrow> (x, y) \<in> (r\<^sup>-)\<^sup>*"
    unfolding rstar_iff_exists_n ..
  finally show "p \<in> (r\<^sup>*)\<^sup>- \<longleftrightarrow> p \<in> (r\<^sup>-)\<^sup>*"
    unfolding p .
qed

end
