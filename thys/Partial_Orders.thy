theory Partial_Orders
  imports Reduction_Systems
begin

section \<open>Orderings\<close>

text \<open>An ordering is just a binary relation with some extra properties. We write
  \<open>a \<succ>\<^sub>r b\<close> for \<open>(a, b) \<in> r\<close>, read ``\<open>a\<close> is greater than \<open>b\<close> in \<open>r\<close>''.\<close>

abbreviation succ :: "'a \<Rightarrow> 'a rel \<Rightarrow> 'a \<Rightarrow> bool" (\<open>(_/ \<succ>\<^sub>_ _)\<close> [51, 1000, 51] 50) where
  "a \<succ>\<^sub>r b \<equiv> (a, b) \<in> r"

subsection \<open>Partial and total orderings\<close>

text \<open>Definition 2.3.1. We use HOL's \<open>irrefl\<close>, \<open>trans\<close>, \<open>refl\<close>, \<open>antisym\<close> and \<open>total\<close>.\<close>

definition partial_ordering :: "'a rel \<Rightarrow> bool" where
  "partial_ordering r \<equiv> irrefl r \<and> trans r"

definition total_ordering :: "'a rel \<Rightarrow> bool" where
  "total_ordering r \<equiv> partial_ordering r \<and> total r"

lemma succ_irrefl:
  assumes "partial_ordering r"
  shows "\<not> a \<succ>\<^sub>r a"
  using assms unfolding partial_ordering_def irrefl_def by simp

lemma succ_trans:
  assumes "partial_ordering r" and "a \<succ>\<^sub>r b" and "b \<succ>\<^sub>r c"
  shows "a \<succ>\<^sub>r c"
  using assms unfolding partial_ordering_def trans_def by blast

lemma succ_total:
  assumes "total_ordering r" and "a \<noteq> b"
  shows "a \<succ>\<^sub>r b \<or> b \<succ>\<^sub>r a"
  using assms unfolding total_ordering_def total_on_def by blast

lemma total_ordering_imp_partial_ordering:
  assumes "total_ordering r"
  shows "partial_ordering r"
  using assms unfolding total_ordering_def by simp

subsection \<open>Orderings as abstract reduction systems\<close>

text \<open>Every relation \<open>r\<close> is an ARS whose reduction \<open>\<^bold>\<rightarrow>\<close> is \<open>r\<close> itself. So a partial
  ordering is an ARS whose reduction relation is irreflexive and transitive.

  Well-foundedness of \<open>r\<close> is the notion \<open>my_wf\<close> of the corresponding ARS:
  there is no infinite descending chain \<open>a\<^sub>0 \<succ>\<^bsub>r\<^esub> a\<^sub>1 \<succ>\<^bsub>r\<^esub> a\<^sub>2 \<succ>\<^bsub>r\<^esub> \<dots>\<close>.\<close>

definition well_founded :: "'a rel \<Rightarrow> bool" where
  "well_founded r \<equiv> ARS.my_wf r"

lemma well_founded_iff_wf:
  "well_founded r \<longleftrightarrow> wf (r\<inverse>)"
proof -
  interpret ARS r .
  show ?thesis
    unfolding well_founded_def my_wf_eq ..
qed

subsection \<open>Quasi-orderings and reflexive partial orderings\<close>

text \<open>Definition 2.3.2.\<close>

definition quasi_ordering :: "'a rel \<Rightarrow> bool" where
  "quasi_ordering r \<equiv> refl r \<and> trans r"

definition reflexive_partial_ordering :: "'a rel \<Rightarrow> bool" where
  "reflexive_partial_ordering r \<equiv> quasi_ordering r \<and> antisym r"

text \<open>Lemma 2.3.4.\<close>

lemma refl_cl_of_partial_ordering_is_reflexive_partial_ordering:
  assumes "partial_ordering r"
  shows "reflexive_partial_ordering (r\<^sup>=)"
proof -
  from assms have irr: "irrefl r" and tr: "trans r"
    unfolding partial_ordering_def by simp_all
  have "refl (r\<^sup>=)"
    by (rule refl_reflcl)
  moreover have "trans (r\<^sup>=)"
    using tr unfolding trans_def by blast
  moreover have "antisym (r\<^sup>=)"
    using irr tr unfolding antisym_def irrefl_def trans_def by blast
  ultimately show ?thesis
    unfolding reflexive_partial_ordering_def quasi_ordering_def by simp
qed

lemma strict_part_of_reflexive_partial_ordering_is_partial_ordering:
  assumes "reflexive_partial_ordering r"
  shows "partial_ordering (r - Id)"
proof -
  from assms have tr: "trans r" and anti: "antisym r"
    unfolding reflexive_partial_ordering_def quasi_ordering_def by simp_all
  have "irrefl (r - Id)"
    unfolding irrefl_def by simp
  moreover have "trans (r - Id)"
    using tr anti unfolding trans_def antisym_def by blast
  ultimately show ?thesis
    unfolding partial_ordering_def by simp
qed

lemma strict_part_of_quasi_ordering_is_partial_ordering:
  assumes "quasi_ordering r"
  shows "partial_ordering (r - r\<inverse>)"
proof -
  from assms have tr: "trans r"
    unfolding quasi_ordering_def by simp
  have "irrefl (r - r\<inverse>)"
    unfolding irrefl_def by simp
  moreover have "trans (r - r\<inverse>)"
    using tr unfolding trans_def by blast
  ultimately show ?thesis
    unfolding partial_ordering_def by simp
qed

subsection \<open>Lexicographic ordering\<close>

text \<open>\<open>(a, b)\<close> is greater than \<open>(c, d)\<close> if \<open>a \<succ>\<^sub>r c\<close>, or \<open>a = c\<close> and \<open>b \<succ>\<^sub>s d\<close>.\<close>

definition lex_prod :: "'a rel \<Rightarrow> 'b rel \<Rightarrow> ('a \<times> 'b) rel" where
  "lex_prod r s \<equiv> {((a, b), (c, d)). a \<succ>\<^sub>r c \<or> (a = c \<and> b \<succ>\<^sub>s d)}"

lemma lex_prod_iff [simp]:
  "((a, b), (c, d)) \<in> lex_prod r s \<longleftrightarrow> a \<succ>\<^sub>r c \<or> (a = c \<and> b \<succ>\<^sub>s d)"
  unfolding lex_prod_def by simp

lemma partial_ordering_lex_prod:
  assumes po_r: "partial_ordering r" and po_s: "partial_ordering s"
  shows "partial_ordering (lex_prod r s)"
proof -
  have "irrefl (lex_prod r s)"
    using succ_irrefl[OF po_r] succ_irrefl[OF po_s] unfolding irrefl_def by auto
  moreover have "trans (lex_prod r s)"
  proof (rule transI)
    fix x y z
    assume xy: "(x, y) \<in> lex_prod r s" and yz: "(y, z) \<in> lex_prod r s"
    obtain a b c d e f where [simp]: "x = (a, b)" "y = (c, d)" "z = (e, f)"
      by (cases x; cases y; cases z)
    from xy yz consider
        "a \<succ>\<^sub>r c" "c \<succ>\<^sub>r e"
      | "a \<succ>\<^sub>r c" "c = e"
      | "a = c" "c \<succ>\<^sub>r e"
      | "a = c" "b \<succ>\<^sub>s d" "c = e" "d \<succ>\<^sub>s f"
      by auto
    then show "(x, z) \<in> lex_prod r s"
    proof cases
      case 1
      from succ_trans[OF po_r 1] show ?thesis by simp
    next
      case 4
      with succ_trans[OF po_s \<open>b \<succ>\<^sub>s d\<close> \<open>d \<succ>\<^sub>s f\<close>] show ?thesis by simp
    qed simp_all
  qed
  ultimately show ?thesis
    unfolding partial_ordering_def by simp
qed

lemma total_lex_prod:
  assumes tot_r: "total r" and tot_s: "total s"
  shows "total (lex_prod r s)"
  unfolding total_on_def
proof (intro ballI impI)
  fix x y :: "'a \<times> 'b"
  assume "x \<noteq> y"
  obtain a b c d where [simp]: "x = (a, b)" "y = (c, d)"
    by (cases x; cases y)
  show "(x, y) \<in> lex_prod r s \<or> (y, x) \<in> lex_prod r s"
  proof (cases "a = c")
    case True
    with \<open>x \<noteq> y\<close> have "b \<noteq> d" by simp
    with tot_s True show ?thesis unfolding total_on_def by auto
  next
    case False
    with tot_r show ?thesis unfolding total_on_def by auto
  qed
qed

lemma total_ordering_lex_prod:
  assumes "total_ordering r" and "total_ordering s"
  shows "total_ordering (lex_prod r s)"
  using assms partial_ordering_lex_prod total_lex_prod
  unfolding total_ordering_def by blast

lemma well_founded_lex_prod:
  assumes "well_founded r" and "well_founded s"
  shows "well_founded (lex_prod r s)"
proof -
  have "wf (r\<inverse> <*lex*> s\<inverse>)"
    using assms Wellfounded.wf_lex_prod unfolding well_founded_iff_wf by blast
  moreover have "(lex_prod r s)\<inverse> = r\<inverse> <*lex*> s\<inverse>"
    unfolding lex_prod_def by auto
  ultimately show ?thesis
    unfolding well_founded_iff_wf by simp
qed

end
