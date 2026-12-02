theory Kruskal
  imports Termination "HOL-Library.Infinite_Set"
begin

section \<open>Kruskal's theorem\<close>

text \<open>Baader \& Nipkow, Section 5.4, Definitions 5.4.2 and 5.4.3, Lemmas 5.4.4 and 5.4.5,
  and Theorem 5.4.6.\<close>

subsection \<open>Well-partial-orders\<close>

text \<open>Following the book's orientation, we write \<open>ge a b\<close> for \<open>a \<succeq> b\<close> (so \<open>a\<^sub>i \<preceq> a\<^sub>j\<close> is
  \<open>ge (f j) (f i)\<close>). A sequence \<open>a\<^sub>0, a\<^sub>1, \<dots>\<close> is good if \<open>a\<^sub>j \<succeq> a\<^sub>i\<close> for some \<open>i < j\<close>, and
  bad otherwise.\<close>

definition good :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> bool" where
  "good ge f \<longleftrightarrow> (\<exists>i j. i < j \<and> ge (f j) (f i))"

text \<open>Every infinite sequence of elements of \<open>A\<close> is good.\<close>

definition almost_full_on :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> bool" where
  "almost_full_on ge A \<longleftrightarrow> (\<forall>f. (\<forall>i. f i \<in> A) \<longrightarrow> good ge f)"

text \<open>Definition 5.4.3: a well-partial-order is a reflexive partial order on \<open>A\<close> in which
  every infinite sequence is good.\<close>

definition wpo_on :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a set \<Rightarrow> bool" where
  "wpo_on ge A \<longleftrightarrow> (\<forall>a \<in> A. ge a a) \<and>
    (\<forall>a \<in> A. \<forall>b \<in> A. \<forall>c \<in> A. ge a b \<longrightarrow> ge b c \<longrightarrow> ge a c) \<and>
    (\<forall>a \<in> A. \<forall>b \<in> A. ge a b \<longrightarrow> ge b a \<longrightarrow> a = b) \<and>
    almost_full_on ge A"

lemma almost_full_onD: "almost_full_on ge A \<Longrightarrow> (\<And>i. f i \<in> A) \<Longrightarrow> good ge f"
  unfolding almost_full_on_def by blast

text \<open>Every well-partial-order is well-founded: in an infinite descending chain
  \<open>a\<^sub>0 \<succ> a\<^sub>1 \<succ> \<dots>\<close> we have \<open>a\<^sub>i \<succ> a\<^sub>j\<close> for all \<open>i < j\<close>, so the chain is bad.\<close>

lemma wpo_on_no_descending_chain:
  fixes f :: "nat \<Rightarrow> 'a"
  assumes "wpo_on ge A" and "\<And>i. f i \<in> A"
  shows "\<not> (\<forall>i. ge (f i) (f (Suc i)) \<and> f i \<noteq> f (Suc i))"
proof
  assume chain: "\<forall>i. ge (f i) (f (Suc i)) \<and> f i \<noteq> f (Suc i)"
  from assms(1) have trans: "\<And>a b c. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> c \<in> A \<Longrightarrow> ge a b \<Longrightarrow> ge b c \<Longrightarrow> ge a c"
    and antisym: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> ge a b \<longrightarrow> ge b a \<longrightarrow> a = b"
    unfolding wpo_on_def by blast+
  have down: "ge (f i) (f j)" if "i < j" for i j
    using that
  proof (induct j)
    case (Suc j)
    then show ?case
      using chain trans[OF assms(2) assms(2) assms(2)] by (cases "i = j") (auto simp: less_Suc_eq)
  qed simp
  from assms(1,2) obtain i j where "i < j" "ge (f j) (f i)"
    unfolding wpo_on_def good_def almost_full_on_def by blast
  moreover have "f i \<noteq> f j" if "i < j" for i j
  proof
    assume eq: "f i = f j"
    from that have "ge (f i) (f (Suc i))" "f i \<noteq> f (Suc i)" using chain by auto
    moreover have "ge (f (Suc i)) (f j)" if "Suc i < j"
      using down[OF that] .
    ultimately show False
      using eq antisym[OF assms(2) assms(2)] \<open>i < j\<close>
      by (metis Suc_lessI)
  qed
  ultimately show False using down antisym[OF assms(2) assms(2)] by metis
qed

subsection \<open>Lemma 5.4.4: infinite ascending subsequences\<close>

lemma almost_full_on_ascending:
  fixes f :: "nat \<Rightarrow> 'a"
  assumes af: "almost_full_on ge A" and f: "\<And>i. f i \<in> A"
  obtains \<theta> where "strict_mono \<theta>" and "\<And>i. ge (f (\<theta> (Suc i))) (f (\<theta> i))"
proof -
  define terminal where "terminal m \<longleftrightarrow> (\<forall>n > m. \<not> ge (f n) (f m))" for m
  have "finite {m. terminal m}"
  proof (rule ccontr)
    assume inf: "infinite {m. terminal m}"
    let ?e = "enumerate {m. terminal m}"
    have "good ge (f \<circ> ?e)" using af f by (auto intro: almost_full_onD)
    then obtain i j where "i < j" "ge (f (?e j)) (f (?e i))" by (auto simp: good_def)
    moreover have "?e i < ?e j" using strict_mono_enumerate[OF inf] \<open>i < j\<close>
      by (simp add: strict_mono_less)
    moreover have "terminal (?e i)" using enumerate_in_set[OF inf] by blast
    ultimately show False by (auto simp: terminal_def)
  qed
  then obtain p where p: "\<And>n. p \<le> n \<Longrightarrow> \<not> terminal n"
    by (metis finite_nat_bounded lessThan_iff mem_Collect_eq not_le subset_iff)
  define \<theta> where "\<theta> = rec_nat p (\<lambda>_ m. SOME n. m < n \<and> ge (f n) (f m))"
  have step: "\<theta> k < \<theta> (Suc k) \<and> ge (f (\<theta> (Suc k))) (f (\<theta> k))" if "p \<le> \<theta> k" for k
  proof -
    from p[OF that] have "\<exists>n. \<theta> k < n \<and> ge (f n) (f (\<theta> k))" by (auto simp: terminal_def)
    moreover have "\<theta> (Suc k) = (SOME n. \<theta> k < n \<and> ge (f n) (f (\<theta> k)))" by (simp add: \<theta>_def)
    ultimately show ?thesis using someI_ex[of "\<lambda>n. \<theta> k < n \<and> ge (f n) (f (\<theta> k))"] by simp
  qed
  have ge_p: "p \<le> \<theta> k" for k
  proof (induct k)
    case 0
    then show ?case by (simp add: \<theta>_def)
  next
    case (Suc k)
    then show ?case using step[OF Suc] by simp
  qed
  show ?thesis
  proof
    show "strict_mono \<theta>" using step[OF ge_p] by (simp add: strict_mono_Suc_iff)
    show "ge (f (\<theta> (Suc i))) (f (\<theta> i))" for i using step[OF ge_p] by blast
  qed
qed

text \<open>With transitivity, the ascending subsequence is a chain: \<open>a\<^sub>\<theta>\<^sub>j \<succeq> a\<^sub>\<theta>\<^sub>i\<close> for \<open>i < j\<close>.\<close>

lemma ascending_chain_trans:
  fixes g :: "nat \<Rightarrow> 'a"
  assumes trans: "\<And>a b c. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> c \<in> A \<Longrightarrow> ge a b \<Longrightarrow> ge b c \<Longrightarrow> ge a c"
    and A: "\<And>i. g i \<in> A" and asc: "\<And>i. ge (g (Suc i)) (g i)" and "i < j"
  shows "ge (g j) (g i)"
  using \<open>i < j\<close>
proof (induct j)
  case (Suc j)
  then show ?case using asc trans[OF A A A] by (cases "i = j") (auto simp: less_Suc_eq)
qed simp

subsection \<open>Lemma 5.4.5: componentwise orders\<close>

text \<open>We need Lemma 5.4.5 for the \<open>n\<close>-fold power \<open>A \<times> \<dots> \<times> A\<close>, i.e.\ for lists of length
  \<open>n\<close> compared componentwise by \<open>list_all2\<close>.\<close>

lemma almost_full_on_lists:
  assumes af: "almost_full_on ge A"
    and trans: "\<And>a b c. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> c \<in> A \<Longrightarrow> ge a b \<Longrightarrow> ge b c \<Longrightarrow> ge a c"
  shows "almost_full_on (list_all2 ge) {xs. length xs = n \<and> set xs \<subseteq> A}"
proof (induct n)
  case 0
  show ?case
    unfolding almost_full_on_def good_def
  proof (intro allI impI)
    fix f :: "nat \<Rightarrow> 'a list"
    assume "\<forall>i. f i \<in> {xs. length xs = 0 \<and> set xs \<subseteq> A}"
    then have "f 0 = []" "f 1 = []" by auto
    then show "\<exists>i j. i < j \<and> list_all2 ge (f j) (f i)" by (intro exI[of _ 0] exI[of _ 1]) auto
  qed
next
  case (Suc n)
  show ?case
    unfolding almost_full_on_def
  proof (intro allI impI)
    fix f :: "nat \<Rightarrow> 'a list"
    assume f: "\<forall>i. f i \<in> {xs. length xs = Suc n \<and> set xs \<subseteq> A}"
    then have len: "length (f i) = Suc n" and set: "set (f i) \<subseteq> A" for i by auto
    have f_eq: "f i = hd (f i) # tl (f i)" for i using len[of i] by (cases "f i") auto
    have hd: "hd (f i) \<in> A" for i using set[of i] f_eq[of i] by (metis list.set_intros(1) subsetD)
    have tl: "tl (f i) \<in> {xs. length xs = n \<and> set xs \<subseteq> A}" for i
      using len[of i] set[of i] by (cases "f i") auto
    obtain \<theta> where \<theta>: "strict_mono \<theta>" and asc: "\<And>i. ge (hd (f (\<theta> (Suc i)))) (hd (f (\<theta> i)))"
      by (rule almost_full_on_ascending[where f = "\<lambda>i. hd (f i)", OF af hd]) blast
    have "good (list_all2 ge) (\<lambda>i. tl (f (\<theta> i)))"
      by (rule almost_full_onD[OF Suc]) (rule tl)
    then obtain k l where "k < l" and tls: "list_all2 ge (tl (f (\<theta> l))) (tl (f (\<theta> k)))"
      by (auto simp: good_def)
    moreover have "ge (hd (f (\<theta> l))) (hd (f (\<theta> k)))"
      using ascending_chain_trans[where A = A and ge = ge and g = "\<lambda>i. hd (f (\<theta> i))",
          OF trans hd asc \<open>k < l\<close>] .
    ultimately have "list_all2 ge (f (\<theta> l)) (f (\<theta> k))"
      by (subst (1 2) f_eq) simp
    moreover have "\<theta> k < \<theta> l" using \<theta> \<open>k < l\<close> by (simp add: strict_mono_less)
    ultimately show "good (list_all2 ge) f" by (auto simp: good_def)
  qed
qed

lemma list_all2_trans_on:
  assumes "\<And>a b c. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> c \<in> A \<Longrightarrow> ge a b \<Longrightarrow> ge b c \<Longrightarrow> ge a c"
    and "list_all2 ge xs ys" and "list_all2 ge ys zs"
    and "set xs \<subseteq> A" and "set ys \<subseteq> A" and "set zs \<subseteq> A"
  shows "list_all2 ge xs zs"
  using assms(2-6)
  by (induct arbitrary: zs rule: list_all2_induct) (auto simp: list_all2_Cons1 intro: assms(1))

lemma list_all2_antisym_on:
  assumes "\<And>a b. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> ge a b \<Longrightarrow> ge b a \<Longrightarrow> a = b"
    and "list_all2 ge xs ys" and "list_all2 ge ys xs"
    and "set xs \<subseteq> A" and "set ys \<subseteq> A"
  shows "xs = ys"
  using assms(2-5) by (induct rule: list_all2_induct) (auto intro: assms(1))

lemma wpo_on_lists:
  assumes "wpo_on ge A"
  shows "wpo_on (list_all2 ge) {xs. length xs = n \<and> set xs \<subseteq> A}"
proof -
  from assms have refl: "\<And>a. a \<in> A \<Longrightarrow> ge a a"
    and trans: "\<And>a b c. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> c \<in> A \<Longrightarrow> ge a b \<Longrightarrow> ge b c \<Longrightarrow> ge a c"
    and antisym: "\<And>a b. a \<in> A \<Longrightarrow> b \<in> A \<Longrightarrow> ge a b \<Longrightarrow> ge b a \<Longrightarrow> a = b"
    and af: "almost_full_on ge A"
    unfolding wpo_on_def by blast+
  show ?thesis
    unfolding wpo_on_def
    using almost_full_on_lists[OF af trans, where n = n]
    by (auto intro!: list.rel_refl_strong intro: refl list_all2_trans_on[OF trans]
        list_all2_antisym_on[OF antisym])
qed

subsection \<open>Homeomorphic embedding\<close>

text \<open>Definition 5.4.2. The arguments are compared by \<open>list_all2\<close>, which also forces both
  terms to have the same number of arguments.\<close>

inductive emb :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<unrhd>\<^sub>e\<^sub>m\<^sub>b\<close> 50) where
  emb_Var [intro]: "Var x \<unrhd>\<^sub>e\<^sub>m\<^sub>b Var x"
| emb_Fun [intro]: "list_all2 (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) ss ts \<Longrightarrow> Fun f ss \<unrhd>\<^sub>e\<^sub>m\<^sub>b Fun f ts"
| emb_arg [intro]: "s \<in> set ss \<Longrightarrow> s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t \<Longrightarrow> Fun f ss \<unrhd>\<^sub>e\<^sub>m\<^sub>b t"

abbreviation emb_le :: "('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" (infix \<open>\<unlhd>\<^sub>e\<^sub>m\<^sub>b\<close> 50) where
  "t \<unlhd>\<^sub>e\<^sub>m\<^sub>b s \<equiv> s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t"

lemma emb_refl [simp]: "t \<unrhd>\<^sub>e\<^sub>m\<^sub>b t"
  by (induct t) (auto intro!: list.rel_refl_strong)

lemma emb_trans: "s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t \<Longrightarrow> t \<unrhd>\<^sub>e\<^sub>m\<^sub>b u \<Longrightarrow> s \<unrhd>\<^sub>e\<^sub>m\<^sub>b u"
proof (induct s t arbitrary: u rule: emb.induct)
  case (emb_Var x)
  then show ?case by simp
next
  case (emb_Fun ss ts f)
  note IH = emb_Fun.hyps
  from emb_Fun.prems show ?case
  proof (cases rule: emb.cases)
    case (emb_Fun us)
    have "list_all2 (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) ss us"
      by (rule list_all2_trans[OF _ IH \<open>list_all2 (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) ts us\<close>]) blast
    then show ?thesis using \<open>u = Fun f us\<close> by auto
  next
    case (emb_arg t')
    then obtain i where i: "i < length ts" "t' = ts ! i" by (auto simp: in_set_conv_nth)
    with IH have "i < length ss" "ss ! i \<unrhd>\<^sub>e\<^sub>m\<^sub>b ts ! i \<and> (\<forall>u. ts ! i \<unrhd>\<^sub>e\<^sub>m\<^sub>b u \<longrightarrow> ss ! i \<unrhd>\<^sub>e\<^sub>m\<^sub>b u)"
      by (auto simp: list_all2_conv_all_nth)
    with i emb_arg show ?thesis by (auto intro: nth_mem)
  qed
next
  case emb_arg
  then show ?case by blast
qed

text \<open>Every subterm is embedded.\<close>

lemma supt_imp_emb: "s \<rhd> t \<Longrightarrow> s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t"
proof (induct s)
  case (Fun f ts)
  then obtain u where "u \<in> set ts" "u \<unrhd> t" by (auto simp: Fun_supt_iff)
  with Fun.hyps show ?case by (auto simp: supteq_iff_supt_or_eq)
qed simp

lemma supteq_imp_emb: "s \<unrhd> t \<Longrightarrow> s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t"
  by (auto simp: supteq_iff_supt_or_eq supt_imp_emb)

lemma term_size_arg: "u \<in> set ts \<Longrightarrow> term_size u < term_size (Fun f ts)"
  by (simp add: le_imp_less_Suc member_le_sum_list)

lemma list_all2_sum_le:
  "list_all2 (\<lambda>x y. g y \<le> g x) xs ys \<Longrightarrow> sum_list (map g ys) \<le> sum_list (map g xs)"
  for g :: "'a \<Rightarrow> nat"
  by (induct rule: list_all2_induct) auto

lemma list_all2_sum_eq:
  fixes g :: "'a \<Rightarrow> nat"
  assumes "list_all2 (\<lambda>x y. g y \<le> g x \<and> (g y = g x \<longrightarrow> x = y)) xs ys"
    and "sum_list (map g ys) = sum_list (map g xs)"
  shows "xs = ys"
  using assms
proof (induct rule: list_all2_induct)
  case (Cons x xs y ys)
  moreover have "sum_list (map g ys) \<le> sum_list (map g xs)"
    using Cons(2) by (auto intro: list_all2_sum_le elim: list_all2_mono)
  ultimately show ?case by auto
qed simp

text \<open>The embedding does not increase the size, and embeds terms of equal size only into
  themselves; hence it is antisymmetric.\<close>

lemma emb_size: "s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t \<Longrightarrow> term_size t \<le> term_size s \<and> (term_size t = term_size s \<longrightarrow> s = t)"
proof (induct rule: emb.induct)
  case (emb_Fun ss ts f)
  then have A: "list_all2 (\<lambda>x y. term_size y \<le> term_size x \<and> (term_size y = term_size x \<longrightarrow> x = y)) ss ts"
    by (auto elim: list_all2_mono)
  have "list_all2 (\<lambda>x y. term_size y \<le> term_size x) ss ts"
    using A by (rule list_all2_mono) blast
  then have "sum_list (map term_size ts) \<le> sum_list (map term_size ss)"
    by (rule list_all2_sum_le)
  then show ?case using list_all2_sum_eq[OF A] by auto
next
  case (emb_arg s ss t f)
  then show ?case using term_size_arg[OF emb_arg(1), of f] by simp
qed simp

lemma emb_antisym: "s \<unrhd>\<^sub>e\<^sub>m\<^sub>b t \<Longrightarrow> t \<unrhd>\<^sub>e\<^sub>m\<^sub>b s \<Longrightarrow> s = t"
  using emb_size by (metis order_antisym)

subsection \<open>Kruskal's theorem\<close>

lemma terms_arg: "Fun f ts \<in> terms \<Sigma> X \<Longrightarrow> t \<in> set ts \<Longrightarrow> t \<in> terms \<Sigma> X"
  by (cases rule: terms.cases) auto

text \<open>The root of a term: a variable, or a function symbol together with its arity.\<close>

fun root :: "('f, 'v) term \<Rightarrow> 'v + ('f \<times> nat)" where
  "root (Var x) = Inl x"
| "root (Fun f ts) = Inr (f, length ts)"

fun args :: "('f, 'v) term \<Rightarrow> ('f, 'v) term list" where
  "args (Var x) = []"
| "args (Fun f ts) = ts"

lemma root_terms: "t \<in> terms \<Sigma> X \<Longrightarrow> root t \<in> Inl ` X \<union> Inr ` \<Sigma>"
  by (cases rule: terms.cases) auto

lemma root_Inr: "root t = Inr (f, n) \<Longrightarrow> t = Fun f (args t) \<and> length (args t) = n"
  by (cases t) auto

lemma root_Inl: "root t = Inl x \<Longrightarrow> t = Var x"
  by (cases t) auto

text \<open>Theorem 5.4.6 (Kruskal). We follow the book's proof by a minimal bad sequence
  \<open>t\<^sub>0, t\<^sub>1, \<dots>\<close>: \<open>t\<^sub>n\<close> is a term of minimal size such that \<open>t\<^sub>0, \<dots>, t\<^sub>n\<close> extends to a bad
  sequence. In step (1) we choose the index \<open>k\<close> as the least index of a term containing an
  element of the bad sequence of arguments, which slightly simplifies the book's argument.\<close>

theorem kruskal:
  fixes \<Sigma> :: "'f signature" and X :: "'v set"
  assumes "finite \<Sigma>" and "finite X"
  shows "almost_full_on (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) (terms \<Sigma> X)"
proof (rule ccontr)
  let ?T = "terms \<Sigma> X"
  define C where "C p = {t. \<exists>g. (\<forall>i. g i \<in> ?T) \<and> \<not> good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) g \<and> (\<forall>i < length p. g i = p ! i)
    \<and> g (length p) = t}" for p
  define nxt where "nxt p = arg_min term_size (\<lambda>t. t \<in> C p)" for p
  define pre where "pre = rec_nat [] (\<lambda>_ p. p @ [nxt p])"
  define m where "m n = nxt (pre n)" for n
  have pre_Suc: "pre (Suc n) = pre n @ [m n]" for n by (simp add: pre_def m_def)
  have len: "length (pre n) = n" for n by (induct n) (simp_all add: pre_def pre_Suc)
  have pre_nth: "pre n ! i = m i" if "i < n" for n i
    using that by (induct n) (auto simp: pre_Suc nth_append len less_Suc_eq)
  have nxt: "nxt p \<in> C p \<and> (\<forall>t \<in> C p. term_size (nxt p) \<le> term_size t)" if "C p \<noteq> {}" for p
    using that arg_min_nat_lemma[of "\<lambda>t. t \<in> C p"] unfolding nxt_def by blast
  assume "\<not> almost_full_on (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) ?T"
  then obtain g0 where "\<forall>i. g0 i \<in> ?T" "\<not> good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) g0" by (auto simp: almost_full_on_def)
  then have C0: "C (pre 0) \<noteq> {}" by (auto simp: C_def pre_def)
  \<comment> \<open>Every prefix \<open>t\<^sub>0, \<dots>, t\<^sub>n\<^sub>-\<^sub>1\<close> extends to a bad sequence.\<close>
  have Cne: "C (pre n) \<noteq> {}" for n
  proof (induct n)
    case (Suc n)
    from nxt[OF Suc] obtain g where g: "\<forall>i. g i \<in> ?T" "\<not> good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) g"
      "\<forall>i < n. g i = pre n ! i" "g n = m n"
      by (auto simp: C_def len m_def)
    then have "\<forall>i < Suc n. g i = pre (Suc n) ! i"
      by (auto simp: pre_Suc nth_append len less_Suc_eq)
    with g have "g (Suc n) \<in> C (pre (Suc n))" by (auto simp: C_def len)
    then show ?case by blast
  qed (rule C0)
  have mC: "m n \<in> C (pre n)" for n using nxt[OF Cne] by (simp add: m_def)
  have mT: "m n \<in> ?T" for n
  proof -
    from mC[of n] obtain g where "\<forall>i. g i \<in> ?T" "g (length (pre n)) = m n"
      unfolding C_def by blast
    then show ?thesis by metis
  qed
  have min: "term_size (m n) \<le> term_size (g n)"
    if "\<forall>i. g i \<in> ?T" "\<not> good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) g" "\<forall>i < n. g i = m i" for g n
  proof -
    have "g n \<in> C (pre n)" using that by (auto simp: C_def len pre_nth)
    then show ?thesis using nxt[OF Cne] by (simp add: m_def)
  qed
  \<comment> \<open>The minimal sequence is bad.\<close>
  have m_bad: "\<not> good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) m"
  proof
    assume "good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) m"
    then obtain i j where ij: "i < j" "m j \<unrhd>\<^sub>e\<^sub>m\<^sub>b m i" by (auto simp: good_def)
    from mC[of j] obtain g where g: "\<not> good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) g" "\<forall>k < j. g k = m k" "g j = m j"
      by (auto simp: C_def len pre_nth)
    with ij have "g j \<unrhd>\<^sub>e\<^sub>m\<^sub>b g i" by simp
    with g(1) ij(1) show False by (auto simp: good_def)
  qed
  \<comment> \<open>(1) The arguments of the terms \<open>t\<^sub>i\<close> are well-partially-ordered.\<close>
  define S where "S = {s. \<exists>i. s \<in> set (args (m i))}"
  have ST: "S \<subseteq> ?T"
  proof
    fix s assume "s \<in> S"
    then obtain i where "s \<in> set (args (m i))" by (auto simp: S_def)
    then show "s \<in> ?T" using mT[of i] by (cases "m i") (auto intro: terms_arg)
  qed
  have afS: "almost_full_on (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) S"
    unfolding almost_full_on_def
  proof (intro allI impI)
    fix s :: "nat \<Rightarrow> ('f, 'v) term" assume s: "\<forall>j. s j \<in> S"
    show "good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) s"
    proof (rule ccontr)
      assume s_bad: "\<not> good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) s"
      from s have "\<forall>j. \<exists>i. s j \<in> set (args (m i))" by (auto simp: S_def)
      then obtain \<phi> where \<phi>: "\<forall>j. s j \<in> set (args (m (\<phi> j)))" by metis
      obtain j0 where j0: "\<forall>j. \<phi> j0 \<le> \<phi> j"
        using ex_has_least_nat[of "\<lambda>_. True" 0 \<phi>] by blast
      define k where "k = \<phi> j0"
      define g where "g i = (if i < k then m i else s (j0 + (i - k)))" for i
      have gT: "g i \<in> ?T" for i using mT s ST by (auto simp: g_def)
      have sub: "s j \<lhd> m (\<phi> j)" for j
        using \<phi>[rule_format, of j] by (cases "m (\<phi> j)") auto
      \<comment> \<open>\<open>g\<close> agrees with \<open>t\<close> below \<open>k\<close> and \<open>g\<^sub>k\<close> is smaller than \<open>t\<^sub>k\<close>, so \<open>g\<close> is good.\<close>
      have "term_size (g k) < term_size (m k)"
        using \<phi>[rule_format, of j0] unfolding g_def k_def
        by (cases "m (\<phi> j0)") (auto simp: le_imp_less_Suc member_le_sum_list)
      then have "good (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) g"
        using min[of g k] gT by (fastforce simp: g_def)
      then obtain i j where ij: "i < j" "g j \<unrhd>\<^sub>e\<^sub>m\<^sub>b g i" by (auto simp: good_def)
      show False
      proof (cases "j < k")
        case True
        with ij m_bad show False by (auto simp: g_def good_def)
      next
        case jk: False
        show False
        proof (cases "i < k")
          case True
          \<comment> \<open>\<open>t\<^sub>i \<unlhd>\<^sub>e\<^sub>m\<^sub>b s\<^sub>j' \<lhd> t\<^sub>\<phi>\<^sub>(\<^sub>j'\<^sub>)\<close> with \<open>i < k \<le> \<phi>(j')\<close>.\<close>
          let ?j' = "j0 + (j - k)"
          have "m i \<unlhd>\<^sub>e\<^sub>m\<^sub>b s ?j'" using ij(2) True jk by (simp add: g_def)
          then have "m i \<unlhd>\<^sub>e\<^sub>m\<^sub>b m (\<phi> ?j')" by (rule emb_trans[OF supt_imp_emb[OF sub]])
          moreover have "i < \<phi> ?j'" using True j0 k_def by (metis order.strict_trans2)
          ultimately show False using m_bad by (auto simp: good_def)
        next
          case False
          with ij jk have "j0 + (i - k) < j0 + (j - k)" "s (j0 + (j - k)) \<unrhd>\<^sub>e\<^sub>m\<^sub>b s (j0 + (i - k))"
            by (auto simp: g_def)
          with s_bad show False by (auto simp: good_def)
        qed
      qed
    qed
  qed
  have wpoS: "wpo_on (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) S"
    using afS by (auto simp: wpo_on_def intro: emb_trans emb_antisym)
  \<comment> \<open>(2) Infinitely many \<open>t\<^sub>i\<close> have the same root.\<close>
  have "range (root \<circ> m) \<subseteq> Inl ` X \<union> Inr ` \<Sigma>" using root_terms[OF mT] by auto
  then have "finite (range (root \<circ> m))"
    by (rule finite_subset) (use assms in auto)
  then obtain r where inf: "infinite ((root \<circ> m) -` {r})"
    using inf_img_fin_dom[of "root \<circ> m" UNIV] by auto
  let ?\<theta> = "enumerate ((root \<circ> m) -` {r})"
  have \<theta>: "strict_mono ?\<theta>" using strict_mono_enumerate[OF inf] .
  have root_\<theta>: "root (m (?\<theta> i)) = r" for i using enumerate_in_set[OF inf, of i] by simp
  have "?\<theta> 0 < ?\<theta> 1" using \<theta> by (simp add: strict_mono_less)
  show False
  proof (cases r)
    case (Inl x)
    then have "m (?\<theta> 0) = m (?\<theta> 1)" using root_\<theta> root_Inl by metis
    then have "m (?\<theta> 1) \<unrhd>\<^sub>e\<^sub>m\<^sub>b m (?\<theta> 0)" by simp
    with \<open>?\<theta> 0 < ?\<theta> 1\<close> m_bad show False unfolding good_def by blast
  next
    case (Inr fn)
    then obtain f n where r: "r = Inr (f, n)" by (cases fn) auto
    define a where "a i = args (m (?\<theta> i))" for i
    have eq: "m (?\<theta> i) = Fun f (a i)" and len_a: "length (a i) = n" for i
      using root_Inr[of "m (?\<theta> i)" f n] root_\<theta>[of i] r by (auto simp: a_def)
    have "a i \<in> {xs. length xs = n \<and> set xs \<subseteq> S}" for i
      using len_a by (auto simp: S_def a_def)
    moreover have "wpo_on (list_all2 (\<unrhd>\<^sub>e\<^sub>m\<^sub>b)) {xs. length xs = n \<and> set xs \<subseteq> S}"
      by (rule wpo_on_lists[OF wpoS])
    ultimately have "good (list_all2 (\<unrhd>\<^sub>e\<^sub>m\<^sub>b)) a"
      unfolding wpo_on_def by (auto intro: almost_full_onD)
    then obtain i j where "i < j" "list_all2 (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) (a j) (a i)" by (auto simp: good_def)
    then have "m (?\<theta> j) \<unrhd>\<^sub>e\<^sub>m\<^sub>b m (?\<theta> i)" unfolding eq by (auto intro: emb_Fun)
    moreover have "?\<theta> i < ?\<theta> j" using \<theta> \<open>i < j\<close> by (simp add: strict_mono_less)
    ultimately show False using m_bad unfolding good_def by blast
  qed
qed

text \<open>Hence \<open>\<unrhd>\<^sub>e\<^sub>m\<^sub>b\<close> is a well-partial-order on \<open>T(\<Sigma>, X)\<close> for finite \<open>\<Sigma>\<close> and \<open>X\<close>.\<close>

corollary kruskal_wpo:
  assumes "finite \<Sigma>" and "finite X"
  shows "wpo_on (\<unrhd>\<^sub>e\<^sub>m\<^sub>b) (terms \<Sigma> X)"
  using kruskal[OF assms] by (auto simp: wpo_on_def intro: emb_trans emb_antisym)

end
