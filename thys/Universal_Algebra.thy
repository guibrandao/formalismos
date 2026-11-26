theory Universal_Algebra
  imports Term_Rewriting "HOL-Library.FuncSet" "HOL-Library.Countable_Set"
begin

section \<open>Equational logic\<close>

text \<open>Baader \& Nipkow, end of Section 3.1. \<open>E \<turnstile> s \<approx> t\<close> (\<open>s \<approx> t\<close> is a syntactic consequence
  of \<open>E\<close>) is defined by the inference rules of equational logic: assumption, reflexivity,
  symmetry, transitivity, instantiation and closure under operations. As in
  \<open>Term_Rewriting\<close>, substitutions and operations are not restricted to a signature.\<close>

inductive derivable :: "('f, 'v) identity set \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool"
  (\<open>_ \<turnstile> _ \<approx> _\<close> [51, 51, 51] 50) for E where
  eq_assumption: "(s, t) \<in> E \<Longrightarrow> E \<turnstile> s \<approx> t"
| eq_refl: "E \<turnstile> t \<approx> t"
| eq_sym: "E \<turnstile> s \<approx> t \<Longrightarrow> E \<turnstile> t \<approx> s"
| eq_trans: "E \<turnstile> s \<approx> t \<Longrightarrow> E \<turnstile> t \<approx> u \<Longrightarrow> E \<turnstile> s \<approx> u"
| eq_subst: "E \<turnstile> s \<approx> t \<Longrightarrow> E \<turnstile> \<sigma> \<cdot> s \<approx> \<sigma> \<cdot> t"
| eq_cong: "list_all2 (derivable E) ss ts \<Longrightarrow> E \<turnstile> Fun f ss \<approx> Fun f ts"

text \<open>As remarked after Example 3.1.13, Theorem 3.1.12 says that \<open>s \<leftrightarrow>\<^sup>*\<^sub>E t\<close> holds iff
  \<open>E \<turnstile> s \<approx> t\<close>.\<close>

theorem derivable_iff_conv: "E \<turnstile> s \<approx> t \<longleftrightarrow> (s, t) \<in> conv E"
proof
  assume "E \<turnstile> s \<approx> t"
  then show "(s, t) \<in> conv E"
  proof (induct)
    case (eq_assumption s t)
    then show ?case using conv_equational_closure(2) by blast
  next
    case (eq_refl t)
    then show ?case by simp
  next
    case (eq_sym s t)
    then show ?case using conv_equational_closure(1) by (auto simp: equiv_def dest: symD)
  next
    case (eq_trans s t u)
    then show ?case by (meson rtrancl_trans)
  next
    case (eq_subst s t \<sigma>)
    from conv_equational_closure(3) eq_subst(2) show ?case by (rule closed_substD)
  next
    case (eq_cong ss ts f)
    then have "list_all2 (\<lambda>s t. (s, t) \<in> conv E) ss ts"
      by (auto elim: list_all2_mono)
    with conv_equational_closure(4)[of E] show ?case unfolding closed_ops_def by blast
  qed
next
  let ?r = "{(s, t). E \<turnstile> s \<approx> t}"
  have "conv E \<subseteq> ?r"
  proof (rule conv_least)
    show "equiv UNIV ?r"
      by (auto simp: equiv_def refl_on_def sym_def trans_def
          intro: derivable.eq_refl derivable.eq_sym derivable.eq_trans)
    show "E \<subseteq> ?r" by (auto intro: derivable.eq_assumption)
    show "closed_subst ?r" unfolding closed_subst_def by (auto intro: derivable.eq_subst)
    show "closed_ops ?r" unfolding closed_ops_def
      by (auto intro: derivable.eq_cong elim: list_all2_mono)
  qed
  then show "(s, t) \<in> conv E \<Longrightarrow> E \<turnstile> s \<approx> t" by blast
qed

section \<open>Algebras, homomorphisms, and congruences\<close>

text \<open>Baader \& Nipkow, Section 3.2.

  Definition 3.2.1: a \<open>\<Sigma>\<close>-algebra \<open>\<A>\<close> consists of a carrier set \<open>A\<close> and, for every
  \<open>f \<in> \<Sigma>\<^sup>(\<^sup>n\<^sup>)\<close>, a function \<open>f\<^sup>\<A> : A\<^sup>n \<rightarrow> A\<close>. We represent \<open>\<A>\<close> by its carrier (a set of
  elements of some type \<open>'a\<close>) and an interpretation \<open>interp \<A> f\<close> taking the list of
  arguments. The condition \<open>algebra \<A>\<close> says that \<open>f\<^sup>\<A>\<close> maps \<open>A\<^sup>n\<close> into \<open>A\<close>; the values of
  \<open>interp \<A> f\<close> outside \<open>A\<^sup>n\<close>, or for symbols not in \<open>\<Sigma>\<^sup>(\<^sup>n\<^sup>)\<close>, are irrelevant.

  In HOL a class of algebras (as in Definition 3.3.2) is a set of algebras whose carriers
  have the same type. Where the book quantifies over all algebras, we either fix a
  sufficiently large carrier type, or prove the result for algebras of an arbitrary type.\<close>

datatype ('f, 'a) algebra = Algebra (carrier: "'a set") (interp: "'f \<Rightarrow> 'a list \<Rightarrow> 'a")

text \<open>The signature \<open>\<Sigma>\<close> is fixed in a locale. Outside of it, constants defined here take
  \<open>\<Sigma>\<close> as their first argument.\<close>

locale universal_algebra =
  fixes \<Sigma> :: "'f signature"
begin

definition algebra :: "('f, 'a) algebra \<Rightarrow> bool" where
  "algebra \<A> \<longleftrightarrow>
    (\<forall>f as. (f, length as) \<in> \<Sigma> \<longrightarrow> as \<in> lists (carrier \<A>) \<longrightarrow> interp \<A> f as \<in> carrier \<A>)"

lemma algebraI [intro?]:
  "(\<And>f as. (f, length as) \<in> \<Sigma> \<Longrightarrow> as \<in> lists (carrier \<A>) \<Longrightarrow> interp \<A> f as \<in> carrier \<A>)
    \<Longrightarrow> algebra \<A>"
  unfolding algebra_def by blast

lemma algebraD:
  "algebra \<A> \<Longrightarrow> (f, length as) \<in> \<Sigma> \<Longrightarrow> as \<in> lists (carrier \<A>) \<Longrightarrow> interp \<A> f as \<in> carrier \<A>"
  unfolding algebra_def by blast

subsection \<open>Subalgebras\<close>

text \<open>Definition 3.2.2(1).\<close>

definition subalgebra :: "('f, 'a) algebra \<Rightarrow> ('f, 'a) algebra \<Rightarrow> bool" where
  "subalgebra \<B> \<A> \<longleftrightarrow> carrier \<B> \<subseteq> carrier \<A> \<and>
    (\<forall>f bs. (f, length bs) \<in> \<Sigma> \<longrightarrow> bs \<in> lists (carrier \<B>) \<longrightarrow>
      interp \<A> f bs = interp \<B> f bs \<and> interp \<B> f bs \<in> carrier \<B>)"

lemma subalgebra_algebra: "subalgebra \<B> \<A> \<Longrightarrow> algebra \<B>"
  unfolding subalgebra_def algebra_def by blast

text \<open>A set \<open>B\<close> is closed under the operations of \<open>\<A>\<close> iff it is the carrier of a
  subalgebra, namely of \<open>\<A>\<close> restricted to \<open>B\<close>.\<close>

definition closed :: "('f, 'a) algebra \<Rightarrow> 'a set \<Rightarrow> bool" where
  "closed \<A> B \<longleftrightarrow> (\<forall>f bs. (f, length bs) \<in> \<Sigma> \<longrightarrow> bs \<in> lists B \<longrightarrow> interp \<A> f bs \<in> B)"

lemma subalgebra_restrict_iff:
  "subalgebra (Algebra B (interp \<A>)) \<A> \<longleftrightarrow> B \<subseteq> carrier \<A> \<and> closed \<A> B"
  unfolding subalgebra_def closed_def by auto

text \<open>Definition 3.2.2(2). The carrier of the subalgebra generated by \<open>X\<close> is the least set
  that contains \<open>X\<close> and is closed under the operations. We define it inductively and show
  below that it is the intersection of all such sets, as in the book.\<close>

inductive_set generate :: "('f, 'a) algebra \<Rightarrow> 'a set \<Rightarrow> 'a set" for \<A> X where
  base: "x \<in> X \<Longrightarrow> x \<in> generate \<A> X"
| step: "(f, length as) \<in> \<Sigma> \<Longrightarrow> (\<And>a. a \<in> set as \<Longrightarrow> a \<in> generate \<A> X) \<Longrightarrow>
    interp \<A> f as \<in> generate \<A> X"

definition generated_subalgebra :: "('f, 'a) algebra \<Rightarrow> 'a set \<Rightarrow> ('f, 'a) algebra" where
  "generated_subalgebra \<A> X = Algebra (generate \<A> X) (interp \<A>)"

lemma closed_generate: "closed \<A> (generate \<A> X)"
  unfolding closed_def by (auto intro: generate.step)

lemma generate_least:
  assumes "X \<subseteq> B" and "closed \<A> B"
  shows "generate \<A> X \<subseteq> B"
proof
  fix a assume "a \<in> generate \<A> X"
  then show "a \<in> B"
    by induct (use assms in \<open>auto simp: closed_def in_lists_conv_set\<close>)
qed

lemma generate_eq_Inter: "generate \<A> X = \<Inter>{B. X \<subseteq> B \<and> closed \<A> B}"
proof (rule antisym)
  show "generate \<A> X \<subseteq> \<Inter>{B. X \<subseteq> B \<and> closed \<A> B}"
    by (auto intro!: Inter_greatest dest: generate_least)
  show "\<Inter>{B. X \<subseteq> B \<and> closed \<A> B} \<subseteq> generate \<A> X"
    by (rule Inter_lower) (auto intro: generate.base closed_generate)
qed

lemma generate_subset_carrier: "algebra \<A> \<Longrightarrow> X \<subseteq> carrier \<A> \<Longrightarrow> generate \<A> X \<subseteq> carrier \<A>"
  by (rule generate_least) (auto simp: closed_def algebra_def)

lemma generated_subalgebra:
  assumes "algebra \<A>" and "X \<subseteq> carrier \<A>"
  shows "subalgebra (generated_subalgebra \<A> X) \<A>"
    and "X \<subseteq> carrier (generated_subalgebra \<A> X)"
    and "subalgebra \<B> \<A> \<Longrightarrow> X \<subseteq> carrier \<B> \<Longrightarrow> carrier (generated_subalgebra \<A> X) \<subseteq> carrier \<B>"
proof -
  show "subalgebra (generated_subalgebra \<A> X) \<A>"
    unfolding generated_subalgebra_def subalgebra_restrict_iff
    using assms closed_generate generate_subset_carrier by blast
  show "X \<subseteq> carrier (generated_subalgebra \<A> X)"
    by (auto simp: generated_subalgebra_def intro: generate.base)
  assume "subalgebra \<B> \<A>" "X \<subseteq> carrier \<B>"
  then have "closed \<A> (carrier \<B>)" unfolding subalgebra_def closed_def by metis
  with \<open>X \<subseteq> carrier \<B>\<close> show "carrier (generated_subalgebra \<A> X) \<subseteq> carrier \<B>"
    unfolding generated_subalgebra_def by (simp add: generate_least)
qed

text \<open>\<open>\<A>\<close> is generated by \<open>X\<close> if the subalgebra of \<open>\<A>\<close> generated by \<open>X\<close> is \<open>\<A>\<close> itself.\<close>

definition generated_by :: "('f, 'a) algebra \<Rightarrow> 'a set \<Rightarrow> bool" where
  "generated_by \<A> X \<longleftrightarrow> X \<subseteq> carrier \<A> \<and> carrier \<A> = generate \<A> X"

subsection \<open>Homomorphisms\<close>

text \<open>Definition 3.2.3. A homomorphism is only constrained on the carrier; two
  homomorphisms are equal (\<open>\<phi> = \<psi>\<close> in the book) if they agree on the carrier.\<close>

definition hom :: "('f, 'a) algebra \<Rightarrow> ('f, 'b) algebra \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "hom \<A> \<B> \<phi> \<longleftrightarrow> (\<forall>a \<in> carrier \<A>. \<phi> a \<in> carrier \<B>) \<and>
    (\<forall>f as. (f, length as) \<in> \<Sigma> \<longrightarrow> as \<in> lists (carrier \<A>) \<longrightarrow>
      \<phi> (interp \<A> f as) = interp \<B> f (map \<phi> as))"

lemma homI [intro?]:
  assumes "\<And>a. a \<in> carrier \<A> \<Longrightarrow> \<phi> a \<in> carrier \<B>"
    and "\<And>f as. (f, length as) \<in> \<Sigma> \<Longrightarrow> as \<in> lists (carrier \<A>) \<Longrightarrow>
      \<phi> (interp \<A> f as) = interp \<B> f (map \<phi> as)"
  shows "hom \<A> \<B> \<phi>"
  using assms unfolding hom_def by blast

lemma hom_carrier: "hom \<A> \<B> \<phi> \<Longrightarrow> a \<in> carrier \<A> \<Longrightarrow> \<phi> a \<in> carrier \<B>"
  unfolding hom_def by blast

lemma hom_interp:
  "hom \<A> \<B> \<phi> \<Longrightarrow> (f, length as) \<in> \<Sigma> \<Longrightarrow> as \<in> lists (carrier \<A>) \<Longrightarrow>
    \<phi> (interp \<A> f as) = interp \<B> f (map \<phi> as)"
  unfolding hom_def by blast

lemma hom_lists: "hom \<A> \<B> \<phi> \<Longrightarrow> as \<in> lists (carrier \<A>) \<Longrightarrow> map \<phi> as \<in> lists (carrier \<B>)"
  by (auto simp: hom_def)

lemma hom_id: "hom \<A> \<A> id"
  by (rule homI) auto

lemma hom_cong:
  assumes "algebra \<A>" and "hom \<A> \<B> \<phi>" and eq: "\<And>a. a \<in> carrier \<A> \<Longrightarrow> \<phi> a = \<psi> a"
  shows "hom \<A> \<B> \<psi>"
proof
  fix a assume "a \<in> carrier \<A>"
  then show "\<psi> a \<in> carrier \<B>" using eq hom_carrier[OF assms(2)] by metis
next
  fix f as assume f: "(f, length as) \<in> \<Sigma>" and as: "as \<in> lists (carrier \<A>)"
  then have "map \<phi> as = map \<psi> as" using eq by (auto simp: in_lists_conv_set)
  moreover have "\<phi> (interp \<A> f as) = \<psi> (interp \<A> f as)"
    using eq algebraD[OF assms(1) f as] by blast
  ultimately show "\<psi> (interp \<A> f as) = interp \<B> f (map \<psi> as)"
    using hom_interp[OF assms(2) f as] by metis
qed

text \<open>Composition of homomorphisms. The book writes \<open>\<phi>\<psi>\<close> for \<open>\<phi> \<circ> \<psi>\<close>.\<close>

lemma hom_comp: "hom \<A> \<B> \<psi> \<Longrightarrow> hom \<B> \<C> \<phi> \<Longrightarrow> hom \<A> \<C> (\<phi> \<circ> \<psi>)"
  by (rule homI) (auto simp: hom_carrier hom_interp hom_lists)

definition hom_image :: "('f, 'a) algebra \<Rightarrow> ('f, 'b) algebra \<Rightarrow> bool" where
  "hom_image \<B> \<A> \<longleftrightarrow> (\<exists>\<phi>. hom \<A> \<B> \<phi> \<and> \<phi> ` carrier \<A> = carrier \<B>)"

abbreviation endomorphism :: "('f, 'a) algebra \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> bool" where
  "endomorphism \<A> \<phi> \<equiv> hom \<A> \<A> \<phi>"

definition iso :: "('f, 'a) algebra \<Rightarrow> ('f, 'b) algebra \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "iso \<A> \<B> \<phi> \<longleftrightarrow> hom \<A> \<B> \<phi> \<and> bij_betw \<phi> (carrier \<A>) (carrier \<B>)"

definition isomorphic :: "('f, 'a) algebra \<Rightarrow> ('f, 'b) algebra \<Rightarrow> bool" (infix \<open>\<cong>\<close> 50) where
  "\<A> \<cong> \<B> \<longleftrightarrow> (\<exists>\<phi>. iso \<A> \<B> \<phi>)"

text \<open>The inverse of an isomorphism is an isomorphism, hence \<open>\<cong>\<close> is symmetric.\<close>

lemma iso_inv:
  assumes "algebra \<A>" and "iso \<A> \<B> \<phi>"
  shows "iso \<B> \<A> (the_inv_into (carrier \<A>) \<phi>)"
proof -
  let ?\<psi> = "the_inv_into (carrier \<A>) \<phi>"
  from assms(2) have hom: "hom \<A> \<B> \<phi>" and bij: "bij_betw \<phi> (carrier \<A>) (carrier \<B>)"
    unfolding iso_def by auto
  then have inj: "inj_on \<phi> (carrier \<A>)" and img: "\<phi> ` carrier \<A> = carrier \<B>"
    by (auto simp: bij_betw_def)
  have bij': "bij_betw ?\<psi> (carrier \<B>) (carrier \<A>)"
    using bij by (rule bij_betw_the_inv_into)
  have "hom \<B> \<A> ?\<psi>"
  proof
    fix b assume "b \<in> carrier \<B>"
    then show "?\<psi> b \<in> carrier \<A>" using bij' by (rule bij_betw_apply[rotated])
  next
    fix f bs assume f: "(f, length bs) \<in> \<Sigma>" and bs: "bs \<in> lists (carrier \<B>)"
    let ?as = "map ?\<psi> bs"
    have as: "?as \<in> lists (carrier \<A>)" using bs bij_betw_apply[OF bij'] by auto
    have "map \<phi> ?as = bs"
      using bs img inj by (auto simp: map_idI f_the_inv_into_f)
    then have "interp \<B> f bs = \<phi> (interp \<A> f ?as)"
      using hom_interp[OF hom _ as] f by simp
    moreover have "interp \<A> f ?as \<in> carrier \<A>"
      using \<open>algebra \<A>\<close> f as by (auto intro: algebraD)
    ultimately show "?\<psi> (interp \<B> f bs) = interp \<A> f ?as"
      using inj by (simp add: the_inv_into_f_f)
  qed
  with bij' show ?thesis unfolding iso_def by blast
qed

lemma iso_comp: "iso \<A> \<B> \<psi> \<Longrightarrow> iso \<B> \<C> \<phi> \<Longrightarrow> iso \<A> \<C> (\<phi> \<circ> \<psi>)"
  unfolding iso_def by (auto intro: hom_comp bij_betw_trans)

lemma isomorphic_refl: "\<A> \<cong> \<A>"
  unfolding isomorphic_def iso_def using hom_id bij_betw_id by blast

lemma isomorphic_sym: "algebra \<A> \<Longrightarrow> \<A> \<cong> \<B> \<Longrightarrow> \<B> \<cong> \<A>"
  unfolding isomorphic_def using iso_inv by blast

lemma isomorphic_trans: "\<A> \<cong> \<B> \<Longrightarrow> \<B> \<cong> \<C> \<Longrightarrow> \<A> \<cong> \<C>"
  unfolding isomorphic_def using iso_comp by blast

subsection \<open>Congruences and quotient algebras\<close>

text \<open>Definition 3.2.4.\<close>

definition congruence :: "('f, 'a) algebra \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "congruence \<A> r \<longleftrightarrow> equiv (carrier \<A>) r \<and>
    (\<forall>f as bs. (f, length as) \<in> \<Sigma> \<longrightarrow> list_all2 (\<lambda>a b. (a, b) \<in> r) as bs \<longrightarrow>
      (interp \<A> f as, interp \<A> f bs) \<in> r)"

lemma congruenceI [intro?]:
  assumes "equiv (carrier \<A>) r"
    and "\<And>f as bs. (f, length as) \<in> \<Sigma> \<Longrightarrow> list_all2 (\<lambda>a b. (a, b) \<in> r) as bs \<Longrightarrow>
      (interp \<A> f as, interp \<A> f bs) \<in> r"
  shows "congruence \<A> r"
  using assms unfolding congruence_def by blast

lemma congruence_equiv: "congruence \<A> r \<Longrightarrow> equiv (carrier \<A>) r"
  unfolding congruence_def by blast

lemma congruenceD:
  "congruence \<A> r \<Longrightarrow> (f, length as) \<in> \<Sigma> \<Longrightarrow> list_all2 (\<lambda>a b. (a, b) \<in> r) as bs \<Longrightarrow>
    (interp \<A> f as, interp \<A> f bs) \<in> r"
  unfolding congruence_def by blast

text \<open>The quotient algebra \<open>\<A>/\<^sub>\<equiv>\<close> has the equivalence classes \<open>[a]\<^sub>\<equiv>\<close> as carrier, and
  \<open>f\<^sup>\<A>\<^sup>/\<^sup>\<equiv>([a\<^sub>1]\<^sub>\<equiv>, \<dots>, [a\<^sub>n]\<^sub>\<equiv>) = [f\<^sup>\<A>(a\<^sub>1, \<dots>, a\<^sub>n)]\<^sub>\<equiv>\<close>. To define it we choose a representative of
  each class; \<open>quotient_interp\<close> below shows that the choice does not matter.\<close>

definition class_rep :: "'a set \<Rightarrow> 'a" where
  "class_rep C = (SOME a. a \<in> C)"

definition quotient_algebra :: "('f, 'a) algebra \<Rightarrow> 'a rel \<Rightarrow> ('f, 'a set) algebra" where
  "quotient_algebra \<A> r = Algebra (carrier \<A> // r) (\<lambda>f Cs. r `` {interp \<A> f (map class_rep Cs)})"

text \<open>The canonical homomorphism \<open>\<pi>\<^sub>\<equiv> : a \<mapsto> [a]\<^sub>\<equiv>\<close>.\<close>

definition canon :: "'a rel \<Rightarrow> 'a \<Rightarrow> 'a set" where
  "canon r a = r `` {a}"

lemma carrier_quotient_algebra [simp]: "carrier (quotient_algebra \<A> r) = carrier \<A> // r"
  by (simp add: quotient_algebra_def)

lemma class_rep:
  assumes "equiv A r" and "C \<in> A // r"
  shows "class_rep C \<in> C" and "class_rep C \<in> A" and "C = canon r (class_rep C)"
proof -
  from assms(2) obtain x where x: "x \<in> A" and C: "C = r `` {x}" by (rule quotientE)
  then have "x \<in> C" using equiv_class_self[OF assms(1) x] by simp
  then show rep: "class_rep C \<in> C" unfolding class_rep_def by (rule someI)
  then have xr: "(x, class_rep C) \<in> r" using C by simp
  then show "class_rep C \<in> A" using equiv_type[OF assms(1)] by blast
  show "C = canon r (class_rep C)"
    using equiv_class_eq[OF assms(1) xr] C by (simp add: canon_def)
qed

lemma class_rep_canon:
  assumes "equiv A r" and "a \<in> A"
  shows "(a, class_rep (canon r a)) \<in> r"
proof -
  have "canon r a \<in> A // r" using assms(2) by (simp add: canon_def quotientI)
  from class_rep(1)[OF assms(1) this] show ?thesis by (simp add: canon_def)
qed

lemma canon_eq_iff:
  assumes "equiv A r" and "a \<in> A" and "b \<in> A"
  shows "canon r a = canon r b \<longleftrightarrow> (a, b) \<in> r"
  using assms by (simp add: canon_def equiv_class_eq_iff)

lemma quotient_interp:
  assumes cong: "congruence \<A> r" and f: "(f, length as) \<in> \<Sigma>" and as: "as \<in> lists (carrier \<A>)"
  shows "interp (quotient_algebra \<A> r) f (map (canon r) as) = canon r (interp \<A> f as)"
proof -
  have equiv: "equiv (carrier \<A>) r" using cong by (rule congruence_equiv)
  let ?bs = "map (class_rep \<circ> canon r) as"
  have "list_all2 (\<lambda>a b. (a, b) \<in> r) as ?bs"
    using as class_rep_canon[OF equiv] by (auto simp: list_all2_conv_all_nth)
  from congruenceD[OF cong f this] have "(interp \<A> f as, interp \<A> f ?bs) \<in> r" .
  then show ?thesis
    using equiv by (simp add: quotient_algebra_def canon_def equiv_class_eq)
qed

text \<open>Lemma 3.2.5(1).\<close>

lemma quotient_algebra:
  assumes "algebra \<A>" and "congruence \<A> r"
  shows "algebra (quotient_algebra \<A> r)"
    and "hom \<A> (quotient_algebra \<A> r) (canon r)"
    and "canon r ` carrier \<A> = carrier (quotient_algebra \<A> r)"
proof -
  have equiv: "equiv (carrier \<A>) r" using assms(2) by (rule congruence_equiv)
  show "algebra (quotient_algebra \<A> r)"
  proof
    fix f Cs assume f: "(f, length Cs) \<in> \<Sigma>" and Cs: "Cs \<in> lists (carrier (quotient_algebra \<A> r))"
    then have "map class_rep Cs \<in> lists (carrier \<A>)" using class_rep(2)[OF equiv] by auto
    with f have "interp \<A> f (map class_rep Cs) \<in> carrier \<A>" by (auto intro: algebraD[OF assms(1)])
    then show "interp (quotient_algebra \<A> r) f Cs \<in> carrier (quotient_algebra \<A> r)"
      by (simp add: quotient_algebra_def quotientI)
  qed
  show "hom \<A> (quotient_algebra \<A> r) (canon r)"
  proof
    fix a assume "a \<in> carrier \<A>"
    then show "canon r a \<in> carrier (quotient_algebra \<A> r)" by (simp add: canon_def quotientI)
  next
    fix f as assume "(f, length as) \<in> \<Sigma>" and "as \<in> lists (carrier \<A>)"
    from quotient_interp[OF assms(2) this]
    show "canon r (interp \<A> f as) = interp (quotient_algebra \<A> r) f (map (canon r) as)" by simp
  qed
  show "canon r ` carrier \<A> = carrier (quotient_algebra \<A> r)"
    by (auto simp: canon_def quotient_def)
qed

text \<open>The kernel \<open>\<equiv>\<^sub>\<phi>\<close> of a homomorphism.\<close>

definition kernel :: "('f, 'a) algebra \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> 'a rel" where
  "kernel \<A> \<phi> = {(a, a'). a \<in> carrier \<A> \<and> a' \<in> carrier \<A> \<and> \<phi> a = \<phi> a'}"

lemma congruence_kernel:
  assumes "algebra \<A>" and "hom \<A> \<B> \<phi>"
  shows "congruence \<A> (kernel \<A> \<phi>)"
proof
  show "equiv (carrier \<A>) (kernel \<A> \<phi>)"
    by (auto simp: kernel_def equiv_def refl_on_def sym_def trans_def)
next
  fix f as bs assume f: "(f, length as) \<in> \<Sigma>" and ab: "list_all2 (\<lambda>a b. (a, b) \<in> kernel \<A> \<phi>) as bs"
  then have as: "as \<in> lists (carrier \<A>)" and bs: "bs \<in> lists (carrier \<A>)"
    and eq: "map \<phi> as = map \<phi> bs"
    by (auto simp: kernel_def list_all2_conv_all_nth in_set_conv_nth intro: nth_equalityI)
  have f': "(f, length bs) \<in> \<Sigma>" using f ab by (simp add: list_all2_lengthD)
  show "(interp \<A> f as, interp \<A> f bs) \<in> kernel \<A> \<phi>"
    using algebraD[OF assms(1) f as] algebraD[OF assms(1) f' bs]
      hom_interp[OF assms(2) f as] hom_interp[OF assms(2) f' bs] eq
    by (simp add: kernel_def)
qed

text \<open>The homomorphism \<open>\<phi>\<^sub>\<equiv> : [a]\<^sub>\<equiv> \<mapsto> \<phi>(a)\<close> induced by \<open>\<phi>\<close> on \<open>\<A>/\<^sub>\<equiv>\<close>.\<close>

definition induced :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a set \<Rightarrow> 'b" where
  "induced \<phi> C = \<phi> (class_rep C)"

text \<open>Lemma 3.2.5(3).\<close>

lemma induced_hom:
  assumes "algebra \<A>" and hom: "hom \<A> \<B> \<phi>" and cong: "congruence \<A> r" and sub: "r \<subseteq> kernel \<A> \<phi>"
  shows "hom (quotient_algebra \<A> r) \<B> (induced \<phi>)"
    and "\<And>a. a \<in> carrier \<A> \<Longrightarrow> \<phi> a = induced \<phi> (canon r a)"
proof -
  have equiv: "equiv (carrier \<A>) r" using cong by (rule congruence_equiv)
  show eq: "\<phi> a = induced \<phi> (canon r a)" if "a \<in> carrier \<A>" for a
    using class_rep_canon[OF equiv that] sub by (auto simp: induced_def kernel_def)
  show "hom (quotient_algebra \<A> r) \<B> (induced \<phi>)"
  proof
    fix C assume "C \<in> carrier (quotient_algebra \<A> r)"
    then show "induced \<phi> C \<in> carrier \<B>"
      using class_rep(2)[OF equiv] hom_carrier[OF hom] by (simp add: induced_def)
  next
    fix f Cs assume f: "(f, length Cs) \<in> \<Sigma>" and Cs: "Cs \<in> lists (carrier (quotient_algebra \<A> r))"
    let ?as = "map class_rep Cs"
    have as: "?as \<in> lists (carrier \<A>)" using Cs class_rep(2)[OF equiv] by auto
    have "induced \<phi> (interp (quotient_algebra \<A> r) f Cs) = \<phi> (interp \<A> f ?as)"
      using eq[OF algebraD[OF assms(1) _ as]] f by (simp add: quotient_algebra_def canon_def)
    also have "\<dots> = interp \<B> f (map (induced \<phi>) Cs)"
      using hom_interp[OF hom _ as] f by (simp add: induced_def[abs_def] comp_def)
    finally show "induced \<phi> (interp (quotient_algebra \<A> r) f Cs) = interp \<B> f (map (induced \<phi>) Cs)" .
  qed
qed

text \<open>Lemma 3.2.5(2): a homomorphic image of \<open>\<A>\<close> is isomorphic to the quotient of \<open>\<A>\<close> by
  the kernel.\<close>

lemma hom_image_iso_quotient:
  assumes "algebra \<A>" and hom: "hom \<A> \<B> \<phi>" and onto: "\<phi> ` carrier \<A> = carrier \<B>"
  shows "iso (quotient_algebra \<A> (kernel \<A> \<phi>)) \<B> (induced \<phi>)"
proof -
  let ?r = "kernel \<A> \<phi>"
  have cong: "congruence \<A> ?r" using assms(1) hom by (rule congruence_kernel)
  then have equiv: "equiv (carrier \<A>) ?r" by (rule congruence_equiv)
  have h: "hom (quotient_algebra \<A> ?r) \<B> (induced \<phi>)"
    and eq: "\<And>a. a \<in> carrier \<A> \<Longrightarrow> \<phi> a = induced \<phi> (canon ?r a)"
    using induced_hom[OF assms(1) hom cong] by auto
  have "inj_on (induced \<phi>) (carrier \<A> // ?r)"
  proof (rule inj_onI)
    fix C D assume C: "C \<in> carrier \<A> // ?r" and D: "D \<in> carrier \<A> // ?r"
      and "induced \<phi> C = induced \<phi> D"
    then have "(class_rep C, class_rep D) \<in> ?r"
      using class_rep(2)[OF equiv] by (auto simp: induced_def kernel_def)
    then show "C = D"
      using class_rep(3)[OF equiv C] class_rep(3)[OF equiv D] class_rep(2)[OF equiv] C D
        canon_eq_iff[OF equiv] by metis
  qed
  moreover have "induced \<phi> ` (carrier \<A> // ?r) = carrier \<B>"
  proof -
    have "carrier \<A> // ?r = canon ?r ` carrier \<A>"
      using quotient_algebra(3)[OF assms(1) cong] by simp
    then have "induced \<phi> ` (carrier \<A> // ?r) = (\<lambda>a. induced \<phi> (canon ?r a)) ` carrier \<A>"
      by (simp add: image_image)
    also have "\<dots> = \<phi> ` carrier \<A>"
      by (rule image_cong) (simp_all add: eq)
    finally show ?thesis using onto by simp
  qed
  ultimately show ?thesis using h by (simp add: iso_def bij_betw_def)
qed

corollary hom_image_isomorphic_quotient:
  assumes "algebra \<A>" and "hom \<A> \<B> \<phi>" and "\<phi> ` carrier \<A> = carrier \<B>"
  shows "\<B> \<cong> quotient_algebra \<A> (kernel \<A> \<phi>)"
proof -
  have "algebra (quotient_algebra \<A> (kernel \<A> \<phi>))"
    using assms(1,2) by (intro quotient_algebra congruence_kernel)
  with hom_image_iso_quotient[OF assms] show ?thesis
    unfolding isomorphic_def using iso_inv by blast
qed

subsection \<open>Direct products\<close>

text \<open>Definition 3.2.6. The carrier of \<open>\<Prod>\<^sub>i\<^sub>\<in>\<^sub>I \<A>\<^sub>i\<close> is the set of (extensional) functions
  \<open>p\<close> on \<open>I\<close> with \<open>p i \<in> A\<^sub>i\<close>, and the operations work component-wise.\<close>

definition product :: "'i set \<Rightarrow> ('i \<Rightarrow> ('f, 'a) algebra) \<Rightarrow> ('f, 'i \<Rightarrow> 'a) algebra" where
  "product I \<A>s =
    Algebra (\<Pi>\<^sub>E i\<in>I. carrier (\<A>s i)) (\<lambda>f ps. \<lambda>i\<in>I. interp (\<A>s i) f (map (\<lambda>p. p i) ps))"

lemma carrier_product [simp]: "carrier (product I \<A>s) = (\<Pi>\<^sub>E i\<in>I. carrier (\<A>s i))"
  by (simp add: product_def)

lemma interp_product:
  "i \<in> I \<Longrightarrow> interp (product I \<A>s) f ps i = interp (\<A>s i) f (map (\<lambda>p. p i) ps)"
  by (simp add: product_def)

lemma algebra_product:
  assumes "\<And>i. i \<in> I \<Longrightarrow> algebra (\<A>s i)"
  shows "algebra (product I \<A>s)"
proof
  fix f ps assume f: "(f, length ps) \<in> \<Sigma>" and ps: "ps \<in> lists (carrier (product I \<A>s))"
  have "interp (\<A>s i) f (map (\<lambda>p. p i) ps) \<in> carrier (\<A>s i)" if "i \<in> I" for i
  proof (rule algebraD[OF assms[OF that]])
    show "(f, length (map (\<lambda>p. p i) ps)) \<in> \<Sigma>" using f by simp
    show "map (\<lambda>p. p i) ps \<in> lists (carrier (\<A>s i))"
      using ps that by (auto simp: PiE_iff)
  qed
  then show "interp (product I \<A>s) f ps \<in> carrier (product I \<A>s)"
    by (simp add: product_def)
qed

text \<open>The projections \<open>\<pi>\<^sub>i\<close> are homomorphisms.\<close>

lemma hom_proj: "i \<in> I \<Longrightarrow> hom (product I \<A>s) (\<A>s i) (\<lambda>p. p i)"
  by (rule homI) (auto simp: interp_product)


section \<open>Free algebras\<close>

text \<open>Baader \& Nipkow, Section 3.3.\<close>

text \<open>Lemma 3.3.1. The book proves it by induction on the stages \<open>A\<^sub>0 \<subseteq> A\<^sub>1 \<subseteq> \<dots>\<close> of the
  generated subalgebra; induction on \<open>generate\<close> is the same argument.\<close>

lemma generated_hom_eq:
  assumes gen: "generated_by \<A> X" and \<phi>: "hom \<A> \<B> \<phi>" and \<psi>: "hom \<A> \<B> \<psi>"
    and eq: "\<And>x. x \<in> X \<Longrightarrow> \<phi> x = \<psi> x" and a: "a \<in> carrier \<A>"
  shows "\<phi> a = \<psi> a"
proof -
  from gen a have "a \<in> generate \<A> X" by (simp add: generated_by_def)
  then show ?thesis
  proof induct
    case (base x)
    then show ?case by (rule eq)
  next
    case (step f as)
    then have as: "as \<in> lists (carrier \<A>)" using gen by (auto simp: generated_by_def)
    then have "map \<phi> as = map \<psi> as" using step(3) by simp
    then show ?case using hom_interp[OF \<phi> step(1) as] hom_interp[OF \<psi> step(1) as] by metis
  qed
qed

text \<open>A homomorphic image of an algebra generated by \<open>X\<close> is generated by the image of \<open>X\<close>.\<close>

lemma generated_by_hom_image:
  assumes "algebra \<B>" and gen: "generated_by \<A> X" and hom: "hom \<A> \<B> \<phi>"
    and onto: "\<phi> ` carrier \<A> = carrier \<B>"
  shows "generated_by \<B> (\<phi> ` X)"
proof -
  have X: "X \<subseteq> carrier \<A>" using gen unfolding generated_by_def by blast
  then have X': "\<phi> ` X \<subseteq> carrier \<B>" using onto by blast
  have "\<phi> a \<in> generate \<B> (\<phi> ` X)" if "a \<in> generate \<A> X" for a
    using that
  proof induct
    case (base x)
    then show ?case by (auto intro: generate.base)
  next
    case (step f as)
    then have as: "as \<in> lists (carrier \<A>)" using gen by (auto simp: generated_by_def)
    have "interp \<B> f (map \<phi> as) \<in> generate \<B> (\<phi> ` X)"
      using step(1,3) by (intro generate.step) auto
    then show ?case using hom_interp[OF hom step(1) as] by simp
  qed
  moreover have "carrier \<B> = \<phi> ` generate \<A> X"
    using gen onto by (simp add: generated_by_def)
  ultimately have "carrier \<B> \<subseteq> generate \<B> (\<phi> ` X)" by auto
  with generate_subset_carrier[OF assms(1) X'] X' show ?thesis
    by (auto simp: generated_by_def)
qed

text \<open>Definition 3.3.2. The extension \<open>\<phi>\<close> of \<open>\<phi>\<close> is unique by Lemma 3.3.1.\<close>

definition free :: "('f, 'a) algebra set \<Rightarrow> ('f, 'a) algebra \<Rightarrow> 'a set \<Rightarrow> bool" where
  "free \<K> \<A> X \<longleftrightarrow> generated_by \<A> X \<and> \<A> \<in> \<K> \<and>
    (\<forall>\<B> \<in> \<K>. \<forall>\<phi> \<in> X \<rightarrow> carrier \<B>. \<exists>\<psi>. hom \<A> \<B> \<psi> \<and> (\<forall>x \<in> X. \<psi> x = \<phi> x))"

abbreviation initial :: "('f, 'a) algebra set \<Rightarrow> ('f, 'a) algebra \<Rightarrow> bool" where
  "initial \<K> \<A> \<equiv> free \<K> \<A> {}"

lemma freeI [intro?]:
  assumes "generated_by \<A> X" and "\<A> \<in> \<K>"
    and "\<And>\<B> \<phi>. \<B> \<in> \<K> \<Longrightarrow> \<phi> \<in> X \<rightarrow> carrier \<B> \<Longrightarrow> \<exists>\<psi>. hom \<A> \<B> \<psi> \<and> (\<forall>x \<in> X. \<psi> x = \<phi> x)"
  shows "free \<K> \<A> X"
  using assms unfolding free_def by blast

lemma freeE:
  assumes "free \<K> \<A> X" and "\<B> \<in> \<K>" and "\<phi> \<in> X \<rightarrow> carrier \<B>"
  obtains \<psi> where "hom \<A> \<B> \<psi>" and "\<And>x. x \<in> X \<Longrightarrow> \<psi> x = \<phi> x"
  using assms unfolding free_def by blast

text \<open>Theorem 3.3.3: free algebras with generating sets of the same cardinality are
  isomorphic.\<close>

theorem free_isomorphic:
  assumes A: "free \<K> \<A> X" and B: "free \<K> \<B> Y" and g: "bij_betw g X Y"
  shows "\<A> \<cong> \<B>"
proof -
  let ?g' = "the_inv_into X g"
  have g': "bij_betw ?g' Y X" using g by (rule bij_betw_the_inv_into)
  have genA: "generated_by \<A> X" and genB: "generated_by \<B> Y"
    using A B by (auto simp: free_def)
  have inA: "\<A> \<in> \<K>" and inB: "\<B> \<in> \<K>" using A B by (auto simp: free_def)
  have "g \<in> X \<rightarrow> carrier \<B>" using g genB by (auto simp: bij_betw_def generated_by_def)
  from freeE[OF A inB this] obtain \<phi>
    where \<phi>: "hom \<A> \<B> \<phi>" and \<phi>X: "\<And>x. x \<in> X \<Longrightarrow> \<phi> x = g x"
    by blast
  have "?g' \<in> Y \<rightarrow> carrier \<A>" using g' genA by (auto simp: bij_betw_def generated_by_def)
  from freeE[OF B inA this] obtain \<theta>
    where \<theta>: "hom \<B> \<A> \<theta>" and \<theta>Y: "\<And>y. y \<in> Y \<Longrightarrow> \<theta> y = ?g' y"
    by blast
  have \<theta>\<phi>: "(\<theta> \<circ> \<phi>) a = id a" if "a \<in> carrier \<A>" for a
  proof (rule generated_hom_eq[OF genA hom_comp[OF \<phi> \<theta>] hom_id _ that])
    fix x assume "x \<in> X"
    then show "(\<theta> \<circ> \<phi>) x = id x"
      using g \<phi>X \<theta>Y by (auto simp: bij_betw_def the_inv_into_f_f)
  qed
  have \<phi>\<theta>: "(\<phi> \<circ> \<theta>) b = id b" if "b \<in> carrier \<B>" for b
  proof (rule generated_hom_eq[OF genB hom_comp[OF \<theta> \<phi>] hom_id _ that])
    fix y assume "y \<in> Y"
    then show "(\<phi> \<circ> \<theta>) y = id y"
      using g g' \<phi>X \<theta>Y by (auto simp: bij_betw_def the_inv_into_f_f)
  qed
  have "bij_betw \<phi> (carrier \<A>) (carrier \<B>)"
    by (rule bij_betw_byWitness[where f' = \<theta>])
      (use \<theta>\<phi> \<phi>\<theta> hom_carrier[OF \<phi>] hom_carrier[OF \<theta>] in auto)
  with \<phi> show ?thesis unfolding isomorphic_def iso_def by blast
qed

corollary initial_isomorphic: "initial \<K> \<A> \<Longrightarrow> initial \<K> \<B> \<Longrightarrow> \<A> \<cong> \<B>"
  by (rule free_isomorphic[where g = id]) auto


section \<open>Term algebras\<close>

text \<open>Baader \& Nipkow, Section 3.4.

  Definition 3.4.1: the term algebra \<open>\<T>(\<Sigma>, X)\<close> has carrier \<open>T(\<Sigma>, X)\<close> and interprets each
  \<open>f\<close> by itself. As in the book, we identify \<open>x \<in> X\<close> with the term \<open>Var x\<close>.\<close>

definition term_algebra :: "'v set \<Rightarrow> ('f, ('f, 'v) term) algebra" where
  "term_algebra X = Algebra (terms \<Sigma> X) Fun"

lemma carrier_term_algebra [simp]: "carrier (term_algebra X) = terms \<Sigma> X"
  and interp_term_algebra [simp]: "interp (term_algebra X) = Fun"
  by (simp_all add: term_algebra_def)

lemma algebra_term_algebra: "algebra (term_algebra X)"
  by (rule algebraI) (auto intro: terms.fun)

lemma Var_in_terms: "x \<in> X \<Longrightarrow> Var x \<in> terms \<Sigma> X"
  by (rule terms.var)

lemma generated_by_term_algebra: "generated_by (term_algebra X) (Var ` X)"
proof -
  have "t \<in> generate (term_algebra X) (Var ` X)" if "t \<in> terms \<Sigma> X" for t
    using that
  proof induct
    case (var x)
    then show ?case by (auto intro: generate.base)
  next
    case ("fun" f ts)
    then show ?case using generate.step[of f ts "term_algebra X" "Var ` X"] by simp
  qed
  moreover have "generate (term_algebra X) (Var ` X) \<subseteq> terms \<Sigma> X"
    using generate_subset_carrier[OF algebra_term_algebra, of "Var ` X" X]
    by (auto intro: terms.var)
  ultimately show ?thesis by (auto simp: generated_by_def intro: terms.var)
qed

text \<open>The extension \<open>\<phi>\<close> of a mapping \<open>\<phi> : X \<rightarrow> B\<close> to terms evaluates a term in \<open>\<B>\<close>.\<close>

fun eval :: "('f, 'a) algebra \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> ('f, 'v) term \<Rightarrow> 'a" where
  "eval \<B> \<alpha> (Var x) = \<alpha> x"
| "eval \<B> \<alpha> (Fun f ts) = interp \<B> f (map (eval \<B> \<alpha>) ts)"

lemma eval_hom:
  assumes "algebra \<B>" and "\<And>x. x \<in> X \<Longrightarrow> \<alpha> x \<in> carrier \<B>"
  shows "hom (term_algebra X) \<B> (eval \<B> \<alpha>)"
proof
  fix t assume "t \<in> carrier (term_algebra X)"
  then have "t \<in> terms \<Sigma> X" by simp
  then show "eval \<B> \<alpha> t \<in> carrier \<B>"
  proof induct
    case (var x)
    then show ?case using assms(2) by simp
  next
    case ("fun" f ts)
    then show ?case using algebraD[OF assms(1), of f "map (eval \<B> \<alpha>) ts"]
      by (force simp: in_lists_conv_set)
  qed
qed simp

text \<open>Every homomorphism from \<open>\<T>(\<Sigma>, X)\<close> is the evaluation of its restriction to the
  variables (Lemma 3.3.1).\<close>

lemma hom_term_algebra_eval:
  assumes "algebra \<B>" and hom: "hom (term_algebra X) \<B> \<phi>" and t: "t \<in> terms \<Sigma> X"
  shows "\<phi> t = eval \<B> (\<phi> \<circ> Var) t"
proof (rule generated_hom_eq[OF generated_by_term_algebra hom eval_hom[OF assms(1)]])
  show "\<And>x. x \<in> X \<Longrightarrow> (\<phi> \<circ> Var) x \<in> carrier \<B>"
    using hom_carrier[OF hom] by (simp add: terms.var)
qed (use t in auto)

text \<open>Theorem 3.4.2: \<open>\<T>(\<Sigma>, X)\<close> is free in the class of all \<open>\<Sigma>\<close>-algebras with generating set
  \<open>X\<close>. The class is that of all algebras over the carrier type of \<open>\<T>(\<Sigma>, X)\<close>;
  \<open>eval_hom\<close> shows the extension property for algebras over any type.\<close>

theorem term_algebra_free:
  fixes X :: "'v set"
  shows "free {\<A>. algebra \<A>} (term_algebra X) (Var ` X)"
proof (rule freeI)
  show "\<exists>\<psi>. hom (term_algebra X) \<B> \<psi> \<and> (\<forall>x \<in> Var ` X. \<psi> x = \<phi> x)"
    if "\<B> \<in> {\<A>. algebra \<A>}" and "\<phi> \<in> Var ` X \<rightarrow> carrier \<B>"
    for \<B> :: "('f, ('f, 'v) term) algebra" and \<phi>
  proof -
    have "hom (term_algebra X) \<B> (eval \<B> (\<phi> \<circ> Var))" using that by (intro eval_hom) auto
    then show ?thesis by auto
  qed
qed (auto simp: generated_by_term_algebra algebra_term_algebra)

text \<open>Substitutions as endomorphisms. The application of a substitution is its extension
  to the term algebra, and every endomorphism of \<open>\<T>(\<Sigma>, X)\<close> is (on \<open>T(\<Sigma>, X)\<close>) the
  application of a substitution that maps \<open>X\<close> into \<open>T(\<Sigma>, X)\<close>.\<close>

lemma subst_apply_eq_eval: "\<sigma> \<cdot> t = eval (term_algebra X) \<sigma> t"
  by (induct t) auto

lemma subst_endomorphism:
  assumes "\<And>x. x \<in> X \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> Y"
  shows "hom (term_algebra X) (term_algebra Y) (subst_apply \<sigma>)"
proof -
  have "subst_apply \<sigma> = eval (term_algebra Y) \<sigma>"
    by (rule ext) (rule subst_apply_eq_eval)
  moreover have "hom (term_algebra X) (term_algebra Y) (eval (term_algebra Y) \<sigma>)"
    by (rule eval_hom[OF algebra_term_algebra]) (simp add: assms)
  ultimately show ?thesis by simp
qed

lemma subst_apply_terms:
  assumes "t \<in> terms \<Sigma> X" and "\<And>x. x \<in> X \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> Y"
  shows "\<sigma> \<cdot> t \<in> terms \<Sigma> Y"
  using hom_carrier[OF subst_endomorphism[OF assms(2)]] assms(1) by simp

lemma endomorphism_subst:
  assumes "hom (term_algebra X) (term_algebra Y) \<phi>" and "t \<in> terms \<Sigma> X"
  shows "\<phi> t = (\<phi> \<circ> Var) \<cdot> t"
  using hom_term_algebra_eval[OF algebra_term_algebra assms]
  by (simp add: subst_apply_eq_eval[symmetric])

lemma terms_mono:
  assumes "X \<subseteq> Y"
  shows "terms \<Sigma> X \<subseteq> terms \<Sigma> Y"
proof
  fix t assume "t \<in> terms \<Sigma> X"
  then show "t \<in> terms \<Sigma> Y" by induct (use assms in \<open>auto intro: terms.intros\<close>)
qed

lemma eval_cong:
  "t \<in> terms \<Sigma> X \<Longrightarrow> (\<And>x. x \<in> X \<Longrightarrow> \<alpha> x = \<beta> x) \<Longrightarrow> eval \<A> \<alpha> t = eval \<A> \<beta> t"
  by (induct t rule: terms.induct) (auto cong: map_cong)

end


section \<open>Equational classes\<close>

text \<open>Baader \& Nipkow, Section 3.5. Identities are pairs of terms in \<open>T(\<Sigma>, V)\<close> for a
  countably infinite set \<open>V\<close> of variables.\<close>

locale equational_classes = universal_algebra \<Sigma> for \<Sigma> :: "'f signature" +
  fixes V :: "'v set"
  assumes infinite_V: "infinite V" and countable_V: "countable V"
begin

abbreviation TV :: "('f, ('f, 'v) term) algebra" (\<open>\<T>\<close>) where
  "\<T> \<equiv> term_algebra V"

text \<open>Definition 3.5.1.\<close>

definition holds :: "('f, 'a) algebra \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term \<Rightarrow> bool"
  (\<open>_ \<Turnstile> _ \<approx> _\<close> [51, 51, 51] 50) where
  "\<A> \<Turnstile> s \<approx> t \<longleftrightarrow> (\<forall>\<phi>. hom \<T> \<A> \<phi> \<longrightarrow> \<phi> s = \<phi> t)"

text \<open>Equivalently, \<open>s\<close> and \<open>t\<close> have the same value under every assignment of elements
  of \<open>\<A>\<close> to the variables.\<close>

lemma holds_iff_eval:
  assumes "algebra \<A>" and "s \<in> terms \<Sigma> V" and "t \<in> terms \<Sigma> V"
  shows "\<A> \<Turnstile> s \<approx> t \<longleftrightarrow> (\<forall>\<alpha>. (\<forall>x \<in> V. \<alpha> x \<in> carrier \<A>) \<longrightarrow> eval \<A> \<alpha> s = eval \<A> \<alpha> t)"
proof
  assume st: "\<A> \<Turnstile> s \<approx> t"
  show "\<forall>\<alpha>. (\<forall>x \<in> V. \<alpha> x \<in> carrier \<A>) \<longrightarrow> eval \<A> \<alpha> s = eval \<A> \<alpha> t"
  proof (intro allI impI)
    fix \<alpha> assume "\<forall>x \<in> V. \<alpha> x \<in> carrier \<A>"
    then have "hom \<T> \<A> (eval \<A> \<alpha>)" by (intro eval_hom[OF assms(1)]) auto
    with st show "eval \<A> \<alpha> s = eval \<A> \<alpha> t" unfolding holds_def by blast
  qed
next
  assume eval: "\<forall>\<alpha>. (\<forall>x \<in> V. \<alpha> x \<in> carrier \<A>) \<longrightarrow> eval \<A> \<alpha> s = eval \<A> \<alpha> t"
  show "\<A> \<Turnstile> s \<approx> t" unfolding holds_def
  proof (intro allI impI)
    fix \<phi> assume hom: "hom \<T> \<A> \<phi>"
    then have "\<forall>x \<in> V. (\<phi> \<circ> Var) x \<in> carrier \<A>"
      using hom_carrier[OF hom] by (simp add: terms.var)
    with eval have "eval \<A> (\<phi> \<circ> Var) s = eval \<A> (\<phi> \<circ> Var) t" by blast
    then show "\<phi> s = \<phi> t"
      using hom_term_algebra_eval[OF assms(1) hom] assms(2,3) by simp
  qed
qed

lemma holds_refl: "\<A> \<Turnstile> t \<approx> t"
  and holds_sym: "\<A> \<Turnstile> s \<approx> t \<Longrightarrow> \<A> \<Turnstile> t \<approx> s"
  and holds_trans: "\<A> \<Turnstile> s \<approx> t \<Longrightarrow> \<A> \<Turnstile> t \<approx> u \<Longrightarrow> \<A> \<Turnstile> s \<approx> u"
  unfolding holds_def by auto

lemma holds_Fun:
  assumes "(f, length ss) \<in> \<Sigma>" and "ss \<in> lists (terms \<Sigma> V)" and "ts \<in> lists (terms \<Sigma> V)"
    and "list_all2 (holds \<A>) ss ts"
  shows "\<A> \<Turnstile> Fun f ss \<approx> Fun f ts"
  unfolding holds_def
proof (intro allI impI)
  fix \<phi> assume hom: "hom \<T> \<A> \<phi>"
  have "map \<phi> ss = map \<phi> ts"
    using assms(4) hom unfolding holds_def by (induct rule: list_all2_induct) auto
  moreover have "(f, length ts) \<in> \<Sigma>" using assms(1,4) by (simp add: list_all2_lengthD)
  ultimately show "\<phi> (Fun f ss) = \<phi> (Fun f ts)"
    using hom_interp[OF hom, of f ss] hom_interp[OF hom, of f ts] assms(1-3) by simp
qed

text \<open>Identities that hold in \<open>\<A>\<close> are closed under endomorphisms of \<open>\<T>(\<Sigma>, V)\<close>.\<close>

lemma holds_endomorphism:
  assumes "hom \<T> \<T> \<psi>" and "\<A> \<Turnstile> s \<approx> t"
  shows "\<A> \<Turnstile> \<psi> s \<approx> \<psi> t"
  using assms hom_comp[OF assms(1)] unfolding holds_def by (metis comp_apply)

text \<open>Definition 3.5.2.\<close>

definition model :: "('f, 'a) algebra \<Rightarrow> ('f, 'v) identity set \<Rightarrow> bool" where
  "model \<A> E \<longleftrightarrow> (\<forall>(s, t) \<in> E. \<A> \<Turnstile> s \<approx> t)"

definition variety :: "('f, 'v) identity set \<Rightarrow> ('f, 'a) algebra set" (\<open>\<V>\<close>) where
  "\<V> E = {\<A>. algebra \<A> \<and> model \<A> E}"

lemma varietyD:
  "\<A> \<in> \<V> E \<Longrightarrow> algebra \<A>" "\<A> \<in> \<V> E \<Longrightarrow> (s, t) \<in> E \<Longrightarrow> \<A> \<Turnstile> s \<approx> t"
  unfolding variety_def model_def by auto

lemma varietyI: "algebra \<A> \<Longrightarrow> (\<And>s t. (s, t) \<in> E \<Longrightarrow> \<A> \<Turnstile> s \<approx> t) \<Longrightarrow> \<A> \<in> \<V> E"
  unfolding variety_def model_def by auto

text \<open>Definition 3.5.3. \<open>E \<Turnstile> s \<approx> t\<close> means that \<open>s \<approx> t\<close> holds in all models of \<open>E\<close>. We
  quantify over the models whose carrier consists of sets of terms. These include the
  quotient algebras \<open>\<T>(\<Sigma>, V)/\<^sub>\<equiv>\<close>, which is all the proofs below need. Birkhoff's Theorem
  then shows that \<open>s \<approx> t\<close> holds in the models of \<open>E\<close> over any type
  (\<open>eq_theory_holds\<close>), so the restriction does not change the relation.\<close>

definition eq_theory :: "('f, 'v) identity set \<Rightarrow> ('f, 'v) term rel" where
  "eq_theory E = {(s, t). s \<in> terms \<Sigma> V \<and> t \<in> terms \<Sigma> V \<and>
    (\<forall>\<A> :: ('f, ('f, 'v) term set) algebra. \<A> \<in> \<V> E \<longrightarrow> \<A> \<Turnstile> s \<approx> t)}"

definition trivial :: "('f, 'v) identity set \<Rightarrow> bool" where
  "trivial E \<longleftrightarrow> eq_theory E = terms \<Sigma> V \<times> terms \<Sigma> V"

lemma eq_theory_terms: "(s, t) \<in> eq_theory E \<Longrightarrow> s \<in> terms \<Sigma> V \<and> t \<in> terms \<Sigma> V"
  unfolding eq_theory_def by blast

lemma subset_eq_theory: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V \<Longrightarrow> E \<subseteq> eq_theory E"
  unfolding eq_theory_def by (auto dest: varietyD(2))

text \<open>A relation on \<open>T(\<Sigma>, V)\<close> is fully invariant if it is closed under endomorphisms
  of \<open>\<T>(\<Sigma>, V)\<close>, i.e.\ under substitutions mapping \<open>V\<close> into \<open>T(\<Sigma>, V)\<close>.\<close>

definition fully_invariant :: "('f, 'v) term rel \<Rightarrow> bool" where
  "fully_invariant r \<longleftrightarrow> (\<forall>\<phi> s t. hom \<T> \<T> \<phi> \<longrightarrow> (s, t) \<in> r \<longrightarrow> (\<phi> s, \<phi> t) \<in> r)"

lemma fully_invariant_subst:
  assumes "fully_invariant r" and "(s, t) \<in> r" and "\<And>x. x \<in> V \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> V"
  shows "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> r"
proof -
  have "hom \<T> \<T> (subst_apply \<sigma>)" by (rule subst_endomorphism) (rule assms(3))
  with assms(1,2) show ?thesis unfolding fully_invariant_def by blast
qed

lemma fully_invariantI:
  assumes "r \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
    and "\<And>\<sigma> s t. (\<And>x. x \<in> V \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> V) \<Longrightarrow> (s, t) \<in> r \<Longrightarrow> (\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> r"
  shows "fully_invariant r"
  unfolding fully_invariant_def
proof (intro allI impI)
  fix \<phi> s t assume hom: "hom \<T> \<T> \<phi>" and st: "(s, t) \<in> r"
  then have "s \<in> terms \<Sigma> V" "t \<in> terms \<Sigma> V" using assms(1) by auto
  then have "\<phi> s = (\<phi> \<circ> Var) \<cdot> s" "\<phi> t = (\<phi> \<circ> Var) \<cdot> t"
    using endomorphism_subst[OF hom] by auto
  moreover have "(\<phi> \<circ> Var) x \<in> terms \<Sigma> V" if "x \<in> V" for x
    using hom_carrier[OF hom] that by (simp add: terms.var)
  ultimately show "(\<phi> s, \<phi> t) \<in> r" using assms(2) st by metis
qed

text \<open>As the book remarks, \<open>\<approx>\<^sub>E\<close> is a congruence on \<open>\<T>(\<Sigma>, V)\<close>.\<close>

lemma congruence_eq_theory: "congruence \<T> (eq_theory E)"
proof
  show "equiv (carrier \<T>) (eq_theory E)"
    unfolding eq_theory_def
    by (auto simp: equiv_def refl_on_def sym_def trans_def intro: holds_refl holds_sym holds_trans)
next
  fix f ss ts assume f: "(f, length ss) \<in> \<Sigma>" and st: "list_all2 (\<lambda>s t. (s, t) \<in> eq_theory E) ss ts"
  have ss: "ss \<in> lists (terms \<Sigma> V)" and ts: "ts \<in> lists (terms \<Sigma> V)"
    using st by (induct rule: list_all2_induct) (auto dest: eq_theory_terms)
  have f': "(f, length ts) \<in> \<Sigma>" using f st by (simp add: list_all2_lengthD)
  have "Fun f ss \<in> terms \<Sigma> V" "Fun f ts \<in> terms \<Sigma> V"
    using f f' ss ts by (auto intro: terms.fun)
  moreover have "\<A> \<Turnstile> Fun f ss \<approx> Fun f ts" if "\<A> \<in> \<V> E" for \<A> :: "('f, ('f, 'v) term set) algebra"
    using st by (intro holds_Fun[OF f ss ts]) (auto simp: eq_theory_def that elim: list_all2_mono)
  ultimately show "(interp \<T> f ss, interp \<T> f ts) \<in> eq_theory E"
    by (simp add: eq_theory_def)
qed

text \<open>Lemma 3.5.4(1).\<close>

lemma fully_invariant_eq_theory: "fully_invariant (eq_theory E)"
  unfolding fully_invariant_def
proof (intro allI impI)
  fix \<phi> s t assume hom: "hom \<T> \<T> \<phi>" and st: "(s, t) \<in> eq_theory E"
  then have "\<phi> s \<in> terms \<Sigma> V" "\<phi> t \<in> terms \<Sigma> V"
    using hom_carrier[OF hom] by (auto dest: eq_theory_terms)
  moreover have "\<A> \<Turnstile> \<phi> s \<approx> \<phi> t" if "\<A> \<in> \<V> E" for \<A> :: "('f, ('f, 'v) term set) algebra"
    using st that holds_endomorphism[OF hom] by (auto simp: eq_theory_def)
  ultimately show "(\<phi> s, \<phi> t) \<in> eq_theory E" by (simp add: eq_theory_def)
qed

text \<open>Lemma 3.5.4(2), for the quotient of \<open>\<T>(\<Sigma>, X)\<close> (\<open>X \<subseteq> V\<close>) by any congruence: every
  homomorphism \<open>\<phi> : \<T>(\<Sigma>, V) \<rightarrow> \<T>(\<Sigma>, X)/\<^sub>\<equiv>\<close> factors as \<open>\<pi>\<^sub>\<equiv> \<circ> \<sigma>\<close> for a substitution
  \<open>\<sigma>\<close> mapping \<open>V\<close> into \<open>T(\<Sigma>, X)\<close>. For \<open>X = V\<close> and \<open>\<equiv> = \<approx>\<^sub>E\<close>, \<open>\<sigma>\<close> is the endomorphism
  \<open>\<psi>\<close> of the book.\<close>

lemma hom_quotient_factor:
  assumes "X \<subseteq> V" and cong: "congruence (term_algebra X) r"
    and hom: "hom \<T> (quotient_algebra (term_algebra X) r) \<phi>"
  obtains \<sigma> where "\<And>x. x \<in> V \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> X"
    and "\<And>t. t \<in> terms \<Sigma> V \<Longrightarrow> \<phi> t = canon r (\<sigma> \<cdot> t)"
proof
  have equiv: "equiv (terms \<Sigma> X) r" using congruence_equiv[OF cong] by simp
  let ?\<sigma> = "\<lambda>x. class_rep (\<phi> (Var x))"
  have \<phi>x: "\<phi> (Var x) \<in> terms \<Sigma> X // r" if "x \<in> V" for x
    using hom_carrier[OF hom] that by (simp add: terms.var)
  then show \<sigma>: "?\<sigma> x \<in> terms \<Sigma> X" if "x \<in> V" for x
    using class_rep(2)[OF equiv] that by blast
  have h: "hom \<T> (quotient_algebra (term_algebra X) r) (canon r \<circ> subst_apply ?\<sigma>)"
    by (rule hom_comp[OF subst_endomorphism quotient_algebra(2)])
      (use \<sigma> cong algebra_term_algebra in auto)
  have eqV: "\<phi> (Var x) = (canon r \<circ> subst_apply ?\<sigma>) (Var x)" if "x \<in> V" for x
    using class_rep(3)[OF equiv \<phi>x[OF that]] by simp
  show "\<phi> t = canon r (?\<sigma> \<cdot> t)" if "t \<in> terms \<Sigma> V" for t
  proof -
    have "\<phi> t = (canon r \<circ> subst_apply ?\<sigma>) t"
      by (rule generated_hom_eq[OF generated_by_term_algebra hom h]) (use eqV that in auto)
    then show ?thesis by simp
  qed
qed

lemma two_vars:
  obtains x y where "x \<in> V" and "y \<in> V" and "x \<noteq> y"
proof -
  obtain x where x: "x \<in> V" using infinite_V infinite_imp_nonempty by blast
  have "infinite (V - {x})" using infinite_V by simp
  then obtain y where "y \<in> V - {x}" using infinite_imp_nonempty by blast
  with x that show ?thesis by blast
qed

text \<open>Lemma 3.5.5(1).\<close>

lemma trivial_iff_vars:
  "trivial E \<longleftrightarrow> (\<exists>x \<in> V. \<exists>y \<in> V. x \<noteq> y \<and> (Var x, Var y) \<in> eq_theory E)"
proof
  assume "trivial E"
  moreover obtain x y where "x \<in> V" "y \<in> V" "x \<noteq> y" by (rule two_vars)
  ultimately show "\<exists>x \<in> V. \<exists>y \<in> V. x \<noteq> y \<and> (Var x, Var y) \<in> eq_theory E"
    by (auto simp: trivial_def intro: terms.var)
next
  assume "\<exists>x \<in> V. \<exists>y \<in> V. x \<noteq> y \<and> (Var x, Var y) \<in> eq_theory E"
  then obtain x y where x: "x \<in> V" and y: "y \<in> V" and xy: "x \<noteq> y"
    and eq: "(Var x, Var y) \<in> eq_theory E" by blast
  have "(s, t) \<in> eq_theory E" if s: "s \<in> terms \<Sigma> V" and t: "t \<in> terms \<Sigma> V" for s t
  proof -
    let ?\<sigma> = "\<lambda>z. if z = x then s else if z = y then t else Var z"
    have "(?\<sigma> \<cdot> Var x, ?\<sigma> \<cdot> Var y) \<in> eq_theory E"
      by (rule fully_invariant_subst[OF fully_invariant_eq_theory eq]) (use s t in \<open>auto intro: terms.var\<close>)
    then show ?thesis using xy by simp
  qed
  then show "trivial E" unfolding trivial_def by (auto dest: eq_theory_terms)
qed

text \<open>A quotient of \<open>\<T>(\<Sigma>, X)\<close> is a model of \<open>E\<close> if the congruence contains all instances
  \<open>\<sigma>(s) \<equiv> \<sigma>(t)\<close>, \<open>s \<approx> t \<in> E\<close>, by substitutions mapping \<open>V\<close> into \<open>T(\<Sigma>, X)\<close>. This is the
  argument of the second paragraph of the proof of Theorem 3.5.6, which the book reuses in
  the proof of Lemma 3.5.13.\<close>

lemma quotient_term_algebra_variety:
  assumes "X \<subseteq> V" and cong: "congruence (term_algebra X) r"
    and E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
    and inst: "\<And>s t \<sigma>. (s, t) \<in> E \<Longrightarrow> (\<And>x. x \<in> V \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> X) \<Longrightarrow> (\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> r"
  shows "quotient_algebra (term_algebra X) r \<in> \<V> E"
proof (rule varietyI)
  show "algebra (quotient_algebra (term_algebra X) r)"
    using algebra_term_algebra cong by (rule quotient_algebra(1))
  fix s t assume st: "(s, t) \<in> E"
  show "quotient_algebra (term_algebra X) r \<Turnstile> s \<approx> t" unfolding holds_def
  proof (intro allI impI)
    fix \<phi> assume hom: "hom \<T> (quotient_algebra (term_algebra X) r) \<phi>"
    obtain \<sigma> where \<sigma>: "\<And>x. x \<in> V \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> X"
      and \<phi>: "\<And>t. t \<in> terms \<Sigma> V \<Longrightarrow> \<phi> t = canon r (\<sigma> \<cdot> t)"
      using hom_quotient_factor[OF assms(1) cong hom] by blast
    have "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> r" using inst[OF st \<sigma>] .
    then have "canon r (\<sigma> \<cdot> s) = canon r (\<sigma> \<cdot> t)"
      using equiv_class_eq[OF congruence_equiv[OF cong]] by (simp add: canon_def)
    then show "\<phi> s = \<phi> t" using \<phi> st E by auto
  qed
qed

subsection \<open>Free algebras in varieties\<close>

text \<open>For \<open>X \<subseteq> V\<close>, the restriction of \<open>\<approx>\<^sub>E\<close> to \<open>T(\<Sigma>, X)\<close> (also written \<open>\<approx>\<^sub>E\<close> in the book),
  the quotient \<open>\<T>(\<Sigma>, X)/\<^sub>\<approx>\<^sub>E\<close>, and its generating set \<open>X/\<^sub>\<approx>\<^sub>E = {[x]\<^sub>\<approx>\<^sub>E | x \<in> X}\<close>.\<close>

definition eq_theory_on :: "'v set \<Rightarrow> ('f, 'v) identity set \<Rightarrow> ('f, 'v) term rel" where
  "eq_theory_on X E = eq_theory E \<inter> terms \<Sigma> X \<times> terms \<Sigma> X"

definition free_quotient :: "'v set \<Rightarrow> ('f, 'v) identity set \<Rightarrow> ('f, ('f, 'v) term set) algebra" where
  "free_quotient X E = quotient_algebra (term_algebra X) (eq_theory_on X E)"

definition free_gens :: "'v set \<Rightarrow> ('f, 'v) identity set \<Rightarrow> ('f, 'v) term set set" where
  "free_gens X E = (\<lambda>x. canon (eq_theory_on X E) (Var x)) ` X"

lemma congruence_eq_theory_on:
  assumes "X \<subseteq> V"
  shows "congruence (term_algebra X) (eq_theory_on X E)"
proof
  have equiv: "equiv (terms \<Sigma> V) (eq_theory E)"
    using congruence_equiv[OF congruence_eq_theory] by simp
  have sub: "terms \<Sigma> X \<subseteq> terms \<Sigma> V" using assms by (rule terms_mono)
  show "equiv (carrier (term_algebra X)) (eq_theory_on X E)"
    unfolding carrier_term_algebra eq_theory_on_def
  proof (rule equivI)
    from equiv have rf: "refl_on (terms \<Sigma> V) (eq_theory E)" and sy: "sym (eq_theory E)"
      and tr: "trans (eq_theory E)" by (auto simp: equiv_def)
    show "refl_on (terms \<Sigma> X) (eq_theory E \<inter> terms \<Sigma> X \<times> terms \<Sigma> X)"
      using rf sub unfolding refl_on_def by blast
    show "sym (eq_theory E \<inter> terms \<Sigma> X \<times> terms \<Sigma> X)"
      using sy unfolding sym_def by blast
    show "trans (eq_theory E \<inter> terms \<Sigma> X \<times> terms \<Sigma> X)"
      using tr unfolding trans_def by blast
  qed auto
next
  fix f ss ts assume f: "(f, length ss) \<in> \<Sigma>"
    and st: "list_all2 (\<lambda>s t. (s, t) \<in> eq_theory_on X E) ss ts"
  have "(interp \<T> f ss, interp \<T> f ts) \<in> eq_theory E"
    by (rule congruenceD[OF congruence_eq_theory f])
      (use st in \<open>auto simp: eq_theory_on_def elim: list_all2_mono\<close>)
  moreover have "ss \<in> lists (terms \<Sigma> X)" "ts \<in> lists (terms \<Sigma> X)"
    using st by (induct rule: list_all2_induct) (auto simp: eq_theory_on_def)
  moreover have "(f, length ts) \<in> \<Sigma>" using f st by (simp add: list_all2_lengthD)
  ultimately show "(interp (term_algebra X) f ss, interp (term_algebra X) f ts) \<in> eq_theory_on X E"
    using f by (auto simp: eq_theory_on_def intro: terms.fun)
qed

lemma algebra_free_quotient: "X \<subseteq> V \<Longrightarrow> algebra (free_quotient X E)"
  unfolding free_quotient_def
  by (rule quotient_algebra(1)[OF algebra_term_algebra congruence_eq_theory_on])

lemma free_quotient_variety:
  assumes "X \<subseteq> V" and E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
  shows "free_quotient X E \<in> \<V> E"
  unfolding free_quotient_def
proof (rule quotient_term_algebra_variety[OF assms(1) congruence_eq_theory_on[OF assms(1)] E])
  fix s t \<sigma> assume st: "(s, t) \<in> E" and \<sigma>: "\<And>x. x \<in> V \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> X"
  have \<sigma>': "\<sigma> x \<in> terms \<Sigma> V" if "x \<in> V" for x using \<sigma>[OF that] terms_mono[OF assms(1)] by blast
  have "(s, t) \<in> eq_theory E" using subset_eq_theory[OF E] st by blast
  from fully_invariant_subst[OF fully_invariant_eq_theory this \<sigma>']
  have "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> eq_theory E" .
  moreover have "\<sigma> \<cdot> s \<in> terms \<Sigma> X" "\<sigma> \<cdot> t \<in> terms \<Sigma> X"
    using st E by (auto intro: subst_apply_terms \<sigma>)
  ultimately show "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> eq_theory_on X E" by (simp add: eq_theory_on_def)
qed

lemma free_quotient_generated:
  assumes "X \<subseteq> V"
  shows "generated_by (free_quotient X E) (free_gens X E)"
proof -
  let ?r = "eq_theory_on X E"
  have cong: "congruence (term_algebra X) ?r" using assms by (rule congruence_eq_theory_on)
  have "generated_by (free_quotient X E) (canon ?r ` Var ` X)"
    unfolding free_quotient_def
    using generated_by_hom_image[OF quotient_algebra(1) generated_by_term_algebra
        quotient_algebra(2) quotient_algebra(3)] algebra_term_algebra cong by blast
  then show ?thesis by (simp add: free_gens_def image_image)
qed

text \<open>The universal property of \<open>\<T>(\<Sigma>, X)/\<^sub>\<approx>\<^sub>E\<close> holds for every algebra (over any type) in
  which all identities of \<open>\<approx>\<^sub>E\<close> hold. This is the third paragraph of the proof of
  Theorem 3.5.6.\<close>

lemma free_quotient_extension:
  assumes "X \<subseteq> V" and alg: "algebra \<A>" and holds: "\<And>s t. (s, t) \<in> eq_theory E \<Longrightarrow> \<A> \<Turnstile> s \<approx> t"
    and \<phi>: "\<phi> \<in> free_gens X E \<rightarrow> carrier \<A>"
  obtains \<psi> where "hom (free_quotient X E) \<A> \<psi>" and "\<And>g. g \<in> free_gens X E \<Longrightarrow> \<psi> g = \<phi> g"
proof -
  let ?r = "eq_theory_on X E"
  let ?\<theta> = "\<lambda>x. \<phi> (canon ?r (Var x))"
  have cong: "congruence (term_algebra X) ?r" using assms(1) by (rule congruence_eq_theory_on)
  have sub: "terms \<Sigma> X \<subseteq> terms \<Sigma> V" using assms(1) by (rule terms_mono)
  have \<theta>: "?\<theta> x \<in> carrier \<A>" if "x \<in> X" for x using \<phi> that by (auto simp: free_gens_def)
  have hom: "hom (term_algebra X) \<A> (eval \<A> ?\<theta>)" using alg \<theta> by (rule eval_hom)
  have "?r \<subseteq> kernel (term_algebra X) (eval \<A> ?\<theta>)"
  proof
    fix p assume "p \<in> ?r"
    then obtain s t where p: "p = (s, t)" and st: "(s, t) \<in> eq_theory E"
      and s: "s \<in> terms \<Sigma> X" and t: "t \<in> terms \<Sigma> X"
      by (auto simp: eq_theory_on_def)
    let ?a = "eval \<A> ?\<theta> s"
    let ?\<theta>' = "\<lambda>x. if x \<in> X then ?\<theta> x else ?a"
    have "?a \<in> carrier \<A>" using hom_carrier[OF hom] s by simp
    then have \<theta>': "\<forall>x \<in> V. ?\<theta>' x \<in> carrier \<A>" using \<theta> by auto
    have sV: "s \<in> terms \<Sigma> V" and tV: "t \<in> terms \<Sigma> V" using s t sub by auto
    have "\<A> \<Turnstile> s \<approx> t" using st by (rule holds)
    note all = iffD1[OF holds_iff_eval[OF alg sV tV] this]
    have "eval \<A> ?\<theta>' s = eval \<A> ?\<theta>' t" by (rule all[rule_format]) (use \<theta>' in blast)
    moreover have "eval \<A> ?\<theta>' s = eval \<A> ?\<theta> s" "eval \<A> ?\<theta>' t = eval \<A> ?\<theta> t"
      using s t by (auto intro: eval_cong)
    ultimately show "p \<in> kernel (term_algebra X) (eval \<A> ?\<theta>)"
      using s t p by (simp add: kernel_def)
  qed
  from induced_hom[OF algebra_term_algebra hom cong this]
  have h: "hom (free_quotient X E) \<A> (induced (eval \<A> ?\<theta>))"
    and eq: "\<And>t. t \<in> terms \<Sigma> X \<Longrightarrow> eval \<A> ?\<theta> t = induced (eval \<A> ?\<theta>) (canon ?r t)"
    by (auto simp: free_quotient_def)
  show ?thesis
  proof (rule that[OF h])
    fix g assume "g \<in> free_gens X E"
    then obtain x where "x \<in> X" and "g = canon ?r (Var x)" by (auto simp: free_gens_def)
    then show "induced (eval \<A> ?\<theta>) g = \<phi> g" using eq[of "Var x"] by (simp add: terms.var)
  qed
qed

text \<open>Theorem 3.5.6 and Corollary 3.5.8: \<open>\<T>(\<Sigma>, X)/\<^sub>\<approx>\<^sub>E\<close> is free in \<open>\<V>(E)\<close> with generating
  set \<open>X/\<^sub>\<approx>\<^sub>E\<close>.\<close>

theorem free_quotient_free:
  assumes "X \<subseteq> V" and E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
  shows "free (\<V> E) (free_quotient X E) (free_gens X E)"
proof
  show "generated_by (free_quotient X E) (free_gens X E)"
    using assms(1) by (rule free_quotient_generated)
  show "free_quotient X E \<in> \<V> E" using assms by (rule free_quotient_variety)
  fix \<B> :: "('f, ('f, 'v) term set) algebra" and \<phi>
  assume B: "\<B> \<in> \<V> E" and \<phi>: "\<phi> \<in> free_gens X E \<rightarrow> carrier \<B>"
  have "\<B> \<Turnstile> s \<approx> t" if "(s, t) \<in> eq_theory E" for s t
    using that B by (auto simp: eq_theory_def)
  from free_quotient_extension[OF assms(1) varietyD(1)[OF B] this \<phi>]
  show "\<exists>\<psi>. hom (free_quotient X E) \<B> \<psi> \<and> (\<forall>g \<in> free_gens X E. \<psi> g = \<phi> g)" by metis
qed

text \<open>If \<open>E\<close> is not trivial, \<open>x \<mapsto> [x]\<^sub>\<approx>\<^sub>E\<close> is a bijection between \<open>X\<close> and \<open>X/\<^sub>\<approx>\<^sub>E\<close>.\<close>

lemma free_gens_bij:
  assumes "X \<subseteq> V" and "\<not> trivial E"
  shows "bij_betw (\<lambda>x. canon (eq_theory_on X E) (Var x)) X (free_gens X E)"
proof -
  have equiv: "equiv (terms \<Sigma> X) (eq_theory_on X E)"
    using congruence_equiv[OF congruence_eq_theory_on[OF assms(1)]] by simp
  have "inj_on (\<lambda>x. canon (eq_theory_on X E) (Var x)) X"
  proof (rule inj_onI)
    fix x y assume x: "x \<in> X" and y: "y \<in> X"
      and "canon (eq_theory_on X E) (Var x) = canon (eq_theory_on X E) (Var y)"
    then have "(Var x, Var y) \<in> eq_theory E"
      using canon_eq_iff[OF equiv] by (auto simp: eq_theory_on_def intro: terms.var)
    then show "x = y" using assms trivial_iff_vars x y by blast
  qed
  then show ?thesis by (simp add: bij_betw_def free_gens_def)
qed

text \<open>Theorem 3.5.6.\<close>

theorem free_quotient_V:
  assumes "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
  shows "free (\<V> E) (free_quotient V E) (free_gens V E)"
    and "\<not> trivial E \<Longrightarrow> countable (free_gens V E) \<and> infinite (free_gens V E)"
proof -
  show "free (\<V> E) (free_quotient V E) (free_gens V E)"
    using free_quotient_free[OF subset_refl assms] .
  assume "\<not> trivial E"
  from free_gens_bij[OF subset_refl this] have "bij_betw (\<lambda>x. canon (eq_theory_on V E) (Var x)) V (free_gens V E)" .
  then show "countable (free_gens V E) \<and> infinite (free_gens V E)"
    using countable_V infinite_V by (auto simp: bij_betw_def free_gens_def dest: finite_imageD)
qed

text \<open>Corollary 3.5.7.\<close>

corollary free_quotient_holds_iff:
  assumes E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" and s: "s \<in> terms \<Sigma> V" and t: "t \<in> terms \<Sigma> V"
  shows "free_quotient V E \<Turnstile> s \<approx> t \<longleftrightarrow> (s, t) \<in> eq_theory E"
proof
  assume "free_quotient V E \<Turnstile> s \<approx> t"
  moreover have "hom \<T> (free_quotient V E) (canon (eq_theory_on V E))"
    unfolding free_quotient_def
    by (rule quotient_algebra(2)[OF algebra_term_algebra congruence_eq_theory_on]) simp
  ultimately have "canon (eq_theory_on V E) s = canon (eq_theory_on V E) t"
    unfolding holds_def by blast
  then show "(s, t) \<in> eq_theory E"
    using canon_eq_iff[OF congruence_equiv[OF congruence_eq_theory_on[OF subset_refl]]] s t
    by (simp add: eq_theory_on_def)
next
  assume "(s, t) \<in> eq_theory E"
  then show "free_quotient V E \<Turnstile> s \<approx> t"
    using free_quotient_variety[OF subset_refl E] by (simp add: eq_theory_def)
qed

text \<open>Corollary 3.5.8: \<open>\<T>(\<Sigma>, \<emptyset>)/\<^sub>\<approx>\<^sub>E\<close> is the initial algebra in \<open>\<V>(E)\<close>.\<close>

corollary free_quotient_initial:
  assumes "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
  shows "initial (\<V> E) (free_quotient {} E)"
  using free_quotient_free[OF empty_subsetI assms] by (simp add: free_gens_def)

subsection \<open>Birkhoff's Theorem\<close>

text \<open>Lemma 3.5.12 restates Theorem 3.1.12 for \<open>T(\<Sigma>, V)\<close>. In \<open>Term_Rewriting\<close>, \<open>\<leftrightarrow>\<^sup>*\<^sub>E\<close> is
  defined on all terms, so a conversion between terms of \<open>T(\<Sigma>, V)\<close> may pass through terms
  with other variables, or with symbols not in \<open>\<Sigma>\<close>. The function \<open>clean\<close> replaces such
  subterms by a fixed variable of \<open>V\<close>, which maps such a conversion back into \<open>T(\<Sigma>, V)\<close>.\<close>

definition some_var :: 'v where
  "some_var = (SOME x. x \<in> V)"

lemma some_var: "some_var \<in> V"
  unfolding some_var_def using infinite_V infinite_imp_nonempty by (metis some_in_eq)

fun clean :: "('f, 'v) term \<Rightarrow> ('f, 'v) term" where
  "clean (Var x) = (if x \<in> V then Var x else Var some_var)"
| "clean (Fun f ts) = (if (f, length ts) \<in> \<Sigma> then Fun f (map clean ts) else Var some_var)"

lemma clean_terms: "clean t \<in> terms \<Sigma> V"
  by (induct t) (auto intro!: terms.fun terms.var some_var)

lemma clean_id: "t \<in> terms \<Sigma> V \<Longrightarrow> clean t = t"
  by (induct t rule: terms.induct) (auto intro: map_idI)

lemma clean_subst: "l \<in> terms \<Sigma> V \<Longrightarrow> clean (\<sigma> \<cdot> l) = (clean \<circ> \<sigma>) \<cdot> l"
  by (induct l rule: terms.induct) auto

lemma clean_rstep:
  assumes cong: "congruence \<T> r" and fi: "fully_invariant r" and lr: "(l, r') \<in> r"
    and l: "l \<in> terms \<Sigma> V" and r': "r' \<in> terms \<Sigma> V"
  shows "p \<in> poss u \<Longrightarrow> u |_ p = \<sigma> \<cdot> l \<Longrightarrow> (clean u, clean (u\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r'\<rbrakk>)) \<in> r"
proof (induct p arbitrary: u)
  case Nil
  have "((clean \<circ> \<sigma>) \<cdot> l, (clean \<circ> \<sigma>) \<cdot> r') \<in> r"
    by (rule fully_invariant_subst[OF fi lr]) (simp add: clean_terms)
  with Nil show ?case by (simp add: clean_subst[OF l] clean_subst[OF r'])
next
  case (Cons i p)
  have refl: "(t, t) \<in> r" if "t \<in> terms \<Sigma> V" for t
    using congruence_equiv[OF cong] that by (auto simp: equiv_def refl_on_def)
  from Cons(2) obtain f us where u: "u = Fun f us" and i: "i < length us"
    and p: "p \<in> poss (us ! i)" by (cases u) auto
  let ?u' = "(us ! i)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r'\<rbrakk>"
  have IH: "(clean (us ! i), clean ?u') \<in> r" using Cons p u by simp
  show ?case
  proof (cases "(f, length us) \<in> \<Sigma>")
    case True
    have "list_all2 (\<lambda>a b. (a, b) \<in> r) (map clean us) ((map clean us)[i := clean ?u'])"
      using IH i refl clean_terms
      by (auto simp: list_all2_conv_all_nth nth_list_update)
    from congruenceD[OF cong _ this] True
    have "(Fun f (map clean us), Fun f ((map clean us)[i := clean ?u'])) \<in> r" by simp
    then show ?thesis using True u by (simp add: map_update)
  next
    case False
    then show ?thesis using u refl some_var by (simp add: terms.var)
  qed
qed

lemma clean_conv:
  assumes cong: "congruence \<T> r" and fi: "fully_invariant r" and E: "E \<subseteq> r"
    and st: "(s, t) \<in> conv E"
  shows "(clean s, clean t) \<in> r"
proof -
  have equiv: "equiv (terms \<Sigma> V) r" using congruence_equiv[OF cong] by simp
  have Et: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" using E equiv_type[OF equiv] by blast
  have rs: "(clean u, clean w) \<in> r" if "(u, w) \<in> rstep E" for u w
  proof -
    from that obtain l r' p \<sigma> where lr: "(l, r') \<in> E" and p: "p \<in> poss u"
      and u: "u |_ p = \<sigma> \<cdot> l" and w: "w = u\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r'\<rbrakk>" by (rule rstepE)
    show ?thesis
      using clean_rstep[OF cong fi _ _ _ p u] lr E Et w by blast
  qed
  from st show ?thesis
  proof (induct rule: rtrancl_induct)
    case base
    then show ?case using equiv clean_terms by (auto simp: equiv_def refl_on_def)
  next
    case (step u w)
    then have "(clean u, clean w) \<in> r \<or> (clean w, clean u) \<in> r" using rs by blast
    then have "(clean u, clean w) \<in> r" using equiv by (auto simp: equiv_def dest: symD)
    with step(3) show ?case using equiv by (auto simp: equiv_def dest: transD)
  qed
qed

text \<open>Lemma 3.5.12: \<open>\<leftrightarrow>\<^sup>*\<^sub>E\<close> (on \<open>T(\<Sigma>, V)\<close>) is the smallest fully invariant congruence on
  \<open>\<T>(\<Sigma>, V)\<close> that contains \<open>E\<close>.\<close>

lemma conv_fully_invariant_congruence:
  assumes E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
  shows "congruence \<T> (conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V)"
    and "fully_invariant (conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V)"
    and "E \<subseteq> conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V"
proof -
  let ?r = "conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V"
  have equiv: "equiv UNIV (conv E)" by (rule conv_equational_closure(1))
  show "congruence \<T> ?r"
  proof
    show "equiv (carrier \<T>) ?r"
      unfolding carrier_term_algebra
    proof (rule equivI)
      from equiv have sy: "sym (conv E)" and tr: "trans (conv E)" by (auto simp: equiv_def)
      show "refl_on (terms \<Sigma> V) ?r" unfolding refl_on_def by blast
      show "sym ?r" using sy unfolding sym_def by blast
      show "trans ?r" using tr unfolding trans_def by blast
    qed auto
  next
    fix f ss ts assume f: "(f, length ss) \<in> \<Sigma>" and st: "list_all2 (\<lambda>s t. (s, t) \<in> ?r) ss ts"
    have "list_all2 (\<lambda>s t. (s, t) \<in> conv E) ss ts" using st by (auto elim: list_all2_mono)
    then have "(Fun f ss, Fun f ts) \<in> conv E"
      using conv_equational_closure(4)[of E] unfolding closed_ops_def by blast
    moreover have "ss \<in> lists (terms \<Sigma> V)" "ts \<in> lists (terms \<Sigma> V)"
      using st by (induct rule: list_all2_induct) auto
    moreover have "(f, length ts) \<in> \<Sigma>" using f st by (simp add: list_all2_lengthD)
    ultimately show "(interp \<T> f ss, interp \<T> f ts) \<in> ?r"
      using f by (auto intro: terms.fun)
  qed
  show "fully_invariant ?r"
  proof (rule fully_invariantI)
    fix \<sigma> s t assume \<sigma>: "\<And>x. x \<in> V \<Longrightarrow> \<sigma> x \<in> terms \<Sigma> V" and st: "(s, t) \<in> ?r"
    then show "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> ?r"
      using closed_substD[OF conv_equational_closure(3)] by (auto intro: subst_apply_terms)
  qed blast
  show "E \<subseteq> ?r" using conv_equational_closure(2) E by blast
qed

lemma conv_least_fully_invariant:
  assumes "congruence \<T> r" and "fully_invariant r" and "E \<subseteq> r"
  shows "conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V \<subseteq> r"
  using clean_conv[OF assms] clean_id by fastforce

text \<open>Lemma 3.5.13.\<close>

lemma eq_theory_least:
  assumes cong: "congruence \<T> r" and fi: "fully_invariant r" and E: "E \<subseteq> r"
  shows "eq_theory E \<subseteq> r"
proof
  fix p assume "p \<in> eq_theory E"
  then obtain s t where p: "p = (s, t)" and st: "(s, t) \<in> eq_theory E" by (cases p) auto
  have equiv: "equiv (terms \<Sigma> V) r" using congruence_equiv[OF cong] by simp
  have Et: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" using E equiv_type[OF equiv] by blast
  have "quotient_algebra \<T> r \<in> \<V> E"
    by (rule quotient_term_algebra_variety[OF subset_refl cong Et])
      (use fully_invariant_subst[OF fi] E in blast)
  then have "quotient_algebra \<T> r \<Turnstile> s \<approx> t" using st by (simp add: eq_theory_def)
  moreover have "hom \<T> (quotient_algebra \<T> r) (canon r)"
    using algebra_term_algebra cong by (rule quotient_algebra(2))
  ultimately have "canon r s = canon r t" unfolding holds_def by blast
  then show "p \<in> r"
    using canon_eq_iff[OF equiv] eq_theory_terms[OF st] p by simp
qed

text \<open>Theorem 3.5.14 (Birkhoff): \<open>\<leftrightarrow>\<^sup>*\<^sub>E\<close> and \<open>\<approx>\<^sub>E\<close> coincide.\<close>

theorem birkhoff:
  assumes "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
  shows "conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V = eq_theory E"
proof
  show "conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V \<subseteq> eq_theory E"
    by (rule conv_least_fully_invariant[OF congruence_eq_theory fully_invariant_eq_theory
          subset_eq_theory[OF assms]])
  show "eq_theory E \<subseteq> conv E \<inter> terms \<Sigma> V \<times> terms \<Sigma> V"
    by (rule eq_theory_least[OF conv_fully_invariant_congruence[OF assms]])
qed

text \<open>In other words, \<open>\<turnstile>\<close> and \<open>\<Turnstile>\<close> coincide.\<close>

corollary derivable_iff_eq_theory:
  assumes "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" and "s \<in> terms \<Sigma> V" and "t \<in> terms \<Sigma> V"
  shows "E \<turnstile> s \<approx> t \<longleftrightarrow> (s, t) \<in> eq_theory E"
  using birkhoff[OF assms(1)] assms(2,3) by (auto simp: derivable_iff_conv)

text \<open>The identities that hold in an algebra form a fully invariant congruence.\<close>

lemma holds_fully_invariant_congruence:
  assumes "algebra \<A>"
  defines "r \<equiv> {(s, t). s \<in> terms \<Sigma> V \<and> t \<in> terms \<Sigma> V \<and> \<A> \<Turnstile> s \<approx> t}"
  shows "congruence \<T> r" and "fully_invariant r"
proof -
  show "congruence \<T> r"
  proof
    show "equiv (carrier \<T>) r"
      by (auto simp: r_def equiv_def refl_on_def sym_def trans_def
          intro: holds_refl holds_sym holds_trans)
  next
    fix f ss ts assume f: "(f, length ss) \<in> \<Sigma>" and st: "list_all2 (\<lambda>s t. (s, t) \<in> r) ss ts"
    have ss: "ss \<in> lists (terms \<Sigma> V)" and ts: "ts \<in> lists (terms \<Sigma> V)"
      using st by (induct rule: list_all2_induct) (auto simp: r_def)
    have "(f, length ts) \<in> \<Sigma>" using f st by (simp add: list_all2_lengthD)
    moreover have "\<A> \<Turnstile> Fun f ss \<approx> Fun f ts"
      using st by (intro holds_Fun[OF f ss ts]) (auto simp: r_def elim: list_all2_mono)
    ultimately show "(interp \<T> f ss, interp \<T> f ts) \<in> r"
      using f ss ts by (auto simp: r_def intro: terms.fun)
  qed
  show "fully_invariant r"
    unfolding fully_invariant_def
  proof (intro allI impI)
    fix \<phi> s t assume hom: "hom \<T> \<T> \<phi>" and "(s, t) \<in> r"
    then show "(\<phi> s, \<phi> t) \<in> r"
      using hom_carrier[OF hom] holds_endomorphism[OF hom] by (auto simp: r_def)
  qed
qed

text \<open>Hence \<open>s \<approx>\<^sub>E t\<close> implies that \<open>s \<approx> t\<close> holds in every model of \<open>E\<close>, whatever the type
  of its carrier: \<open>\<approx>\<^sub>E\<close> is the semantic consequence relation of Definition 3.5.3.\<close>

theorem eq_theory_holds:
  assumes E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" and A: "\<A> \<in> \<V> E" and st: "(s, t) \<in> eq_theory E"
  shows "\<A> \<Turnstile> s \<approx> t"
proof -
  let ?r = "{(s, t). s \<in> terms \<Sigma> V \<and> t \<in> terms \<Sigma> V \<and> \<A> \<Turnstile> s \<approx> t}"
  have "E \<subseteq> ?r" using E varietyD(2)[OF A] by auto
  from conv_least_fully_invariant[OF holds_fully_invariant_congruence[OF varietyD(1)[OF A]] this]
  show ?thesis using st birkhoff[OF E] by auto
qed

text \<open>The universal property of Theorem 3.5.6 and Corollary 3.5.8 therefore holds for
  models over any type.\<close>

corollary free_quotient_extension_any:
  assumes "X \<subseteq> V" and E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" and A: "\<A> \<in> \<V> E"
    and "\<phi> \<in> free_gens X E \<rightarrow> carrier \<A>"
  obtains \<psi> where "hom (free_quotient X E) \<A> \<psi>" and "\<And>g. g \<in> free_gens X E \<Longrightarrow> \<psi> g = \<phi> g"
  using free_quotient_extension[OF assms(1) varietyD(1)[OF A] eq_theory_holds[OF E A] assms(4)]
  by blast

text \<open>Lemma 3.5.5(2).\<close>

lemma trivial_variety_subsingleton:
  assumes E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" and "trivial E" and A: "\<A> \<in> \<V> E"
    and a: "a \<in> carrier \<A>" and b: "b \<in> carrier \<A>"
  shows "a = b"
proof -
  obtain x y where x: "x \<in> V" and y: "y \<in> V" and xy: "x \<noteq> y" by (rule two_vars)
  have "(Var x, Var y) \<in> eq_theory E"
    using \<open>trivial E\<close> x y by (auto simp: trivial_def intro: terms.var)
  then have "\<A> \<Turnstile> Var x \<approx> Var y" by (rule eq_theory_holds[OF E A])
  then have all: "\<forall>\<alpha>. (\<forall>z \<in> V. \<alpha> z \<in> carrier \<A>) \<longrightarrow> \<alpha> x = \<alpha> y"
    using holds_iff_eval[OF varietyD(1)[OF A]] x y by (simp add: terms.var)
  have "(\<lambda>z. if z = x then a else b) x = (\<lambda>z. if z = x then a else b) y"
    by (rule all[rule_format]) (use a b in auto)
  then show ?thesis using xy by simp
qed

lemma trivial_iff_variety_subsingleton:
  assumes E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V"
  shows "trivial E \<longleftrightarrow>
    (\<forall>\<A> :: ('f, ('f, 'v) term set) algebra. \<A> \<in> \<V> E \<longrightarrow> (\<forall>a \<in> carrier \<A>. \<forall>b \<in> carrier \<A>. a = b))"
proof
  assume tr: "trivial E"
  show "\<forall>\<A> :: ('f, ('f, 'v) term set) algebra. \<A> \<in> \<V> E \<longrightarrow> (\<forall>a \<in> carrier \<A>. \<forall>b \<in> carrier \<A>. a = b)"
    by (intro allI impI ballI) (rule trivial_variety_subsingleton[OF E tr])
next
  assume sub: "\<forall>\<A> :: ('f, ('f, 'v) term set) algebra. \<A> \<in> \<V> E \<longrightarrow> (\<forall>a \<in> carrier \<A>. \<forall>b \<in> carrier \<A>. a = b)"
  show "trivial E"
  proof (rule ccontr)
    assume nt: "\<not> trivial E"
    obtain x y where x: "x \<in> V" and y: "y \<in> V" and xy: "x \<noteq> y" by (rule two_vars)
    let ?g = "\<lambda>z. canon (eq_theory_on V E) (Var z)"
    have "?g x \<in> carrier (free_quotient V E)" "?g y \<in> carrier (free_quotient V E)"
      using x y by (auto simp: free_quotient_def canon_def intro: quotientI terms.var)
    then have "?g x = ?g y" using sub[rule_format, OF free_quotient_variety[OF subset_refl E]] by blast
    with free_gens_bij[OF subset_refl nt] x y xy show False
      by (auto simp: bij_betw_def dest: inj_onD)
  qed
qed

subsection \<open>Inductive theories\<close>

text \<open>Definition 3.5.10: the identities that hold in the initial algebra
  \<open>\<T>(\<Sigma>, \<emptyset>)/\<^sub>\<approx>\<^sub>E\<close>. (The book assumes that \<open>\<Sigma>\<close> contains a constant, so that \<open>T(\<Sigma>, \<emptyset>)\<close> is
  nonempty; the definition does not need it.)\<close>

definition ind_theory :: "('f, 'v) identity set \<Rightarrow> ('f, 'v) term rel" where
  "ind_theory E = {(s, t). s \<in> terms \<Sigma> V \<and> t \<in> terms \<Sigma> V \<and> free_quotient {} E \<Turnstile> s \<approx> t}"

lemma eq_theory_subset_ind_theory:
  "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V \<Longrightarrow> eq_theory E \<subseteq> ind_theory E"
  using free_quotient_variety[OF empty_subsetI] by (auto simp: eq_theory_def ind_theory_def)

subsection \<open>Varieties are closed under subalgebras, homomorphic images and products\<close>

text \<open>Theorem 3.5.15, direction (1 \<open>\<Longrightarrow>\<close> 2). The algebras may have carriers of any type.\<close>

lemma variety_subalgebra:
  assumes sub: "subalgebra \<B> \<A>" and A: "\<A> \<in> \<V> E"
  shows "\<B> \<in> \<V> E"
proof (rule varietyI)
  show "algebra \<B>" using sub by (rule subalgebra_algebra)
  fix s t assume st: "(s, t) \<in> E"
  show "\<B> \<Turnstile> s \<approx> t" unfolding holds_def
  proof (intro allI impI)
    fix \<phi> assume hom: "hom \<T> \<B> \<phi>"
    have "hom \<T> \<A> \<phi>"
    proof
      fix a assume "a \<in> carrier \<T>"
      then show "\<phi> a \<in> carrier \<A>" using hom_carrier[OF hom] sub by (auto simp: subalgebra_def)
    next
      fix f ts assume f: "(f, length ts) \<in> \<Sigma>" and ts: "ts \<in> lists (carrier \<T>)"
      have "map \<phi> ts \<in> lists (carrier \<B>)" using hom_lists[OF hom ts] .
      then show "\<phi> (interp \<T> f ts) = interp \<A> f (map \<phi> ts)"
        using hom_interp[OF hom f ts] sub f by (simp add: subalgebra_def)
    qed
    with varietyD(2)[OF A st] show "\<phi> s = \<phi> t" unfolding holds_def by blast
  qed
qed

lemma variety_hom_image:
  assumes E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" and A: "\<A> \<in> \<V> E" and "algebra \<B>"
    and h: "hom \<A> \<B> h" and onto: "h ` carrier \<A> = carrier \<B>"
  shows "\<B> \<in> \<V> E"
proof (rule varietyI[OF assms(3)])
  fix s t assume st: "(s, t) \<in> E"
  show "\<B> \<Turnstile> s \<approx> t" unfolding holds_def
  proof (intro allI impI)
    fix \<phi> assume hom: "hom \<T> \<B> \<phi>"
    let ?\<alpha> = "\<lambda>x. SOME a. a \<in> carrier \<A> \<and> h a = \<phi> (Var x)"
    have \<alpha>: "?\<alpha> x \<in> carrier \<A> \<and> h (?\<alpha> x) = \<phi> (Var x)" if "x \<in> V" for x
    proof (rule someI_ex)
      have "\<phi> (Var x) \<in> h ` carrier \<A>" using hom_carrier[OF hom] that onto by (simp add: terms.var)
      then show "\<exists>a. a \<in> carrier \<A> \<and> h a = \<phi> (Var x)" by auto
    qed
    have e: "hom \<T> \<A> (eval \<A> ?\<alpha>)" using varietyD(1)[OF A] \<alpha> by (intro eval_hom) auto
    have eq: "\<phi> u = (h \<circ> eval \<A> ?\<alpha>) u" if "u \<in> terms \<Sigma> V" for u
      by (rule generated_hom_eq[OF generated_by_term_algebra hom hom_comp[OF e h]])
        (use \<alpha> that in auto)
    have "eval \<A> ?\<alpha> s = eval \<A> ?\<alpha> t" using varietyD(2)[OF A st] e unfolding holds_def by blast
    then show "\<phi> s = \<phi> t" using eq st E by auto
  qed
qed

lemma variety_product:
  assumes E: "E \<subseteq> terms \<Sigma> V \<times> terms \<Sigma> V" and A: "\<And>i. i \<in> I \<Longrightarrow> \<A>s i \<in> \<V> E"
  shows "product I \<A>s \<in> \<V> E"
proof (rule varietyI)
  show "algebra (product I \<A>s)" using A by (intro algebra_product varietyD(1))
  fix s t assume st: "(s, t) \<in> E"
  show "product I \<A>s \<Turnstile> s \<approx> t" unfolding holds_def
  proof (intro allI impI)
    fix \<phi> assume hom: "hom \<T> (product I \<A>s) \<phi>"
    have s: "\<phi> s \<in> (\<Pi>\<^sub>E i\<in>I. carrier (\<A>s i))" and t: "\<phi> t \<in> (\<Pi>\<^sub>E i\<in>I. carrier (\<A>s i))"
      using hom_carrier[OF hom] st E by auto
    have "\<phi> s i = \<phi> t i" if "i \<in> I" for i
    proof -
      have "hom \<T> (\<A>s i) ((\<lambda>p. p i) \<circ> \<phi>)" using hom hom_proj[OF that] by (rule hom_comp)
      with varietyD(2)[OF A[OF that] st] show ?thesis unfolding holds_def by auto
    qed
    then show "\<phi> s = \<phi> t" using s t by (auto intro: PiE_ext)
  qed
qed

text \<open>Not formalized: Proposition 3.5.11 (free algebras with uncountably many generators)
  and the direction (2 \<open>\<Longrightarrow>\<close> 1) of Theorem 3.5.15. Both quantify over classes of algebras of
  arbitrary cardinality, which do not fit a single carrier type in HOL. The book notes that
  Theorem 3.5.15 is not used in later chapters.\<close>

end


section \<open>Examples\<close>

subsection \<open>Example 3.3.4: a class without initial algebra\<close>

text \<open>\<open>\<Sigma> = {a, b, c}\<close> consists of three constants, and \<open>\<K>\<close> is the class of algebras with
  \<open>a\<^sup>\<A> = b\<^sup>\<A>\<close> or \<open>a\<^sup>\<A> = c\<^sup>\<A>\<close>. If the carrier type has two distinct elements, \<open>\<K>\<close> has no
  initial algebra.\<close>

datatype abc = Ca | Cb | Cc

definition \<Sigma>_abc :: "abc signature" where
  "\<Sigma>_abc = {(Ca, 0), (Cb, 0), (Cc, 0)}"

interpretation abc: universal_algebra \<Sigma>_abc .

definition \<K>_abc :: "(abc, 'a) algebra set" where
  "\<K>_abc = {\<A>. abc.algebra \<A> \<and> (interp \<A> Ca [] = interp \<A> Cb [] \<or> interp \<A> Ca [] = interp \<A> Cc [])}"

lemma no_initial_abc:
  fixes x y :: 'a and \<A> :: "(abc, 'a) algebra"
  assumes "x \<noteq> y"
  shows "\<not> abc.free \<K>_abc \<A> {}"
proof
  assume init: "abc.free \<K>_abc \<A> {}"
  then have "\<A> \<in> \<K>_abc" by (simp add: abc.free_def)
  then consider "interp \<A> Ca [] = interp \<A> Cb []" | "interp \<A> Ca [] = interp \<A> Cc []"
    by (auto simp: \<K>_abc_def)
  then show False
  proof cases
    case 1
    \<comment> \<open>\<open>\<B>\<close> interprets \<open>a, c\<close> by \<open>x\<close> and \<open>b\<close> by \<open>y\<close>\<close>
    let ?\<B> = "Algebra {x, y} (\<lambda>f _. if f = Cb then y else x)"
    have B: "?\<B> \<in> \<K>_abc" by (auto simp: \<K>_abc_def abc.algebra_def)
    obtain \<phi> where hom: "abc.hom \<A> ?\<B> \<phi>"
      using abc.freeE[OF init B, where \<phi> = "\<lambda>_. x"] by auto
    have "\<phi> (interp \<A> Ca []) = x" "\<phi> (interp \<A> Cb []) = y"
      using abc.hom_interp[OF hom, of _ "[]"] by (auto simp: \<Sigma>_abc_def)
    with 1 assms show False by simp
  next
    case 2
    \<comment> \<open>\<open>\<B>\<close> interprets \<open>a, b\<close> by \<open>x\<close> and \<open>c\<close> by \<open>y\<close>\<close>
    let ?\<B> = "Algebra {x, y} (\<lambda>f _. if f = Cc then y else x)"
    have B: "?\<B> \<in> \<K>_abc" by (auto simp: \<K>_abc_def abc.algebra_def)
    obtain \<phi> where hom: "abc.hom \<A> ?\<B> \<phi>"
      using abc.freeE[OF init B, where \<phi> = "\<lambda>_. x"] by auto
    have "\<phi> (interp \<A> Ca []) = x" "\<phi> (interp \<A> Cc []) = y"
      using abc.hom_interp[OF hom, of _ "[]"] by (auto simp: \<Sigma>_abc_def)
    with 2 assms show False by simp
  qed
qed

subsection \<open>Example 3.5.9: an inductive theory larger than the equational theory\<close>

text \<open>\<open>\<Sigma> = {a, b, f}\<close> with constants \<open>a, b\<close> and binary \<open>f\<close>, and
  \<open>E = {f(f(x, y), z) \<approx> f(x, f(y, z)), f(a, b) \<approx> f(b, a)}\<close>. The commutativity identity
  \<open>f(x, y) \<approx> f(y, x)\<close> holds in the initial algebra, but \<open>f(x, y) \<approx>\<^sub>E f(y, x)\<close> does not
  hold. The variables are the natural numbers; \<open>x, y, z\<close> are \<open>0, 1, 2\<close>.\<close>

datatype abf = Ea | Eb | Ef

definition \<Sigma>_abf :: "abf signature" where
  "\<Sigma>_abf = {(Ea, 0), (Eb, 0), (Ef, 2)}"

interpretation abf: equational_classes \<Sigma>_abf "UNIV :: nat set"
  by unfold_locales auto

abbreviation ca :: "(abf, nat) term" where "ca \<equiv> Fun Ea []"
abbreviation cb :: "(abf, nat) term" where "cb \<equiv> Fun Eb []"
abbreviation app :: "(abf, nat) term \<Rightarrow> (abf, nat) term \<Rightarrow> (abf, nat) term" where
  "app u v \<equiv> Fun Ef [u, v]"

definition E_abf :: "(abf, nat) identity set" where
  "E_abf = {(app (app (Var 0) (Var 1)) (Var 2), app (Var 0) (app (Var 1) (Var 2))), (app ca cb, app cb ca)}"

lemma app_terms: "u \<in> terms \<Sigma>_abf X \<Longrightarrow> v \<in> terms \<Sigma>_abf X \<Longrightarrow> app u v \<in> terms \<Sigma>_abf X"
  by (rule terms.fun) (auto simp: \<Sigma>_abf_def)

lemma ca_terms: "ca \<in> terms \<Sigma>_abf X" and cb_terms: "cb \<in> terms \<Sigma>_abf X"
  by (auto intro!: terms.fun simp: \<Sigma>_abf_def)

lemma E_abf_terms: "E_abf \<subseteq> terms \<Sigma>_abf UNIV \<times> terms \<Sigma>_abf UNIV"
  by (auto simp: E_abf_def intro!: app_terms ca_terms cb_terms terms.var)

text \<open>A countermodel: lists of numbers with concatenation, where \<open>a\<close> and \<open>b\<close> are both \<open>[0]\<close>.\<close>

definition lists_alg :: "(abf, nat list) algebra" where
  "lists_alg = Algebra UNIV (\<lambda>f as. case f of Ef \<Rightarrow> concat as | _ \<Rightarrow> [0])"

lemma lists_alg_algebra: "abf.algebra lists_alg"
  by (simp add: abf.algebra_def lists_alg_def)

lemma lists_alg_variety: "lists_alg \<in> abf.variety E_abf"
proof (rule abf.varietyI[OF lists_alg_algebra])
  fix s t assume st: "(s, t) \<in> E_abf"
  then have s: "s \<in> terms \<Sigma>_abf UNIV" and t: "t \<in> terms \<Sigma>_abf UNIV" using E_abf_terms by auto
  show "abf.holds lists_alg s t"
    unfolding abf.holds_iff_eval[OF lists_alg_algebra s t]
    using st by (auto simp: E_abf_def lists_alg_def)
qed

lemma not_commutative: "(app (Var 0) (Var 1), app (Var 1) (Var 0)) \<notin> abf.eq_theory E_abf"
proof
  have x: "app (Var 0) (Var 1) \<in> terms \<Sigma>_abf UNIV" and y: "app (Var 1) (Var 0) \<in> terms \<Sigma>_abf UNIV"
    by (auto intro!: app_terms terms.var)
  assume "(app (Var 0) (Var 1), app (Var 1) (Var 0)) \<in> abf.eq_theory E_abf"
  from abf.eq_theory_holds[OF E_abf_terms lists_alg_variety this]
  have "abf.holds lists_alg (app (Var 0) (Var 1)) (app (Var 1) (Var 0))" .
  note all = this[unfolded abf.holds_iff_eval[OF lists_alg_algebra x y]]
  have "abf.eval lists_alg (\<lambda>n. [n]) (app (Var 0) (Var 1)) = abf.eval lists_alg (\<lambda>n. [n]) (app (Var 1) (Var 0))"
    by (rule all[rule_format]) (simp add: lists_alg_def)
  then show False by (simp add: lists_alg_def)
qed

text \<open>In the initial algebra, \<open>f\<close> is commutative on ground terms: modulo associativity, ground
  terms are nonempty words over \<open>{a, b}\<close>, and \<open>a\<close> and \<open>b\<close> commute.\<close>

context
begin

private abbreviation eqc :: "(abf, nat) term \<Rightarrow> (abf, nat) term \<Rightarrow> bool" (infix \<open>\<sim>\<close> 50) where
  "u \<sim> v \<equiv> (u, v) \<in> conv E_abf"

private lemma eqc_refl: "u \<sim> u" by simp

private lemma eqc_sym: "u \<sim> v \<Longrightarrow> v \<sim> u"
  using conv_equational_closure(1)[of E_abf] by (auto simp: equiv_def dest: symD)

private lemma eqc_trans [trans]: "u \<sim> v \<Longrightarrow> v \<sim> w \<Longrightarrow> u \<sim> w"
  by (rule rtrancl_trans)

private lemma eqc_app: "u \<sim> u' \<Longrightarrow> v \<sim> v' \<Longrightarrow> app u v \<sim> app u' v'"
  using conv_equational_closure(4)[of E_abf] unfolding closed_ops_def by auto

private lemma eqc_assoc: "app (app u v) w \<sim> app u (app v w)"
proof -
  let ?\<sigma> = "\<lambda>n. if n = 0 then u else if n = 1 then v else w"
  have "(app (app (Var 0) (Var 1)) (Var 2), app (Var 0) (app (Var 1) (Var 2))) \<in> conv E_abf"
    using conv_equational_closure(2)[of E_abf] unfolding E_abf_def by blast
  from closed_substD[OF conv_equational_closure(3) this, of ?\<sigma>] show ?thesis by simp
qed

private lemma eqc_ab: "app ca cb \<sim> app cb ca"
  using conv_equational_closure(2)[of E_abf] unfolding E_abf_def by blast

private lemma ground_cases:
  assumes "g \<in> terms \<Sigma>_abf {}"
  obtains "g = ca" | "g = cb" | g1 g2 where "g = app g1 g2"
    and "g1 \<in> terms \<Sigma>_abf {}" and "g2 \<in> terms \<Sigma>_abf {}"
  using assms
proof cases
  case ("fun" f ts)
  then show ?thesis
    using that by (auto simp: \<Sigma>_abf_def length_Suc_conv numeral_2_eq_2)
qed simp

private lemma comm_const:
  assumes "c = ca \<or> c = cb" and "g \<in> terms \<Sigma>_abf {}"
  shows "app c g \<sim> app g c"
  using assms(2)
proof (induct "size g" arbitrary: g rule: less_induct)
  case less
  from less(2) show ?case
  proof (cases rule: ground_cases)
    case 1
    then show ?thesis using assms(1) eqc_ab eqc_sym by auto
  next
    case 2
    then show ?thesis using assms(1) eqc_ab eqc_sym by auto
  next
    case (3 g1 g2)
    have IH1: "app c g1 \<sim> app g1 c" and IH2: "app c g2 \<sim> app g2 c"
      using 3 less(1) by auto
    have "app c (app g1 g2) \<sim> app (app c g1) g2" by (rule eqc_sym[OF eqc_assoc])
    also have "app (app c g1) g2 \<sim> app (app g1 c) g2" by (rule eqc_app[OF IH1 eqc_refl])
    also have "app (app g1 c) g2 \<sim> app g1 (app c g2)" by (rule eqc_assoc)
    also have "app g1 (app c g2) \<sim> app g1 (app g2 c)" by (rule eqc_app[OF eqc_refl IH2])
    also have "app g1 (app g2 c) \<sim> app (app g1 g2) c" by (rule eqc_sym[OF eqc_assoc])
    finally show ?thesis using 3 by simp
  qed
qed

private lemma comm_ground:
  assumes "g \<in> terms \<Sigma>_abf {}" and "h \<in> terms \<Sigma>_abf {}"
  shows "app g h \<sim> app h g"
  using assms(1)
proof (induct "size g" arbitrary: g rule: less_induct)
  case less
  from less(2) show ?case
  proof (cases rule: ground_cases)
    case 1
    then show ?thesis using comm_const assms(2) by blast
  next
    case 2
    then show ?thesis using comm_const assms(2) by blast
  next
    case (3 g1 g2)
    have IH1: "app g1 h \<sim> app h g1" and IH2: "app g2 h \<sim> app h g2"
      using 3 less(1) by auto
    have "app (app g1 g2) h \<sim> app g1 (app g2 h)" by (rule eqc_assoc)
    also have "app g1 (app g2 h) \<sim> app g1 (app h g2)" by (rule eqc_app[OF eqc_refl IH2])
    also have "app g1 (app h g2) \<sim> app (app g1 h) g2" by (rule eqc_sym[OF eqc_assoc])
    also have "app (app g1 h) g2 \<sim> app (app h g1) g2" by (rule eqc_app[OF IH1 eqc_refl])
    also have "app (app h g1) g2 \<sim> app h (app g1 g2)" by (rule eqc_assoc)
    finally show ?thesis using 3 by simp
  qed
qed

lemma commutative_inductive:
  "(app (Var 0) (Var 1), app (Var 1) (Var 0)) \<in> abf.ind_theory E_abf"
proof -
  let ?r = "abf.eq_theory_on {} E_abf"
  have cong: "abf.congruence (abf.term_algebra {}) ?r"
    by (rule abf.congruence_eq_theory_on) simp
  have "abf.holds (abf.free_quotient {} E_abf) (app (Var 0) (Var 1)) (app (Var 1) (Var 0))"
    unfolding abf.holds_def
  proof (intro allI impI)
    fix \<phi> :: "(abf, nat) term \<Rightarrow> (abf, nat) term set"
    assume hom: "abf.hom abf.TV (abf.free_quotient {} E_abf) \<phi>"
    obtain \<sigma> where \<sigma>': "\<And>x. x \<in> UNIV \<Longrightarrow> \<sigma> x \<in> terms \<Sigma>_abf {}"
      and \<phi>: "\<And>t. t \<in> terms \<Sigma>_abf UNIV \<Longrightarrow> \<phi> t = abf.canon ?r (\<sigma> \<cdot> t)"
      by (rule abf.hom_quotient_factor[OF empty_subsetI cong hom[unfolded abf.free_quotient_def]])
        blast
    have \<sigma>: "\<sigma> x \<in> terms \<Sigma>_abf {}" for x using \<sigma>' by simp
    have g: "app (\<sigma> 0) (\<sigma> 1) \<in> terms \<Sigma>_abf {}" "app (\<sigma> 1) (\<sigma> 0) \<in> terms \<Sigma>_abf {}"
      using \<sigma> by (auto intro: app_terms)
    then have "app (\<sigma> 0) (\<sigma> 1) \<in> terms \<Sigma>_abf UNIV" "app (\<sigma> 1) (\<sigma> 0) \<in> terms \<Sigma>_abf UNIV"
      using abf.terms_mono[of "{}" UNIV] by auto
    with comm_ground[OF \<sigma> \<sigma>] have "(app (\<sigma> 0) (\<sigma> 1), app (\<sigma> 1) (\<sigma> 0)) \<in> abf.eq_theory E_abf"
      using abf.birkhoff[OF E_abf_terms] by blast
    with g have "(app (\<sigma> 0) (\<sigma> 1), app (\<sigma> 1) (\<sigma> 0)) \<in> ?r"
      by (simp add: abf.eq_theory_on_def)
    then have "abf.canon ?r (app (\<sigma> 0) (\<sigma> 1)) = abf.canon ?r (app (\<sigma> 1) (\<sigma> 0))"
      using equiv_class_eq[OF abf.congruence_equiv[OF cong]] by (simp add: abf.canon_def)
    then show "\<phi> (app (Var 0) (Var 1)) = \<phi> (app (Var 1) (Var 0))"
      using \<phi> by (simp add: app_terms terms.var)
  qed
  then show ?thesis
    by (simp add: abf.ind_theory_def app_terms terms.var)
qed

end

end
