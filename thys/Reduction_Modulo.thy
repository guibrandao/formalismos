theory Reduction_Modulo
  imports Commutation "HOL-Library.Multiset"
begin

section \<open>Reduction modulo an equivalence\<close>

text \<open>Ohlebusch, Section 2.5. An ARS modulo is an ARS together with a symmetric relation
  \<open>\<turnstile>\<stileturn>\<close>; \<open>\<sim>\<close> always denotes the reflexive transitive closure of \<open>\<turnstile>\<stileturn>\<close>, hence an
  equivalence relation.\<close>

locale ARS_mod = ARS +
  fixes E :: "'a rel" (\<open>\<^bold>\<turnstile>\<^bold>\<stileturn>\<close>)
  assumes sym_E: "sym \<^bold>\<turnstile>\<^bold>\<stileturn>"
begin

abbreviation sim :: "'a rel" (\<open>\<^bold>\<sim>\<close>) where
  "\<^bold>\<sim> \<equiv> \<^bold>\<turnstile>\<^bold>\<stileturn>\<^sup>*"

lemma sim_sym: "(a, b) \<in> \<^bold>\<sim> \<Longrightarrow> (b, a) \<in> \<^bold>\<sim>"
  using sym_E sym_rtrancl by (metis symD)

lemma sim_trans: "(a, b) \<in> \<^bold>\<sim> \<Longrightarrow> (b, c) \<in> \<^bold>\<sim> \<Longrightarrow> (a, c) \<in> \<^bold>\<sim>"
  by (rule rtrancl_trans)

text \<open>Definition 2.5.1\<close>

abbreviation conv_mod_step :: "'a rel" (\<open>\<^bold>\<Turnstile>\<close>) where
  "\<^bold>\<Turnstile> \<equiv> \<^bold>\<rightarrow> \<union> \<^bold>\<leftarrow> \<union> \<^bold>\<sim>"

abbreviation conv_mod :: "'a rel" (\<open>\<^bold>\<approx>\<close>) where
  "\<^bold>\<approx> \<equiv> \<^bold>\<Turnstile>\<^sup>*"

abbreviation join_mod :: "'a rel" (\<open>\<^bold>\<down>\<^sub>\<sim>\<close>) where
  "\<^bold>\<down>\<^sub>\<sim> \<equiv> \<^bold>\<rightarrow>\<^sup>* O \<^bold>\<sim> O \<^sup>*\<^bold>\<leftarrow>"

abbreviation rstep_mod :: "'a rel" (\<open>\<^bold>\<rightarrow>\<^sub>\<sim>\<close>) where
  "\<^bold>\<rightarrow>\<^sub>\<sim> \<equiv> \<^bold>\<sim> O \<^bold>\<rightarrow> O \<^bold>\<sim>"

definition SN_mod :: bool where
  "SN_mod \<equiv> ARS.is_terminating \<^bold>\<rightarrow>\<^sub>\<sim>"

lemma join_mod_iff:
  "(a, b) \<in> \<^bold>\<down>\<^sub>\<sim> \<longleftrightarrow> (\<exists>c d. a \<rightarrow>\<^sup>* c \<and> (c, d) \<in> \<^bold>\<sim> \<and> b \<rightarrow>\<^sup>* d)"
  by (auto simp: rtrancl_converse)

lemma join_mod_sym: "(a, b) \<in> \<^bold>\<down>\<^sub>\<sim> \<Longrightarrow> (b, a) \<in> \<^bold>\<down>\<^sub>\<sim>"
  unfolding join_mod_iff using sim_sym by blast

text \<open>Definition 2.5.2. The coherence properties (7)--(12) are stated for an arbitrary
  relation \<open>H\<close>, since the book uses them both for \<open>H = \<turnstile>\<stileturn>\<close> and for \<open>H = \<sim>\<close>.\<close>

definition diamond_mod :: bool where
  "diamond_mod \<equiv> \<^bold>\<sim> O \<^sup>*\<^bold>\<leftarrow> O \<^bold>\<rightarrow>\<^sup>* O \<^bold>\<sim> \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition CR_mod :: bool where
  "CR_mod \<equiv> \<^bold>\<approx> \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition ACR_mod :: bool where
  "ACR_mod \<equiv> \<^sup>*\<^bold>\<leftarrow> O \<^bold>\<sim> O \<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition CON_mod :: bool where
  "CON_mod \<equiv> \<^sup>*\<^bold>\<leftarrow> O \<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition LCON_mod :: bool where
  "LCON_mod \<equiv> \<^bold>\<leftarrow> O \<^bold>\<rightarrow> \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition SLCON_mod :: bool where
  "SLCON_mod \<equiv> \<^bold>\<leftarrow> O \<^bold>\<rightarrow> \<subseteq> \<^bold>\<rightarrow>\<^sup>= O \<^bold>\<sim> O \<^sup>*\<^bold>\<leftarrow>"

definition COH :: "'a rel \<Rightarrow> bool" where
  "COH H \<equiv> H O \<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition LCOH :: "'a rel \<Rightarrow> bool" where
  "LCOH H \<equiv> H O \<^bold>\<rightarrow> \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition SCOH :: "'a rel \<Rightarrow> bool" where
  "SCOH H \<equiv> H O \<^bold>\<rightarrow>\<^sup>* O \<^bold>\<sim> \<subseteq> \<^bold>\<down>\<^sub>\<sim>"

definition COM :: "'a rel \<Rightarrow> bool" where
  "COM H \<equiv> H O \<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<rightarrow>\<^sup>* O \<^bold>\<sim>"

definition SCOM :: "'a rel \<Rightarrow> bool" where
  "SCOM H \<equiv> H O \<^bold>\<rightarrow> \<subseteq> \<^bold>\<rightarrow>\<^sup>= O \<^bold>\<sim>"

definition LCMU :: "'a rel \<Rightarrow> bool" where
  "LCMU H \<equiv> H O \<^bold>\<rightarrow> \<subseteq> \<^bold>\<rightarrow>\<^sup>+ O \<^bold>\<sim>"

text \<open>Proposition 2.5.3 (the confluence modulo hierarchy). The equivalence of
  \<open>\<diamond>(\<rightarrow>\<^sup>* \<cdot> \<sim>)\<close> and \<open>CR\<^sub>\<sim>\<close> is proven after Proposition 2.5.6; the other implications
  are trivial.\<close>

lemma conv_mod_comp:
  assumes "R\<^sub>1 \<subseteq> \<^bold>\<approx>" and "R\<^sub>2 \<subseteq> \<^bold>\<approx>"
  shows "R\<^sub>1 O R\<^sub>2 \<subseteq> \<^bold>\<approx>"
  using assms by (auto intro: rtrancl_trans)

lemma CR_mod_imp_ACR_mod:
  assumes CR_mod
  shows ACR_mod
proof -
  have "\<^sup>*\<^bold>\<leftarrow> \<subseteq> \<^bold>\<approx>" and "\<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<approx>"
    by (rule rtrancl_mono, blast)+
  moreover have "\<^bold>\<sim> \<subseteq> \<^bold>\<approx>" by blast
  ultimately have "\<^sup>*\<^bold>\<leftarrow> O \<^bold>\<sim> O \<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<approx>" by (intro conv_mod_comp)
  then show ?thesis using assms unfolding CR_mod_def ACR_mod_def by blast
qed

lemma ACR_mod_imp_CON_mod:
  assumes ACR_mod
  shows CON_mod
  using assms unfolding ACR_mod_def CON_mod_def by blast

lemma CON_mod_imp_LCON_mod:
  assumes CON_mod
  shows LCON_mod
  using assms unfolding CON_mod_def LCON_mod_def by blast

lemma SLCON_mod_imp_LCON_mod:
  assumes SLCON_mod
  shows LCON_mod
  using assms unfolding SLCON_mod_def LCON_mod_def by blast

text \<open>Proposition 2.5.4 (the coherence hierarchy). The first implication
  \<open>SCOM \<Rightarrow> COM\<close> is Lemma 2.5.5 below; the other ones are trivial.\<close>

lemma COM_imp_SCOH:
  assumes "COM H"
  shows "SCOH H"
proof -
  have "H O \<^bold>\<rightarrow>\<^sup>* O \<^bold>\<sim> \<subseteq> \<^bold>\<rightarrow>\<^sup>* O \<^bold>\<sim> O \<^bold>\<sim>"
    using assms unfolding COM_def by blast
  also have "\<dots> \<subseteq> \<^bold>\<down>\<^sub>\<sim>" by (auto intro: rtrancl_trans)
  finally show ?thesis unfolding SCOH_def .
qed

lemma SCOH_imp_COH:
  assumes "SCOH H"
  shows "COH H"
  using assms unfolding SCOH_def COH_def by blast

lemma COH_imp_LCOH:
  assumes "COH H"
  shows "LCOH H"
  using assms unfolding COH_def LCOH_def by blast

lemma LCMU_imp_LCOH:
  assumes "LCMU H"
  shows "LCOH H"
proof -
  have "\<^bold>\<rightarrow>\<^sup>+ O \<^bold>\<sim> \<subseteq> \<^bold>\<down>\<^sub>\<sim>" by auto
  then show ?thesis using assms unfolding LCMU_def LCOH_def by (rule order_trans[rotated])
qed

text \<open>Lemma 2.5.5 (1)\<close>

lemma COM_E_iff_COM_sim:
  shows "COM \<^bold>\<turnstile>\<^bold>\<stileturn> \<longleftrightarrow> COM \<^bold>\<sim>"
proof
  assume com: "COM \<^bold>\<turnstile>\<^bold>\<stileturn>"
  have "\<exists>d. a \<rightarrow>\<^sup>* d \<and> (d, c) \<in> \<^bold>\<sim>" if "(a, b) \<in> \<^bold>\<sim>" and "b \<rightarrow>\<^sup>* c" for a b c
    using that
  proof (induction arbitrary: c rule: converse_rtrancl_induct)
    case base
    then show ?case by blast
  next
    case (step a a')
    then obtain d where "a' \<rightarrow>\<^sup>* d" and "(d, c) \<in> \<^bold>\<sim>" by blast
    then obtain e where "a \<rightarrow>\<^sup>* e" and "(e, d) \<in> \<^bold>\<sim>"
      using com step(1) unfolding COM_def by blast
    then show ?case using \<open>(d, c) \<in> \<^bold>\<sim>\<close> by (blast intro: sim_trans)
  qed
  then show "COM \<^bold>\<sim>" unfolding COM_def by blast
next
  assume "COM \<^bold>\<sim>"
  then show "COM \<^bold>\<turnstile>\<^bold>\<stileturn>" unfolding COM_def by blast
qed

text \<open>Lemma 2.5.5 (2). As in the book, we prove \<open>SCOM\<^sub>\<turnstile>\<^sub>\<stileturn> \<Rightarrow> COM\<^sub>\<sim>\<close>: first
  \<open>a \<sim> b \<rightarrow> c \<Rightarrow> a \<rightarrow>\<^sup>= d \<sim> c\<close> by induction on the number of \<open>\<turnstile>\<stileturn>\<close>-steps, then
  \<open>a \<sim> b \<rightarrow>\<^sup>* c \<Rightarrow> a \<rightarrow>\<^sup>* d \<sim> c\<close> by induction on the number of \<open>\<rightarrow>\<close>-steps.\<close>

lemma SCOM_imp_COM:
  assumes "SCOM \<^bold>\<turnstile>\<^bold>\<stileturn>"
  shows "COM \<^bold>\<turnstile>\<^bold>\<stileturn>"
proof -
  have one: "\<exists>d. a \<rightarrow>\<^sup>= d \<and> (d, c) \<in> \<^bold>\<sim>" if "(a, b) \<in> \<^bold>\<sim>" and "b \<rightarrow> c" for a b c
    using that
  proof (induction rule: converse_rtrancl_induct)
    case base
    then show ?case by blast
  next
    case (step a b\<^sub>1)
    then obtain b\<^sub>2 where "b\<^sub>1 \<rightarrow>\<^sup>= b\<^sub>2" and "(b\<^sub>2, c) \<in> \<^bold>\<sim>" by blast
    show ?case
    proof (cases "b\<^sub>1 = b\<^sub>2")
      case True
      then have "(a, c) \<in> \<^bold>\<sim>"
        using step(1) \<open>(b\<^sub>2, c) \<in> \<^bold>\<sim>\<close> by (blast intro: converse_rtrancl_into_rtrancl)
      then show ?thesis by blast
    next
      case False
      then have "b\<^sub>1 \<rightarrow> b\<^sub>2" using \<open>b\<^sub>1 \<rightarrow>\<^sup>= b\<^sub>2\<close> by blast
      then obtain b\<^sub>3 where "a \<rightarrow>\<^sup>= b\<^sub>3" and "(b\<^sub>3, b\<^sub>2) \<in> \<^bold>\<sim>"
        using assms step(1) unfolding SCOM_def by blast
      then show ?thesis using \<open>(b\<^sub>2, c) \<in> \<^bold>\<sim>\<close> by (blast intro: sim_trans)
    qed
  qed
  have "\<exists>d. a \<rightarrow>\<^sup>* d \<and> (d, c) \<in> \<^bold>\<sim>" if "(a, b) \<in> \<^bold>\<sim>" and "b \<rightarrow>\<^sup>* c" for a b c
    using that(2)
  proof (induction rule: rtrancl_induct)
    case base
    then show ?case using that(1) by blast
  next
    case (step c c')
    then obtain d where "a \<rightarrow>\<^sup>* d" and "(d, c) \<in> \<^bold>\<sim>" by blast
    then obtain d' where "d \<rightarrow>\<^sup>= d'" and "(d', c') \<in> \<^bold>\<sim>"
      using one step(2) by blast
    then show ?case using \<open>a \<rightarrow>\<^sup>* d\<close>
      by (metis Un_iff pair_in_Id_conv rtrancl.rtrancl_into_rtrancl)
  qed
  then have "COM \<^bold>\<sim>" unfolding COM_def by blast
  then show ?thesis using COM_E_iff_COM_sim by simp
qed

text \<open>Proposition 2.5.6\<close>

lemma SCOH_simD:
  assumes "SCOH \<^bold>\<sim>" and "(a, b) \<in> \<^bold>\<sim>" and "b \<rightarrow>\<^sup>* c" and "(c, d) \<in> \<^bold>\<sim>"
  shows "\<exists>e f. a \<rightarrow>\<^sup>* e \<and> (e, f) \<in> \<^bold>\<sim> \<and> d \<rightarrow>\<^sup>* f"
  using assms unfolding SCOH_def join_mod_iff[symmetric] by blast

lemma CR_mod_imp_diamond_mod:
  assumes CR_mod
  shows diamond_mod
proof -
  have "\<^sup>*\<^bold>\<leftarrow> \<subseteq> \<^bold>\<approx>" and "\<^bold>\<rightarrow>\<^sup>* \<subseteq> \<^bold>\<approx>"
    by (rule rtrancl_mono, blast)+
  moreover have "\<^bold>\<sim> \<subseteq> \<^bold>\<approx>" by blast
  ultimately have "\<^bold>\<sim> O \<^sup>*\<^bold>\<leftarrow> O \<^bold>\<rightarrow>\<^sup>* O \<^bold>\<sim> \<subseteq> \<^bold>\<approx>" by (intro conv_mod_comp)
  then show ?thesis using assms unfolding CR_mod_def diamond_mod_def by blast
qed

lemma diamond_mod_imp_CON_mod:
  assumes diamond_mod
  shows CON_mod
  using assms unfolding diamond_mod_def CON_mod_def by blast

lemma diamond_mod_imp_SCOH:
  assumes diamond_mod
  shows "SCOH \<^bold>\<sim>"
  using assms unfolding diamond_mod_def SCOH_def by blast

lemma CON_mod_SCOH_imp_CR_mod:
  assumes CON_mod and "SCOH \<^bold>\<sim>"
  shows CR_mod
proof -
  have "(a, b) \<in> \<^bold>\<down>\<^sub>\<sim>" if "(a, b) \<in> \<^bold>\<approx>" for a b
    using that
  proof (induction rule: rtrancl_induct)
    case base
    then show ?case by blast
  next
    case (step b' b)
    then obtain c d where ac: "a \<rightarrow>\<^sup>* c" and cd: "(c, d) \<in> \<^bold>\<sim>" and b'd: "b' \<rightarrow>\<^sup>* d"
      unfolding join_mod_iff by blast
    consider (i) "(b', b) \<in> \<^bold>\<sim>" | (ii) "b' \<rightarrow> b" | (iii) "b \<rightarrow> b'"
      using step(2) by blast
    then show ?case
    proof cases
      case i
      obtain f e where "b \<rightarrow>\<^sup>* f" and "(f, e) \<in> \<^bold>\<sim>" and "c \<rightarrow>\<^sup>* e"
        using SCOH_simD[OF assms(2) sim_sym[OF i] b'd sim_sym[OF cd]] by blast
      then show ?thesis
        unfolding join_mod_iff using ac sim_sym by (blast intro: rtrancl_trans)
    next
      case ii
      have "(d, b) \<in> \<^sup>*\<^bold>\<leftarrow> O \<^bold>\<rightarrow>\<^sup>*"
        using b'd ii by (auto simp: rtrancl_converse)
      then have "(d, b) \<in> \<^bold>\<down>\<^sub>\<sim>" using assms(1) unfolding CON_mod_def by blast
      then obtain e f where "d \<rightarrow>\<^sup>* e" and "(e, f) \<in> \<^bold>\<sim>" and "b \<rightarrow>\<^sup>* f"
        unfolding join_mod_iff by blast
      moreover obtain g h where "c \<rightarrow>\<^sup>* g" and "(g, h) \<in> \<^bold>\<sim>" and "f \<rightarrow>\<^sup>* h"
        using SCOH_simD[OF assms(2) cd \<open>d \<rightarrow>\<^sup>* e\<close> \<open>(e, f) \<in> \<^bold>\<sim>\<close>] by blast
      ultimately show ?thesis
        unfolding join_mod_iff using ac by (blast intro: rtrancl_trans)
    next
      case iii
      then show ?thesis
        unfolding join_mod_iff using ac cd b'd by (blast intro: converse_rtrancl_into_rtrancl)
    qed
  qed
  then show ?thesis unfolding CR_mod_def by auto
qed

proposition CR_mod_equivalences:
  shows "CR_mod \<longleftrightarrow> diamond_mod" and "diamond_mod \<longleftrightarrow> CON_mod \<and> SCOH \<^bold>\<sim>"
  using CR_mod_imp_diamond_mod diamond_mod_imp_CON_mod diamond_mod_imp_SCOH
    CON_mod_SCOH_imp_CR_mod by blast+

text \<open>The remaining equivalence of Proposition 2.5.3.\<close>

lemma diamond_mod_iff_CR_mod:
  shows "diamond_mod \<longleftrightarrow> CR_mod"
  using CR_mod_equivalences(1) by simp

text \<open>Lemma 2.5.7\<close>

lemma WN_COH_imp_SCOH:
  assumes is_normalizing and "COH \<^bold>\<sim>"
  shows "SCOH \<^bold>\<sim>"
proof -
  have "(a, d) \<in> \<^bold>\<down>\<^sub>\<sim>"
    if ab: "(a, b) \<in> \<^bold>\<sim>" and bc: "b \<rightarrow>\<^sup>* c" and cd: "(c, d) \<in> \<^bold>\<sim>" for a b c d
  proof -
    obtain c' where "c' \<in> nf(c)"
      using assms(1) unfolding is_normalizing_def by blast
    then have cc': "c \<rightarrow>\<^sup>* c'" and nf_c': "c' \<in> NF(\<^bold>\<rightarrow>)"
      unfolding normal_form_def normal_forms_wrt_def is_reducible_wrt_def by auto
    have coh: "\<exists>e. x \<rightarrow>\<^sup>* e \<and> (e, c') \<in> \<^bold>\<sim>" if "(x, y) \<in> \<^bold>\<sim>" and "y \<rightarrow>\<^sup>* c'" for x y
    proof -
      have "(x, c') \<in> \<^bold>\<sim> O \<^bold>\<rightarrow>\<^sup>*" using that by blast
      then have "(x, c') \<in> \<^bold>\<down>\<^sub>\<sim>" using assms(2) unfolding COH_def by blast
      then obtain e e' where "x \<rightarrow>\<^sup>* e" and "(e, e') \<in> \<^bold>\<sim>" and "c' \<rightarrow>\<^sup>* e'"
        unfolding join_mod_iff by blast
      with nf_star_eq[OF nf_c' \<open>c' \<rightarrow>\<^sup>* e'\<close>] show ?thesis by blast
    qed
    have "b \<rightarrow>\<^sup>* c'" using bc cc' by (rule rtrancl_trans)
    obtain e where "a \<rightarrow>\<^sup>* e" and "(e, c') \<in> \<^bold>\<sim>"
      using coh[OF ab \<open>b \<rightarrow>\<^sup>* c'\<close>] by blast
    moreover obtain f where "d \<rightarrow>\<^sup>* f" and "(f, c') \<in> \<^bold>\<sim>"
      using coh[OF sim_sym[OF cd] cc'] by blast
    ultimately show ?thesis
      unfolding join_mod_iff by (meson sim_sym sim_trans)
  qed
  then show ?thesis unfolding SCOH_def by blast
qed

lemma WN_CON_COH_imp_CR_mod:
  assumes is_normalizing and CON_mod and "COH \<^bold>\<sim>"
  shows CR_mod
  using CON_mod_SCOH_imp_CR_mod WN_COH_imp_SCOH assms by blast

lemma ACR_mod_imp_COH:
  assumes ACR_mod
  shows "COH \<^bold>\<sim>"
  using assms unfolding ACR_mod_def COH_def by blast

lemma WN_ACR_imp_CR_mod:
  assumes is_normalizing and ACR_mod
  shows CR_mod
  using WN_CON_COH_imp_CR_mod ACR_mod_imp_CON_mod ACR_mod_imp_COH assms by blast

end

subsection \<open>Labelled reductions and the lexicographic maximum measure\<close>

text \<open>An ARS \<open>(A, {\<rightarrow>\<^sub>\<alpha>}\<^sub>\<alpha>\<^sub>\<in>\<^sub>I)\<close> is a family \<open>R :: 'i \<Rightarrow> 'a rel\<close>. The label of a finite
  reduction sequence is the string (list) of the labels of its steps; \<open>steps R \<sigma>\<close> is the
  relation \<open>\<rightarrow>\<^sub>\<sigma>\<close> of reductions with label \<open>\<sigma>\<close>.\<close>

fun steps :: "('i \<Rightarrow> 'a rel) \<Rightarrow> 'i list \<Rightarrow> 'a rel" where
  "steps R [] = Id"
| "steps R (\<alpha> # \<sigma>) = R \<alpha> O steps R \<sigma>"

lemma steps_append: "steps R (\<sigma> @ \<tau>) = steps R \<sigma> O steps R \<tau>"
  by (induction \<sigma>) auto

lemma steps_imp_rtrancl:
  assumes "set \<sigma> \<subseteq> I" and "(a, b) \<in> steps R \<sigma>"
  shows "(a, b) \<in> (\<Union>\<alpha>\<in>I. R \<alpha>)\<^sup>*"
  using assms
proof (induction \<sigma> arbitrary: a)
  case Nil
  then show ?case by simp
next
  case (Cons \<alpha> \<sigma>)
  then obtain a' where "(a, a') \<in> R \<alpha>" and "(a', b) \<in> steps R \<sigma>" by auto
  moreover have "(a, a') \<in> (\<Union>\<alpha>\<in>I. R \<alpha>)" using Cons.prems(1) \<open>(a, a') \<in> R \<alpha>\<close> by auto
  moreover have "(a', b) \<in> (\<Union>\<alpha>\<in>I. R \<alpha>)\<^sup>*"
    using Cons.IH Cons.prems(1) \<open>(a', b) \<in> steps R \<sigma>\<close> by simp
  ultimately show ?case by (meson converse_rtrancl_into_rtrancl)
qed

lemma rtrancl_imp_steps:
  assumes "(a, b) \<in> (\<Union>\<alpha>\<in>I. R \<alpha>)\<^sup>*"
  shows "\<exists>\<sigma>. set \<sigma> \<subseteq> I \<and> (a, b) \<in> steps R \<sigma>"
  using assms
proof (induction rule: converse_rtrancl_induct)
  case base
  have "(b, b) \<in> steps R []" by simp
  then show ?case by (metis empty_set empty_subsetI)
next
  case (step a a')
  then obtain \<alpha> \<sigma> where "\<alpha> \<in> I" "(a, a') \<in> R \<alpha>" "set \<sigma> \<subseteq> I" "(a', b) \<in> steps R \<sigma>" by blast
  then have "set (\<alpha> # \<sigma>) \<subseteq> I \<and> (a, b) \<in> steps R (\<alpha> # \<sigma>)" by auto
  then show ?case by blast
qed

text \<open>Definition 2.5.8. A well-founded partial ordering \<open>\<succ>\<close> on \<open>I\<close> is a relation \<open>gt\<close>
  with \<open>(\<alpha>, \<beta>) \<in> gt\<close> meaning \<open>\<alpha> \<succ> \<beta>\<close>. Multisets are those of \<open>HOL-Library\<close>; the
  multiset extension \<open>\<succ>\<^sub>m\<^sub>u\<^sub>l\<close> of \<open>\<succ>\<close> is \<open>(mult (gt\<inverse>))\<inverse>\<close>.\<close>

definition down :: "'i rel \<Rightarrow> 'i \<Rightarrow> 'i set" where
  "down gt \<alpha> = {\<beta>. (\<alpha>, \<beta>) \<in> gt}"

definition down_mset :: "'i rel \<Rightarrow> 'i multiset \<Rightarrow> 'i set" where
  "down_mset gt M = (\<Union>\<alpha>\<in>set_mset M. down gt \<alpha>)"

definition down_list :: "'i rel \<Rightarrow> 'i list \<Rightarrow> 'i set" where
  "down_list gt \<sigma> = down_mset gt (mset \<sigma>)"

fun lmm :: "'i rel \<Rightarrow> 'i list \<Rightarrow> 'i multiset" where
  "lmm gt [] = {#}"
| "lmm gt (\<alpha> # \<sigma>) = {#\<alpha>#} + filter_mset (\<lambda>\<beta>. \<beta> \<notin> down gt \<alpha>) (lmm gt \<sigma>)"

text \<open>The examples of the book, for the natural ordering on \<open>I = {1, 2, 3, 4}\<close>.\<close>

lemma "lmm {(m, n). m > (n::nat)} [1, 3, 2, 3, 4, 3] = {#1, 3, 3, 4#}"
  by (simp add: down_def)

lemma "lmm {(m, n). m > (n::nat)} [2, 1, 1] = {#2#}"
  by (simp add: down_def)

text \<open>The two properties of the measure used in the proof of Theorem 2.5.10:
  \<open>\<parallel>\<beta>\<tau>\<parallel> \<succeq>\<^sub>m\<^sub>u\<^sub>l \<parallel>\<beta>\<parallel>\<close> and \<open>\<parallel>\<beta>\<tau>\<parallel> \<succ>\<^sub>m\<^sub>u\<^sub>l \<parallel>\<tau>\<parallel>\<close>.\<close>

lemma lmm_Cons_ge_single: "(lmm gt [\<beta>], lmm gt (\<beta> # \<tau>)) \<in> (mult (gt\<inverse>))\<^sup>="
proof (cases "filter_mset (\<lambda>x. x \<notin> down gt \<beta>) (lmm gt \<tau>) = {#}")
  case True
  then show ?thesis by simp
next
  case False
  then show ?thesis
    using one_step_implies_mult[of _ "{#}" "gt\<inverse>" "{#\<beta>#}"] by simp
qed

lemma lmm_Cons_gt: "(lmm gt \<tau>, lmm gt (\<beta> # \<tau>)) \<in> mult (gt\<inverse>)"
proof -
  let ?F = "filter_mset (\<lambda>x. x \<notin> down gt \<beta>) (lmm gt \<tau>)"
  let ?G = "filter_mset (\<lambda>x. x \<in> down gt \<beta>) (lmm gt \<tau>)"
  have "lmm gt \<tau> = ?F + ?G" by (metis multiset_partition add.commute)
  moreover have "(?F + ?G, ?F + {#\<beta>#}) \<in> mult (gt\<inverse>)"
    by (rule one_step_implies_mult) (auto simp: down_def)
  ultimately show ?thesis by (simp add: add.commute)
qed

lemma mult_refl_trans:
  assumes "(M, N) \<in> (mult r)\<^sup>=" and "(N, K) \<in> (mult r)\<^sup>="
  shows "(M, K) \<in> (mult r)\<^sup>="
  using assms unfolding mult_def by (auto intro: trancl_trans)

subsection \<open>Commutation modulo and Theorem 2.5.10\<close>

text \<open>Definition 2.5.9. Here \<open>S\<close> is the equivalence \<open>\<sim>\<close>.\<close>

definition subcommutes_mod :: "'a rel \<Rightarrow> 'a rel \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "subcommutes_mod S R\<^sub>\<alpha> R\<^sub>\<beta> \<equiv> R\<^sub>\<alpha>\<inverse> O R\<^sub>\<beta> \<subseteq> R\<^sub>\<beta>\<^sup>= O S O (R\<^sub>\<alpha>\<^sup>=)\<inverse>"

definition commutes_mod :: "'a rel \<Rightarrow> 'a rel \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "commutes_mod S R\<^sub>\<alpha> R\<^sub>\<beta> \<equiv> subcommutes_mod S (R\<^sub>\<alpha>\<^sup>*) (R\<^sub>\<beta>\<^sup>*)"

lemma commutes_mod_iff:
  "commutes_mod S R\<^sub>\<alpha> R\<^sub>\<beta> \<longleftrightarrow> (R\<^sub>\<alpha>\<^sup>*)\<inverse> O R\<^sub>\<beta>\<^sup>* \<subseteq> R\<^sub>\<beta>\<^sup>* O S O (R\<^sub>\<alpha>\<^sup>*)\<inverse>"
  unfolding commutes_mod_def subcommutes_mod_def by simp

text \<open>Theorem 2.5.10. The ARS is \<open>(A, {\<rightarrow>\<^sub>\<alpha>}\<^sub>\<alpha>\<^sub>\<in>\<^sub>I, \<sim>)\<close> with \<open>\<sim> = E\<^sup>*\<close> for a symmetric
  \<open>E\<close>, and \<open>\<succ>\<close> is well-founded (the proof does not need that it is a partial ordering).
  The three diagrams of Figure 2.11 are the assumptions \<open>diag_i\<close>, \<open>diag_ii\<close> and
  \<open>diag_iii\<close>; vertical labels are taken from \<open>I\<^sub>v\<close>, horizontal ones from \<open>I\<^sub>h\<close>.\<close>

locale labelled_ARS_mod =
  fixes R :: "'i \<Rightarrow> 'a rel" and E :: "'a rel" and gt :: "'i rel" and I\<^sub>v I\<^sub>h :: "'i set"
  assumes sym_E: "sym E" and wf_gt: "wf (gt\<inverse>)"
    and diag_i: "\<And>\<alpha> \<beta> a b c. \<alpha> \<in> I\<^sub>v \<Longrightarrow> \<beta> \<in> I\<^sub>h \<Longrightarrow> (a, b) \<in> R \<alpha> \<Longrightarrow> (a, c) \<in> R \<beta> \<Longrightarrow>
      \<exists>\<tau>' \<sigma>' d e. set \<tau>' \<subseteq> I\<^sub>h \<and> set \<sigma>' \<subseteq> I\<^sub>v \<and> (b, d) \<in> steps R \<tau>' \<and> (d, e) \<in> E\<^sup>* \<and>
        (c, e) \<in> steps R \<sigma>' \<and> (lmm gt \<tau>', lmm gt [\<beta>]) \<in> (mult (gt\<inverse>))\<^sup>="
    and diag_ii: "\<And>\<sigma> y x q p. set \<sigma> \<subseteq> I\<^sub>v \<Longrightarrow> (y, x) \<in> E\<^sup>* \<Longrightarrow> (x, q) \<in> steps R \<sigma> \<Longrightarrow>
      (q, p) \<in> E\<^sup>* \<Longrightarrow> \<exists>\<sigma>' \<tau>' r t. set \<sigma>' \<subseteq> I\<^sub>v \<and> set \<tau>' \<subseteq> I\<^sub>h \<and>
        (y, r) \<in> steps R \<sigma>' \<and> (r, t) \<in> E\<^sup>* \<and> (p, t) \<in> steps R \<tau>'"
    and diag_iii: "\<And>\<tau> w x y z. set \<tau> \<subseteq> I\<^sub>h \<Longrightarrow> (w, x) \<in> E\<^sup>* \<Longrightarrow> (x, y) \<in> steps R \<tau> \<Longrightarrow>
      (y, z) \<in> E\<^sup>* \<Longrightarrow> \<exists>\<tau>' \<sigma>' v u. set \<tau>' \<subseteq> I\<^sub>h \<and> set \<sigma>' \<subseteq> I\<^sub>v \<and>
        (w, v) \<in> steps R \<tau>' \<and> (v, u) \<in> E\<^sup>* \<and> (z, u) \<in> steps R \<sigma>'"
begin

lemma E_rtrancl_sym: "(x, y) \<in> E\<^sup>* \<Longrightarrow> (y, x) \<in> E\<^sup>*"
  using sym_E sym_rtrancl by (metis symD)

text \<open>Theorem 2.5.10 (1)\<close>

theorem labelled_commutes_mod:
  shows "commutes_mod (E\<^sup>*) (\<Union>\<alpha>\<in>I\<^sub>v. R \<alpha>) (\<Union>\<beta>\<in>I\<^sub>h. R \<beta>)"
proof -
  let ?R\<^sub>v = "\<Union>\<alpha>\<in>I\<^sub>v. R \<alpha>" and ?R\<^sub>h = "\<Union>\<beta>\<in>I\<^sub>h. R \<beta>"
  let ?J = "?R\<^sub>h\<^sup>* O E\<^sup>* O (?R\<^sub>v\<^sup>*)\<inverse>"
  \<comment> \<open>\<open>(\<parallel>\<tau>\<parallel>, |\<sigma>|) >\<^sub>l\<^sub>e\<^sub>x (\<parallel>\<tau>'\<parallel>, |\<sigma>'|)\<close>, for horizontal \<open>\<tau>\<close> and vertical \<open>\<sigma>\<close>\<close>
  define r where "r = inv_image (mult (gt\<inverse>) <*lex*> less_than)
    (\<lambda>(\<tau> :: 'i list, \<sigma> :: 'i list). (lmm gt \<tau>, length \<sigma>))"
  have "wf r" unfolding r_def using wf_gt by (intro wf_inv_image wf_lex_prod wf_mult wf_less_than)
  have main: "(b, c) \<in> ?J"
    if "set \<sigma> \<subseteq> I\<^sub>v" and "set \<tau> \<subseteq> I\<^sub>h" and "(a, b) \<in> steps R \<sigma>" and "(a, c) \<in> steps R \<tau>"
    for \<tau> \<sigma> a b c
    using \<open>wf r\<close> that
  proof (induction "(\<tau>, \<sigma>)" arbitrary: \<tau> \<sigma> a b c rule: wf_induct_rule)
    case less
    note \<sigma>I = less.prems(1) and \<tau>I = less.prems(2)
      and ab = less.prems(3) and ac = less.prems(4)
    have IH: "(b', c') \<in> ?J"
      if "((\<tau>', \<sigma>'), (\<tau>, \<sigma>)) \<in> r" and "set \<sigma>' \<subseteq> I\<^sub>v" and "set \<tau>' \<subseteq> I\<^sub>h"
        and "(a', b') \<in> steps R \<sigma>'" and "(a', c') \<in> steps R \<tau>'" for \<tau>' \<sigma>' a' b' c'
      using less.hyps[OF that] .
    show ?case
    proof (cases \<sigma>)
      case Nil
      then have "b = a" using ab by simp
      moreover have "(a, c) \<in> ?R\<^sub>h\<^sup>*" using steps_imp_rtrancl[OF \<tau>I ac] .
      ultimately show ?thesis by blast
    next
      case \<sigma>: (Cons \<alpha> \<sigma>\<^sub>1)
      show ?thesis
      proof (cases \<tau>)
        case Nil
        then have "c = a" using ac by simp
        moreover have "(a, b) \<in> ?R\<^sub>v\<^sup>*" using steps_imp_rtrancl[OF \<sigma>I ab] .
        ultimately show ?thesis by blast
      next
        case \<tau>: (Cons \<beta> \<tau>\<^sub>1)
        obtain a\<^sub>1 where aa\<^sub>1: "(a, a\<^sub>1) \<in> R \<alpha>" and a\<^sub>1b: "(a\<^sub>1, b) \<in> steps R \<sigma>\<^sub>1"
          using ab \<sigma> by auto
        obtain a\<^sub>2 where aa\<^sub>2: "(a, a\<^sub>2) \<in> R \<beta>" and a\<^sub>2c: "(a\<^sub>2, c) \<in> steps R \<tau>\<^sub>1"
          using ac \<tau> by auto
        have \<alpha>: "\<alpha> \<in> I\<^sub>v" and \<sigma>\<^sub>1I: "set \<sigma>\<^sub>1 \<subseteq> I\<^sub>v" using \<sigma>I \<sigma> by auto
        have \<beta>: "\<beta> \<in> I\<^sub>h" and \<tau>\<^sub>1I: "set \<tau>\<^sub>1 \<subseteq> I\<^sub>h" using \<tau>I \<tau> by auto
        \<comment> \<open>(1): Figure 2.11(i)\<close>
        obtain \<nu> \<sigma>\<^sub>2 d\<^sub>1 e\<^sub>1 where \<nu>I: "set \<nu> \<subseteq> I\<^sub>h" and \<sigma>\<^sub>2I: "set \<sigma>\<^sub>2 \<subseteq> I\<^sub>v"
          and a\<^sub>1d\<^sub>1: "(a\<^sub>1, d\<^sub>1) \<in> steps R \<nu>" and d\<^sub>1e\<^sub>1: "(d\<^sub>1, e\<^sub>1) \<in> E\<^sup>*"
          and a\<^sub>2e\<^sub>1: "(a\<^sub>2, e\<^sub>1) \<in> steps R \<sigma>\<^sub>2"
          and \<nu>\<beta>: "(lmm gt \<nu>, lmm gt [\<beta>]) \<in> (mult (gt\<inverse>))\<^sup>="
          using diag_i[OF \<alpha> \<beta> aa\<^sub>1 aa\<^sub>2] by blast
        \<comment> \<open>(2): induction hypothesis, since \<open>\<parallel>\<beta>\<tau>\<^sub>1\<parallel> \<succeq>\<^sub>m\<^sub>u\<^sub>l \<parallel>\<beta>\<parallel> \<succeq>\<^sub>m\<^sub>u\<^sub>l \<parallel>\<nu>\<parallel>\<close> and \<open>|\<alpha>\<sigma>\<^sub>1| > |\<sigma>\<^sub>1|\<close>\<close>
        have "(lmm gt \<nu>, lmm gt \<tau>) \<in> (mult (gt\<inverse>))\<^sup>="
          using mult_refl_trans[OF \<nu>\<beta> lmm_Cons_ge_single] \<tau> by simp
        then have r\<^sub>2: "((\<nu>, \<sigma>\<^sub>1), (\<tau>, \<sigma>)) \<in> r" unfolding r_def using \<sigma> by auto
        have "(b, d\<^sub>1) \<in> ?J" by (rule IH[OF r\<^sub>2 \<sigma>\<^sub>1I \<nu>I a\<^sub>1b a\<^sub>1d\<^sub>1])
        then obtain p\<^sub>1 q\<^sub>1 where bp\<^sub>1: "(b, p\<^sub>1) \<in> ?R\<^sub>h\<^sup>*" and p\<^sub>1q\<^sub>1: "(p\<^sub>1, q\<^sub>1) \<in> E\<^sup>*"
          and d\<^sub>1q\<^sub>1: "(d\<^sub>1, q\<^sub>1) \<in> ?R\<^sub>v\<^sup>*" by blast
        \<comment> \<open>(3): Figure 2.11(ii)\<close>
        obtain \<sigma>\<^sub>d where "set \<sigma>\<^sub>d \<subseteq> I\<^sub>v" and "(d\<^sub>1, q\<^sub>1) \<in> steps R \<sigma>\<^sub>d"
          using rtrancl_imp_steps[OF d\<^sub>1q\<^sub>1] by blast
        then obtain \<sigma>\<^sub>3 \<tau>\<^sub>3 r\<^sub>1 t where \<sigma>\<^sub>3I: "set \<sigma>\<^sub>3 \<subseteq> I\<^sub>v" and \<tau>\<^sub>3I: "set \<tau>\<^sub>3 \<subseteq> I\<^sub>h"
          and e\<^sub>1r\<^sub>1: "(e\<^sub>1, r\<^sub>1) \<in> steps R \<sigma>\<^sub>3" and r\<^sub>1t: "(r\<^sub>1, t) \<in> E\<^sup>*"
          and p\<^sub>1t: "(p\<^sub>1, t) \<in> steps R \<tau>\<^sub>3"
          using diag_ii[of \<sigma>\<^sub>d e\<^sub>1 d\<^sub>1 q\<^sub>1 p\<^sub>1] E_rtrancl_sym[OF d\<^sub>1e\<^sub>1] E_rtrancl_sym[OF p\<^sub>1q\<^sub>1]
          by blast
        \<comment> \<open>(4): induction hypothesis, since \<open>\<parallel>\<beta>\<tau>\<^sub>1\<parallel> \<succ>\<^sub>m\<^sub>u\<^sub>l \<parallel>\<tau>\<^sub>1\<parallel>\<close>\<close>
        have r\<^sub>4: "((\<tau>\<^sub>1, \<sigma>\<^sub>2 @ \<sigma>\<^sub>3), (\<tau>, \<sigma>)) \<in> r"
          unfolding r_def using lmm_Cons_gt[of gt \<tau>\<^sub>1 \<beta>] \<tau> by simp
        have a\<^sub>2r\<^sub>1: "(a\<^sub>2, r\<^sub>1) \<in> steps R (\<sigma>\<^sub>2 @ \<sigma>\<^sub>3)"
          using a\<^sub>2e\<^sub>1 e\<^sub>1r\<^sub>1 by (auto simp: steps_append)
        have \<sigma>\<^sub>2\<^sub>3I: "set (\<sigma>\<^sub>2 @ \<sigma>\<^sub>3) \<subseteq> I\<^sub>v" using \<sigma>\<^sub>2I \<sigma>\<^sub>3I by simp
        have "(r\<^sub>1, c) \<in> ?J" by (rule IH[OF r\<^sub>4 \<sigma>\<^sub>2\<^sub>3I \<tau>\<^sub>1I a\<^sub>2r\<^sub>1 a\<^sub>2c])
        then obtain x\<^sub>1 y\<^sub>1 where r\<^sub>1x\<^sub>1: "(r\<^sub>1, x\<^sub>1) \<in> ?R\<^sub>h\<^sup>*" and x\<^sub>1y\<^sub>1: "(x\<^sub>1, y\<^sub>1) \<in> E\<^sup>*"
          and cy\<^sub>1: "(c, y\<^sub>1) \<in> ?R\<^sub>v\<^sup>*" by blast
        \<comment> \<open>(5): Figure 2.11(iii)\<close>
        obtain \<tau>\<^sub>x where "set \<tau>\<^sub>x \<subseteq> I\<^sub>h" and "(r\<^sub>1, x\<^sub>1) \<in> steps R \<tau>\<^sub>x"
          using rtrancl_imp_steps[OF r\<^sub>1x\<^sub>1] by blast
        then obtain \<tau>\<^sub>5 \<sigma>\<^sub>5 v u where \<tau>\<^sub>5I: "set \<tau>\<^sub>5 \<subseteq> I\<^sub>h" and \<sigma>\<^sub>5I: "set \<sigma>\<^sub>5 \<subseteq> I\<^sub>v"
          and tv: "(t, v) \<in> steps R \<tau>\<^sub>5" and vu: "(v, u) \<in> E\<^sup>*" and y\<^sub>1u: "(y\<^sub>1, u) \<in> steps R \<sigma>\<^sub>5"
          using diag_iii[of \<tau>\<^sub>x t r\<^sub>1 x\<^sub>1 y\<^sub>1] E_rtrancl_sym[OF r\<^sub>1t] x\<^sub>1y\<^sub>1 by blast
        \<comment> \<open>pasting the diagrams\<close>
        have "(b, v) \<in> ?R\<^sub>h\<^sup>*"
          using bp\<^sub>1 steps_imp_rtrancl[OF \<tau>\<^sub>3I p\<^sub>1t] steps_imp_rtrancl[OF \<tau>\<^sub>5I tv]
          by (meson rtrancl_trans)
        moreover have "(c, u) \<in> ?R\<^sub>v\<^sup>*"
          using cy\<^sub>1 steps_imp_rtrancl[OF \<sigma>\<^sub>5I y\<^sub>1u] by (meson rtrancl_trans)
        ultimately show ?thesis using vu by blast
      qed
    qed
  qed
  show ?thesis unfolding commutes_mod_iff
  proof (rule subrelI)
    fix b c
    assume "(b, c) \<in> (?R\<^sub>v\<^sup>*)\<inverse> O ?R\<^sub>h\<^sup>*"
    then obtain a where "(a, b) \<in> ?R\<^sub>v\<^sup>*" and "(a, c) \<in> ?R\<^sub>h\<^sup>*" by blast
    then obtain \<sigma> \<tau> where \<sigma>: "set \<sigma> \<subseteq> I\<^sub>v" "(a, b) \<in> steps R \<sigma>"
      and \<tau>: "set \<tau> \<subseteq> I\<^sub>h" "(a, c) \<in> steps R \<tau>"
      using rtrancl_imp_steps by metis
    from main[OF \<sigma>(1) \<tau>(1) \<sigma>(2) \<tau>(2)] show "(b, c) \<in> ?J" .
  qed
qed

text \<open>Theorem 2.5.10 (2). As in the book: \<open>\<A>\<close> is \<open>SCOH\<^sub>\<sim>\<close> by Figure 2.11(iii), and
  \<open>CON\<^sub>\<sim>\<close> by part (1); hence it is \<open>CR\<^sub>\<sim>\<close> by Proposition 2.5.6.\<close>

theorem labelled_CR_mod:
  assumes v: "(\<Union>\<alpha>\<in>I\<^sub>v. R \<alpha>) = (\<Union>\<alpha>\<in>I. R \<alpha>)" and h: "(\<Union>\<beta>\<in>I\<^sub>h. R \<beta>) = (\<Union>\<alpha>\<in>I. R \<alpha>)"
  shows "ARS_mod.CR_mod (\<Union>\<alpha>\<in>I. R \<alpha>) E"
proof -
  let ?R = "\<Union>\<alpha>\<in>I. R \<alpha>"
  interpret A: ARS_mod ?R E by unfold_locales (rule sym_E)
  have "A.SCOH (E\<^sup>*)"
    unfolding A.SCOH_def
  proof (rule subrelI)
    fix w z
    assume "(w, z) \<in> E\<^sup>* O ?R\<^sup>* O E\<^sup>*"
    then obtain x y where "(w, x) \<in> E\<^sup>*" and "(x, y) \<in> ?R\<^sup>*" and "(y, z) \<in> E\<^sup>*"
      by blast
    moreover obtain \<tau> where "set \<tau> \<subseteq> I\<^sub>h" and "(x, y) \<in> steps R \<tau>"
      using rtrancl_imp_steps \<open>(x, y) \<in> ?R\<^sup>*\<close> h by metis
    ultimately obtain \<tau>' \<sigma>' v u where \<tau>'I: "set \<tau>' \<subseteq> I\<^sub>h" and \<sigma>'I: "set \<sigma>' \<subseteq> I\<^sub>v"
      and wv: "(w, v) \<in> steps R \<tau>'" and vu: "(v, u) \<in> E\<^sup>*" and zu: "(z, u) \<in> steps R \<sigma>'"
      using diag_iii by meson
    have "(w, v) \<in> ?R\<^sup>*" using steps_imp_rtrancl[OF \<tau>'I wv] h by simp
    moreover have "(z, u) \<in> ?R\<^sup>*" using steps_imp_rtrancl[OF \<sigma>'I zu] v by simp
    ultimately show "(w, z) \<in> A.join_mod" unfolding A.join_mod_iff using vu by blast
  qed
  moreover have A.CON_mod
    using labelled_commutes_mod v h
    unfolding commutes_mod_iff A.CON_mod_def by (simp add: rtrancl_converse)
  ultimately show ?thesis using A.CON_mod_SCOH_imp_CR_mod by blast
qed

end

lemma rtrancl_imp_steps_const:
  assumes "(a, b) \<in> R\<^sup>*"
  shows "\<exists>\<sigma>. set \<sigma> \<subseteq> {l} \<and> (a, b) \<in> steps (\<lambda>_. R) \<sigma>"
  using rtrancl_imp_steps[where I="{l}" and R="\<lambda>_. R"] assms by simp

lemma steps_const_imp_rtrancl:
  assumes "(a, b) \<in> steps (\<lambda>_. R) \<sigma>"
  shows "(a, b) \<in> R\<^sup>*"
  using assms by (induction \<sigma> arbitrary: a) (auto intro: converse_rtrancl_into_rtrancl)

context ARS_mod
begin

text \<open>Corollary 2.5.11. As in the book, the ARS \<open>\<B> = (A, \<langle>\<rightarrow>\<^sub>h, \<rightarrow>\<^sub>v\<rangle>, \<sim>)\<close> with
  \<open>\<rightarrow>\<^sub>h = \<rightarrow>\<^sub>v = \<rightarrow>\<close> and \<open>h \<succ> v\<close> satisfies the diagrams of Figure 2.11: \<open>SLCON\<^sub>\<sim>\<close>
  gives (i) and \<open>SCOH\<^sub>\<sim>\<close> gives (ii) and (iii). We take \<open>h = True\<close> and \<open>v = False\<close>.\<close>

corollary SLCON_SCOH_imp_CR_mod:
  assumes slcon: SLCON_mod and scoh: "SCOH \<^bold>\<sim>"
  shows CR_mod
proof -
  let ?R = "\<lambda>_ :: bool. \<^bold>\<rightarrow>"
  have "{(True, False)}\<inverse> \<subseteq> inv_image less_than (\<lambda>b :: bool. if b then 1 :: nat else 0)"
    by auto
  then have wf_B: "wf ({(True, False)}\<inverse>)"
    by (rule wf_subset[OF wf_inv_image[OF wf_less_than]])
  have d_i: "\<exists>\<tau>' \<sigma>' d e. set \<tau>' \<subseteq> {True} \<and> set \<sigma>' \<subseteq> {False} \<and>
      (b, d) \<in> steps ?R \<tau>' \<and> (d, e) \<in> \<^bold>\<sim> \<and> (c, e) \<in> steps ?R \<sigma>' \<and>
      (lmm {(True, False)} \<tau>', lmm {(True, False)} [\<beta>]) \<in> (mult ({(True, False)}\<inverse>))\<^sup>="
    if "\<alpha> \<in> {False}" and \<beta>: "\<beta> \<in> {True}" and ab: "a \<rightarrow> b" and ac: "a \<rightarrow> c"
    for \<alpha> \<beta> a b c
  proof -
    have "(b, c) \<in> \<^bold>\<leftarrow> O \<^bold>\<rightarrow>" using ab ac by blast
    then have "(b, c) \<in> \<^bold>\<rightarrow>\<^sup>= O \<^bold>\<sim> O \<^sup>*\<^bold>\<leftarrow>" using slcon unfolding SLCON_mod_def by blast
    then obtain d e where bd: "b \<rightarrow>\<^sup>= d" and de: "(d, e) \<in> \<^bold>\<sim>" and ce: "c \<rightarrow>\<^sup>* e"
      by (auto simp: rtrancl_converse)
    obtain \<sigma>' where "set \<sigma>' \<subseteq> {False}" and "(c, e) \<in> steps ?R \<sigma>'"
      using rtrancl_imp_steps_const[where l=False, OF ce] by blast
    moreover have "set (if b = d then [] else [True]) \<subseteq> {True}" by simp
    moreover have "(b, d) \<in> steps ?R (if b = d then [] else [True])" using bd by auto
    moreover have "(lmm {(True, False)} (if b = d then [] else [True]), lmm {(True, False)} [\<beta>])
        \<in> (mult ({(True, False)}\<inverse>))\<^sup>="
      using \<beta> one_step_implies_mult[of "{#True#}" "{#}" _ "{#}"] by auto
    ultimately show ?thesis using de by blast
  qed
  have d_ii: "\<exists>\<sigma>' \<tau>' r t. set \<sigma>' \<subseteq> {False} \<and> set \<tau>' \<subseteq> {True} \<and>
      (y, r) \<in> steps ?R \<sigma>' \<and> (r, t) \<in> \<^bold>\<sim> \<and> (p, t) \<in> steps ?R \<tau>'"
    if "set \<sigma> \<subseteq> {False}" and h1: "(y, x) \<in> \<^bold>\<sim>" and h2: "(x, q) \<in> steps ?R \<sigma>" and h3: "(q, p) \<in> \<^bold>\<sim>"
    for \<sigma> y x q p
  proof -
    obtain r t where "y \<rightarrow>\<^sup>* r" and "(r, t) \<in> \<^bold>\<sim>" and "p \<rightarrow>\<^sup>* t"
      using SCOH_simD[OF scoh h1 steps_const_imp_rtrancl[OF h2] h3] by blast
    then show ?thesis using rtrancl_imp_steps_const by metis
  qed
  have d_iii: "\<exists>\<tau>' \<sigma>' v u. set \<tau>' \<subseteq> {True} \<and> set \<sigma>' \<subseteq> {False} \<and>
      (w, v) \<in> steps ?R \<tau>' \<and> (v, u) \<in> \<^bold>\<sim> \<and> (z, u) \<in> steps ?R \<sigma>'"
    if "set \<tau> \<subseteq> {True}" and h1: "(w, x) \<in> \<^bold>\<sim>" and h2: "(x, y) \<in> steps ?R \<tau>" and h3: "(y, z) \<in> \<^bold>\<sim>"
    for \<tau> w x y z
  proof -
    obtain v u where "w \<rightarrow>\<^sup>* v" and "(v, u) \<in> \<^bold>\<sim>" and "z \<rightarrow>\<^sup>* u"
      using SCOH_simD[OF scoh h1 steps_const_imp_rtrancl[OF h2] h3] by blast
    then show ?thesis using rtrancl_imp_steps_const by metis
  qed
  interpret B: labelled_ARS_mod ?R E "{(True, False)}" "{False}" "{True}"
    by unfold_locales (fact sym_E wf_B d_i d_ii d_iii)+
  show ?thesis using B.labelled_CR_mod[of UNIV] by simp
qed

lemma join_modI: "a \<rightarrow>\<^sup>* c \<Longrightarrow> (c, d) \<in> \<^bold>\<sim> \<Longrightarrow> b \<rightarrow>\<^sup>* d \<Longrightarrow> (a, b) \<in> \<^bold>\<down>\<^sub>\<sim>"
  unfolding join_mod_iff by blast

lemma join_modE:
  assumes "(a, b) \<in> \<^bold>\<down>\<^sub>\<sim>"
  obtains c d where "a \<rightarrow>\<^sup>* c" and "(c, d) \<in> \<^bold>\<sim>" and "b \<rightarrow>\<^sup>* d"
  using assms unfolding join_mod_iff by blast

text \<open>Proposition 2.5.12 (Huet). As in the book, we show \<open>CON\<^sub>\<sim>\<close> and \<open>SCOH\<^sub>\<sim>\<close>:
  by induction on \<open>\<rightarrow>\<^sup>+\<close>, if (i) \<open>a \<^sup>*\<leftarrow> b \<rightarrow>\<^sup>* d\<close> or (ii) \<open>a \<sim> b \<rightarrow>\<^sup>* c \<sim> d\<close>, then
  \<open>a \<down>\<^sub>\<sim> d\<close>.\<close>

proposition SN_LCON_LCOH_imp_CR_mod:
  assumes is_terminating and LCON_mod and "LCOH \<^bold>\<sim>"
  shows CR_mod
proof -
  have "wf (\<^bold>\<leftarrow>\<^sup>+)"
    using terminating_is_wf[OF assms(1)] my_wf_eq by (simp add: wf_trancl)
  have main: "(\<forall>a d. b \<rightarrow>\<^sup>* a \<longrightarrow> b \<rightarrow>\<^sup>* d \<longrightarrow> (a, d) \<in> \<^bold>\<down>\<^sub>\<sim>) \<and>
      (\<forall>a c d. (a, b) \<in> \<^bold>\<sim> \<longrightarrow> b \<rightarrow>\<^sup>* c \<longrightarrow> (c, d) \<in> \<^bold>\<sim> \<longrightarrow> (a, d) \<in> \<^bold>\<down>\<^sub>\<sim>)" for b
    using \<open>wf (\<^bold>\<leftarrow>\<^sup>+)\<close>
  proof (induction b rule: wf_induct_rule)
    case (less b)
    have IH\<^sub>i: "(a, d) \<in> \<^bold>\<down>\<^sub>\<sim>" if "b \<rightarrow>\<^sup>+ e" and "e \<rightarrow>\<^sup>* a" and "e \<rightarrow>\<^sup>* d" for e a d
      using less.IH[of e] that by (simp add: trancl_converse)
    have IH\<^sub>i\<^sub>i: "(a, d) \<in> \<^bold>\<down>\<^sub>\<sim>"
      if "b \<rightarrow>\<^sup>+ e" and "(a, e) \<in> \<^bold>\<sim>" and "e \<rightarrow>\<^sup>* c" and "(c, d) \<in> \<^bold>\<sim>" for e a c d
      using less.IH[of e] that by (simp add: trancl_converse)
    have plus: "b \<rightarrow>\<^sup>+ y" if "b \<rightarrow> x" and "x \<rightarrow>\<^sup>* y" for x y
      using that by (rule rtrancl_into_trancl2)
    \<comment> \<open>(i)\<close>
    have "(a, d) \<in> \<^bold>\<down>\<^sub>\<sim>" if ba: "b \<rightarrow>\<^sup>* a" and bd: "b \<rightarrow>\<^sup>* d" for a d
    proof (cases "b = a \<or> b = d")
      case True
      then show ?thesis using ba bd join_modI by blast
    next
      case False
      then obtain a' d' where ba': "b \<rightarrow> a'" and a'a: "a' \<rightarrow>\<^sup>* a"
        and bd': "b \<rightarrow> d'" and d'd: "d' \<rightarrow>\<^sup>* d"
        using ba bd rstar_neq_imp_step by meson
      \<comment> \<open>(1): \<open>LCON\<^sub>\<sim>\<close> on \<open>a' \<leftarrow> b \<rightarrow> d'\<close>\<close>
      have "(a', d') \<in> \<^bold>\<leftarrow> O \<^bold>\<rightarrow>" using ba' bd' by blast
      then have "(a', d') \<in> \<^bold>\<down>\<^sub>\<sim>" using assms(2) unfolding LCON_mod_def by blast
      then obtain x y where a'x: "a' \<rightarrow>\<^sup>* x" and xy: "(x, y) \<in> \<^bold>\<sim>" and d'y: "d' \<rightarrow>\<^sup>* y"
        by (rule join_modE)
      \<comment> \<open>(2), (3): IH(i) at \<open>a'\<close> and at \<open>d'\<close>\<close>
      obtain p q where ap: "a \<rightarrow>\<^sup>* p" and pq: "(p, q) \<in> \<^bold>\<sim>" and xq: "x \<rightarrow>\<^sup>* q"
        using IH\<^sub>i[OF r_into_trancl[OF ba'] a'a a'x] by (rule join_modE)
      obtain r s where dr: "d \<rightarrow>\<^sup>* r" and rs: "(r, s) \<in> \<^bold>\<sim>" and ys: "y \<rightarrow>\<^sup>* s"
        using IH\<^sub>i[OF r_into_trancl[OF bd'] d'd d'y] by (rule join_modE)
      \<comment> \<open>(4): IH(ii) at \<open>x\<close> on \<open>y \<sim> x \<rightarrow>\<^sup>* q \<sim> p\<close>\<close>
      obtain t t' where yt: "y \<rightarrow>\<^sup>* t" and tt': "(t, t') \<in> \<^bold>\<sim>" and pt': "p \<rightarrow>\<^sup>* t'"
        using IH\<^sub>i\<^sub>i[OF plus[OF ba' a'x] sim_sym[OF xy] xq sim_sym[OF pq]] by (rule join_modE)
      \<comment> \<open>(5): IH(i) at \<open>y\<close> on \<open>s \<^sup>*\<leftarrow> y \<rightarrow>\<^sup>* t\<close>\<close>
      have b_y: "b \<rightarrow>\<^sup>+ y" using plus[OF bd' d'y] .
      obtain \<alpha> \<beta> where s\<alpha>: "s \<rightarrow>\<^sup>* \<alpha>" and \<alpha>\<beta>: "(\<alpha>, \<beta>) \<in> \<^bold>\<sim>" and t\<beta>: "t \<rightarrow>\<^sup>* \<beta>"
        using IH\<^sub>i[OF b_y ys yt] by (rule join_modE)
      \<comment> \<open>(6), (7): IH(ii) at \<open>t\<close> and at \<open>s\<close>, pasting the bottom boundary\<close>
      obtain \<gamma> \<delta> where t'\<gamma>: "t' \<rightarrow>\<^sup>* \<gamma>" and \<gamma>\<delta>: "(\<gamma>, \<delta>) \<in> \<^bold>\<sim>" and \<alpha>\<delta>: "\<alpha> \<rightarrow>\<^sup>* \<delta>"
        using IH\<^sub>i\<^sub>i[OF trancl_rtrancl_trancl[OF b_y yt] sim_sym[OF tt'] t\<beta> sim_sym[OF \<alpha>\<beta>]]
        by (rule join_modE)
      obtain \<epsilon> \<zeta> where r\<epsilon>: "r \<rightarrow>\<^sup>* \<epsilon>" and \<epsilon>\<zeta>: "(\<epsilon>, \<zeta>) \<in> \<^bold>\<sim>" and \<gamma>\<zeta>: "\<gamma> \<rightarrow>\<^sup>* \<zeta>"
        using IH\<^sub>i\<^sub>i[OF trancl_rtrancl_trancl[OF b_y ys] rs rtrancl_trans[OF s\<alpha> \<alpha>\<delta>] sim_sym[OF \<gamma>\<delta>]]
        by (rule join_modE)
      have "a \<rightarrow>\<^sup>* \<zeta>"
        using ap pt' t'\<gamma> \<gamma>\<zeta> by (meson rtrancl_trans)
      moreover have "(\<zeta>, \<epsilon>) \<in> \<^bold>\<sim>"
        using \<epsilon>\<zeta> by (rule sim_sym)
      moreover have "d \<rightarrow>\<^sup>* \<epsilon>"
        using dr r\<epsilon> by (rule rtrancl_trans)
      ultimately show ?thesis
        by (rule join_modI)
    qed
    moreover
    \<comment> \<open>(ii), Figure 2.14\<close>
    have "(a, d) \<in> \<^bold>\<down>\<^sub>\<sim>" if ab: "(a, b) \<in> \<^bold>\<sim>" and bc: "b \<rightarrow>\<^sup>* c" and cd: "(c, d) \<in> \<^bold>\<sim>"
      for a c d
    proof (cases "b = c")
      case True
      then have "(a, d) \<in> \<^bold>\<sim>" using ab cd by (blast intro: sim_trans)
      then show ?thesis by (blast intro: join_modI)
    next
      case False
      then obtain c' where bc': "b \<rightarrow> c'" and c'c: "c' \<rightarrow>\<^sup>* c"
        using bc rstar_neq_imp_step by meson
      \<comment> \<open>(1): \<open>LCOH\<^sub>\<sim>\<close>\<close>
      have "(a, c') \<in> \<^bold>\<sim> O \<^bold>\<rightarrow>" using ab bc' by blast
      then have "(a, c') \<in> \<^bold>\<down>\<^sub>\<sim>" using assms(3) unfolding LCOH_def by blast
      then obtain f e where af: "a \<rightarrow>\<^sup>* f" and fe: "(f, e) \<in> \<^bold>\<sim>" and c'e: "c' \<rightarrow>\<^sup>* e"
        by (rule join_modE)
      \<comment> \<open>(2), (3), (4): induction hypothesis\<close>
      obtain g h where eg: "e \<rightarrow>\<^sup>* g" and gh: "(g, h) \<in> \<^bold>\<sim>" and ch: "c \<rightarrow>\<^sup>* h"
        using IH\<^sub>i[OF r_into_trancl[OF bc'] c'e c'c] by (rule join_modE)
      obtain j i where fj: "f \<rightarrow>\<^sup>* j" and ji: "(j, i) \<in> \<^bold>\<sim>" and hi: "h \<rightarrow>\<^sup>* i"
        using IH\<^sub>i\<^sub>i[OF plus[OF bc' c'e] fe eg gh] by (rule join_modE)
      obtain k l where dk: "d \<rightarrow>\<^sup>* k" and kl: "(k, l) \<in> \<^bold>\<sim>" and jl: "j \<rightarrow>\<^sup>* l"
        using IH\<^sub>i\<^sub>i[OF plus[OF bc' c'c] sim_sym[OF cd] rtrancl_trans[OF ch hi] sim_sym[OF ji]]
        by (rule join_modE)
      have "a \<rightarrow>\<^sup>* l"
        using af fj jl by (meson rtrancl_trans)
      from this sim_sym[OF kl] dk show ?thesis
        by (rule join_modI)
    qed
    ultimately show ?case by blast
  qed
  have CON_mod
    unfolding CON_mod_def
  proof (rule subrelI)
    fix a d
    assume "(a, d) \<in> \<^sup>*\<^bold>\<leftarrow> O \<^bold>\<rightarrow>\<^sup>*"
    then obtain b where "b \<rightarrow>\<^sup>* a" and "b \<rightarrow>\<^sup>* d"
      by (auto simp: rtrancl_converse)
    then show "(a, d) \<in> \<^bold>\<down>\<^sub>\<sim>" using main by blast
  qed
  moreover have "SCOH \<^bold>\<sim>"
    unfolding SCOH_def using main by blast
  ultimately show ?thesis by (rule CON_mod_SCOH_imp_CR_mod)
qed

end

end
