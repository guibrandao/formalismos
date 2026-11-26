theory Commutation
imports Reduction_Systems
begin

definition diamond :: "'a rel \<Rightarrow> bool" (\<open>\<diamond>\<close>) where
  "\<diamond> R \<equiv> \<forall>a b c. (a, b) \<in> R \<and> (a, c) \<in> R \<longrightarrow> (\<exists>d. (b, d) \<in> R \<and> (c, d) \<in> R)"

lemma diamond_iff_comp:
  fixes R :: "'a rel"
  shows "\<diamond> R \<longleftrightarrow> R\<inverse> O R \<subseteq> R O R\<inverse>"
  unfolding diamond_def by blast

text\<open>Unfolding \<open>R ^^ n\<close> one step at a time, from the left.\<close>

lemma comp_zero_iff:
  fixes R :: "'a rel"
  shows "(x, y) \<in> R ^^ 0 \<longleftrightarrow> x = y"
  by simp

lemma comp_suc_iff:
  fixes R :: "'a rel"
  shows "(x, y) \<in> R ^^ Suc n \<longleftrightarrow> (\<exists>z. (x, z) \<in> R \<and> (z, y) \<in> R ^^ n)"
  by (blast intro: relpow_Suc_I2 dest: relpow_Suc_D2)

lemma diamond_strip:
  fixes R :: "'a rel"
  assumes "\<diamond> R" and "(a, b) \<in> R" and "(a, c) \<in> R ^^ n"
  shows "\<exists>d. (b, d) \<in> R ^^ n \<and> (c, d) \<in> R"
  using assms(2,3)
proof(induction n arbitrary: a b)
  case 0
  hence "a = c" unfolding comp_zero_iff by blast
  hence "(b, b) \<in> R ^^ 0" and "(c, b) \<in> R"
    using 0(1) unfolding comp_zero_iff by blast+
  thus ?case by blast
next
  case (Suc n)
  obtain z where "(a, z) \<in> R" and "(z, c) \<in> R ^^ n"
    using Suc.prems(2) unfolding comp_suc_iff by blast
  then obtain e where "(b, e) \<in> R" and "(z, e) \<in> R"
    using assms(1) Suc.prems(1) unfolding diamond_def by blast
  then obtain d where "(e, d) \<in> R ^^ n" and "(c, d) \<in> R"
    using Suc.IH \<open>(z, c) \<in> R ^^ n\<close> by blast
  have "(b, d) \<in> R ^^ (Suc n)"
    unfolding comp_suc_iff using \<open>(b, e) \<in> R\<close> \<open>(e, d) \<in> R ^^ n\<close> by blast
  thus ?case using \<open>(c, d) \<in> R\<close> by blast
qed

lemma diamond_comp:
  fixes R :: "'a rel"
  assumes "\<diamond> R" and "(a, b) \<in> R ^^ m" and "(a, c) \<in> R ^^ n"
  shows "\<exists>d. (b, d) \<in> R ^^ n \<and> (c, d) \<in> R ^^ m"
  using assms(2,3)
proof(induction m arbitrary: a b c)
  case 0
  hence "a = b" unfolding comp_zero_iff by blast
  hence "(b, c) \<in> R ^^ n" and "(c, c) \<in> R ^^ 0"
    using 0(2) unfolding comp_zero_iff by blast+
  thus ?case by blast
next
  case (Suc m)
  obtain z where "(a, z) \<in> R" and "(z, b) \<in> R ^^ m"
    using Suc.prems(1) unfolding comp_suc_iff by blast
  then obtain e where "(z, e) \<in> R ^^ n" and "(c, e) \<in> R"
    using diamond_strip[OF assms(1)] Suc.prems(2) by blast
  then obtain d where "(b, d) \<in> R ^^ n" and "(e, d) \<in> R ^^ m"
    using Suc.IH \<open>(z, b) \<in> R ^^ m\<close> by blast
  have "(c, d) \<in> R ^^ (Suc m)"
    unfolding comp_suc_iff using \<open>(c, e) \<in> R\<close> \<open>(e, d) \<in> R ^^ m\<close> by blast
  thus ?case using \<open>(b, d) \<in> R ^^ n\<close> by blast
qed

lemma diamond_rstar:
  assumes "\<diamond> R"
  shows "\<diamond> (R\<^sup>*)"
  unfolding diamond_def rtrancl_power
  using diamond_comp[OF assms] by blast

lemma rstar_rstar_subset:
  fixes r :: "'a rel"
  shows "(r\<^sup>*)\<^sup>* \<subseteq> r\<^sup>*"
  by simp

context ARS
begin

text \<open>Remarks after Definition 2.4.1: \<open>\<rightarrow>\<close> is confluent iff \<open>\<diamond>(\<rightarrow>\<^sup>*)\<close>, and
  \<open>\<diamond>(\<rightarrow>)\<close> implies that \<open>\<rightarrow>\<close> is strongly confluent.\<close>

lemma diamond_imp_sc:
  assumes "\<diamond> \<^bold>\<rightarrow>"
  shows SC
  using assms unfolding diamond_def strongly_confluent_def by blast

lemma conf_iff_diamond_rtc:
  shows "is_confluent \<longleftrightarrow> \<diamond> (\<^bold>\<rightarrow>\<^sup>*)"
  unfolding is_confluent_def diamond_def joinable_def
  using inv_rstar_iff by simp

text \<open>Lemma 2.4.2\<close>

lemma diamond_between_imp_confluent:
  fixes S :: "'a rel"
  assumes "\<diamond> S" and "\<^bold>\<rightarrow> \<subseteq> S" and "S \<subseteq> \<^bold>\<rightarrow>\<^sup>*"
  shows is_confluent
proof -
  have "\<^bold>\<rightarrow>\<^sup>* = S\<^sup>*"
    using rtrancl_subset[OF assms(2,3)] by simp
  thus ?thesis
    using conf_iff_diamond_rtc diamond_rstar[OF assms(1)] by simp
qed

end

text \<open>Definition 2.4.3\<close>

definition subcommutes :: "'a rel \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "subcommutes R\<^sub>\<alpha> R\<^sub>\<beta> \<equiv> R\<^sub>\<alpha>\<inverse> O R\<^sub>\<beta> \<subseteq> R\<^sub>\<beta>\<^sup>= O (R\<^sub>\<alpha>\<^sup>=)\<inverse>"

definition subcommutative :: "'a rel \<Rightarrow> bool" where
  "subcommutative R \<equiv> subcommutes R R"

definition commutes :: "'a rel \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "commutes R\<^sub>\<alpha> R\<^sub>\<beta> \<equiv> (R\<^sub>\<alpha>\<^sup>*)\<inverse> O R\<^sub>\<beta>\<^sup>* \<subseteq> R\<^sub>\<beta>\<^sup>* O (R\<^sub>\<alpha>\<^sup>*)\<inverse>"

lemma commutesD:
  assumes "commutes R\<^sub>\<alpha> R\<^sub>\<beta>" and "(a, b) \<in> R\<^sub>\<alpha>\<^sup>*" and "(a, c) \<in> R\<^sub>\<beta>\<^sup>*"
  shows "\<exists>d. (b, d) \<in> R\<^sub>\<beta>\<^sup>* \<and> (c, d) \<in> R\<^sub>\<alpha>\<^sup>*"
  using assms unfolding commutes_def by blast

lemma commutes_sym:
  assumes "commutes R\<^sub>\<alpha> R\<^sub>\<beta>"
  shows "commutes R\<^sub>\<beta> R\<^sub>\<alpha>"
  using assms unfolding commutes_def by blast

text \<open>Remarks after Definition 2.4.3. If \<open>\<rightarrow>\<^sub>\<alpha>\<close> subcommutes with \<open>\<rightarrow>\<^sub>\<beta>\<close>, then
  \<open>\<rightarrow>\<^sub>\<alpha>\<close> commutes with \<open>\<rightarrow>\<^sub>\<beta>\<close>: first a single \<open>\<alpha>\<close>-step is closed against an
  \<open>\<beta>\<close>-reduction (strip lemma), then induction on the \<open>\<alpha>\<close>-reduction.\<close>

lemma subcommutes_strip:
  assumes "subcommutes R\<^sub>\<alpha> R\<^sub>\<beta>" and "(a, b) \<in> R\<^sub>\<alpha>" and "(a, c) \<in> R\<^sub>\<beta>\<^sup>*"
  shows "\<exists>d. (b, d) \<in> R\<^sub>\<beta>\<^sup>* \<and> (c, d) \<in> R\<^sub>\<alpha>\<^sup>="
  using assms(3)
proof (induction rule: rtrancl_induct)
  case base
  then show ?case using assms(2) by blast
next
  case (step c c')
  then obtain d where bd: "(b, d) \<in> R\<^sub>\<beta>\<^sup>*" and cd: "(c, d) \<in> R\<^sub>\<alpha>\<^sup>=" by blast
  show ?case
  proof (cases "c = d")
    case True
    then show ?thesis using bd step(2) by (blast intro: rtrancl_into_rtrancl)
  next
    case False
    then have "(c, d) \<in> R\<^sub>\<alpha>" using cd by blast
    then obtain e where "(d, e) \<in> R\<^sub>\<beta>\<^sup>=" and "(c', e) \<in> R\<^sub>\<alpha>\<^sup>="
      using assms(1) step(2) unfolding subcommutes_def by blast
    then show ?thesis
      using bd by (metis Un_iff pair_in_Id_conv rtrancl.rtrancl_into_rtrancl)
  qed
qed

lemma subcommutes_imp_commutes:
  assumes "subcommutes R\<^sub>\<alpha> R\<^sub>\<beta>"
  shows "commutes R\<^sub>\<alpha> R\<^sub>\<beta>"
proof -
  have "\<exists>d. (b, d) \<in> R\<^sub>\<beta>\<^sup>* \<and> (c, d) \<in> R\<^sub>\<alpha>\<^sup>*"
    if "(a, b) \<in> R\<^sub>\<alpha>\<^sup>*" and "(a, c) \<in> R\<^sub>\<beta>\<^sup>*" for a b c
    using that(1)
  proof (induction rule: rtrancl_induct)
    case base
    then show ?case using that(2) by blast
  next
    case (step b b')
    then obtain d where bd: "(b, d) \<in> R\<^sub>\<beta>\<^sup>*" and cd: "(c, d) \<in> R\<^sub>\<alpha>\<^sup>*" by blast
    obtain e where "(b', e) \<in> R\<^sub>\<beta>\<^sup>*" and "(d, e) \<in> R\<^sub>\<alpha>\<^sup>="
      using subcommutes_strip[OF assms step(2) bd] by blast
    then show ?case
      using cd by (metis Un_iff pair_in_Id_conv rtrancl.rtrancl_into_rtrancl)
  qed
  then show ?thesis unfolding commutes_def by blast
qed

text \<open>A relation commutes with itself iff it is confluent, and every subcommutative
  relation is strongly confluent.\<close>

lemma commutes_self_iff_confluent:
  shows "commutes R R \<longleftrightarrow> ARS.is_confluent R"
  unfolding commutes_def ARS.confluent_equivalence by (simp add: rtrancl_converse)

lemma subcommutative_imp_sc:
  assumes "subcommutative R"
  shows "ARS.strongly_confluent R"
  using assms unfolding subcommutative_def subcommutes_def ARS.strongly_confluent_def
  by blast

text \<open>Lemma 2.4.4 (Hindley--Rosen). The ARS \<open>(A, {\<rightarrow>\<^sub>\<alpha>}\<^sub>\<alpha>\<^sub>\<in>\<^sub>I)\<close> is the relation
  \<open>\<Union>\<^sub>\<alpha>\<^sub>\<in>\<^sub>I \<rightarrow>\<^sub>\<alpha>\<close>. Following the book, Lemma 2.4.2 is applied to \<open>\<leadsto> = \<Union>\<^sub>\<alpha>\<^sub>\<in>\<^sub>I \<rightarrow>\<^sub>\<alpha>\<^sup>*\<close>.\<close>

lemma hindley_rosen:
  fixes R :: "'i \<Rightarrow> 'a rel"
  assumes "\<forall>\<alpha>\<in>I. \<forall>\<beta>\<in>I. commutes (R \<alpha>) (R \<beta>)"
  shows "ARS.is_confluent (\<Union>\<alpha>\<in>I. R \<alpha>)"
proof (rule ARS.diamond_between_imp_confluent)
  let ?S = "\<Union>\<alpha>\<in>I. (R \<alpha>)\<^sup>*"
  show "\<diamond> ?S"
    unfolding diamond_def
  proof (intro allI impI)
    fix a b c
    assume "(a, b) \<in> ?S \<and> (a, c) \<in> ?S"
    then obtain \<alpha> \<beta> where "\<alpha> \<in> I" "(a, b) \<in> (R \<alpha>)\<^sup>*" and "\<beta> \<in> I" "(a, c) \<in> (R \<beta>)\<^sup>*"
      by blast
    then obtain d where "(b, d) \<in> (R \<beta>)\<^sup>*" and "(c, d) \<in> (R \<alpha>)\<^sup>*"
      using assms commutesD by metis
    then show "\<exists>d. (b, d) \<in> ?S \<and> (c, d) \<in> ?S"
      using \<open>\<alpha> \<in> I\<close> \<open>\<beta> \<in> I\<close> by blast
  qed
  show "(\<Union>\<alpha>\<in>I. R \<alpha>) \<subseteq> ?S" by blast
  show "?S \<subseteq> (\<Union>\<alpha>\<in>I. R \<alpha>)\<^sup>*"
    by (blast intro: rtrancl_mono[THEN subsetD])
qed

text \<open>Corollary 2.4.5: the special case \<open>I = {1, 2}\<close>.\<close>

corollary confluent_commute_imp_confluent_Un:
  assumes "ARS.is_confluent R\<^sub>1" and "ARS.is_confluent R\<^sub>2" and "commutes R\<^sub>1 R\<^sub>2"
  shows "ARS.is_confluent (R\<^sub>1 \<union> R\<^sub>2)"
proof -
  let ?R = "\<lambda>i::nat. if i = 1 then R\<^sub>1 else R\<^sub>2"
  have "\<forall>\<alpha>\<in>{1,2}. \<forall>\<beta>\<in>{1,2}. commutes (?R \<alpha>) (?R \<beta>)"
    using assms commutes_sym commutes_self_iff_confluent by auto
  moreover have "(\<Union>\<alpha>\<in>{1,2}. ?R \<alpha>) = R\<^sub>1 \<union> R\<^sub>2" by auto
  ultimately show ?thesis using hindley_rosen[of "{1,2}" ?R] by simp
qed

lemma confluentD:
  assumes "ARS.is_confluent R" and "(a, b) \<in> R\<^sup>*" and "(a, c) \<in> R\<^sup>*"
  shows "\<exists>d. (b, d) \<in> R\<^sup>* \<and> (c, d) \<in> R\<^sup>*"
  using assms commutesD commutes_self_iff_confluent by metis

text \<open>Definition 2.4.6\<close>

definition requests :: "'a rel \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "requests R\<^sub>2 R\<^sub>1 \<equiv> (R\<^sub>1\<^sup>*)\<inverse> O R\<^sub>2\<^sup>* \<subseteq> R\<^sub>2\<^sup>* O R\<^sub>1\<^sup>* O (R\<^sub>1\<^sup>*)\<inverse>"

text \<open>Lemma 2.4.7 (Rosen's request lemma). As in the book, \<open>\<leadsto> = \<rightarrow>\<^sub>2\<^sup>* \<cdot> \<rightarrow>\<^sub>1\<^sup>*\<close> has the
  diamond property (Figure 2.6) and Lemma 2.4.2 is applied.\<close>

lemma request_lemma:
  assumes "ARS.is_confluent R\<^sub>1" and "ARS.is_confluent R\<^sub>2" and "requests R\<^sub>2 R\<^sub>1"
  shows "ARS.is_confluent (R\<^sub>1 \<union> R\<^sub>2)"
proof (rule ARS.diamond_between_imp_confluent)
  let ?S = "R\<^sub>2\<^sup>* O R\<^sub>1\<^sup>*"
  have req: "\<exists>u v. (b, u) \<in> R\<^sub>2\<^sup>* \<and> (u, v) \<in> R\<^sub>1\<^sup>* \<and> (z, v) \<in> R\<^sub>1\<^sup>*"
    if "(x, b) \<in> R\<^sub>1\<^sup>*" and "(x, z) \<in> R\<^sub>2\<^sup>*" for x b z
    using assms(3) that unfolding requests_def by blast
  show "\<diamond> ?S"
    unfolding diamond_def
  proof (intro allI impI)
    fix a b c
    assume "(a, b) \<in> ?S \<and> (a, c) \<in> ?S"
    then obtain x y where ax: "(a, x) \<in> R\<^sub>2\<^sup>*" and xb: "(x, b) \<in> R\<^sub>1\<^sup>*"
      and ay: "(a, y) \<in> R\<^sub>2\<^sup>*" and yc: "(y, c) \<in> R\<^sub>1\<^sup>*" by blast
    \<comment> \<open>(a) \<open>\<rightarrow>\<^sub>2\<close> is CR\<close>
    obtain z where xz: "(x, z) \<in> R\<^sub>2\<^sup>*" and yz: "(y, z) \<in> R\<^sub>2\<^sup>*"
      using confluentD[OF assms(2) ax ay] by blast
    \<comment> \<open>(c) \<open>\<rightarrow>\<^sub>2\<close> requests \<open>\<rightarrow>\<^sub>1\<close>, applied twice\<close>
    obtain u v where bu: "(b, u) \<in> R\<^sub>2\<^sup>*" and uv: "(u, v) \<in> R\<^sub>1\<^sup>*" and zv: "(z, v) \<in> R\<^sub>1\<^sup>*"
      using req[OF xb xz] by blast
    obtain u' v' where cu': "(c, u') \<in> R\<^sub>2\<^sup>*" and u'v': "(u', v') \<in> R\<^sub>1\<^sup>*"
      and zv': "(z, v') \<in> R\<^sub>1\<^sup>*"
      using req[OF yc yz] by blast
    \<comment> \<open>(b) \<open>\<rightarrow>\<^sub>1\<close> is CR\<close>
    obtain w where vw: "(v, w) \<in> R\<^sub>1\<^sup>*" and v'w: "(v', w) \<in> R\<^sub>1\<^sup>*"
      using confluentD[OF assms(1) zv zv'] by blast
    have "(b, w) \<in> ?S" using bu uv vw by (blast intro: rtrancl_trans)
    moreover have "(c, w) \<in> ?S" using cu' u'v' v'w by (blast intro: rtrancl_trans)
    ultimately show "\<exists>d. (b, d) \<in> ?S \<and> (c, d) \<in> ?S" by blast
  qed
  show "R\<^sub>1 \<union> R\<^sub>2 \<subseteq> ?S" by (meson UnE relcomp.relcompI r_into_rtrancl rtrancl.rtrancl_refl subrelI)
  have "R\<^sub>1\<^sup>* \<subseteq> (R\<^sub>1 \<union> R\<^sub>2)\<^sup>*" and "R\<^sub>2\<^sup>* \<subseteq> (R\<^sub>1 \<union> R\<^sub>2)\<^sup>*"
    by (simp_all add: rtrancl_mono)
  then show "?S \<subseteq> (R\<^sub>1 \<union> R\<^sub>2)\<^sup>*"
    by (blast intro: rtrancl_trans)
qed

text \<open>Definition 2.4.8\<close>

definition refinement :: "'a rel \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "refinement R\<^sub>1 R\<^sub>2 \<equiv> R\<^sub>2 \<subseteq> R\<^sub>1\<^sup>*"

definition compatible_refinement :: "'a rel \<Rightarrow> 'a rel \<Rightarrow> bool" where
  "compatible_refinement R\<^sub>1 R\<^sub>2 \<equiv>
    refinement R\<^sub>1 R\<^sub>2 \<and> (\<forall>a b. (a, b) \<in> R\<^sub>1\<^sup>* \<longrightarrow> (\<exists>c. (a, c) \<in> R\<^sub>2\<^sup>* \<and> (b, c) \<in> R\<^sub>2\<^sup>*))"

text \<open>Proposition 2.4.9 (Staples)\<close>

proposition compatible_refinement_confluent:
  assumes "compatible_refinement R\<^sub>1 R\<^sub>2" and "ARS.is_confluent R\<^sub>2"
  shows "ARS.is_confluent R\<^sub>1"
proof -
  have ref: "R\<^sub>2\<^sup>* \<subseteq> R\<^sub>1\<^sup>*"
    using assms(1) unfolding compatible_refinement_def refinement_def
    by (metis rtrancl_subset_rtrancl)
  have "\<exists>d. (a, d) \<in> R\<^sub>1\<^sup>* \<and> (b, d) \<in> R\<^sub>1\<^sup>*"
    if xa: "(x, a) \<in> R\<^sub>1\<^sup>*" and xb: "(x, b) \<in> R\<^sub>1\<^sup>*" for x a b
  proof -
    have comp: "\<exists>c. (u, c) \<in> R\<^sub>2\<^sup>* \<and> (w, c) \<in> R\<^sub>2\<^sup>*" if "(u, w) \<in> R\<^sub>1\<^sup>*" for u w
      using assms(1) that unfolding compatible_refinement_def by simp
    \<comment> \<open>compatibility\<close>
    obtain c c' where "(a, c) \<in> R\<^sub>2\<^sup>*" "(x, c) \<in> R\<^sub>2\<^sup>*" "(x, c') \<in> R\<^sub>2\<^sup>*" "(b, c') \<in> R\<^sub>2\<^sup>*"
      using comp[OF xa] comp[OF xb] by blast
    \<comment> \<open>\<open>\<rightarrow>\<^sub>2\<close> is CR\<close>
    moreover obtain d where "(c, d) \<in> R\<^sub>2\<^sup>*" "(c', d) \<in> R\<^sub>2\<^sup>*"
      using confluentD[OF assms(2) \<open>(x, c) \<in> R\<^sub>2\<^sup>*\<close> \<open>(x, c') \<in> R\<^sub>2\<^sup>*\<close>] by blast
    \<comment> \<open>refinement\<close>
    ultimately show ?thesis using ref by (blast intro: rtrancl_trans)
  qed
  then show ?thesis
    unfolding ARS.is_confluent_def ARS.joinable_def by (simp add: rtrancl_converse) blast
qed

end 