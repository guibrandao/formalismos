theory Multisets_WF
  imports Multisets
begin

section \<open>Well-foundedness of the multiset extension\<close>

text \<open>We prove Theorem 2.3.12 directly from the definitions of \<open>Multisets\<close>. The idea is to
  split each step \<open>M\<^sub>1 \<succ>\<^sub>m\<^sub>u\<^sub>l M\<^sub>2\<close> into \<^emph>\<open>one-element steps\<close>, which replace a single
  occurrence of some \<open>a\<close> by finitely many elements smaller than \<open>a\<close>, and to show by
  well-founded induction that every finite multiset is accessible for the one-element steps.\<close>

subsection \<open>Multiplicities as natural numbers\<close>

text \<open>A finite multiset takes only values \<open>Fin n\<close>; \<open>nat_of\<close> reads off \<open>n\<close>. Equations between
  finite multisets then reduce to pointwise equations between natural numbers.\<close>

fun nat_of :: "nat_inf \<Rightarrow> nat" where
  "nat_of (Fin n) = n"
| "nat_of \<infinity> = 0"

lemma nat_of_mempty: "nat_of (\<emptyset> x) = 0"
  by (simp add: mempty_def zero_nat_inf_def)

lemma nat_of_fmsingleton: "nat_of (\<lbrakk>a\<rbrakk> x) = (if x = a then 1 else 0)"
  by (simp add: fmsingleton_def zero_nat_inf_def)

text \<open>The part of a multiset whose elements satisfy \<open>P\<close>.\<close>

definition mfilter :: "('a \<Rightarrow> bool) \<Rightarrow> 'a multiset \<Rightarrow> 'a multiset" where
  "mfilter P M = (\<lambda>x. if P x then M x else 0)"

lemma nat_of_mfilter: "nat_of (mfilter P M x) = (if P x then nat_of (M x) else 0)"
  by (simp add: mfilter_def zero_nat_inf_def)

text \<open>Sum of multisets is associative and commutative, with unit \<open>\<emptyset>\<close>.\<close>

lemma msum_assoc: "(M \<oplus> N) \<oplus> K = M \<oplus> (N \<oplus> K)"
  by (simp add: msum_def add.assoc)

lemma msum_commute: "M \<oplus> N = N \<oplus> M"
  by (simp add: msum_def add.commute)

lemma msum_left_commute: "M \<oplus> (N \<oplus> K) = N \<oplus> (M \<oplus> K)"
  by (simp add: msum_def add.left_commute)

lemmas msum_ac = msum_assoc msum_commute msum_left_commute

lemma msum_mempty [simp]: "M \<oplus> \<emptyset> = M"
  by (simp add: msum_def mempty_def)

lemma mempty_msum [simp]: "\<emptyset> \<oplus> M = M"
  by (simp add: msum_def mempty_def)

text \<open>A \<^emph>\<open>one-element step\<close> replaces one occurrence of \<open>a\<close> by a finite multiset \<open>K\<close> of
  elements smaller than \<open>a\<close>. We orient it as \<open>(smaller, bigger)\<close>, as HOL's \<open>wf\<close> expects.\<close>

definition mul_step :: "'a set \<Rightarrow> 'a rel \<Rightarrow> 'a multiset rel" where
  "mul_step A r = {(N, M). \<exists>M\<^sub>0 a K. M\<^sub>0 \<in> \<F>\<M>(A) \<and> a \<in> A \<and> K \<in> \<F>\<M>(A) \<and>
     M = M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk> \<and> N = M\<^sub>0 \<oplus> K \<and> (\<forall>b. b \<^bold>\<in> K \<longrightarrow> a \<succ>\<^sub>r b)}"

lemma mul_stepI:
  assumes "M\<^sub>0 \<in> \<F>\<M>(A)" and "a \<in> A" and "K \<in> \<F>\<M>(A)"
    and "\<forall>b. b \<^bold>\<in> K \<longrightarrow> a \<succ>\<^sub>r b"
  shows "(M\<^sub>0 \<oplus> K, M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk>) \<in> mul_step A r"
  using assms unfolding mul_step_def by blast

subsection \<open>Well-foundedness of the transitive closure\<close>

text \<open>HOL already provides this: @{thm [source] wf_trancl}.\<close>

lemmas wf_trans_cl = wf_trancl

context
  fixes A :: "'a set"
begin

lemma fm_eqI:
  assumes "M \<in> \<F>\<M>(A)" and "N \<in> \<F>\<M>(A)"
    and "\<And>x. nat_of (M x) = nat_of (N x)"
  shows "M = N"
proof
  fix x
  obtain m n where "M x = Fin m" "N x = Fin n"
    using assms(1,2) finite_multisets_Fin by metis
  with assms(3)[of x] show "M x = N x"
    by simp
qed

lemma nat_of_msum:
  assumes "M \<in> \<F>\<M>(A)" and "N \<in> \<F>\<M>(A)"
  shows "nat_of ((M \<oplus> N) x) = nat_of (M x) + nat_of (N x)"
proof -
  obtain m n where "M x = Fin m" "N x = Fin n"
    using assms finite_multisets_Fin by metis
  then show ?thesis
    by (simp add: msum_def)
qed

lemma nat_of_mdiff:
  assumes "M \<in> \<F>\<M>(A)" and "N \<in> \<F>\<M>(A)"
  shows "nat_of ((M \<^bold>\<setminus> N) x) = nat_of (M x) - nat_of (N x)"
proof -
  obtain m n where "M x = Fin m" "N x = Fin n"
    using assms finite_multisets_Fin by metis
  then show ?thesis
    by (simp add: mdiff_def)
qed

lemma nat_of_zero_iff:
  assumes "M \<in> \<F>\<M>(A)"
  shows "M x = 0 \<longleftrightarrow> nat_of (M x) = 0"
proof -
  obtain m where "M x = Fin m"
    using assms finite_multisets_Fin by metis
  then show ?thesis
    by (simp add: zero_nat_inf_def)
qed

lemma member_mul_nat_of:
  assumes "M \<in> \<F>\<M>(A)"
  shows "x \<^bold>\<in> M \<longleftrightarrow> 0 < nat_of (M x)"
  using nat_of_zero_iff[OF assms] by (simp add: member_mul_iff)

lemma msubseteq_nat_of:
  assumes "M \<in> \<F>\<M>(A)" and "N \<in> \<F>\<M>(A)"
  shows "M \<^bold>\<subseteq> N \<longleftrightarrow> (\<forall>x. nat_of (M x) \<le> nat_of (N x))"
proof -
  have "M x \<le> N x \<longleftrightarrow> nat_of (M x) \<le> nat_of (N x)" for x
  proof -
    obtain m n where "M x = Fin m" "N x = Fin n"
      using assms finite_multisets_Fin by metis
    then show ?thesis by simp
  qed
  then show ?thesis
    by (simp add: msubseteq_def)
qed

lemma mempty_finite_multisets: "\<emptyset> \<in> \<F>\<M>(A)"
  by (simp add: finite_multisets_iff mempty_def zero_nat_inf_def)

lemma fmsingleton_finite_multisets: "a \<in> A \<Longrightarrow> \<lbrakk>a\<rbrakk> \<in> \<F>\<M>(A)"
  by (auto simp: finite_multisets_iff fmsingleton_def zero_nat_inf_def split: if_splits)

lemma mfilter_finite_multisets:
  assumes "M \<in> \<F>\<M>(A)"
  shows "mfilter P M \<in> \<F>\<M>(A)"
proof -
  have sub: "{x. mfilter P M x \<noteq> 0} \<subseteq> {x. M x \<noteq> 0}"
    by (auto simp: mfilter_def)
  with assms finite_subset[OF sub] show ?thesis
    by (auto simp: finite_multisets_iff mfilter_def zero_nat_inf_def)
qed

subsection \<open>Induction over finite multisets\<close>

text \<open>Every finite multiset is built from \<open>\<emptyset>\<close> by adding one element at a time.\<close>

lemma finite_multisets_induct [consumes 1, case_names empty add]:
  assumes "M \<in> \<F>\<M>(A)"
    and P0: "P \<emptyset>"
    and Padd: "\<And>M a. M \<in> \<F>\<M>(A) \<Longrightarrow> a \<in> A \<Longrightarrow> P M \<Longrightarrow> P (M \<oplus> \<lbrakk>a\<rbrakk>)"
  shows "P M"
proof -
  have "P N" if "finite S" and "N \<in> \<F>\<M>(A)" and "{x. N x \<noteq> 0} \<subseteq> S" for S N
    using that
  proof (induction S arbitrary: N rule: finite_induct)
    case empty
    then have "N = \<emptyset>"
      by (auto simp: mempty_def fun_eq_iff)
    with P0 show ?case by simp
  next
    case (insert a S)
    have "P N" if "N \<in> \<F>\<M>(A)" and "{x. N x \<noteq> 0} \<subseteq> insert a S" and "nat_of (N a) = n" for N n
      using that
    proof (induction n arbitrary: N)
      case 0
      then have "{x. N x \<noteq> 0} \<subseteq> S"
        using nat_of_zero_iff[OF 0(1), of a] by auto
      with 0(1) show ?case
        by (rule insert.IH)
    next
      case (Suc n)
      have Na: "N a \<noteq> 0"
        using Suc.prems(3) nat_of_zero_iff[OF Suc.prems(1), of a] by simp
      then have a: "a \<in> A"
        using Suc.prems(1) by (auto simp: finite_multisets_iff)
      define N' where "N' = N(a := Fin n)"
      have sub: "{x. N' x \<noteq> 0} \<subseteq> {x. N x \<noteq> 0}"
        using Na by (auto simp: N'_def)
      then have N': "N' \<in> \<F>\<M>(A)"
        using Suc.prems(1) a finite_subset[OF sub] by (auto simp: finite_multisets_iff N'_def)
      have "{x. N' x \<noteq> 0} \<subseteq> insert a S" and "nat_of (N' a) = n"
        using sub Suc.prems(2) by (auto simp: N'_def)
      with N' have "P N'"
        by (rule Suc.IH)
      moreover have "N = N' \<oplus> \<lbrakk>a\<rbrakk>"
        using Suc.prems(3)
        by (intro fm_eqI[OF Suc.prems(1) msum_finite_multisets[OF N' fmsingleton_finite_multisets[OF a]]])
          (simp add: nat_of_msum[OF N' fmsingleton_finite_multisets[OF a]] nat_of_fmsingleton,
           simp add: N'_def)
      ultimately show ?case
        using Padd[OF N' a] by simp
    qed
    from this[OF insert.prems refl] show ?case .
  qed
  moreover have "finite {x. M x \<noteq> 0}"
    using assms(1) by (simp add: finite_multisets_iff)
  ultimately show ?thesis
    using assms(1) by blast
qed

text \<open>Simplification rules that turn equations between finite multisets over \<open>A\<close> into
  arithmetic on multiplicities.\<close>

lemmas fm_simps = nat_of_msum nat_of_mdiff nat_of_mfilter nat_of_fmsingleton nat_of_mempty
  msum_finite_multisets mdiff_finite_multisets mfilter_finite_multisets
  mempty_finite_multisets fmsingleton_finite_multisets

subsection \<open>A step of \<open>\<succ>\<^sub>m\<^sub>u\<^sub>l\<close> is a sequence of one-element steps\<close>

text \<open>Replace the elements of \<open>X\<close> one at a time: the last added element \<open>a\<close> of \<open>X\<close> is
  replaced by the part of \<open>Y\<close> below \<open>a\<close>, and the rest of \<open>Y\<close> is handled by induction.\<close>

lemma mul_step_trancl:
  assumes "X \<in> \<F>\<M>(A)" and "X \<noteq> \<emptyset>"
    and "I \<in> \<F>\<M>(A)" and "Y \<in> \<F>\<M>(A)"
    and "\<forall>y. y \<^bold>\<in> Y \<longrightarrow> (\<exists>x. x \<^bold>\<in> X \<and> x \<succ>\<^sub>r y)"
  shows "(I \<oplus> Y, I \<oplus> X) \<in> (mul_step A r)\<^sup>+"
  using assms
proof (induction X arbitrary: I Y rule: finite_multisets_induct)
  case empty
  then show ?case by simp
next
  case (add X a)
  note I = add.prems(2) and Y = add.prems(3) and X = add.hyps(1) and a = add.hyps(2)
  let ?Y\<^sub>a = "mfilter (\<lambda>y. a \<succ>\<^sub>r y) Y" and ?Y' = "mfilter (\<lambda>y. \<not> a \<succ>\<^sub>r y) Y"
  have Y\<^sub>a: "?Y\<^sub>a \<in> \<F>\<M>(A)" and Y': "?Y' \<in> \<F>\<M>(A)"
    using Y by (simp_all add: mfilter_finite_multisets)
  have step: "((I \<oplus> X) \<oplus> ?Y\<^sub>a, I \<oplus> (X \<oplus> \<lbrakk>a\<rbrakk>)) \<in> mul_step A r"
    using mul_stepI[OF msum_finite_multisets[OF I X] a Y\<^sub>a]
    by (simp add: msum_assoc member_mul_nat_of[OF Y\<^sub>a] nat_of_mfilter)
  have dom': "\<forall>y. y \<^bold>\<in> ?Y' \<longrightarrow> (\<exists>x. x \<^bold>\<in> X \<and> x \<succ>\<^sub>r y)"
  proof (intro allI impI)
    fix y
    assume "y \<^bold>\<in> ?Y'"
    then have not_ay: "\<not> a \<succ>\<^sub>r y" and "y \<^bold>\<in> Y"
      by (simp_all add: member_mul_nat_of[OF Y'] member_mul_nat_of[OF Y] nat_of_mfilter split: if_splits)
    with add.prems(4) obtain x where "x \<^bold>\<in> X \<oplus> \<lbrakk>a\<rbrakk>" and "x \<succ>\<^sub>r y"
      by blast
    with not_ay X a show "\<exists>x. x \<^bold>\<in> X \<and> x \<succ>\<^sub>r y"
      by (auto simp: member_mul_nat_of fm_simps split: if_splits)
  qed
  have Y_split: "I \<oplus> Y = (I \<oplus> ?Y\<^sub>a) \<oplus> ?Y'"
    using I Y by (intro fm_eqI) (simp_all add: fm_simps)
  show ?case
  proof (cases "X = \<emptyset>")
    case True
    have "?Y' = \<emptyset>"
    proof (rule fm_eqI[OF Y' mempty_finite_multisets])
      fix y
      have "\<not> y \<^bold>\<in> ?Y'"
        using dom' by (simp add: True member_mul_nat_of[OF mempty_finite_multisets] nat_of_mempty)
      then show "nat_of (?Y' y) = nat_of (\<emptyset> y)"
        by (simp add: member_mul_nat_of[OF Y'] nat_of_mempty)
    qed
    then have "I \<oplus> Y = (I \<oplus> X) \<oplus> ?Y\<^sub>a"
      by (simp add: Y_split True)
    with step show ?thesis
      by simp
  next
    case False
    have "((I \<oplus> ?Y\<^sub>a) \<oplus> ?Y', (I \<oplus> ?Y\<^sub>a) \<oplus> X) \<in> (mul_step A r)\<^sup>+"
      by (rule add.IH[OF False msum_finite_multisets[OF I Y\<^sub>a] Y' dom'])
    also have "(I \<oplus> ?Y\<^sub>a) \<oplus> X = (I \<oplus> X) \<oplus> ?Y\<^sub>a"
      by (simp add: msum_ac)
    finally show ?thesis
      using step unfolding Y_split[symmetric] by (rule trancl_into_trancl)
  qed
qed

subsection \<open>One-element steps are well-founded\<close>

lemma mul_step_finite_multisets:
  assumes "(N, M) \<in> mul_step A r"
  shows "N \<in> \<F>\<M>(A)" and "M \<in> \<F>\<M>(A)"
  using assms unfolding mul_step_def by (auto simp: fm_simps)

text \<open>If \<open>N\<close> is one step below \<open>M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk>\<close>, then either the step happens inside \<open>M\<^sub>0\<close>,
  or it is the occurrence of \<open>a\<close> that is replaced.\<close>

lemma mul_step_add_cases:
  assumes "(N, M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk>) \<in> mul_step A r"
    and M\<^sub>0: "M\<^sub>0 \<in> \<F>\<M>(A)" and a: "a \<in> A"
  shows "(\<exists>M. (M, M\<^sub>0) \<in> mul_step A r \<and> N = M \<oplus> \<lbrakk>a\<rbrakk>) \<or>
    (\<exists>K. K \<in> \<F>\<M>(A) \<and> (\<forall>b. b \<^bold>\<in> K \<longrightarrow> a \<succ>\<^sub>r b) \<and> N = M\<^sub>0 \<oplus> K)"
proof -
  obtain M\<^sub>1 a' K where M\<^sub>1: "M\<^sub>1 \<in> \<F>\<M>(A)" and a': "a' \<in> A" and K: "K \<in> \<F>\<M>(A)"
    and eq: "M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk> = M\<^sub>1 \<oplus> \<lbrakk>a'\<rbrakk>" and N: "N = M\<^sub>1 \<oplus> K"
    and dom: "\<forall>b. b \<^bold>\<in> K \<longrightarrow> a' \<succ>\<^sub>r b"
    using assms(1) unfolding mul_step_def by blast
  have pt: "nat_of (M\<^sub>0 x) + (if x = a then 1 else 0) = nat_of (M\<^sub>1 x) + (if x = a' then 1 else 0)" for x
    using arg_cong[OF eq, of "\<lambda>M. nat_of (M x)"] M\<^sub>0 a M\<^sub>1 a' by (simp add: fm_simps)
  show ?thesis
  proof (cases "a = a'")
    case True
    then have "M\<^sub>0 = M\<^sub>1"
      using pt by (intro fm_eqI[OF M\<^sub>0 M\<^sub>1]) simp
    with K dom N True show ?thesis
      by blast
  next
    case False
    let ?K\<^sub>0 = "M\<^sub>0 \<^bold>\<setminus> \<lbrakk>a'\<rbrakk>"
    have K\<^sub>0: "?K\<^sub>0 \<in> \<F>\<M>(A)"
      by (rule mdiff_finite_multisets[OF M\<^sub>0])
    have a'_in: "nat_of (M\<^sub>0 a') = nat_of (M\<^sub>1 a') + 1"
      using pt[of a'] False by simp
    then have M\<^sub>0_eq: "M\<^sub>0 = ?K\<^sub>0 \<oplus> \<lbrakk>a'\<rbrakk>"
      using M\<^sub>0 a' by (intro fm_eqI) (auto simp: fm_simps)
    have "N = (?K\<^sub>0 \<oplus> K) \<oplus> \<lbrakk>a\<rbrakk>"
    proof (rule fm_eqI)
      show "N \<in> \<F>\<M>(A)" and "(?K\<^sub>0 \<oplus> K) \<oplus> \<lbrakk>a\<rbrakk> \<in> \<F>\<M>(A)"
        using M\<^sub>1 K K\<^sub>0 a unfolding N by (simp_all add: fm_simps)
      fix x
      show "nat_of (N x) = nat_of (((?K\<^sub>0 \<oplus> K) \<oplus> \<lbrakk>a\<rbrakk>) x)"
        using pt[of x] a'_in False M\<^sub>0 M\<^sub>1 K a a' unfolding N
        by (cases "x = a"; cases "x = a'") (simp_all add: fm_simps)
    qed
    moreover have "(?K\<^sub>0 \<oplus> K, M\<^sub>0) \<in> mul_step A r"
      using mul_stepI[OF K\<^sub>0 a' K dom] M\<^sub>0_eq by simp
    ultimately show ?thesis
      by blast
  qed
qed

text \<open>We show that every finite multiset is \<^emph>\<open>accessible\<close>, i.e.\ there is no infinite descending
  chain of one-element steps starting from it. First: if \<open>M\<^sub>0\<close> is accessible, all one-element
  steps below \<open>M\<^sub>0\<close> stay accessible after adding \<open>a\<close>, and adding any \<open>b\<close> below \<open>a\<close> preserves
  accessibility, then \<open>M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk>\<close> is accessible.\<close>

lemma acc_msum_fmsingleton_aux:
  assumes M\<^sub>0: "M\<^sub>0 \<in> Wellfounded.acc (mul_step A r)" "M\<^sub>0 \<in> \<F>\<M>(A)" and a: "a \<in> A"
    and H1: "\<And>M. (M, M\<^sub>0) \<in> mul_step A r \<Longrightarrow> M \<oplus> \<lbrakk>a\<rbrakk> \<in> Wellfounded.acc (mul_step A r)"
    and H2: "\<And>b M. a \<succ>\<^sub>r b \<Longrightarrow> b \<in> A \<Longrightarrow> M \<in> Wellfounded.acc (mul_step A r) \<Longrightarrow>
      M \<in> \<F>\<M>(A) \<Longrightarrow> M \<oplus> \<lbrakk>b\<rbrakk> \<in> Wellfounded.acc (mul_step A r)"
  shows "M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk> \<in> Wellfounded.acc (mul_step A r)"
proof -
  have acc_K: "M\<^sub>0 \<oplus> K \<in> Wellfounded.acc (mul_step A r)"
    if "K \<in> \<F>\<M>(A)" and "\<forall>b. b \<^bold>\<in> K \<longrightarrow> a \<succ>\<^sub>r b" for K
    using that
  proof (induction K rule: finite_multisets_induct)
    case empty
    from M\<^sub>0(1) show ?case by simp
  next
    case (add K b)
    have b_fm: "\<lbrakk>b\<rbrakk> \<in> \<F>\<M>(A)"
      using add.hyps(2) by (rule fmsingleton_finite_multisets)
    have "b \<^bold>\<in> K \<oplus> \<lbrakk>b\<rbrakk>" and "\<forall>c. c \<^bold>\<in> K \<longrightarrow> a \<succ>\<^sub>r c"
      using add.prems add.hyps b_fm by (auto simp: member_mul_nat_of fm_simps)
    then have "a \<succ>\<^sub>r b" and "M\<^sub>0 \<oplus> K \<in> Wellfounded.acc (mul_step A r)"
      using add.prems add.IH by blast+
    from H2[OF \<open>a \<succ>\<^sub>r b\<close> add.hyps(2) \<open>M\<^sub>0 \<oplus> K \<in> _\<close> msum_finite_multisets[OF M\<^sub>0(2) add.hyps(1)]]
    show ?case
      by (simp add: msum_assoc)
  qed
  show ?thesis
  proof (rule accI)
    fix N
    assume "(N, M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk>) \<in> mul_step A r"
    from mul_step_add_cases[OF this M\<^sub>0(2) a] H1 acc_K
    show "N \<in> Wellfounded.acc (mul_step A r)"
      by blast
  qed
qed

text \<open>Second, by induction on accessibility of \<open>M\<close>: if adding any \<open>b\<close> below \<open>a\<close> preserves
  accessibility, then so does adding \<open>a\<close>.\<close>

lemma acc_msum_fmsingleton_step:
  assumes H2: "\<And>b M. a \<succ>\<^sub>r b \<Longrightarrow> b \<in> A \<Longrightarrow> M \<in> Wellfounded.acc (mul_step A r) \<Longrightarrow>
      M \<in> \<F>\<M>(A) \<Longrightarrow> M \<oplus> \<lbrakk>b\<rbrakk> \<in> Wellfounded.acc (mul_step A r)"
    and a: "a \<in> A"
    and "M \<in> Wellfounded.acc (mul_step A r)" and "M \<in> \<F>\<M>(A)"
  shows "M \<oplus> \<lbrakk>a\<rbrakk> \<in> Wellfounded.acc (mul_step A r)"
  using assms(3,4)
proof (induction M rule: acc.induct)
  case (accI M)
  have acc_M: "M \<in> Wellfounded.acc (mul_step A r)"
    using accI.hyps by (rule acc.accI)
  have ih_step: "N \<oplus> \<lbrakk>a\<rbrakk> \<in> Wellfounded.acc (mul_step A r)" if "(N, M) \<in> mul_step A r" for N
    using that mul_step_finite_multisets(1)[OF that] by (rule accI.IH)
  show ?case
    by (rule acc_msum_fmsingleton_aux[OF acc_M accI.prems a ih_step H2])
qed

text \<open>Third, by well-founded induction on \<open>a\<close>: adding any \<open>a \<in> A\<close> preserves accessibility.\<close>

lemma acc_msum_fmsingleton:
  assumes "wf (r\<inverse>)" and "a \<in> A"
    and "M \<in> Wellfounded.acc (mul_step A r)" and "M \<in> \<F>\<M>(A)"
  shows "M \<oplus> \<lbrakk>a\<rbrakk> \<in> Wellfounded.acc (mul_step A r)"
  using assms
proof (induction a arbitrary: M rule: wf_induct_rule)
  case (less a)
  have ih_below: "N \<oplus> \<lbrakk>b\<rbrakk> \<in> Wellfounded.acc (mul_step A r)"
    if "a \<succ>\<^sub>r b" and "b \<in> A" and "N \<in> Wellfounded.acc (mul_step A r)" and "N \<in> \<F>\<M>(A)"
    for b N
    using less.IH[of b N] that by simp
  from acc_msum_fmsingleton_step[OF ih_below less.prems]
  show ?case .
qed

lemma mempty_acc: "\<emptyset> \<in> Wellfounded.acc (mul_step A r)"
proof (rule accI)
  fix N
  assume "(N, \<emptyset>) \<in> mul_step A r"
  then obtain M\<^sub>0 a where M\<^sub>0: "M\<^sub>0 \<in> \<F>\<M>(A)" and a: "a \<in> A" and eq: "\<emptyset> = M\<^sub>0 \<oplus> \<lbrakk>a\<rbrakk>"
    unfolding mul_step_def by blast
  from arg_cong[OF eq, of "\<lambda>M. nat_of (M a)"] M\<^sub>0 a
  show "N \<in> Wellfounded.acc (mul_step A r)"
    by (simp add: fm_simps)
qed

text \<open>Finally, every multiset is accessible: the finite ones by induction, and the others
  because no step leads to them.\<close>

lemma wf_mul_step:
  assumes "wf (r\<inverse>)"
  shows "wf (mul_step A r)"
proof -
  have "M \<in> Wellfounded.acc (mul_step A r)" if "M \<in> \<F>\<M>(A)" for M
    using that
  proof (induction M rule: finite_multisets_induct)
    case empty
    show ?case by (rule mempty_acc)
  next
    case (add M a)
    from assms add.hyps(2) add.IH add.hyps(1) show ?case
      by (rule acc_msum_fmsingleton)
  qed
  moreover have "M \<in> Wellfounded.acc (mul_step A r)" if "M \<notin> \<F>\<M>(A)" for M
    using that by (auto intro: accI dest: mul_step_finite_multisets(2))
  ultimately show ?thesis
    by (auto simp: wf_iff_acc)
qed

end

subsection \<open>Theorem 2.3.12\<close>

text \<open>Each step \<open>M\<^sub>1 \<succ>\<^sub>m\<^sub>u\<^sub>l M\<^sub>2\<close> is a sequence of one-element steps from \<open>M\<^sub>1\<close> down to \<open>M\<^sub>2\<close>,
  since \<open>M\<^sub>1 = (M\<^sub>1 \<^bold>\<setminus> X) \<oplus> X\<close> and \<open>M\<^sub>2 = (M\<^sub>1 \<^bold>\<setminus> X) \<oplus> Y\<close>.\<close>

lemma mul_ext_imp_mul_step:
  assumes "(M\<^sub>1, M\<^sub>2) \<in> mul_ext A r"
  shows "(M\<^sub>2, M\<^sub>1) \<in> (mul_step A r)\<^sup>+"
proof -
  obtain X Y where M\<^sub>1: "M\<^sub>1 \<in> \<F>\<M>(A)" and X: "X \<in> \<F>\<M>(A)" and Y: "Y \<in> \<F>\<M>(A)"
    and ne: "\<emptyset> \<noteq> X" and sub: "X \<^bold>\<subseteq> M\<^sub>1" and eq: "M\<^sub>2 = (M\<^sub>1 \<^bold>\<setminus> X) \<oplus> Y"
    and dom: "\<forall>y. y \<^bold>\<in> Y \<longrightarrow> (\<exists>x. x \<^bold>\<in> X \<and> x \<succ>\<^sub>r y)"
    using assms unfolding mul_ext_def by blast
  let ?I = "M\<^sub>1 \<^bold>\<setminus> X"
  have I: "?I \<in> \<F>\<M>(A)"
    by (rule mdiff_finite_multisets[OF M\<^sub>1])
  have "M\<^sub>1 = ?I \<oplus> X"
  proof (rule fm_eqI[OF M\<^sub>1 msum_finite_multisets[OF I X]])
    fix x
    from sub msubseteq_nat_of[OF X M\<^sub>1] have "nat_of (X x) \<le> nat_of (M\<^sub>1 x)"
      by blast
    then show "nat_of (M\<^sub>1 x) = nat_of ((?I \<oplus> X) x)"
      by (simp add: nat_of_msum[OF I X] nat_of_mdiff[OF M\<^sub>1 X])
  qed
  with mul_step_trancl[OF X ne[symmetric] I Y dom] eq show ?thesis
    by simp
qed

text \<open>Conversely, \<open>a \<succ> b\<close> gives \<open>\<lbrakk>a\<rbrakk> \<succ>\<^sub>m\<^sub>u\<^sub>l \<lbrakk>b\<rbrakk>\<close>, so a descending chain in \<open>A\<close> gives one of singletons.\<close>

lemma fmsingleton_mul_ext:
  assumes "a \<in> A" and "b \<in> A" and "a \<succ>\<^sub>r b"
  shows "(\<lbrakk>a\<rbrakk>, \<lbrakk>b\<rbrakk>) \<in> mul_ext A r"
proof -
  have fm: "\<lbrakk>a\<rbrakk> \<in> \<F>\<M>(A)" "\<lbrakk>b\<rbrakk> \<in> \<F>\<M>(A)"
    using assms(1,2) by (simp_all add: fmsingleton_finite_multisets)
  have "\<emptyset> \<noteq> \<lbrakk>a\<rbrakk>" and "\<lbrakk>a\<rbrakk> \<^bold>\<subseteq> \<lbrakk>a\<rbrakk>" and "\<lbrakk>b\<rbrakk> = (\<lbrakk>a\<rbrakk> \<^bold>\<setminus> \<lbrakk>a\<rbrakk>) \<oplus> \<lbrakk>b\<rbrakk>"
    and "\<forall>y. y \<^bold>\<in> \<lbrakk>b\<rbrakk> \<longrightarrow> (\<exists>x. x \<^bold>\<in> \<lbrakk>a\<rbrakk> \<and> x \<succ>\<^sub>r y)"
    using assms(3)
    by (auto simp: fun_eq_iff mempty_def msubseteq_def msum_def mdiff_def member_mul_iff
        fmsingleton_def zero_nat_inf_def)
  with fm show ?thesis
    unfolding mul_ext_def by blast
qed

text \<open>Theorem 2.3.12. For an ordering \<open>\<succ>\<close> on \<open>A\<close>, the finite multiset extension is
  well-founded if and only if \<open>\<succ>\<close> is. (The proof does not need \<open>\<succ>\<close> to be a partial ordering.)\<close>

theorem well_founded_mul_ext:
  assumes "r \<subseteq> A \<times> A"
  shows "well_founded (mul_ext A r) \<longleftrightarrow> well_founded r"
proof
  assume "well_founded r"
  then have "wf ((mul_step A r)\<^sup>+)"
    by (simp add: well_founded_iff_wf wf_mul_step wf_trans_cl)
  moreover have "(mul_ext A r)\<inverse> \<subseteq> (mul_step A r)\<^sup>+"
    by (auto intro: mul_ext_imp_mul_step)
  ultimately show "well_founded (mul_ext A r)"
    unfolding well_founded_iff_wf by (rule wf_subset)
next
  assume "well_founded (mul_ext A r)"
  then have "wf (inv_image ((mul_ext A r)\<inverse>) fmsingleton)"
    by (simp add: well_founded_iff_wf)
  moreover have "r\<inverse> \<subseteq> inv_image ((mul_ext A r)\<inverse>) fmsingleton"
    using assms by (auto simp: inv_image_def intro: fmsingleton_mul_ext)
  ultimately show "well_founded r"
    unfolding well_founded_iff_wf by (rule wf_subset)
qed

end
