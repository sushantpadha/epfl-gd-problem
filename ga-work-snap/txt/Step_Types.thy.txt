(* Type reasoning for recursive computations represented by step functions *)
theory Step_Types
  imports Step_Universal
begin

subsection "Type reasoning about recursive functions"

(* a type is just a set of natural numbers *)
(* XXX not sure if a set or predicate is better here *)
type_synonym sftype = "nat set"

(* the natural-number type constructor *)
abbreviation sfNat :: sftype ("\<^bold>\<nat>") where "sfNat \<equiv> UNIV"

(* the function type constructor for functions from s to t *)
definition sfFun :: "sftype \<Rightarrow> sftype \<Rightarrow> sftype" (infixr "\<^bold>\<Rightarrow>" 200) where
  "sfFun s t \<equiv> {n. \<exists>f. n = \<lbrace>f\<rbrace> \<and> s \<subseteq> sfdom (pr2fi f) \<and> sfimg s (pr2fi f) \<subseteq> t}"

lemma sfFunI: "s \<subseteq> sfdom (pr2fi f) \<Longrightarrow> sfimg s (pr2fi f) \<subseteq> t \<Longrightarrow> \<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t"
  using sfFun_def by auto

lemma sfFunE: "\<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> (s \<subseteq> sfdom (pr2fi f) \<Longrightarrow> sfimg s (pr2fi f) \<subseteq> t \<Longrightarrow> P) \<Longrightarrow> P"
  using sfFun_def by auto

lemma sfFun_niscode: "\<not> iscode (ft::pridx) fn \<Longrightarrow> fn \<notin> s \<^bold>\<Rightarrow> t"
  using iscode_def sfFun_def by auto

lemma sfFun_ex_sfd: "fn \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> a \<in> s \<Longrightarrow> \<exists>fi r s. fn = \<lbrace>fi\<rbrace> \<and> sfd (pr2fi fi) a s r"
proof -
  assume a: "a \<in> s" and fn: "fn \<in> sfFun s t"
  then obtain fi where fi: "fn = \<lbrace>fi\<rbrace>" and dom: "s \<subseteq> sfdom (pr2fi fi)" and
                       img: "sfimg s (pr2fi fi) \<subseteq> t"
    using sfFun_def by auto
  then obtain r s where "sfd (pr2fi fi) a s r"
    by (metis a mem_Collect_eq sfdom_def sfdomp_sfd subset_iff)
  then have "fn = \<lbrace>fi\<rbrace> \<and> sfd (pr2fi fi) a s r"
    by (simp add: fi)
  then show ?thesis by auto
qed

lemma sfFun_ex_sfde: "fn \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> a \<in> s \<Longrightarrow> \<exists>fi r. fn = \<lbrace>fi\<rbrace> \<and> sfde (pr2fi fi) a r"
  using sfFun_ex_sfd sfde_def by auto

lemma sfFun_sfd_result: "\<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> a \<in> s \<Longrightarrow> sfd (pr2fi f) a y r \<Longrightarrow> r \<in> t"
  by (meson in_mono sfFunE sfimgI)

lemma sfFun_sfde_result: "\<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> a \<in> s \<Longrightarrow> sfde (pr2fi f) a r \<Longrightarrow> r \<in> t"
  by (meson in_mono sfFunE sfde_def sfimgI)

(* introduction/elimination rules for pridx function codes *)
lemma sfFun_code_sfdeI: "(\<And>a. a \<in> s \<Longrightarrow> \<exists>r \<in> t. sfde (pr2fi f) a r) \<Longrightarrow> \<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t"
proof -
  assume sfde: "\<And>a. a \<in> s \<Longrightarrow> \<exists>r \<in> t. sfde (pr2fi f) a r"
  show "\<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t"
  proof (intro sfFunI)
    show "s \<subseteq> sfdom (pr2fi f)"
      by (metis sfde Zero_not_Suc sfdeE sfdomI subset_eq)
  next
    show "sfimg s (pr2fi f) \<subseteq> t"
    proof (intro subsetI)
      fix a
      show "a \<in> sfimg s (pr2fi f) \<Longrightarrow> a \<in> t"
        by (metis order_refl sfd_mono_sfr sfde sfde_def sfimgE sfr_unique)
    qed
  qed
qed

lemma sfFun_code_sfdeE: "\<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> a \<in> s \<Longrightarrow> \<exists>r \<in> t. sfde (pr2fi f) a r"
  by (metis (no_types, opaque_lifting) decode_encode sfFun_ex_sfde sfFun_sfde_result)

lemma sfFun_code_iff_sfde: "\<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t \<longleftrightarrow> (\<forall>a \<in> s. \<exists>r \<in> t. sfde (pr2fi f) a r)"
  by (meson sfFun_code_sfdeE sfFun_code_sfdeI)

(* introduction/elimination rules for functions as natural-number variables *)
lemma sfFun_sfdeI: "fn = \<lbrace>f\<rbrace> \<Longrightarrow> (\<forall>a \<in> s. \<exists>r \<in> t. sfde (pr2fi f) a r) \<Longrightarrow> fn \<in> s \<^bold>\<Rightarrow> t"
  using sfFun_code_sfdeI by blast

lemma sfFun_sfdeE: "fn \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> (\<exists>f. fn = \<lbrace>f\<rbrace> \<and> (\<forall>a \<in> s. \<exists>r \<in> t. sfde (pr2fi f) a r))"
  by (metis iscode_encode_decode sfFun_code_iff_sfde sfFun_niscode)

lemma sfFun_iff_sfde: "fn \<in> s \<^bold>\<Rightarrow> t \<longleftrightarrow> (\<exists>f. fn = \<lbrace>f\<rbrace> \<and> (\<forall>a \<in> s. \<exists>r \<in> t. sfde (pr2fi f) a r))"
  using sfFun_sfdeE sfFun_sfdeI by blast

(* directly obtain a pridx result when the result is a continuation of function type *)
lemma sfFun_sfde_contE:
  assumes fn: "fn \<in> s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u"
  shows "\<exists>f. fn = \<lbrace>f\<rbrace> \<and> (\<forall>a \<in> s. \<exists>g::pridx. \<lbrace>g\<rbrace> \<in> t \<^bold>\<Rightarrow> u \<and> sfde (pr2fi f) a \<lbrace>g\<rbrace>)"
proof -
  define f::pridx where "f \<equiv> decode fn"
  have "\<forall>a \<in> s. \<exists>g::pridx. \<lbrace>g\<rbrace> \<in> t \<^bold>\<Rightarrow> u \<and> sfde (pr2fi f) a \<lbrace>g\<rbrace>"
  proof (intro ballI)
    fix a
    assume "a \<in> s"
    then obtain gn where gs: "sfde (pr2fi f) a gn" and gn: "gn \<in> t \<^bold>\<Rightarrow> u"
      by (metis decode_encode f_def fn sfFun_iff_sfde)
    define g::pridx where "g \<equiv> decode gn"
    have "\<lbrace>g\<rbrace> \<in> t \<^bold>\<Rightarrow> u \<and> sfde (pr2fi f) a \<lbrace>g\<rbrace>"
      by (metis gs g_def gn iscode_encode_decode sfFun_niscode)
    then show "\<exists>g::pridx. \<lbrace>g\<rbrace> \<in> t \<^bold>\<Rightarrow> u \<and> sfde (pr2fi f) a \<lbrace>g\<rbrace>" by auto
  qed
  then show ?thesis
    using fn sfFun_sfdeE by blast
qed

lemma sfFun_code_sfde_contE:
  assumes fn: "\<lbrace>f\<rbrace> \<in> s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u"
  shows "\<forall>a \<in> s. \<exists>g::pridx. \<lbrace>g\<rbrace> \<in> t \<^bold>\<Rightarrow> u \<and> sfde (pr2fi f) a \<lbrace>g\<rbrace>"
  using fn sfFun_sfde_contE by fastforce

lemma sfFun_sfAppE:
  assumes fn: "fn \<in> s \<^bold>\<Rightarrow> t" and h: "\<forall>a\<in>s. \<exists>r\<in>t. sfde sfApp \<langle>fn,a\<rangle> r \<Longrightarrow> P"
  shows "P"
  by (metis fn h sfApp_sfdeI sfFun_iff_sfde)

lemma sfFun_sfApp2E:
  assumes fn: "fn \<in> s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u" and h: "\<forall>a\<in>s. \<forall>b\<in>t. \<exists>r\<in>u. sfde sfApp2 \<langle>fn,a,b\<rangle> r \<Longrightarrow> P"
  shows "P"
  by (metis fn h sfApp2_sfde sfFun_code_sfdeE sfFun_sfde_contE)

lemma sfFun_sfApp3E:
  assumes fn: "fn \<in> s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u \<^bold>\<Rightarrow> v" and
          h: "\<forall>a\<in>s. \<forall>b\<in>t. \<forall>c\<in>u. \<exists>r\<in>v. sfde sfApp3 \<langle>fn,a,b,c\<rangle> r \<Longrightarrow> P"
        shows "P"
  by (smt (verit, ccfv_threshold) fn h sfApp2_sfdeE sfApp3_sfde sfFun_ex_sfd sfFun_sfApp2E
      sfFun_sfde_result)


subsection "Constant functions as step functions"

definition sfConst :: "nat \<Rightarrow> pridx" where
  "sfConst c \<equiv> prconstfi (Suc c)"

lemma sfConst_sfde: "sfde (pr2fi (sfConst c)) a c"
  by (metis pr2fi_prconstfi sfConst_def sfdeI zero_order(3))

lemma sfConst_sfdomp: "sfdomp (pr2fi (sfConst c)) n"
  by (simp add: sfConst_def sfdomp_def)

lemma sfConst_sfdom: "sfdom (pr2fi (sfConst c)) = UNIV"
  by (simp add: sfConst_sfdomp sfdom_def)

(* a function producing the constant c is of type s \<^bold>\<Rightarrow> t provided c is of type t *)
lemma sfConst_sftype: "c \<in> t \<Longrightarrow> \<lbrace>sfConst c\<rbrace> \<in> s \<^bold>\<Rightarrow> t"
proof (intro sfFunI)
  show "s \<subseteq> sfdom (pr2fi (sfConst c))"
    by (simp add: sfConst_sfdom)
next
  show "c \<in> t \<Longrightarrow> sfimg s (pr2fi (sfConst c)) \<subseteq> t"
    by (metis diff_Suc_1 pr2fi_prconstfi sfConst_def sfd_def sfimgE subsetI)
qed


subsection "The successor function as a step function"

definition sfSuc :: "pridx" where
  "sfSuc \<equiv> prSucr prSucL"

lemma sfSuc_sfd: "sfd (pr2fi sfSuc) a 0 (Suc a)"
  by (simp add: pr2fi_n2pr sfSuc_def sfd_def)

lemma sfSuc_sfde: "sfde (pr2fi sfSuc) a (Suc a)"
  using sfSuc_sfd sfde_def by auto

lemma sfSuc_sfdom: "sfdom (pr2fi (sfSuc)) = UNIV"
  by (simp add: sfSuc_def sfdom_def sfdomp_def)

lemma sfSuc_sftype: "\<lbrace>sfSuc\<rbrace> \<in> sfNat \<^bold>\<Rightarrow> sfNat"
  by (simp add: sfFunI sfSuc_sfdom)


end