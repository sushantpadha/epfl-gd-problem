(* Interpretation of primitive-recursive functions as step functions defining computations *)
theory Step_Combinators
  imports Step_Types
begin


subsection "Continuations"

(* build a continuation: given a number n encoding current state and a coded step function g,
   code a step function f that takes its x argument and invokes g with \<langle>n,x\<rangle> as x. *)
definition prcontfi :: "any \<Rightarrow> pridx \<Rightarrow> pridx" where
  "prcontfi n g \<equiv> prSub g (prSub prPair (prconstfi n) (prInit rInitL)) (prInit rInitR)"

definition prContFun :: "pridx" where
  "prContFun \<equiv> priof (\<lambda>n g. \<lbrace>prcontfi n (decode g)\<rbrace>)"

lemma n2pr_prcontfiI [intro!]: 
        "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>g x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>prcontfi (n x y) (g x y)\<rbrace>)"
  by (unfold prcontfi_def, auto)

lemma pr2fi_prcontfi: "pr2fi (prcontfi n g) x y = pr2fi g \<langle>n,x\<rangle> y"
proof -
  have "\<And>x y. pr2fi (prSub prPair (prconstfi n) (prInit rInitL)) x y = \<langle>n,x\<rangle>"
    by (simp)
  then show ?thesis
    by (simp add: prcontfi_def)
qed

lemma pr2fi_prContFun: "pr2fi prContFun n \<lbrace>g\<rbrace> = \<lbrace>prcontfi n g\<rbrace>"
  by (simp add: decode_encode n2pr_coding_decodeI n2pr_prcontfiI pr2fi_priof prContFun_def)

lemma sfd_prcontfi: "sfd (pr2fi (prcontfi n g)) x y r = sfd (pr2fi g) \<langle>n,x\<rangle> y r"
  by (simp add: pr2fi_n2pr pr2fi_prcontfi sfd_def)

lemma sfde_prcontfi: "sfde (pr2fi (prcontfi n g)) x r = sfde (pr2fi g) \<langle>n,x\<rangle> r"
  by (simp add: sfd_prcontfi sfde_def)


subsection "Recursive function combinators"

(* the identity combinator I is just the code for a function that returns its argument *)
definition rcombI :: pridx where
  "rcombI \<equiv> prInit rInitS"

(* the K combinator takes argument x and encodes a constant function yielding x *)
definition rcombK :: pridx where
  "rcombK \<equiv> prSucr (prSucx prConstFunx)"


(* the I combinator *)
lemma recfcode_rcombI: "recfcode \<lbrace>rcombI\<rbrace> id"
proof -
  define fi where "fi \<equiv> prInit rInitS"
  define f where "f \<equiv> pr2fi fi"
  have "\<forall>x. \<exists>y. sfd f x y (id x)" using fi_def f_def sfd_def by auto
  then have "spnf f id" by (simp add: f_def pr2fi_n2pr spnf_sfdI)
  then show "recfcode \<lbrace>rcombI\<rbrace> id" using f_def fi_def rcombI_def recfcodeI by force
qed

lemma recfev_rcombI: "recfev \<lbrace>rcombI\<rbrace> x = x"
  using recfcode_rcombI recfev_eq by auto

lemma rcombI_sfde: "sfde (pr2fi rcombI) x x"
  using recfcode_def recfcode_rcombI sfde_def spnf_def by force

lemma fcombI_sfdomp: "sfdomp (pr2fi rcombI) n"
  by (simp add: rcombI_def sfdomp_def)

lemma fcombI_sfdom: "sfdom (pr2fi rcombI) = UNIV"
  by (simp add: rcombI_def sfdom_def sfdomp_def)

lemma rcombI_sftype: "\<lbrace>rcombI\<rbrace> \<in> t \<^bold>\<Rightarrow> t"
proof (intro sfFunI)
  show "t \<subseteq> sfdom (pr2fi rcombI)"
    by (simp add: fcombI_sfdom)
next
  show "sfimg t (pr2fi rcombI) \<subseteq> t"
  proof (intro subsetI)
    fix r
    assume "r \<in> sfimg t (pr2fi rcombI)"
    then show "r \<in> t"
      by (metis diff_Suc_1 pr2fi_prSucL prSucL_def rcombI_def sfd_def sfimgE)
  qed
qed


(* the K combinator *)
lemma pr2fi_rcombK: "pr2fi rcombK x y = Suc \<lbrace>sfConst x\<rbrace>"
  by (simp add: rcombK_def sfConst_def)

(* XXX recvev is probably obsolete because it works only on total functions *)
lemma recfev_rcombK: "recfev \<lbrace>rcombK\<rbrace> x = \<lbrace>prconstfi (Suc x)\<rbrace>"
proof -
  define f where "f \<equiv> \<lambda>x. \<lbrace>prconstfi (Suc x)\<rbrace>"
  have "spnf (pr2fi (prSucr (prSucx prConstFunx))) f"
    by (metis f_def gr_implies_not_zero pr2fi_n2pr pr2fi_rcombK rcombK_def sfConst_def sfdeI
        spnf_def)
  then have "recfcode \<lbrace>rcombK\<rbrace> f" using rcombK_def recfcode_def by auto
  then have "recfev \<lbrace>rcombK\<rbrace> x = f x" by (rule recfev_eq)
  then show ?thesis using f_def by simp
qed

lemma recfev_recfev_rcombK: "recfev (recfev \<lbrace>rcombK\<rbrace> x) y = x"
proof -
  have "spnf (pr2fi (prconstfi (Suc x))) (\<lambda>y. x)"
    using pr2fi_n2pr sfConst_def sfConst_sfde spnfI by presburger
  then have "recfcode \<lbrace>prconstfi (Suc x)\<rbrace> (\<lambda>y. x)" using recfcodeI by auto
  then have "recfev \<lbrace>prconstfi (Suc x)\<rbrace> y = x" using recfev_eq by auto
  then show ?thesis by (simp add: recfev_rcombK)
qed

lemma rcombK_sfde: 
  assumes ra: "sfde (pr2fi rcombK) a \<lbrace>ra\<rbrace>" and rb: "sfde (pr2fi ra) \<lbrace>b\<rbrace> rb"
  shows "rb = a"
proof -
  have "\<And>y. pr2fi prConstFunx a y = \<lbrace>prconstfi a\<rbrace>" by simp
  then have "\<And>y. pr2fi (prSucx prConstFunx) a y = \<lbrace>prconstfi (Suc a)\<rbrace>" by simp
  then have "\<And>y. pr2fi rcombK a y = Suc \<lbrace>prconstfi (Suc a)\<rbrace>" by (simp add: rcombK_def)
  then have ra: "ra = prconstfi (Suc a)"
    by (metis decode_encode nat.inject ra sfdeE)
  then have "\<And>x y. pr2fi ra x y = Suc a" by auto
  then show "rb = a"
    by (metis rb recfev_rcombK recfev_recfev_rcombK sfdeE)
qed

lemma rcombK_sfdomp: "sfdomp (pr2fi rcombK) n"
  by (simp add: pr2fi_rcombK sfdompI)

lemma rcombK_sfdom: "sfdom (pr2fi rcombK) = UNIV"
  by (simp add: pr2fi_rcombK sfdom_def sfdomp_def)

lemma rcombK_sftype: "\<lbrace>rcombK\<rbrace> \<in> t \<^bold>\<Rightarrow> s \<^bold>\<Rightarrow> t"
proof (intro sfFunI)
  show "t \<subseteq> sfdom (pr2fi rcombK)"
    by (simp add: rcombK_sfdom)
next
  show "sfimg t (pr2fi rcombK) \<subseteq> s \<^bold>\<Rightarrow> t"
    by (metis diff_Suc_1 pr2fi_rcombK sfConst_sftype sfd_def sfimgE subsetI)
qed


subsection "The functional substitution or S combinator"

(* post-continuation implementation function for S combinator *)
definition rcombS_impl :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rcombS_impl a b c s \<equiv> if sfapp1 \<langle>a,c\<rangle> s \<noteq> 0 \<and> sfapp1 \<langle>b,c\<rangle> s \<noteq> 0
                          then sfapp1 \<langle>sfapp1 \<langle>a,c\<rangle> s - 1, sfapp1 \<langle>b,c\<rangle> s - 1\<rangle> s
                          else 0"

(* second S continuation: gets called with arguments x=c and step count y *)
definition rcombS_abc :: pridx where
  "rcombS_abc = priof (\<lambda>x y. rcombS_impl (cpx (cpx x)) (cpy (cpx x)) (cpy x) y)"

(* first S continuation: gets called with argument x=\<langle>a,b\<rangle> and step count y *)
definition rcombS_ab :: pridx where
  "rcombS_ab \<equiv> prSucr (prSub prContFun prProjL (prCode rcombS_abc))"

(* the S combinator: functional substitution *)
definition rcombS :: pridx where
  "rcombS \<equiv> prSucr (prSub prContFun prProjL (prCode rcombS_ab))"


lemma n2pr_rcombS_implI: "n2pr a \<Longrightarrow> n2pr b \<Longrightarrow> n2pr c \<Longrightarrow> n2pr s
                         \<Longrightarrow> n2pr (\<lambda>x y. rcombS_impl (a x y) (b x y) (c x y) (s x y))"
  by (unfold rcombS_impl_def, auto)

lemma pr2fi_rcombS_abc: "pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> s = rcombS_impl a b c s"
proof -
  have "n2pr (\<lambda>x. rcombS_impl (cpx (cpx x)) (cpy (cpx x)) (cpy x))"
    by (auto intro!: n2pr_rcombS_implI)
  then have "pr2fi rcombS_abc = (\<lambda>x. rcombS_impl (cpx (cpx x)) (cpy (cpx x)) (cpy x))"
    by (simp add: pr2fi_priof rcombS_abc_def)
  then show ?thesis by simp
qed

lemma rcombS_abc_sfde: 
  assumes ac: "sfde (pr2fi a) c \<lbrace>ac\<rbrace>" and bc: "sfde (pr2fi b) c bc" and
          acbc: "sfde (pr2fi ac) bc acbc"
        shows "sfde (pr2fi rcombS_abc) \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> acbc" and
              "pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> s \<noteq> 0 \<Longrightarrow> pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> s = Suc acbc"
proof -
  from ac have acapp: "sfde sfapp1 \<langle>\<lbrace>a\<rbrace>,c\<rangle> \<lbrace>ac\<rbrace>" by (rule sfapp1_sfde)
  then obtain acs where acs: "sfapp1 \<langle>\<lbrace>a\<rbrace>,c\<rangle> acs = Suc \<lbrace>ac\<rbrace>" by (meson sfdeE)
  from bc have bcapp: "sfde sfapp1 \<langle>\<lbrace>b\<rbrace>,c\<rangle> bc" by (rule sfapp1_sfde)
  then obtain bcs where bcs: "sfapp1 \<langle>\<lbrace>b\<rbrace>,c\<rangle> bcs = Suc bc" by (meson sfdeE)
  from acbc have acbcapp: "sfde sfapp1 \<langle>\<lbrace>ac\<rbrace>,bc\<rangle> acbc" by (rule sfapp1_sfde)
  then obtain acbcs where acbcs: "sfapp1 \<langle>\<lbrace>ac\<rbrace>,bc\<rangle> acbcs = Suc acbc" by (meson sfdeE)

  (* if rcombS_impl ever terminates, then it terminates with the correct answer *)
  have correct: "\<And>s. rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c s \<noteq> 0 \<Longrightarrow> rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c s = Suc acbc"
  proof -
    fix s
    assume ne0: "rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c s \<noteq> 0"
    have "sfapp1 \<langle>\<lbrace>a\<rbrace>,c\<rangle> s \<noteq> 0" by (meson ne0 rcombS_impl_def)
    then have "sfapp1 \<langle>\<lbrace>a\<rbrace>,c\<rangle> s = Suc \<lbrace>ac\<rbrace>"
      by (meson acapp linorder_not_le sfdeE sflockedE sflocked_sfapp1)
    then have aceq: "sfapp1 \<langle>\<lbrace>a\<rbrace>,c\<rangle> s - 1 = \<lbrace>ac\<rbrace>" by simp
    have "sfapp1 \<langle>\<lbrace>b\<rbrace>,c\<rangle> s \<noteq> 0" by (meson ne0 rcombS_impl_def)
    then have "sfapp1 \<langle>\<lbrace>b\<rbrace>,c\<rangle> s = Suc bc"
      by (metis bcapp linorder_not_le sfapp1_def sfdeE sflock_mono)
    then have bceq: "sfapp1 \<langle>\<lbrace>b\<rbrace>,c\<rangle> s - 1 = bc" by simp
    have "sfapp1 \<langle>\<lbrace>ac\<rbrace>,bc\<rangle> s \<noteq> 0"
      by (metis aceq bceq ne0 rcombS_impl_def)
    then have "sfapp1 \<langle>\<lbrace>ac\<rbrace>,bc\<rangle> s = Suc acbc"
      by (meson acbcapp not_le_imp_less sfdeE sflockedE sflocked_sfapp1)
    then show "rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c s = Suc acbc"
      by (metis aceq bceq ne0 rcombS_impl_def)
  qed
  then show "pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> s \<noteq> 0 \<Longrightarrow> pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> s = Suc acbc"
    using pr2fi_rcombS_abc by auto

  (* there is some step s (not necessarily the first) at which rcombS_impl terminates *)
  define s where "s \<equiv> max (max acs bcs) acbcs"
  have acs': "sfapp1 \<langle>\<lbrace>a\<rbrace>,c\<rangle> s = Suc \<lbrace>ac\<rbrace>"
    by (metis acs max.cobounded1 s_def sflockedE sflocked_sfapp1)
  have bcs': "sfapp1 \<langle>\<lbrace>b\<rbrace>,c\<rangle> s = Suc bc"
    by (metis bcs max.cobounded1 max.commute s_def sflockedE sflocked_sfapp1)
  have acbcs': "sfapp1 \<langle>\<lbrace>ac\<rbrace>,bc\<rangle> s = Suc acbc"
    by (metis acbcs max.cobounded2 s_def sflockedE sflocked_sfapp1)
  have sne0: "rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c s \<noteq> 0"
    by (simp add: acbcs' acs' bcs' rcombS_impl_def)
  then obtain sl where "rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c sl \<noteq> 0" and 
                       sll: "sl = (LEAST s. rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c s \<noteq> 0)"
    by (metis (mono_tags, lifting) LeastI)
  then have rsl: "rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c sl = Suc acbc"
    using correct by blast
  have lt: "\<forall>s<sl. rcombS_impl \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> c s = 0"
    using not_less_Least sll by blast
  then show "sfde (pr2fi rcombS_abc) \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> acbc"
    using pr2fi_n2pr pr2fi_rcombS_abc rsl sfdeI by force
qed

(* the combinator always terminates yielding the first continuation *)
lemma rcombS_sfde_ab: "sfde (pr2fi rcombS) a \<lbrace>prcontfi a rcombS_ab\<rbrace>"
proof -
  have "\<And>y. pr2fi (prSub prContFun prProjL (prCode rcombS_ab)) a y = \<lbrace>prcontfi a rcombS_ab\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombS a y = Suc \<lbrace>prcontfi a rcombS_ab\<rbrace>"
    by (simp add: rcombS_def)
  then show ?thesis
    using pr2fi_n2pr sfdeI by blast
qed

(* the first continuation always terminates yielding the second *)
lemma rcombS_sfde_abc: "sfde (pr2fi (prcontfi a rcombS_ab)) b \<lbrace>prcontfi \<langle>a,b\<rangle> rcombS_abc\<rbrace>"
proof -
  have "\<And>y. pr2fi (prSub prContFun prProjL (prCode rcombS_abc)) a y = \<lbrace>prcontfi a rcombS_abc\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombS_ab \<langle>a,b\<rangle> y = Suc \<lbrace>prcontfi \<langle>a,b\<rangle> rcombS_abc\<rbrace>"
    by (simp add: pr2fi_prContFun rcombS_ab_def)
  then show ?thesis
    using pr2fi_n2pr pr2fi_prcontfi sfd_def sfde_def by auto
qed

lemma rcombS_sfde: 
  assumes ra: "sfde (pr2fi rcombS) \<lbrace>a\<rbrace> \<lbrace>ra\<rbrace>" and rb: "sfde (pr2fi ra) \<lbrace>b\<rbrace> \<lbrace>rb\<rbrace>" and
          rc: "sfde (pr2fi rb) c rc" and
          ac: "sfde (pr2fi a) c \<lbrace>ac\<rbrace>" and bc: "sfde (pr2fi b) c bc" and
          acbc: "sfde (pr2fi ac) bc acbc"
  shows "rc = acbc"
proof -

  (* prove the first continuation construction works *)
  have "\<And>x y. pr2fi (prSub prContFun prProjL (prCode rcombS_ab)) x y = \<lbrace>prcontfi x rcombS_ab\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombS \<lbrace>a\<rbrace> y = Suc \<lbrace>prcontfi \<lbrace>a\<rbrace> rcombS_ab\<rbrace>"
    by (simp add: rcombS_def)
  then have "ra = prcontfi \<lbrace>a\<rbrace> rcombS_ab"
    by (metis decode_encode diff_Suc_1 ra sfdeE)
  then have pra: "\<And>x y. pr2fi ra x y = pr2fi rcombS_ab \<langle>\<lbrace>a\<rbrace>,x\<rangle> y"
    using pr2fi_prcontfi by force

  (* prove the second continuation construction works *)
  have "\<And>x y. pr2fi (prSub prContFun prProjL (prCode rcombS_abc)) x y = \<lbrace>prcontfi x rcombS_abc\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombS_ab \<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle> y = Suc \<lbrace>prcontfi \<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle> rcombS_abc\<rbrace>"
    by (simp add: rcombS_ab_def)
  then have "rb = prcontfi \<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle> rcombS_abc"
    by (metis pra decode_encode nat.inject rb sfdeE)
  then have prb: "\<And>x y. pr2fi rb x y = pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,x\<rangle> y"
    using pr2fi_prcontfi by force

  (* complete the execution with all arguments *)
  obtain s where "pr2fi rb c s = Suc rc"
    by (meson rc sfdeE)
  then have eqrc: "pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> s = Suc rc"
    by (simp add: prb)
  then have "pr2fi rcombS_abc \<langle>\<langle>\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>\<rangle>,c\<rangle> s = Suc acbc"
    by (metis Zero_not_Suc ac acbc bc rcombS_abc_sfde(2))
  then show "rc = acbc"
    by (simp add: eqrc)
qed

lemma rcombS_sfde_sfApp3:
  assumes ra: "sfde sfApp3 \<langle>\<lbrace>rcombS\<rbrace>,\<lbrace>a\<rbrace>,\<lbrace>b\<rbrace>,c\<rangle> rc" and
          ac: "sfde (pr2fi a) c \<lbrace>ac\<rbrace>" and bc: "sfde (pr2fi b) c bc" and
          acbc: "sfde (pr2fi ac) bc acbc"
        shows "rc = acbc"
proof -
  obtain cb and cc where "sfde (pr2fi rcombS) \<lbrace>a\<rbrace> \<lbrace>cb\<rbrace>" and "sfde (pr2fi cb) \<lbrace>b\<rbrace> \<lbrace>cc\<rbrace>" and
                         "sfde (pr2fi cc) c rc"
    using ra sfApp3_sfdeE by blast
  then show ?thesis
    using ac acbc bc rcombS_sfde by force
qed

lemma rcombS_sfdom: "sfdom (pr2fi rcombS) = UNIV"
  by (metis Suc_neq_Zero UNIV_eq_I pr2fi_prSucr rcombS_def sfdomI)

lemma rcombS_abc_sftype: "a \<in> s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u \<Longrightarrow> b \<in> s \<^bold>\<Rightarrow> t \<Longrightarrow> \<lbrace>prcontfi \<langle>a,b\<rangle> rcombS_abc\<rbrace> \<in> s \<^bold>\<Rightarrow> u"
proof (intro sfFun_code_sfdeI)
  fix c
  assume a: "a \<in> s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u" and b: "b \<in> s \<^bold>\<Rightarrow> t" and c: "c \<in> s"

  obtain fb where fb: "b = \<lbrace>fb\<rbrace>" and "\<forall>a \<in> s. \<exists>r \<in> t. sfde (pr2fi fb) a r"
    using b sfFun_iff_sfde by auto
  then obtain bc where bc: "sfde (pr2fi fb) c bc" and bct: "bc \<in> t"
    using c by blast

  obtain fa where fa: "a = \<lbrace>fa\<rbrace>" and "\<forall>a \<in> s. \<exists>r \<in> t \<^bold>\<Rightarrow> u. sfde (pr2fi fa) a r"
    using a sfFun_iff_sfde by auto
  then obtain ac where dac: "sfde (pr2fi fa) c ac" and "ac \<in> t \<^bold>\<Rightarrow> u"
    using c by blast
  then obtain fac where fac: "ac = \<lbrace>fac\<rbrace>" and "\<forall>a \<in> t. \<exists>r \<in> u. sfde (pr2fi fac) a r"
    using sfFun_iff_sfde by auto
  then obtain acbc where acbc: "sfde (pr2fi fac) bc acbc" and acbcu: "acbc \<in> u"
    using bct by blast
  then have "sfde (pr2fi (prcontfi \<langle>a,b\<rangle> rcombS_abc)) c acbc"
    using fa fac fb dac bc rcombS_abc_sfde(1) sfde_prcontfi by blast
  then show "\<exists>r\<in>u. sfde (pr2fi (prcontfi \<langle>a,b\<rangle> rcombS_abc)) c r"
    using acbcu by auto
qed

lemma rcombS_ab_sftype: "a \<in> s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u \<Longrightarrow> \<lbrace>prcontfi a rcombS_ab\<rbrace> \<in> (s \<^bold>\<Rightarrow> t) \<^bold>\<Rightarrow> (s \<^bold>\<Rightarrow> u)"
  by (meson rcombS_abc_sftype rcombS_sfde_abc sfFun_iff_sfde)

lemma rcombS_sftype: "\<lbrace>rcombS\<rbrace> \<in> (s \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> u) \<^bold>\<Rightarrow> (s \<^bold>\<Rightarrow> t) \<^bold>\<Rightarrow> (s \<^bold>\<Rightarrow> u)"
  by (meson rcombS_ab_sftype rcombS_sfde_ab sfFun_iff_sfde)


subsection "The R combinator for functional primitive recursion"

(* termination condition for R combinator implementation *)
definition rcombR_cond :: "nat \<Rightarrow> pridx \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> pridx list \<Rightarrow> nat \<Rightarrow> bool" where
  "rcombR_cond g h n R C s \<equiv> Suc n = length R \<and> nthu R 0 = g \<and> n = length C \<and>
                             (\<forall>x<n. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C x\<rbrace> \<and>
                                    sfApp \<langle>\<lbrace>nthu C x\<rbrace>,nthu R x\<rangle> s = Suc (nthu R (Suc x)))"

(* post-continuation implementation function for R combinator *)
definition rcombR_impl :: "nat \<Rightarrow> pridx \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> pridx list \<Rightarrow> nat \<Rightarrow> nat" where
  "rcombR_impl g h n R C s \<equiv> if rcombR_cond g h n R C s then Suc (nthu R n) else 0"

(* second R continuation: gets called with arguments x=c and step count y *)
definition sfcombR_ghn :: n2f where
  "sfcombR_ghn x y \<equiv> rcombR_impl (cpx (cpx x)) (decode (cpy (cpx x))) (cpy x)
                                 (decode (cpx (cpx y))) (decode (cpy (cpx y))) (cpy y)"
definition rcombR_ghn :: pridx where
  "rcombR_ghn = priof (sflock sfcombR_ghn)"

(* first R continuation: gets called with argument x=\<langle>a,b\<rangle> and step count y *)
definition rcombR_gh :: pridx where
  "rcombR_gh \<equiv> prSucr (prSub prContFun prProjL (prCode rcombR_ghn))"

(* the R combinator: functional primitive recursion *)
definition rcombR :: pridx where
  "rcombR \<equiv> prSucr (prSub prContFun prProjL (prCode rcombR_gh))"

(* the R combinator *)

(* the termination condition is monotonic in the step count *)
lemma rcombr_cond_mono: 
  assumes c: "rcombR_cond g h n R C s" and s: "s \<le> s'"
  shows "rcombR_cond g h n R C s'"
proof -
  have "\<forall>x<n. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C x\<rbrace>" using c rcombR_cond_def by blast
  then have C: "\<forall>x<n. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s' = Suc \<lbrace>nthu C x\<rbrace>" using s sfApp_mono by blast
  have "\<forall>x<n. sfApp \<langle>\<lbrace>nthu C x\<rbrace>,nthu R x\<rangle> s = Suc (nthu R (Suc x))" using c rcombR_cond_def by blast
  then have R: "\<forall>x<n. sfApp \<langle>\<lbrace>nthu C x\<rbrace>,nthu R x\<rangle> s' = Suc (nthu R (Suc x))" using s sfApp_mono by blast
  show ?thesis using C R c rcombR_cond_def by force
qed

lemma n2pr_rcombR_implI: "n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>h x y\<rbrace>) \<Longrightarrow> n2pr n \<Longrightarrow>
                          n2pr (\<lambda>x y. \<lbrace>R x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>C x y\<rbrace>) \<Longrightarrow> n2pr s
                         \<Longrightarrow> n2pr (\<lambda>x y. rcombR_impl (g x y) (h x y) (n x y) (R x y) (C x y) (s x y))"
  by (unfold rcombR_cond_def rcombR_impl_def, auto intro!: n2pr_nthu_nat)

(* from a longer condition we can get a shorter condition *)
lemma rcombr_cond_take:
  assumes cond: "rcombR_cond g h n R C s" and le: "n' \<le> n"
  shows "rcombR_cond g h n' (take (Suc n') R) (take n' C) s"
proof -
  define R' where "R' \<equiv> take (Suc n') R"
  define C' where "C' \<equiv> take n' C"

  have lR: "Suc n = length R" using cond rcombR_cond_def by blast
  then have "min (length R) (Suc n') = Suc n'" using le by force
  then have lR': "Suc n' = length R'" by (simp add: R'_def)

  have "nthu R 0 = g" using cond rcombR_cond_def by blast
  then have "R ! 0 = g" by (metis gr0_conv_Suc lR nthu_eq_nth_def)
  then have "R' ! 0 = g" by (simp add: R'_def)
  then have R0: "nthu R' 0 = g" by (metis lR' nthu_eq_nth_def zero_less_Suc)

  have lC: "n = length C" using cond rcombR_cond_def by blast
  then have "min (length C) n' = n'" using le by force
  then have lC': "n' = length C'" by (simp add: C'_def)

  have RC: "\<forall>x<n'. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C' x\<rbrace> \<and>
                   sfApp \<langle>\<lbrace>nthu C' x\<rbrace>,nthu R' x\<rangle> s = Suc (nthu R' (Suc x))"
  proof (intro allI impI)
    fix x
    assume ltn: "x < n'"
    have "sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C x\<rbrace>" using ltn cond le rcombR_cond_def by auto
    then have R: "sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C' x\<rbrace>" by (metis C'_def ltn nthu_take)
    have "sfApp \<langle>\<lbrace>nthu C x\<rbrace>,nthu R x\<rangle> s = Suc (nthu R (Suc x))"
      using cond le ltn rcombR_cond_def by auto
    then have C: "sfApp \<langle>\<lbrace>nthu C' x\<rbrace>,nthu R' x\<rangle> s = Suc (nthu R' (Suc x))"
      by (metis C'_def R'_def Suc_less_eq less_Suc_eq ltn nthu_take)
    show "sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C' x\<rbrace> \<and>
          sfApp \<langle>\<lbrace>nthu C' x\<rbrace>,nthu R' x\<rangle> s = Suc (nthu R' (Suc x))"
      by (simp add: R C)
  qed

  show ?thesis
    using C'_def R'_def R0 RC lC' lR' rcombR_cond_def by presburger
qed

(*
lemma pr2fi_rcombR_ghn_impl: "pr2fi rcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> \<langle>\<langle>R,C\<rangle>,s\<rangle> = 
                         rcombR_impl g h n (decode R) (decode C) s"
proof -
  have "n2pr (\<lambda>x y. rcombR_impl (cpx (cpx x)) (decode (cpy (cpx x))) (cpy x)
                              (decode (cpx (cpx y))) (decode (cpy (cpx y))) (cpy y))"
    by (auto intro!: n2pr_rcombR_implI)
  then have "pr2fi rcombR_ghn = (\<lambda>x y. rcombR_impl (cpx (cpx x)) (decode (cpy (cpx x))) (cpy x)
                                                   (decode (cpx (cpx y))) (decode (cpy (cpx y))) (cpy y))"
    by (simp add: pr2fi_priof rcombR_ghn_def sfcombR_ghn_def)
  then show ?thesis
    by (simp add: decode_encode)
qed
*)

(* if the R combinator termination condition holds for n, then it holds for all n' < n. 
lemma rcombR_cond_lt: "rcombR_cond g h n R C s \<Longrightarrow> n' < n \<Longrightarrow> rcombR_cond g h n' R C s"
  using rcombR_cond_def by auto

lemma rcombR_ghn_term: "rcombR_cond g h n R C s
                         \<Longrightarrow> pr2fi rcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C\<rbrace>\<rangle>,s\<rangle> = Suc (R!n)"
proof (induction n)
  show "rcombR_cond g h 0 R C s \<Longrightarrow> pr2fi rcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,0\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C\<rbrace>\<rangle>,s\<rangle> = Suc (R ! 0)"
    by (metis decode_encode nthu_eq_nth_def pr2fi_rcombR_ghn_impl rcombR_cond_def rcombR_impl_def)
next
  fix n
  assume "rcombR_cond g h n R C s \<Longrightarrow> pr2fi rcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C\<rbrace>\<rangle>,s\<rangle> = Suc (R ! n)" and
         cond: "rcombR_cond g h (Suc n) R C s"
  then have ih: "pr2fi rcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C\<rbrace>\<rangle>,s\<rangle> = Suc (R ! n)"
    using rcombR_cond_lt by blast
  then show "pr2fi rcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C\<rbrace>\<rangle>,s\<rangle> = Suc (R ! Suc n)"
    by (metis cond decode_encode nthu_eq_nth_def pr2fi_rcombR_ghn_impl rcombR_cond_def rcombR_impl_def)
qed

lemma rcombR_cond_sfde1: "rcombR_cond g h n R C s \<Longrightarrow> x < n \<Longrightarrow> sfde (pr2fi h) x \<lbrace>C ! x\<rbrace>"
  by (mextis dual_order.strict_trans1 nthu_eq_nth_def rcombR_cond_def sfappc_sfdeE)
*)

(* if rcombR_impl yields a result for any given R,C,s, then it yields the correct result *)
lemma rcombR_impl_safe: "rcombR_cond g h n R C s \<Longrightarrow> rcombR_impl g h n R C s = Suc (R ! n)"
  by (metis lessI nthu_eq_nth_def rcombR_cond_def rcombR_impl_def)

lemma rcombR_impl_unique: "rcombR_impl g h n R C s = Suc r \<Longrightarrow> rcombR_impl g h n R C s' = Suc r' 
                           \<Longrightarrow> r = r'"
  by (metis Zero_not_Suc nat.inject rcombR_impl_def)

lemma rcombR_cond_uniqueRC: "rcombR_cond g h n R C s \<Longrightarrow> rcombR_cond g h n R' C' s'
                             \<Longrightarrow> R = R' \<and> C = C'"
proof (induction n arbitrary: R C R' C')
  fix R C R' C'
  assume r: "rcombR_cond g h 0 R C s" and r': "rcombR_cond g h 0 R' C' s'"
  have R: "R = [g]"
    by (metis Suc_inject length_0_conv length_Suc_conv nth_Cons_0 r rcombR_cond_def rcombR_impl_def
        rcombR_impl_safe)
  have R': "R' = [g]"
    by (metis Suc_inject length_0_conv length_Suc_conv nth_Cons_0 r' rcombR_cond_def rcombR_impl_def
        rcombR_impl_safe)
  have C: "C = []"
    by (metis length_greater_0_conv nat_less_le r rcombR_cond_def)
  have C': "C' = []"
    by (metis length_greater_0_conv list.size(3) r' rcombR_cond_def)
  show "R = R' \<and> C = C'"
    by (simp add: C C' R R')
next
  fix n R C R' C'
  assume ih: "\<And>R C R' C'. rcombR_cond g h n R C s \<Longrightarrow>
                           rcombR_cond g h n R' C' s' \<Longrightarrow> R = R' \<and> C = C'" and
         cond: "rcombR_cond g h (Suc n) R C s" and
         cond': "rcombR_cond g h (Suc n) R' C' s'"

  have take: "rcombR_cond g h n (take (Suc n) R) (take n C) s"
    using cond rcombr_cond_take by force
  then have take': "rcombR_cond g h n (take (Suc n) R') (take n C') s"
    by (metis cond' ih le_add2 plus_1_eq_Suc rcombr_cond_take)
  have takeReq: "take (Suc n) R = take (Suc n) R'"
    by (metis cond' ih le_add2 plus_1_eq_Suc rcombr_cond_take take)
  have takeCeq: "take n C = take n C'"
    by (metis cond' ih le_add2 plus_1_eq_Suc rcombr_cond_take take)

  have C: "sfApp \<langle>\<lbrace>h\<rbrace>,n\<rangle> s = Suc \<lbrace>nthu C n\<rbrace>" using cond rcombR_cond_def by blast
  have C': "sfApp \<langle>\<lbrace>h\<rbrace>,n\<rangle> s' = Suc \<lbrace>nthu C' n\<rbrace>" using cond' rcombR_cond_def by blast
  have "nthu C n = nthu C' n"
    by (meson C C' encode_eq sflocked_sfApp sflocked_unique)
  then have "take n C @ [nthu C n] = take n C' @ [nthu C' n]" using takeCeq by blast
  then have Ceq: "C = C'"
    by (metis Orderings.order_eq_iff cond cond' drop_all id_take_nthu_drop lessI rcombR_cond_def)

  have R: "sfApp \<langle>\<lbrace>nthu C n\<rbrace>,nthu R n\<rangle> s = Suc (nthu R (Suc n))"
    using cond rcombR_cond_def by blast
  have R': "sfApp \<langle>\<lbrace>nthu C' n\<rbrace>,nthu R' n\<rangle> s' = Suc (nthu R' (Suc n))"
    using cond' rcombR_cond_def by blast
  have Rneq: "nthu R n = nthu R' n" by (metis lessI nthu_take takeReq)
  then have "nthu R (Suc n) = nthu R' (Suc n)"
    using R R' Ceq sflocked_sfApp sflocked_unique by presburger
  then have "take (Suc n) R @ [nthu R (Suc n)] = take (Suc n) R' @ [nthu R' (Suc n)]"
    using takeReq by blast
  then have Req: "R = R'"
    by (metis append.right_neutral append_eq_conv_conj cond cond' id_take_nthu_drop less_Suc_eq
        rcombR_cond_def)

  show "R = R' \<and> C = C'" by (simp add: Ceq Req)
qed

(* under suitable conditions there is an R,C,s for which rcombR_impl yields a (correct) result *)
lemma rcombR_impl_live: 
  assumes gt: "g \<in> t" and ht: "\<lbrace>h\<rbrace> \<in> \<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t"
  shows "\<exists>R C s. rcombR_cond g h n R C s \<and> (\<forall>x\<le>n. R!x \<in> t)"
proof (induction n)
  have "rcombR_cond g h 0 [g] [] 0 \<and> (\<forall>x\<le>0. [g]!x \<in> t)"
    by (simp add: gt nthu_eq_nth_def rcombR_cond_def)
  then show "\<exists>R C s. rcombR_cond g h 0 R C s \<and> (\<forall>x\<le>0. R ! x \<in> t)"
    by force
next
  fix n
  assume "\<exists>R C s. rcombR_cond g h n R C s \<and> (\<forall>x\<le>n. R ! x \<in> t)"
  then obtain R C s where cond: "rcombR_cond g h n R C s" and Rt: "\<forall>x\<le>n. R ! x \<in> t" by auto
  then obtain hc::pridx where hct: "\<lbrace>hc\<rbrace> \<in> t \<^bold>\<Rightarrow> t" and hcd: "sfde (pr2fi h) n \<lbrace>hc\<rbrace>"
    using ht sfFun_code_sfde_contE by blast
  then obtain r where rt: "r \<in> t" and rd: "sfde (pr2fi hc) (R ! n) r"
    by (meson Rt le_eq_less_or_eq sfFun_code_iff_sfde)

  from hcd have hca: "sfde sfApp \<langle>\<lbrace>h\<rbrace>,n\<rangle> \<lbrace>hc\<rbrace>" by (rule sfApp_sfdeI)
  then obtain hcs where hcs: "sfApp \<langle>\<lbrace>h\<rbrace>,n\<rangle> hcs = Suc \<lbrace>hc\<rbrace>" by (metis sfdeE)
  from rd have ra: "sfde sfApp \<langle>\<lbrace>hc\<rbrace>,R!n\<rangle> r" by (rule sfApp_sfdeI)
  then obtain rs where rs: "sfApp \<langle>\<lbrace>hc\<rbrace>,R!n\<rangle> rs = Suc r" by (metis sfdeE)

  define R' where "R' \<equiv> R @ [r]"
  define C' where "C' \<equiv> C @ [hc]"
  define s' where "s' \<equiv> max s (max hcs rs)"
  have lR': "Suc (Suc n) = length R'" using R'_def cond rcombR_cond_def by simp
  have R0': "nthu R' 0 = g"
    by (metis R'_def cond nthu_append_left rcombR_cond_def zero_less_Suc)
  have lC': "Suc n = length C'" using C'_def cond rcombR_cond_def by simp

  have appC: "\<forall>x<n. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C x\<rbrace>" using cond rcombR_cond_def by blast
  then have appC': "\<forall>x<n. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s = Suc \<lbrace>nthu C' x\<rbrace>"
    by (metis C'_def cond nthu_append_left rcombR_cond_def)
  then have C'ltn: "\<forall>x<n. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s' = Suc \<lbrace>nthu C' x\<rbrace>"
    by (metis max.cobounded1 s'_def sfApp_mono)
  have C'eqn: "sfApp \<langle>\<lbrace>h\<rbrace>,n\<rangle> s' = Suc \<lbrace>nthu C' n\<rbrace>"
    by (metis C'_def cond hcs max.cobounded2 max_def nthu_append_length
        rcombR_cond_def s'_def sfApp_mono)
  have C': "\<forall>x<Suc n. sfApp \<langle>\<lbrace>h\<rbrace>,x\<rangle> s' = Suc \<lbrace>nthu C' x\<rbrace>"
    using C'eqn C'ltn less_Suc_eq by auto

  have "\<forall>x<n. sfApp \<langle>\<lbrace>nthu C x\<rbrace>,nthu R x\<rangle> s = Suc (nthu R (Suc x))"
    using cond rcombR_cond_def by blast
  then have "\<forall>x<n. sfApp \<langle>\<lbrace>nthu C' x\<rbrace>,nthu R x\<rangle> s = Suc (nthu R (Suc x))"
    using appC appC' by auto
  then have "\<forall>x<n. sfApp \<langle>\<lbrace>nthu C' x\<rbrace>,nthu R' x\<rangle> s = Suc (nthu R' (Suc x))"
    by (metis R'_def cond nat_add_left_cancel_less nthu_append_left plus_1_eq_Suc rcombR_cond_def
        trans_less_add2)
  then have R'ltn: "\<forall>x<n. sfApp \<langle>\<lbrace>nthu C' x\<rbrace>,nthu R' x\<rangle> s' = Suc (nthu R' (Suc x))"
    by (metis max.cobounded1 s'_def sfApp_mono)
  have R'eqn: "sfApp \<langle>\<lbrace>nthu C' n\<rbrace>,nthu R' n\<rangle> s' = Suc (nthu R' (Suc n))"
    by (metis C'_def R'_def cond lessI max.cobounded2 nthu_append_length nthu_append_left
        nthu_eq_nth_def rcombR_cond_def rs s'_def sfApp_mono)
  have R': "\<forall>x<Suc n. sfApp \<langle>\<lbrace>nthu C' x\<rbrace>,nthu R' x\<rangle> s' = Suc (nthu R' (Suc x))"
    using R'eqn R'ltn less_Suc_eq by presburger

  have condR': "rcombR_cond g h (Suc n) R' C' s'"
    using C' R' R0' lC' lR' rcombR_cond_def by presburger
  have tR': "\<forall>x\<le>Suc n. R' ! x \<in> t"
    by (metis R'_def Rt cond le_SucE le_eq_less_or_eq nth_append_left nth_append_length
        rcombR_cond_def rt)
  then show "\<exists>R C s. rcombR_cond g h (Suc n) R C s \<and> (\<forall>x\<le>Suc n. R ! x \<in> t)"
    using condR' by blast
qed

lemma n2pr_sfcombR_ghn: "n2pr sfcombR_ghn"
  by (unfold sfcombR_ghn_def, intro n2pr_rcombR_implI, auto)

lemma sfcombR_ghn_unique: 
  assumes r: "sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> RCs = Suc r" and r': "sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> RCs' = Suc r'"
  shows "r = r'"
proof -
  define R where "R \<equiv> decode (cpx (cpx RCs)) :: nat list"
  define C where "C \<equiv> cpy (cpx RCs)"
  define s where "s \<equiv> cpy RCs"
  have dr: "sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,C\<rangle>,s\<rangle> = Suc r"
    by (simp add: C_def R_def encode_decode_bij r s_def)
  define R' where "R' \<equiv> decode (cpx (cpx RCs')) :: nat list"
  define C' where "C' \<equiv> cpy (cpx RCs')"
  define s' where "s' \<equiv> cpy RCs'"
  have dr': "sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R'\<rbrace>,C'\<rangle>,s'\<rangle> = Suc r'"
    by (simp add: C'_def R'_def encode_decode_bij r' s'_def)
  have "sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,C\<rangle>,s'\<rangle> = Suc r' \<Longrightarrow> r = r'"
    by (metis dr cpair_cpx_simp rcombR_impl_unique sfcombR_ghn_def)
  show "r = r'"
    oops

lemma sfcombR_ghn_unique: "sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,C\<rangle>,s\<rangle> = Suc r \<Longrightarrow>
                           sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,C\<rangle>,s'\<rangle> = Suc r' \<Longrightarrow> r = r'"
  by (metis cpair_cpx_simp rcombR_impl_unique sfcombR_ghn_def)

lemma sfcombR_ghn_safe: "sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,C\<rangle>,s\<rangle> \<noteq> 0 
                        \<Longrightarrow> sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,C\<rangle>,s\<rangle> = Suc (R ! n)"
  by (metis cpair_cpx_simp cpair_cpy_simp decode_encode rcombR_impl_def rcombR_impl_safe
      sfcombR_ghn_def)

lemma sfcombR_ghn_live:
  assumes gt: "g \<in> t" and ht: "\<lbrace>h::pridx\<rbrace> \<in> \<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t"
  shows "\<exists>R C s. sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C::pridx list\<rbrace>\<rangle>,s\<rangle> = Suc (R ! n)"
proof -
  obtain R C s where "rcombR_cond g h n R C s" and "(\<forall>x\<le>n. R!x \<in> t)"
    by (metis gt ht rcombR_impl_live)
  then have "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C\<rbrace>\<rangle>,s\<rangle> = Suc (R ! n)"
    by (simp add: decode_encode rcombR_impl_safe sfcombR_ghn_def)
  then show "\<exists>R C s. sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C::pridx list\<rbrace>\<rangle>,s\<rangle> = Suc (R ! n)" by auto
qed

lemma sfcombR_ghn_0: "sfde sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,0\<rangle> g"
proof -
  obtain R C s where cond: "rcombR_cond g h 0 R C s"
    by (metis length_Cons less_nat_zero_code list.size(3) nth_Cons_0 nthu_eq_nth_def rcombR_cond_def
        zero_less_Suc)
  then have "R!0 = g"
    by (metis lessI nthu_eq_nth_def rcombR_cond_def)
  then have "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,0\<rangle> \<langle>\<langle>\<lbrace>R\<rbrace>,\<lbrace>C\<rbrace>\<rangle>,s\<rangle> = Suc g"
    by (simp add: cond decode_encode rcombR_impl_safe sfcombR_ghn_def)
  then obtain RCs where ne0: "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,0\<rangle> RCs \<noteq> 0" and
                        lst: "RCs = (LEAST RCs. sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,0\<rangle> RCs \<noteq> 0)"
    by (metis (mono_tags, lifting) LeastI old.nat.distinct(2))
  have eq: "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,0\<rangle> RCs = Suc g"
    by (metis (no_types, lifting) cpair_cpx_simp cpair_cpy_simp rcombR_cond_def rcombR_impl_def
        sfcombR_ghn_def ne0)
  have lt: "\<forall>z<RCs. sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,0\<rangle> z = 0"
    using lst not_less_Least by blast
  then have "sfd sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,0\<rangle> RCs g"
    by (simp add: eq n2pr_sfcombR_ghn sfdI)
  then show "sfde sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,0\<rangle> g"
    using sfde_def by auto
qed

lemma rcombR_ghn_0: "sfde (pr2fi rcombR_ghn) \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,0\<rangle> g"
  by (simp add: n2pr_sfcombR_ghn pr2fi_priof rcombR_ghn_def sfcombR_ghn_0 sfde_sflock
      sflock_primrec)

lemma sfcombR_ghn_Suc:
  assumes gt: "g \<in> t" and ht: "\<lbrace>h::pridx\<rbrace> \<in> \<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t" and
          r: "sfde sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,n\<rangle> r" and r': "sfde sfApp2 \<langle>\<lbrace>h\<rbrace>,n,r\<rangle> r'"
  shows "sfde sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> r'"
proof -
  obtain RCs where eq: "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,n\<rangle> RCs = Suc r" and
                   lt: "\<forall>z<RCs. sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,n\<rangle> z = 0"
    by (metis r sfdeE)
  define R where "R \<equiv> decode (cpx (cpx RCs)) :: nat list"
  define C where "C \<equiv> decode (cpy (cpx RCs)) :: pridx list"
  define s where "s \<equiv> cpy RCs"
  have impl: "rcombR_impl g h n R C s = Suc r"
    by (metis C_def R_def eq cpair_cpx_simp cpair_cpy_simp decode_encode s_def sfcombR_ghn_def)
  then have cond: "rcombR_cond g h n R C s"
    by (metis Zero_not_Suc rcombR_impl_def)

  obtain R' C' s' where cond': "rcombR_cond g h (Suc n) R' C' s'" and Rt: "\<forall>x\<le>Suc n. R'!x \<in> t"
    by (meson gt ht rcombR_impl_live)
  then have ghn: "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> \<langle>\<langle>\<lbrace>R'\<rbrace>,\<lbrace>C'\<rbrace>\<rangle>,s'\<rangle> = Suc (R' ! Suc n)"
    by (simp add: decode_encode rcombR_impl_safe sfcombR_ghn_def)

  have Req: "R = take (Suc n) R'"
    by (meson cond cond' le_eq_less_or_eq lessI rcombR_cond_uniqueRC rcombr_cond_take)
  have Ceq: "C = take n C'"
    by (metis cond cond' le_add2 plus_1_eq_Suc rcombR_cond_uniqueRC rcombr_cond_take)
  have req: "r = R ! n" using cond impl rcombR_impl_safe by auto

  obtain c where dhc: "sfde (pr2fi h) n \<lbrace>c\<rbrace>" and dcr': "sfde (pr2fi c) r r'"
    using r' sfApp2_sfdeE by blast
  have ahc: "sfde sfApp \<langle>\<lbrace>h\<rbrace>,n\<rangle> \<lbrace>c\<rbrace>" using dhc sfApp_sfdeI by blast
  have acr': "sfde sfApp \<langle>\<lbrace>c\<rbrace>,r\<rangle> r'" using dcr' sfApp_sfdeI by blast

  have "sfApp \<langle>\<lbrace>h\<rbrace>,n\<rangle> s' = Suc \<lbrace>nthu C' n\<rbrace>" using cond' rcombR_cond_def by blast
  then have ceq: "c = nthu C' n"
    by (meson ahc encode_eqE sfdeE sflocked_sfApp sflocked_unique)

  have appsuc: "sfApp \<langle>\<lbrace>nthu C' n\<rbrace>,nthu R' n\<rangle> s' = Suc (nthu R' (Suc n))"
    using cond' rcombR_cond_def by blast
  then have req: "r = nthu R' n"
    by (metis Req cond diff_Suc_1 lessI nthu_take rcombR_impl_def rcombR_impl_safe req)
  then have r'eq: "r' = nthu R' (Suc n)"
    by (metis appsuc acr' ceq sfdeE sflocked_sfApp sflocked_unique)

  have "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> \<langle>\<langle>\<lbrace>R'\<rbrace>,\<lbrace>C'\<rbrace>\<rangle>,s'\<rangle> = Suc (nthu R' (Suc n))"
    using cond' ghn rcombR_impl_def rcombR_impl_safe by force
  then have "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> \<langle>\<langle>\<lbrace>R'\<rbrace>,\<lbrace>C'\<rbrace>\<rangle>,s'\<rangle> = Suc r'" by (simp add: r'eq)
  then obtain RCsl where ne0: "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> RCsl \<noteq> 0" and
                         lst: "RCsl \<equiv> (LEAST s. sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> s \<noteq> 0)"
    by (metis (mono_tags, lifting) LeastI nat.distinct(1))
  have eqs: "sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> RCsl = Suc r'"
    by (metis (no_types, lifting) cond' cpair_cpx_simp cpair_cpy_simp decode_encode ne0 r'eq
        rcombR_cond_uniqueRC rcombR_impl_def sfcombR_ghn_def)
  have lts: "\<forall>z<RCsl. sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> z = 0"
    using lst not_less_Least by auto
  have "sfd sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> RCsl r'"
    by (simp add: eqs lts n2pr_sfcombR_ghn sfd_def)
  then show "sfde sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> r'"
    by (simp add: sfd_sfde)
qed

(* the combinator always terminates yielding the first continuation *)
lemma rcombR_sfde_gh: "sfde (pr2fi rcombR) a \<lbrace>prcontfi a rcombR_gh\<rbrace>"
proof -
  have "\<And>y. pr2fi (prSub prContFun prProjL (prCode rcombR_gh)) a y = \<lbrace>prcontfi a rcombR_gh\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombR a y = Suc \<lbrace>prcontfi a rcombR_gh\<rbrace>"
    by (simp add: rcombR_def)
  then show ?thesis
    using pr2fi_n2pr sfdeI by blast
qed

(* the first continuation always terminates yielding the second *)
lemma rcombR_sfde_ghn: "sfde (pr2fi (prcontfi a rcombR_gh)) b \<lbrace>prcontfi \<langle>a,b\<rangle> rcombR_ghn\<rbrace>"
proof -
  have "\<And>y. pr2fi (prSub prContFun prProjL (prCode rcombR_ghn)) a y = \<lbrace>prcontfi a rcombR_ghn\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombR_gh \<langle>a,b\<rangle> y = Suc \<lbrace>prcontfi \<langle>a,b\<rangle> rcombR_ghn\<rbrace>"
    by (simp add: pr2fi_prContFun rcombR_gh_def)
  then show ?thesis
    using pr2fi_n2pr pr2fi_prcontfi sfd_def sfde_def by auto
qed

lemma rcombR_sfde_ghn_eq:
  assumes ra: "sfde (pr2fi rcombR) g \<lbrace>ch\<rbrace>" and rb: "sfde (pr2fi ch) h \<lbrace>cn\<rbrace>" and
          rc: "sfde (pr2fi cn) n r" and
          ac: "sfde (pr2fi rcombR_ghn) \<langle>\<langle>g,h\<rangle>,n\<rangle> r'"
  shows "r = r'"
proof -

  (* prove the first continuation construction works *)
  have "\<And>x y. pr2fi (prSub prContFun prProjL (prCode rcombR_gh)) x y = \<lbrace>prcontfi x rcombR_gh\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombR g y = Suc \<lbrace>prcontfi g rcombR_gh\<rbrace>"
    by (simp add: rcombR_def)
  then have "ch = prcontfi g rcombR_gh"
    by (metis decode_encode diff_Suc_1 ra sfdeE)
  then have pra: "\<And>x y. pr2fi ch x y = pr2fi rcombR_gh \<langle>g,x\<rangle> y"
    using pr2fi_prcontfi by force

  (* prove the second continuation construction works *)
  have "\<And>x y. pr2fi (prSub prContFun prProjL (prCode rcombR_ghn)) x y = \<lbrace>prcontfi x rcombR_ghn\<rbrace>"
    using pr2fi_prContFun by force
  then have "\<And>y. pr2fi rcombR_gh \<langle>g,h\<rangle> y = Suc \<lbrace>prcontfi \<langle>g,h\<rangle> rcombR_ghn\<rbrace>"
    by (simp add: rcombR_gh_def)
  then have "cn = prcontfi \<langle>g,h\<rangle> rcombR_ghn"
    by (metis pra decode_encode nat.inject rb sfdeE)
  then have prb: "\<And>x y. pr2fi cn x y = pr2fi rcombR_ghn \<langle>\<langle>g,h\<rangle>,x\<rangle> y"
    using pr2fi_prcontfi by force

  (* complete the execution with all arguments *)
  obtain s where "pr2fi cn n s = Suc r"
    by (meson rc sfdeE)
  then have eqrc: "pr2fi rcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> s = Suc r"
    by (simp add: prb)
  then have "pr2fi rcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> s = Suc r'"
    by (smt (verit, best) ac linorder_not_less n2pr_sfcombR_ghn nat.distinct(1) pr2fi_priof
        rcombR_ghn_def sfdeE sflock_mono sflock_primrec)
  then show "r = r'"
    by (simp add: eqrc)
qed

lemma rcombR_sfde_sfApp3:
  assumes ra: "sfde sfApp3 \<langle>\<lbrace>rcombR\<rbrace>,g,h,n\<rangle> r" and
          ac: "sfde (pr2fi rcombR_ghn) \<langle>\<langle>g,h\<rangle>,n\<rangle> r'"
        shows "r = r'"
proof -
  obtain ch and cn where "sfde (pr2fi rcombR) g \<lbrace>ch\<rbrace>" and "sfde (pr2fi ch) h \<lbrace>cn\<rbrace>" and
                         "sfde (pr2fi cn) n r"
    using ra sfApp3_sfdeE by blast
  then show ?thesis
    by (simp add: ac rcombR_sfde_ghn_eq)
qed

lemma rcombR_ghn_sftype:
  assumes g: "g \<in> t" and h: "h \<in> \<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t"
  shows "\<lbrace>prcontfi \<langle>g,h\<rangle> rcombR_ghn\<rbrace> \<in> \<^bold>\<nat> \<^bold>\<Rightarrow> t"
proof (intro sfFun_code_sfdeI)
  fix n
  show "\<exists>r\<in>t. sfde (pr2fi (prcontfi \<langle>g,h\<rangle> rcombR_ghn)) n r"
  proof (induction n)
    have "sfde (pr2fi (prcontfi \<langle>g,h\<rangle> rcombR_ghn)) 0 g"
      using h rcombR_ghn_0 sfFun_ex_sfd sfde_prcontfi by blast
    then show "\<exists>r\<in>t. sfde (pr2fi (prcontfi \<langle>g,h\<rangle> rcombR_ghn)) 0 r"
      using g by auto
  next
    fix n
    assume "\<exists>r\<in>t. sfde (pr2fi (prcontfi \<langle>g,h\<rangle> rcombR_ghn)) n r"
    then obtain r where rt: "r \<in> t" and "sfde (pr2fi (prcontfi \<langle>g,h\<rangle> rcombR_ghn)) n r"
      by blast
    then have rd: "sfde sfcombR_ghn \<langle>\<langle>g,h\<rangle>,n\<rangle> r"
      by (metis n2pr_sfcombR_ghn pr2fi_priof rcombR_ghn_def sfde_prcontfi sfde_sflock
          sflock_primrec)

    obtain fh where fh: "h = \<lbrace>fh\<rbrace>" and "\<forall>a\<in>\<^bold>\<nat>. \<exists>g::pridx. \<lbrace>g\<rbrace> \<in> t \<^bold>\<Rightarrow> t \<and> sfde (pr2fi fh) a \<lbrace>g\<rbrace>"
      using h sfFun_sfde_contE by blast
    then obtain ct::pridx where ctt: "\<lbrace>ct\<rbrace> \<in> t \<^bold>\<Rightarrow> t" and ctd: "sfde (pr2fi fh) n \<lbrace>ct\<rbrace>"
      by blast
    then obtain r' where dr': "sfde (pr2fi ct) r r'"
      using rt sfFun_code_iff_sfde by auto
    then have "sfde sfApp2 \<langle>\<lbrace>fh\<rbrace>,n,r\<rangle> r'"
      using ctd sfApp2_sfde by auto
    then have r'ghn: "sfde sfcombR_ghn \<langle>\<langle>g,h\<rangle>,Suc n\<rangle> r'"
      using fh g h rd sfcombR_ghn_Suc by auto
    have r't: "r' \<in> t"
      using ctt dr' rt sfFun_sfde_result by blast
    show "\<exists>r\<in>t. sfde (pr2fi (prcontfi \<langle>g,h\<rangle> rcombR_ghn)) (Suc n) r"
      by (metis n2pr_sfcombR_ghn pr2fi_priof r'ghn r't rcombR_ghn_def sfde_prcontfi sfde_sflock
          sflock_primrec)
  qed
qed

lemma rcombR_gh_sftype: "g \<in> t \<Longrightarrow> \<lbrace>prcontfi g rcombR_gh\<rbrace> \<in> (\<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t) \<^bold>\<Rightarrow> (\<^bold>\<nat> \<^bold>\<Rightarrow> t)"
  by (meson rcombR_ghn_sftype rcombR_sfde_ghn sfFun_code_sfdeI)

lemma rcombR_sftype: "\<lbrace>rcombR\<rbrace> \<in> t \<^bold>\<Rightarrow> (\<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t) \<^bold>\<Rightarrow> \<^bold>\<nat> \<^bold>\<Rightarrow> t"
  by (meson rcombR_gh_sftype rcombR_sfde_gh sfFun_code_sfdeI)

lemma rcombR_0:
  assumes ra: "sfde sfApp3 \<langle>\<lbrace>rcombR\<rbrace>,g,\<lbrace>h::pridx\<rbrace>,0\<rangle> r"
  shows "r = g"
proof -
  have "sfde (pr2fi rcombR_ghn) \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,0\<rangle> g" by (rule rcombR_ghn_0)
  then show "r = g" using ra rcombR_sfde_sfApp3 by auto
qed

thm rcombR_sfde_sfApp3
thm sfFun_sfApp3E

lemma rcombR_Suc:
  assumes gt: "g \<in> t" and ht: "\<lbrace>h::pridx\<rbrace> \<in> \<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t" and
          r: "sfde sfApp3 \<langle>\<lbrace>rcombR\<rbrace>,g,\<lbrace>h\<rbrace>,n\<rangle> r" and r': "sfde sfApp2 \<langle>\<lbrace>h\<rbrace>,n,r\<rangle> r'" and
          rs: "sfde sfApp3 \<langle>\<lbrace>rcombR\<rbrace>,g,\<lbrace>h\<rbrace>,Suc n\<rangle> rs"
  shows "r' = rs"
proof -
  obtain ch and cn where "sfde (pr2fi rcombR) g \<lbrace>ch\<rbrace>" and "sfde (pr2fi ch) \<lbrace>h\<rbrace> \<lbrace>cn\<rbrace>" and
                         "sfde (pr2fi cn) n r"
    using r sfApp3_sfdeE by blast
  obtain chs and cns where "sfde (pr2fi rcombR) g \<lbrace>chs\<rbrace>" and "sfde (pr2fi chs) \<lbrace>h\<rbrace> \<lbrace>cns\<rbrace>" and
                           "sfde (pr2fi cns) (Suc n) rs"
    using rs sfApp3_sfdeE by blast
  oops

(*
lemma sfcombR_ghn_Suc:
  assumes gt: "g \<in> t" and ht: "\<lbrace>h::pridx\<rbrace> \<in> \<^bold>\<nat> \<^bold>\<Rightarrow> t \<^bold>\<Rightarrow> t" and
          r: "sfde sfcombR_ghn \<langle>\<langle>g,\<lbrace>h::pridx\<rbrace>\<rangle>,n\<rangle> r" and r': "sfde sfApp2 \<langle>\<lbrace>h\<rbrace>,n,r\<rangle> r'"
  shows "sfde sfcombR_ghn \<langle>\<langle>g,\<lbrace>h\<rbrace>\<rangle>,Suc n\<rangle> r'"
proof -
*)


(*
subsection "Lambda term to SKI combinator conversion"

inductive lamski :: "nat \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> bool" where
*)


end