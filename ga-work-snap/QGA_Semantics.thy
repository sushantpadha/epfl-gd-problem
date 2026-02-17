section "Semantics of quantified grounded arithmetic (QGA)"

theory QGA_Semantics
  imports QGA_Term BGA_LogicOp
begin

context qga
begin

(* we'll build on the standard universal instance of BGA, so get convenient access to it *)
interpretation b: bga_universal .

(* use an assignment to convert QGA terms with free variables into closed BGA terms *)
(* XXX would be nice to have lambda abstraction to define functions in QGA syntax,
   instead of as natural numbers encoding primitive-recursive step function indices *)
fun tmb :: "asn \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> trm" where
    "tmb A d (tmVar i) = (if i < d then trmVar i else (case (A (i-d)) of 0 \<Rightarrow> b.trmBott | Suc n \<Rightarrow> b.trm_num n))"
  | "tmb A d (tm0) = b.trm0"
  | "tmb A d (tmSuc a) = b.trmSuc (tmb A d a)"
  | "tmb A d (tmPred a) = b.tcPred (tmb A d a)"   (* clamping predecessor *)
  | "tmb A d (tmIf c a b) = b.trmIf (tmb A d c) (tmb A d a) (tmb A d b)"
  | "tmb A d (tmApp f a) = b.tcApp2 (tmb A d f) (tmb A d a)"  (* higher-order function application *)
  | "tmb A d (tmEq a b) = b.tcEq (tmb A d a) (tmb A d b)"
  | "tmb A d (tmNot a) = b.trmNeg (tmb A d a)"
  | "tmb A d (tmOr a b) = b.trmOr (tmb A d a) (tmb A d b)"
  (*currently causes issue when unfolding defn for proving val semantics for trmAll case need to handle i = 0 case*)
  | "tmb A d (tmAll a) = b.trmAll (tmb A (Suc d) a)"

(* convert a QGA term in generic syntax into a corresponding BGA term in generic syntax *)
definition trmb :: "asn \<Rightarrow> nat \<Rightarrow> trm \<Rightarrow> trm" where "trmb A d t \<equiv> tmb A d (tm_of_trm t)"

(* ! TODO handle depth *)
lemma trmb_trmVar0:
  "i \<ge> d \<Longrightarrow> A (i - d) = 0 \<Longrightarrow> trmb A d (trmVar i) = b.trmBott"
  unfolding trmb_def by simp
lemma trmb_trmVarS:
  "i \<ge> d \<Longrightarrow> A (i - d) = Suc n \<Longrightarrow> trmb A d (trmVar i) = b.trm_num n"
  unfolding trmb_def by simp

lemma trmb_trm0: "trmb A d (trm0) = b.trm0" by (simp add: trmb_def)
lemma trmb_trmSuc: "wft a \<Longrightarrow> trmb A d (trmSuc a) = b.trmSuc (trmb A d a)"
  by (simp add: tm_of_trm_suc trmb_def)
lemma trmb_trmPred: "wft a \<Longrightarrow> trmb A d (trmPred a) = b.tcPred (trmb A d a)"
  by (simp add: tm_of_trm_pred trmb_def)
lemma trmb_trmIf: "wft c \<Longrightarrow> wft a \<Longrightarrow> wft b
                   \<Longrightarrow> trmb A d (trmIf c a b) = b.trmIf (trmb A d c) (trmb A d a) (trmb A d b)"
  by (simp add: tm_of_trm_if trmb_def)
lemma trmb_trmApp: "wft f \<Longrightarrow> wft a \<Longrightarrow> trmb A d (trmApp f a) = b.tcApp2 (trmb A d f) (trmb A d a)"
  by (simp add: tm_of_trm_app trmb_def)
lemma trmb_trmEq: "wft a \<Longrightarrow> wft b \<Longrightarrow> trmb A d (trmEq a b) = b.tcEq (trmb A d a) (trmb A d b)"
  by (simp add: tm_of_trm_eq trmb_def)
lemma trmb_trmNeg: "wft p \<Longrightarrow> trmb A d (trmNeg p) = b.trmNeg (trmb A d p)"
  by (simp add: tm_of_trm_not trmb_def)
lemma trmb_trmOr: "wft p \<Longrightarrow> wft q \<Longrightarrow> trmb A d (trmOr p q) = b.trmOr (trmb A d p) (trmb A d q)"
  by (simp add: tm_of_trm_or trmb_def)
lemma trmb_trmAll: "wft p \<Longrightarrow> trmb A d (trmAll p) = b.trmAll (trmb A (Suc d) p)"
  by (simp add: tm_of_trm_all trmb_def)

lemma istm_tmb: "b.istm (tmb A d t)"
  oops

lemma closed_tmb: "closed (tmb A d t)"
  oops


(* produce a step function from a QGA term and assignment 
fun tmsf :: "asn \<Rightarrow> tm \<Rightarrow> n2f" where
    "tmsf A (tmVar i) x y = (case A i of 0 \<Rightarrow> 0 | Suc n \<Rightarrow> n)"
  | "tmsf A (tm0) x y = Suc 0"
  | "tmsf A (tmSuc ...)
*)


subsection "Operational semantics formulated over closed QGA term syntax"

(* XXX should work but maybe not needed if we rely entirely on reduction to BGA semantics *)
inductive ost :: "asn \<Rightarrow> step \<Rightarrow> tm \<Rightarrow> any \<Rightarrow> bool" where
    ost_varI:   "ost A (Suc sp) (tmVar i) r" if "A i = Suc r"
  | ost_0I:     "ost A (Suc sp) (tm0) 0"
  | ost_sucI:   "ost A (Suc sp) (tmSuc a) (Suc ra)" if "ost A sp a ra"
  | ost_predI1: "ost A (Suc sp) (tmPred a) 0" if "ost A sp a 0"
  | ost_predI2: "ost A (Suc sp) (tmPred a) ra" if "ost A sp a (Suc ra)"
  | ost_ifI1:   "ost A (Suc sp) (tmIf c a b) ra" if "ost A sp c 1" and "ost A sp a ra"
  | ost_ifI2:   "ost A (Suc sp) (tmIf c a b) rb" if "ost A sp c 0" and "ost A sp b rb"
  | ost_appI:   "ost A (Suc sp) (tmApp f a) r" if "ost A sp f \<lbrace>fi\<rbrace>" and "ost A sp a ra" and
                                                  "sflock (pr2fi fi) ra sp = Suc r"
  | ost_eqI1:   "ost A (Suc sp) (tmEq a b) 1" if "ost A sp a r" and "ost A sp b r"
  | ost_eqI2:   "ost A (Suc sp) (tmEq a b) 0" if "ost A sp a ra" and "ost A sp b rb" and
                                                 "ra \<noteq> rb"
  | ost_notI:   "ost A (Suc sp) (tmNot p) \<lbrace>\<not>b\<rbrace>" if "ost A sp p \<lbrace>b\<rbrace>"
  | ost_orI1:   "ost A (Suc sp) (tmOr p q) 1" if "ost A sp p 1 \<or> ost A sp q 1"
  | ost_orI2:   "ost A (Suc sp) (tmOr p q) 0" if "ost A sp p 0" and "ost A sp q 0"
  | ost_allI:   "ost A (Suc sp) (tmAll p) r" (* if ... *)


(* the semantics of these QGA terms inherit the corresponding semantics from BGA *)
(* ! TODO depth =0 *)
definition val :: "asn \<Rightarrow> trm \<Rightarrow> any" where "val A t \<equiv> b.val A\<^sub>0 (trmb A 0 t)"
definition tcmpin :: "asn \<Rightarrow> trm \<Rightarrow> nat \<Rightarrow> bool" where "tcmpin A t s \<equiv> b.tcmpin A\<^sub>0 (trmb A 0 t) s"

abbreviation vtrue :: "any \<Rightarrow> bool" where "vtrue \<equiv> b.vtrue"
abbreviation vfalse :: "any \<Rightarrow> bool" where "vfalse \<equiv> b.vfalse"
abbreviation vcmp :: "any \<Rightarrow> bool" where "vcmp \<equiv> b.vcmp"

(* ! TODO new notion of depth aware asn equivalence *)
definition asn_equiv_d :: "asn \<Rightarrow> asn \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  "asn_equiv_d A A' d t \<equiv>
     (\<forall>i. i \<in> free_vars t \<longrightarrow> i \<ge> d \<longrightarrow> A (i - d) = A' (i - d))"

lemma tm_to_trm_the_inv:
  "wft t \<Longrightarrow> tm_to_trm (the_inv tm_to_trm t) = t"
  using tm_of_trm_def tm_to_of_trm by auto

(* TODO at d=0 it corresponds to asn_equiv*)
lemma asn_equiv_d_0:
  "asn_equiv A A' t \<Longrightarrow> asn_equiv_d A A' 0 (tm_of_trm t)"
  unfolding asn_equiv_def asn_equiv_d_def tm_of_trm_def free_vars_def
proof
  assume H: "\<forall>i\<in>{v. free v t}. A i = A' i"
  fix i
  show "i \<in> {v. free v (if wft t then the_inv tm_to_trm t else tmBot)} \<longrightarrow>
        0 \<le> i \<longrightarrow>
        A (i - 0) = A' (i - 0)"
  proof
    assume Fi: "i \<in> {v. free v (if wft t then the_inv tm_to_trm t else tmBot)}"
    show "0 \<le> i \<longrightarrow> A (i - 0) = A' (i - 0)"
    proof
      assume _: "0 \<le> i"
      show "A (i - 0) = A' (i - 0)"
      proof (cases "wft t")
        case False
        thus ?thesis
        using Fi free_tm0 free_tmApp tmBot_def by fastforce (* SH *)
      next
        case True
        have Hi_inv: "free i (the_inv tm_to_trm t)"
          using Fi True by simp

        have Hi_trm: "free i (tm_to_trm (the_inv tm_to_trm t))"
          using Hi_inv by simp

        have Hi: "free i t"
          using Hi_trm True tm_to_trm_the_inv by simp

        have "A i = A' i"
          using H Hi by simp

        thus ?thesis
          by simp
      qed
    qed
  qed
qed

(* increment depth under quantifier *)
lemma asn_equiv_d_Suc_tmAll: "asn_equiv_d A A' d (tmAll t) \<Longrightarrow> asn_equiv_d A A' (Suc d) t"
  unfolding asn_equiv_d_def free_vars_def
    (* sledgehammer based - induction*)
  proof -
    assume prems: "\<forall>i. i \<in> {v. free v (tmAll t)} \<longrightarrow> d \<le> i \<longrightarrow> A (i - d) = A' (i - d)"
    have "\<forall>n na. \<not> Suc n \<le> na \<or> (\<exists>n. Suc n = na)"
      using Suc_le_D by blast
    then show "\<forall>n. n \<in> {n. free n t} \<longrightarrow> Suc d \<le> n \<longrightarrow> A (n - Suc d) = A' (n - Suc d)"
      using prems by (metis (lifting) diff_Suc_Suc diff_is_0_eq free_tmAll mem_Collect_eq)
  qed

(* TODO depth aware *)
(* show tmb produces equivalent trm's if A A' agree on free vars *)
lemma tmb_eq_if_asn_equiv_d: "asn_equiv_d A A' d t \<Longrightarrow> tmb A d t = tmb A' d t"
proof (induction t arbitrary: d)
  case (tmVar i)
  show ?case
  proof (cases "i < d")
    case True
    (* bound variable *)
    then show ?thesis
      by simp
  next
    case False
    hence GE: "d \<le> i" by simp
  
    have "A (i - d) = A' (i - d)"
      using tmVar.prems GE free_tmVar_eq tmVar
      unfolding asn_equiv_d_def free_vars_def
      by simp
  
    then show ?thesis
      using False
      by simp
  qed
  next
    case (tmSuc t)
    then show ?case
      unfolding asn_equiv_d_def free_vars_def
      using free_tmSuc by simp
  next
    case (tmPred t)
    then show ?case 
      unfolding asn_equiv_d_def free_vars_def
      using free_tmPred by simp
  next
    case (tmIf c a b)
    then show ?case 
      unfolding asn_equiv_d_def free_vars_def
      using free_tmIf by simp
  next
    case (tmApp f a)
    then show ?case 
      unfolding asn_equiv_d_def free_vars_def
      using free_tmApp by simp
  next
    case (tmEq a b)
    then show ?case 
      unfolding asn_equiv_d_def free_vars_def
      using free_tmEq by simp
  next
    case (tmNot p)
    then show ?case 
      unfolding asn_equiv_d_def free_vars_def
      using free_tmNot by simp
  next
    case (tmOr p q)
    then show ?case 
      unfolding asn_equiv_d_def free_vars_def
      using free_tmOr by simp
  next
    case (tmAll p)
  
    have Hshift: "asn_equiv_d A A' (Suc d) p"
      using tmAll.prems asn_equiv_d_Suc_tmAll
      by blast
    
    have "tmb A (Suc d) p = tmb A' (Suc d) p"
      using tmAll.IH Hshift
      by simp
    
    then show ?case
    by simp
  next
    case tm0
    then show ?case by simp
qed

(* TODO depth aware *)
(* to prove: if A A' agree on all free vars occuring in t (defn on line 40ish Model.thy),
then `val` gives same result on both
proved via helper lemma that shows equivalence under tmb (given the premise) *)
lemma free_vars_val_eq: "asn_equiv A A' t \<Longrightarrow> val A t = val A' t"
proof -
  assume H: "asn_equiv A A' t"

  have D: "asn_equiv_d A A' 0 (tm_of_trm t)"
    using H
    by (simp add: asn_equiv_d_0)

  have "tmb A 0 (tm_of_trm t) = tmb A' 0 (tm_of_trm t)"
    using tmb_eq_if_asn_equiv_d D
    by simp

  thus "val A t = val A' t"
    using trmb_def val_def by force 
qed

(* basic semantic model properties *)
sublocale model val
proof (unfold_locales)
  fix A i
  show "val A (trmVar i) = A i"
  proof (cases "A i")
    show "A i = 0 \<Longrightarrow> val A (trmVar i) = A i"
      by (simp add: qga.val_def trmb_trmVar0)
  next
    fix n
    show "A i = Suc n \<Longrightarrow> val A (trmVar i) = A i"
      by (simp add: bga.val_num qga.val_def trmb_trmVarS)
  qed
next
  fix A A' t
  show "asn_equiv A A' t \<Longrightarrow> val A t = val A' t"
    by (simp add: free_vars_val_eq)
qed

(* model of boolean truth values in QGA *)
sublocale model_bool val vtrue vfalse
proof (unfold_locales)
  fix v
  show "\<not> (b.vtrue v \<and> b.vfalse v)"
    using b.vtrue_vfalseE by auto
qed

(* multi-variable substitution of concrete values for variables works as expected *)
lemma val_subm_asn_trm:
  "val (subm_asn M A) t = val A (M \<downharpoonright> t)"
proof -
    have T:
  "tmb (subm_asn M A) 0 (tm_of_trm t)
   = tmb A 0 (tm_of_trm (M \<downharpoonright> t))"
proof (cases "wft t")
  case True
  (* well-formed case *)
  have D:
    "asn_equiv_d (subm_asn M A) A 0 (tm_of_trm (M \<downharpoonright> t))"
    by (rule asn_equiv_d_subm)  (* proved separately *)

  have EQ:
    "tmb (subm_asn M A) 0 (tm_of_trm (M \<downharpoonright> t))
     = tmb A 0 (tm_of_trm (M \<downharpoonright> t))"
    using tmb_eq_if_asn_equiv_d D
    by simp

  show ?thesis
    using True EQ
    by (simp add: tm_of_trm_def)
next
  case Falsef
  (* ill-formed case *)
  have "tm_of_trm t = tmBot"
    using False by (simp add: tm_of_trm_def)

  thus ?thesis
    by simp   (* uses tmb_tmBot_const *)
qed

  show ?thesis
    unfolding val_def trmb_def
    using T
    by simp
qed


(* conversion between multi-variable substitution and assignments *)
sublocale model_subm val vtrue
  by (unfold_locales, simp add: val_subm_asn_trm)


subsection "Equality"

(* comparable values *)
sublocale model_cmp val vcmp by (unfold_locales)

(* the equals comparison operator *)
sublocale model_eq val vtrue vfalse vcmp trmEq
  sledgehammer

(* the unequals comparison operator *)
sublocale model_ne val vtrue vfalse vcmp trmEq trmNe
  by (meson b.os_single_valued)

subsection "Logical negation"

sublocale model_neg val vtrue vfalse trmNeg
  by (meson b.os_single_valued)


subsection "Logical disjunction"

sublocale model_or val vtrue vfalse trmNeg trmOr
  by (meson b.os_single_valued)

subsection "Truth preservation of the universal quantifier proof rules"

(* universal quantifier introduction (ir_allI and pr_allI) preserves truth *)
lemma jt_allI [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v\<^sub>0 \<^bold>N \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> jt \<Gamma> (trmAll b)"
  sorry

(* inductive universal quantifier introduction (ir_all_indI and pr_all_indI) preserves truth *)
lemma jt_all_indI [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<^bold>0]\<downharpoonright>b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v\<^sub>0 \<^bold>N \<triangleright> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<^bold>S \<^bold>v\<^sub>0]\<downharpoonright>b\<rbrakk>
                            \<Longrightarrow> jt \<Gamma> (trmAll b)"
  sorry

(* universal quantifier elimination (ir_allE) preserves truth *)
lemma jt_allE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> trmAll b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> jt (\<upharpoonleft>\<Gamma>) ([0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b)"
  sorry

(* existential quantifier introduction (ir_exI and pr_exI) preserves truth *)
lemma jt_exI [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b\<rbrakk> \<Longrightarrow> jt \<Gamma> (trmEx b)"
  sorry

(* existential quantifier elimination (ir_exE and pr_exE) preserves truth *)
lemma jt_exE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> trmEx b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v\<^sub>0 \<^bold>N \<triangleright> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c\<rbrakk> \<Longrightarrow> jt \<Gamma> (c)"
  sorry


end (* locale qga *)

end (* theory *)