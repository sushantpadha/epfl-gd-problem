section "Semantic models of formal systems denoted in our abstract syntax"

theory Model
  imports Proof FSet_Ext
begin

(* XXX some of the short constant names here should probably be made longer,
   more descriptive, and less likely to collide with uses as variables *)


(* an assignment is a function mapping each variable to some concrete encoded values,
   which can represent either "normal" values or "no-value" values like \<bottom>. *)
type_synonym asn = "var \<Rightarrow> any"

(* a finite assignment maps a finite prefix of variables to values and all others to zero:
   unlike arbitrary assignments, finite assignments are codable. *)
type_synonym fasn = "any list"

definition fasn_asn :: "fasn \<Rightarrow> asn" where
  "fasn_asn L i \<equiv> if i < length L then L!i else 0"

lemma fasn_asn_lt: "i < length L \<Longrightarrow> fasn_asn L i = L!i"
  by (simp add: fasn_asn_def)

lemma fasn_asn_ge: "i \<ge> length L \<Longrightarrow> fasn_asn L i = 0"
  by (simp add: fasn_asn_def)


(* assignment constructors for common special-case arities,
   which assign the first variables via parameters and the rest to zero *)
definition asn0 :: "asn" ("A\<^sub>0") where "A\<^sub>0 i = 0"
definition asn1 :: "any \<Rightarrow> asn" where "asn1 x \<equiv> A\<^sub>0(0 := x)"
definition asn2 :: "any \<Rightarrow> any \<Rightarrow> asn" where "asn2 x y \<equiv> A\<^sub>0(0 := x, 1 := y)"

lemma asn1_0_eq [simp]: "asn1 x 0 = x" by (simp add: asn1_def)
lemma asn1_gt_eq: "0 < i \<Longrightarrow> asn1 x i = 0" by (simp add: asn0_def asn1_def)

lemma asn2_0_eq [simp]: "asn2 x y 0 = x" by (simp add: asn2_def)
lemma asn2_1_eq [simp]: "asn2 x y (Suc 0) = y" by (simp add: asn2_def)
lemma asn2_2_eq: "1 < i \<Longrightarrow> asn2 x y i = 0" by (simp add: asn0_def asn2_def)


(* assignments are equivalent term T if they agree on the free variables in T *)
definition asn_equiv :: "asn \<Rightarrow> asn \<Rightarrow> 'a::trms \<Rightarrow> bool" where
  "asn_equiv A A' T \<equiv> \<forall>i \<in> free_vars T. A i = A' i"

lemma asn_equivI: "(\<And>i. free i T \<Longrightarrow> A i = A' i) \<Longrightarrow> asn_equiv A A' T"
  by (simp add: asn_equiv_def free_vars_memb)
lemma asn_equivE: "asn_equiv A A' T \<Longrightarrow> free i T \<Longrightarrow> A i = A' i"
  by (simp add: asn_equiv_def free_vars_def)


(* lift an assignment by n variables starting with variable v *)
definition asn_lift :: "var \<Rightarrow> nat \<Rightarrow> asn \<Rightarrow> asn" where
  "asn_lift v n A i \<equiv> if i < v then A i else if i < v+n then 0 else A (i-n)"

lemma asn_lift_lt: "i < v \<Longrightarrow> asn_lift v n A i = A i" by (simp add: asn_lift_def)
lemma asn_lift_in: "v \<le> i \<Longrightarrow> i < v+n \<Longrightarrow> asn_lift v n A i = 0" by (simp add: asn_lift_def)
lemma asn_lift_ge: "v+n \<le> i \<Longrightarrow> asn_lift v n A i = A (i-n)" by (simp add: asn_lift_def)

(* XXX could probably be strengthened to:
lemma asn_equiv_lift_trm: "asn_equiv (asn_lift v n A) (asn_lift v n A') (lift v n (t::trm)) \<longleftrightarrow> asn_equiv A A' t"
*)
lemma asn_equiv_lift_trm: "asn_equiv A A' t \<Longrightarrow> asn_equiv (asn_lift v n A) (asn_lift v n A') (lift v n (t::trm))"
proof -
  assume eqv: "asn_equiv A A' t"
  show "asn_equiv (asn_lift v n A) (asn_lift v n A') (lift v n t)"
  proof (intro asn_equivI)
    fix i
    assume f: "free i (lift v n t)"
    show "asn_lift v n A i = asn_lift v n A' i"
    proof (cases "i < v")
      show "i < v \<Longrightarrow> asn_lift v n A i = asn_lift v n A' i"
        using asn_equivE asn_lift_lt eqv f free_lift_lt by auto
    next
      assume gev: "\<not> i < v"
      show "asn_lift v n A i = asn_lift v n A' i"
      proof (cases "i < v+n")
        show "i < v + n \<Longrightarrow> asn_lift v n A i = asn_lift v n A' i"
          by (simp add: asn_lift_def gev)
      next
        assume "\<not> i < v + n"
        then have "free (i-n) t"
          by (metis add_le_imp_le_diff diff_add dual_order.trans f free_lift_ge le_add2
              not_le_imp_less)
        then have "A (i-n) = A' (i-n)"
          using asn_equivE eqv by blast
        then show "asn_lift v n A i = asn_lift v n A' i"
          using asn_lift_def gev by presburger
      qed
    qed
  qed
qed

lemma asn_equiv_opr: "asn_equiv A A' (trmOpr op b T) \<Longrightarrow> t \<in> set T \<Longrightarrow> asn_equiv (asn_lift 0 b A) (asn_lift 0 b A') t"
  by (smt (verit) asn_equivI asn_equiv_def asn_lift_def diff_add free_vars_oprI linorder_not_less
      not_less_zero plus_nat.add_0)


(* A model relates terms to values, under some assignment of variables to values.
   We take values here to be natural-number Gödel codes of semantic values,
   only in order to avoid parameterized locale typing hell in HOL.
   This formulation works well for a single-sorted term structure as we use,
   but is slightly divergent from the multi-sorted (at least bi-sorted) tradition
   in which terms are considered distinct from formulas.
   The value of a term depends on the assignment only for variables free in the term. *)
(* XXX assuming values are codable may not work for the domain theoretic approach?
   or perhaps it will work as long as values that need to be compared are codable? *)
locale model =
  fixes val :: "asn \<Rightarrow> trm \<Rightarrow> any"
  assumes val_var: "val A (\<^bold>vi) = A i"
    and free_vars_val_eq: "asn_equiv A A' t \<Longrightarrow> val A t = val A' t"
begin

(* XXX we should be able to prove free_vars_val_eq instead of assuming it... *)
lemma free_vars_val_eq: "asn_equiv A A' t \<Longrightarrow> val A t = val A' t"
proof (induction t arbitrary: A A')
  fix x A A'
  show "asn_equiv A A' (trmVar x) \<Longrightarrow> val A (trmVar x) = val A' (trmVar x)"
    by (simp add: asn_equivE free_trm val_var)
next
  fix op b T A A'
  assume ih: "\<And>t A A'. t \<in> set T \<Longrightarrow> asn_equiv A A' t \<Longrightarrow> val A t = val A' t" and
         eqv: "asn_equiv A A' (trmOpr op b T)"
  have eqv': "\<And>t. t \<in> set T \<Longrightarrow> asn_equiv (asn_lift 0 b A) (asn_lift 0 b A') t"
    using asn_equiv_opr eqv by auto
  then have "\<And>t. t \<in> set T \<Longrightarrow> val (asn_lift 0 b A) t = val (asn_lift 0 b A') t"
    using ih by blast
  then show "val A (trmOpr op b T) = val A' (trmOpr op b T)"
    oops
    (* to get this, I'll need an assumption to the effect that for each operator op,
       there is a function taking the values of the operand values yielded by T
       that yields the value of the result.
       This would be perfectly aligned with classic model theory, and maybe I should do that,
       but at the moment I don't see an overriding need to make that change... *)

(* term t denotes any value under assignment A 
definition tany :: "(var \<rightharpoonup> any) \<Rightarrow> trm \<Rightarrow> bool" where
  "tany A t \<equiv> \<exists>v. valp A t v"
*)

(* apply a single-variable substitution to a variable assignment *)
definition sub1_asn :: "var \<Rightarrow> trm \<Rightarrow> asn \<Rightarrow> asn" where
  "sub1_asn v t A \<equiv> A(v := val A t)"

(* apply a substitution map to a variable assignment *)
definition subm_asn :: "(var \<rightharpoonup> trm) \<Rightarrow> asn \<Rightarrow> asn" (*(infix "\<downharpoonright>\<^sub>A" 90)*) where
  "subm_asn M A i \<equiv> case M i of None \<Rightarrow> A i | Some t \<Rightarrow> val A t"

lemma asn_equiv_subm_asn2: "fresh 2 t \<Longrightarrow> asn_equiv (subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A) (asn2 (val A x) (val A y)) t"
proof (intro asn_equivI)
  fix i
  assume f: "fresh 2 t" and i: "free i t"
  then have "i = 0 \<or> i = 1" by (simp add: fresh_def less_2_cases_iff)
  then show "subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A i = asn2 (val A x) (val A y) i"
    using subm_asn_def by auto
qed

end

(* a model that identifies certain values as true values *)
locale model_true = model +
  fixes vtrue :: "any \<Rightarrow> bool"               (* whether a value denotes true *)
begin

(* satisfaction of hypotheses, conclusions, and judgments *)
abbreviation tsat :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tsat A t \<equiv> vtrue (val A t)"

(* assignment A satisfies all hypotheses in a finite set H *)
definition hsat :: "asn \<Rightarrow> trm fset \<Rightarrow> bool" where
  "hsat A H \<equiv> \<forall>h |\<in>| H. tsat A h"

(* judgment 'H \<turnstile> c' preserves truth over all assignments:
   if A satisfies all hypotheses H then it also satisfies conclusion c. *)
definition jt :: "trm fset \<Rightarrow> trm \<Rightarrow> bool" where
  "jt H c \<equiv> \<forall>A. hsat A H \<longrightarrow> tsat A c"

(* all judgments in proof P preserve truth under all assignments. *)
definition pt :: "prf_proof \<Rightarrow> bool" where
  "pt P \<equiv> \<forall>H c. P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<longrightarrow> jt H c"

end

(* a model in which substitution for variables works as expected *)
(* XXX is model_subm unnecessary if we depend instead on assignment equivalence? *)
locale model_subm = model_true +
  assumes val_subm_asn_trm: "val (subm_asn M A) t = val A (M\<downharpoonright>t)"
begin

lemma sub1_asn_eq_subm_asn: "sub1_asn v s A = subm_asn [v\<mapsto>s] A"
  using sub1_asn_def subm_asn_def by auto

lemma val_sub1_asn_trm: "val (sub1_asn v s A) t = val A ([v\<Zpinj>s]t)"
  by (simp add: sub1_asn_eq_subm_asn trm_sub1_eq_subm val_subm_asn_trm)

lemma subm_same_val: "val A a = val A b \<Longrightarrow> subm_asn [x\<mapsto>a] A = subm_asn [x\<mapsto>b] A"
  using subm_asn_def by fastforce


lemma "asn_equiv (subm_asn M A) (subm_asn M' A) t \<longleftrightarrow> subm_equiv M M' t"
proof (induction t)
  fix x
  show "asn_equiv (subm_asn M A) (subm_asn M' A) (trmVar x) \<longleftrightarrow> subm_equiv M M' (trmVar x)"
    oops

lemma "subm_equiv M M' (t::trm) \<Longrightarrow> asn_equiv (subm_asn M A) (subm_asn M' A) t"
proof -
  assume "subm_equiv M M' t"
  then have "val A (M\<downharpoonright>t) = val A (M'\<downharpoonright>t)" using subm_trm_equiv by force
  then have "val (subm_asn M A) t = val (subm_asn M' A) t" by (simp add: val_subm_asn_trm)
  oops

end

(* satisfaction under the null assignment implies satisfaction under any assignment *)
locale model_asn0 = model_true +
  assumes tsat_asn0: "tsat A\<^sub>0 c \<Longrightarrow> tsat A c"

(* a model that preserves truth through all valid proof derivations *)
locale model_preserves_truth = model_true + prf_derives +
  assumes derives_preserves_truth: "pt P \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jt H c"

(* a model that identifies certain values as false values *)
locale model_false = model +
  fixes vfalse :: "any \<Rightarrow> bool"               (* whether a value denotes true *)
begin

(* falsity of terms under an assignment *)
abbreviation tfalse :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tfalse A t \<equiv> vfalse (val A t)"

end

(* a model that has disjoint boolean true and false values *)
locale model_bool = model_true + model_false +
  assumes vtrue_vfalse_disj: "\<not>(vtrue v \<and> vfalse v)"
begin

definition vbool :: "any \<Rightarrow> bool" where
  "vbool v \<equiv> vtrue v \<or> vfalse v"

(* Boolean type predicate indicating that a term maps to a boolean value under assignment A.
   For classical logics this depends statically only on syntactic term/formulat structure,
   but for graounded logics this can depend dynamically on complex computations. *)
abbreviation tbool :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tbool A t \<equiv> vbool (val A t)"

end

(* A standard truth model is single-valued and has boolean true and false *)
(* XXX obsolete? *)
locale model_truth = (*model_single_valued +*) model_bool

(* a model of negation that works for both classical and grounded reasoning *)
locale model_neg = model_truth + trm_neg + 
  assumes tbool_neg: "tbool A (\<^bold>\<not>a) \<longleftrightarrow> tbool A a"
    and   tsat_neg: "tbool A a \<Longrightarrow> tsat A (\<^bold>\<not>a) \<longleftrightarrow> \<not>tsat A a"

(* a truth-preserving model with negation is syntactically consistent *)
locale model_neg_preserves_truth = model_neg + model_preserves_truth

(* a model of positive-case logical disjunction for both classical and grounded reasoning *)
locale model_or = model_bool + trm_neg + trm_or +
  assumes tsat_or: "tsat A (a \<^bold>\<or> b) \<longleftrightarrow> tsat A a \<or> tsat A b"

(* a model of negative-case logical disjunction *)
locale model_neg_or = model_bool + trm_neg + trm_or +
  assumes tsat_neg_or: "tsat A (\<^bold>\<not>(a \<^bold>\<or> b)) \<longleftrightarrow> tsat A (\<^bold>\<not>a) \<and> tsat A (\<^bold>\<not>b)"

(* a model with a predicate determining whether values are comparable *)
locale model_cmp = model +
  fixes vcmp :: "any \<Rightarrow> bool"    (* value is comparable *)
begin

abbreviation tcmp :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tcmp A t \<equiv> vcmp (val A t)"

end

(* a model with a notion of having yielded a comparable value in a given number of steps *)
locale model_cmpin = model_cmp +
  fixes tcmpin :: "asn \<Rightarrow> trm \<Rightarrow> nat \<Rightarrow> bool"
  assumes tcmpin_0: "\<not>tcmpin A t 0"
    and   tcmpin_mono: "tcmpin A t i \<Longrightarrow> i \<le> j \<Longrightarrow> tcmpin A t j"
    and   tcmpin_ex: "tcmp A t \<longleftrightarrow> (\<exists>i. tcmpin A t i)"
(*    and   tcmpin_var: "tcmpin A (\<^bold>vi) s \<Longrightarrow> vcmp (A i)" *)

(* a model of equality *)
locale model_eq = model_bool + model_cmp + trm_eq +
  assumes tbool_eq: "tbool A (ta \<^bold>= tb) \<longleftrightarrow> vcmp (val A ta) \<and> vcmp (val A tb)"
    and   tsat_eq: "tbool A (ta \<^bold>= tb) \<Longrightarrow> tsat A (ta \<^bold>= tb) \<longleftrightarrow> val A ta = val A tb"

locale model_ne = model_eq + trm_ne +
  assumes tbool_ne: "tbool A (ta \<^bold>\<noteq> tb) \<longleftrightarrow> tbool A (ta \<^bold>= tb)"
    and   tsat_ne: "tbool A (ta \<^bold>\<noteq> tb) \<Longrightarrow> tsat A (ta \<^bold>\<noteq> tb) \<longleftrightarrow> \<not>tsat A (ta \<^bold>= tb)"

(* a truth-preserving model with equals and not-equals is syntactically consistent *)
locale model_eq_preserves_truth = model_eq + model_ne + model_preserves_truth

(* a model of the object-type predicate corresponding to comparable objects *)
locale model_type_obj = model_true + model_cmp + trm_type_obj +
  assumes tsat_type_obj: "tsat A (t \<^bold>O) \<longleftrightarrow> tcmp A t"

(* a model with a notion of having produced a boolean value within a given number of steps,
   primarily useful for proving nontermination or "bottom" results. *)
locale model_boolin = model_bool +
  fixes tboolin :: "asn \<Rightarrow> trm \<Rightarrow> nat \<Rightarrow> bool"
  assumes tboolin_0: "\<not>tboolin A t 0"
    and   tboolin_mono: "tboolin A t i \<Longrightarrow> i \<le> j \<Longrightarrow> tboolin A t j"
    and   tboolin_ex: "tbool A t \<longleftrightarrow> (\<exists>i. tboolin A t i)"

(* a model with a notion of having produced no information value in a given number of steps,
   primarily useful for proving nontermination or "bottom" results. *)
(* XXX probably obsoleted by model_boolin etc *)
locale model_nvi =
  fixes nvi :: "asn \<Rightarrow> trm \<Rightarrow> nat \<Rightarrow> bool"
(*  assumes nvi_lt: "nvi A t i \<Longrightarrow> j \<le> i \<Longrightarrow> nvi A t j" (* nvi is antimonotone *) need? *)

(* a model in which we can prove that a term never yields a boolean truth value *)
locale model_bool_nvi = model_bool + model_nvi +
  assumes "\<forall>i. nvi A t i \<Longrightarrow> \<not>tbool A t"

(* a formal system is semantically consistent if all provable well-formed formulas
   are semantically true in our model of the system *)
locale model_consistent = well_formed_formula + entails + model_true +
  assumes model_consistent: "\<emptyset> \<turnstile> c \<Longrightarrow> wff c \<Longrightarrow> tsat A c"

(* a formal system is semantically complete if all semantically true well-formed formulas
   are provable via the syntactic entailment rules *)
locale model_complete = well_formed_formula + entails + model_true +
  assumes model_complete: "\<forall>A. tsat A c \<Longrightarrow> wff c \<Longrightarrow> \<emptyset> \<turnstile> c"


subsection "Models with variable assignments"

context model
begin

lemma subm_asn_eqI1: "M i = Some t \<Longrightarrow> subm_asn M A i = val A t"
  by (simp add: subm_asn_def)
lemma subm_asn_eqI2: "M i = None \<Longrightarrow> subm_asn M A i = A i"
  by (simp add: subm_asn_def)

lemma subm_asn_eqE: "subm_asn M A i = r \<Longrightarrow>
                     (\<And>t. M i = Some t \<Longrightarrow> r = val A t \<Longrightarrow> P) \<Longrightarrow> 
                     (M i = None \<Longrightarrow> r = A i \<Longrightarrow> P) \<Longrightarrow> P"
  using subm_asn_def by force

end


subsection "Satisfaction of hypotheses"

context model_true
begin

(*
lemma tsatI: "vtrue (val A t) \<Longrightarrow> tsat A t"
  unfolding tsat_def by (auto)

lemma tsatE: "tsat A t \<Longrightarrow> (vtrue (val A t) \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding tsat_def by (auto)
*)

lemma hsatI: "(\<And>h. h |\<in>| H \<Longrightarrow> tsat A h) \<Longrightarrow> hsat A H"
  unfolding hsat_def by (simp)

lemma hsatE: "hsat A H \<Longrightarrow> t |\<in>| H \<Longrightarrow> (tsat A t \<Longrightarrow> p) \<Longrightarrow> p"
  unfolding hsat_def by (simp)

lemma hsat_insert: "tsat A t \<Longrightarrow> hsat A H \<Longrightarrow> hsat A (t \<triangleright> H)"
  unfolding hsat_def by (simp)

end


subsection "Truth preservation of judgments"

context model_true
begin

lemma jtI: "(\<And>A. hsat A H \<Longrightarrow> tsat A c) \<Longrightarrow> jt H c"
  unfolding jt_def by (auto)

lemma jtE: "jt H c \<Longrightarrow> hsat A H \<Longrightarrow> (tsat A c \<Longrightarrow> p) \<Longrightarrow> p"
  unfolding jt_def by (simp)

end


subsection "Truth preservation of proofs"

context model_true
begin

lemma ptI: "(\<And>H c. P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jt H c) \<Longrightarrow> pt P"
  unfolding pt_def by (simp)

lemma ptE: "pt P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> (jt H c \<Longrightarrow> p) \<Longrightarrow> p"
  unfolding pt_def by (simp)

lemma pt_empty [simp]: "pt []"
  unfolding pt_def by (simp)

lemma pt_consI: "pt P \<Longrightarrow> jt H c \<Longrightarrow> pt ((H,c) # P)"
  unfolding pt_def by (simp)

(* combination of ptE and jtE that we use often *)
lemma pjtE: "pt P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> hsat A H \<Longrightarrow> (tsat A c \<Longrightarrow> p) \<Longrightarrow> p"
  by (elim ptE jtE)

end

(* a model that preserves truth across all valid proof derivations *)
context model_preserves_truth
begin

(* any valid proof preserves truth *)
lemma valid_preserves_truth: "valid P \<Longrightarrow> pt P"
proof (induction P, auto intro: ptI)
  fix H c P
  assume pt: "pt P" and drv: "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk>"
  show "pt ((H, c) # P)"
  proof (intro pt_consI, rule pt)
    from pt and drv show "jt H c" by (rule derives_preserves_truth)
  qed
qed

(* semantic consistency: any unconditionally-provable statement is true in the model *)
lemma proof_consistent: "P \<P>\<lbrakk>\<emptyset> \<turnstile> c\<rbrakk> \<Longrightarrow> tsat A c"
  by (metis emptyset_fset_def equalsffemptyD hsat_def pjtE prf_derives.proves_containsE
      proves_validE valid_preserves_truth)

lemma entails_consistent: "\<emptyset> \<turnstile> c \<Longrightarrow> tsat A c"
  by (metis entails_provesE proof_consistent)

sublocale model_consistent wff entails val vtrue
proof (unfold_locales)
  fix c A
  show "\<emptyset> \<turnstile> c \<Longrightarrow> tsat A c"
    by (meson proof_consistent entails_provesE)
qed

end

context model_subm
begin

(* consistent substitution of terms for variables preserves truth *)
lemma jt_subm [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jt (M\<downharpoonright>H) (M\<downharpoonright>c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>H \<turnstile> c\<rbrakk>" and hs: "hsat A (M\<downharpoonright>H)"
  let ?A = "subm_asn M A"
  from hs have "hsat ?A H"
    by (simp add: hsat_def subm_def trms_map_fset_def val_subm_asn_trm)
  then have "tsat ?A c"
    using c pjtE pt by blast
  then show "tsat A (M \<downharpoonright> c)"
    by (simp add: val_subm_asn_trm)
qed

lemma jt_sub1 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jt ([v\<Zpinj>(s::trm)]H) ([v\<Zpinj>s]c)"
  by (metis finsertCI hsat_def jt_def mk_disjoint_finsert ptE sub1_fset_insert
      val_sub1_asn_trm)

lemma not_free_preserves_sat: "hsat A \<Gamma> \<Longrightarrow> hyp_not_free i \<Gamma> \<Longrightarrow> hsat (subm_asn [i \<mapsto> t] A) \<Gamma>"
proof (intro hsatI)
  fix h
  assume hs: "hsat A \<Gamma>" and hf: "hyp_not_free i \<Gamma>" and hyp: "h |\<in>| \<Gamma>"
  then have "tsat A h" using hsat_def by simp
  then have vt: "vtrue (val A h)" by simp
  from hf and hyp have "\<not>trm_free i h" using hyp_not_free_def by simp
  then have "h = [i\<mapsto>t]\<downharpoonright>h" using subm_trm_not_free by simp
  then have "vtrue (val A ([i\<mapsto>t]\<downharpoonright>h))" using vt by auto
  then show "tsat (subm_asn [i \<mapsto> t] A) h" by (simp add: val_subm_asn_trm)
qed

end


subsection "Boolean truth values"

context model_bool
begin

lemma vtrue_vfalseE: "vtrue v \<Longrightarrow> vfalse v \<Longrightarrow> P"
  using vtrue_vfalse_disj by auto

lemma vboolI1: "vtrue v \<Longrightarrow> vbool v" unfolding vbool_def by (simp)
lemma vboolI2: "vfalse v \<Longrightarrow> vbool v" unfolding vbool_def by (simp)
lemma vboolE: "vbool v \<Longrightarrow> (vtrue v \<Longrightarrow> P) \<Longrightarrow> (vfalse v \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding vbool_def by (auto)

(*
lemma tboolI: "valp A t v \<Longrightarrow> vbool v \<Longrightarrow> tbool A t"
  unfolding tbool_def by (auto)
lemma tboolE: "tbool A t \<Longrightarrow> (\<And>v. valp A t v \<Longrightarrow> vbool v \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding tbool_def by (auto)
*)

lemma tbool_or: "tbool A t = (tsat A t \<or> tfalse A t)"
  by (simp add: vbool_def)

end


subsection "Logical negation"

context model_neg
begin

lemma tbool_eq: "tbool A a = (tsat A a \<or> tsat A (\<^bold>\<not>a))"
  using tbool_neg tsat_neg vboolI1 by blast

lemma tboolI1: "tsat A a \<Longrightarrow> tbool A a" by (simp add: tbool_eq)
lemma tboolI2: "tsat A (\<^bold>\<not>a) \<Longrightarrow> tbool A a" by (simp add: tbool_eq)

lemma tboolE1: "tbool A a \<Longrightarrow> (tsat A a \<Longrightarrow> P) \<Longrightarrow> (tsat A (\<^bold>\<not>a) \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding tbool_eq by (elim disjE)

lemma tsat_negE: "tsat A a \<Longrightarrow> tsat A (\<^bold>\<not>a) \<Longrightarrow> P"
  using tboolI2 tsat_neg by blast

lemma tsat_neg_tfalse: "tsat A (\<^bold>\<not>a) = tfalse A a"
  using model_bool.vbool_def model_bool_axioms tboolI2 tsat_neg vtrue_vfalse_disj by blast

end

(* a truth-preserving model with negation is also syntactically consistent *)
context model_neg_preserves_truth
begin

sublocale consistent_logic entails trmNeg
proof (unfold_locales)
  show "entails_neg.consistent (\<turnstile>) trmNeg \<emptyset>"
    by (metis proof_consistent entails_neg.consistent_def entails_provesE tsat_negE)
qed

end

context model_eq_preserves_truth
begin

print_locale consistent_eq_logic
sublocale consistent_eq_logic entails trmEq trmNe
proof (unfold_locales)
  show "entails_eq.consistent_eq (\<turnstile>) (\<^bold>=) (\<^bold>\<noteq>) \<emptyset>"
    by (metis proof_consistent entails_eq.consistent_eq_def entails_provesE model_bool.vboolI1
        model_bool_axioms tsat_ne)
qed

end


subsection "Logical disjunction"

context model_or
begin
end


subsection "Equality and inequality"

context model_eq
begin

lemma tbool_eqI: "vcmp (val A ta) \<Longrightarrow> vcmp (val A tb) \<Longrightarrow> tbool A (ta \<^bold>= tb)"
  by (simp add: tbool_eq)
lemma tbool_eqE: "tbool A (ta \<^bold>= tb) \<Longrightarrow> (vcmp (val A ta) \<Longrightarrow> vcmp (val A tb) \<Longrightarrow> P) \<Longrightarrow> P"
  using tbool_eq by auto

lemma tsat_eqI: "tbool A (ta \<^bold>= tb) \<Longrightarrow> val A ta = val A tb \<Longrightarrow> tsat A (ta \<^bold>= tb)"
  by (simp add: tsat_eq)
lemma tsat_eqE: "tsat A (ta \<^bold>= tb) \<Longrightarrow> (tbool A (ta \<^bold>= tb) \<Longrightarrow> val A ta = val A tb \<Longrightarrow> P) \<Longrightarrow> P"
  using tsat_eq vbool_def by blast

end

context model_ne
begin

lemma tbool_neI: "vcmp (val A ta) \<Longrightarrow> vcmp (val A tb) \<Longrightarrow> tbool A (ta \<^bold>\<noteq> tb)"
  by (simp add: tbool_eq tbool_ne)
lemma tbool_neE: "tbool A (ta \<^bold>\<noteq> tb) \<Longrightarrow> (vcmp (val A ta) \<Longrightarrow> vcmp (val A tb) \<Longrightarrow> P) \<Longrightarrow> P"
  by (simp add: tbool_eq tbool_ne)

lemma tsat_neI: "tbool A (ta \<^bold>\<noteq> tb) \<Longrightarrow> val A ta \<noteq> val A tb \<Longrightarrow> tsat A (ta \<^bold>\<noteq> tb)"
  by (simp add: tbool_ne tsat_eq tsat_ne)
lemma tsat_neE: "tsat A (ta \<^bold>\<noteq> tb) \<Longrightarrow> (tbool A (ta \<^bold>\<noteq> tb) \<Longrightarrow> val A ta \<noteq> val A tb \<Longrightarrow> P) \<Longrightarrow> P"
  by (meson tbool_eq tbool_neE tsat_eq tsat_ne vboolI1)

end


subsection "Primitive recursion"

(* a model whose proof checker is primitive recursive *)


end