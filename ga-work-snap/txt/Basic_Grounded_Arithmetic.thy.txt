section "The quantifier-free logic of Base Grounded Arithmetic (BGA)"

theory Basic_Grounded_Arithmetic
  imports Syntax_Term
begin


subsection "Concrete instantiation of BGA syntax in HOL datatypes"

(* we'll represent variables concretely as natural numbers *)
(* type_synonym var = nat *)

(* a BGA term can express only variables and natural-number constructors *)
datatype tm =
    tmVar  var    (* a variable represented as a natural number *)
  | tmNil         (* natural number zero, or boolean true *)
  | tmSuc  tm     (* successor of natural number tx *)

(* a BGA formula can express equality, negation, disjunction, and the existential quantifier *)
datatype fm =
    fmVar  var    (* a variable represented as a natural number *)
  | fmEq   tm tm  (* equality test for natural numbers, yielding a boolean *)
  | fmNeg  fm     (* logical negation *)
  | fmOr   fm fm  (* logical disjunction, non-strict in both arguments *)

(* define conjunction, implication, biconditional as non-primitive operators *)
definition fmAnd :: "fm \<Rightarrow> fm \<Rightarrow> fm" where
  "fmAnd a b \<equiv> fmNeg (fmOr (fmNeg a) (fmNeg b))"
definition fmImp :: "fm \<Rightarrow> fm \<Rightarrow> fm" where
  "fmImp a b \<equiv> fmOr (fmNeg a) b"
definition fmIff :: "fm \<Rightarrow> fm \<Rightarrow> fm" where
  "fmIff a b \<equiv> fmAnd (fmImp a b) (fmImp b a)"


subsection "Injections into syntax_trm abstract syntax"

fun tm_to_trm :: "tm \<Rightarrow> trm" where
    "tm_to_trm (tmVar v) = trmVar v"
  | "tm_to_trm (tmNil) = trmOpr 0 0 []"
  | "tm_to_trm (tmSuc t) = trmOpr 1 0 [tm_to_trm t]"

fun fm_to_trm :: "fm \<Rightarrow> trm" where
    "fm_to_trm (fmVar v) = trmVar v"
  | "fm_to_trm (fmEq tx ty) = trmOpr 0 0 [tm_to_trm tx, tm_to_trm ty]"
  | "fm_to_trm (fmNeg fx) = trmOpr 1 0 [fm_to_trm fx]"
  | "fm_to_trm (fmOr fx fy) = trmOpr 2 0 [fm_to_trm fx, fm_to_trm fy]"

lemma tm_to_trm_inj: "inj tm_to_trm"
proof (intro injI)
  fix x y
  show "tm_to_trm x = tm_to_trm y \<Longrightarrow> x = y"
  proof (induction x arbitrary: y)
    fix x y
    show "tm_to_trm (tmVar x) = tm_to_trm y \<Longrightarrow> tmVar x = y" by (cases y, auto)
  next
    fix y
    show "tm_to_trm tmNil = tm_to_trm y \<Longrightarrow> tmNil = y" by (cases y, auto)
  next
    fix x y
    assume ih: "\<And>y. tm_to_trm x = tm_to_trm y \<Longrightarrow> x = y"
    then show "tm_to_trm (tmSuc x) = tm_to_trm y \<Longrightarrow> tmSuc x = y" by (cases y, auto)
  qed
qed

interpretation tm: syntax_trm_inj "tm_to_trm"
  by (unfold_locales, rule tm_to_trm_inj)

lemma fm_to_trm_inj: "inj fm_to_trm"
proof (intro injI)
  fix x y
  show "fm_to_trm x = fm_to_trm y \<Longrightarrow> x = y"
  proof (induction x arbitrary: y)
    fix x y
    show "fm_to_trm (fmVar x) = fm_to_trm y \<Longrightarrow> fmVar x = y" by (cases y, auto)
  next
    fix xa xb y
    show "fm_to_trm (fmEq xa xb) = fm_to_trm y \<Longrightarrow> fmEq xa xb = y" 
      by (cases y, auto elim: tm.to_trm_eqE)
  next
    fix x y
    assume ih: "\<And>y. fm_to_trm x = fm_to_trm y \<Longrightarrow> x = y"
    then show "fm_to_trm (fmNeg x) = fm_to_trm y \<Longrightarrow> fmNeg x = y" by (cases y, auto)
  next
    fix x1 x2 y
    assume ih1: "\<And>y. fm_to_trm x1 = fm_to_trm y \<Longrightarrow> x1 = y" and
           ih2: "\<And>y. fm_to_trm x2 = fm_to_trm y \<Longrightarrow> x2 = y"
    then show "fm_to_trm (fmOr x1 x2) = fm_to_trm y \<Longrightarrow> fmOr x1 x2 = y" by (cases y, auto)
  qed
qed

interpretation fm: syntax_trm_inj "fm_to_trm"
  by (unfold_locales, rule fm_to_trm_inj)


instantiation tm :: syntax_trm
begin

definition to_trm_tm_def: "to_trm \<equiv> tm_to_trm"

instance proof qed (simp add: to_trm_tm_def tm_to_trm_inj)
end


instantiation fm :: syntax_trm
begin

definition to_trm_fm_def: "to_trm \<equiv> fm_to_trm"

instance proof qed (simp add: to_trm_fm_def fm_to_trm_inj)
end

(*
instantiation fm :: syntax_prop_logic
begin

definition trmNeg_fm_def: "trmNeg a \<equiv> fmNeg (of_trm a)"
definition trmOr_fm_def:  "trmOr a b \<equiv> fmOr (of_trm a) (of_trm b)"
definition trmAnd_fm_def:  "trmAnd a b \<equiv> fmAnd (of_trm a) (of_trm b)"
definition trmImp_fm_def:  "trmImp a b \<equiv> fmImp (of_trm a) (of_trm b)"
definition trmIff_fm_def:  "trmIff a b \<equiv> fmIff (of_trm a) (of_trm b)"

instance proof qed
end
*)

end (* theory *)