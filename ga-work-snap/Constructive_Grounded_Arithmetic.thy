section "The predicate logic of Constructive Grounded Arithmetic (CGA)"

theory Constructive_Grounded_Arithmetic
  imports Main
begin

context 
begin


subsection "Concrete instantiation of CGA syntax in HOL datatypes"

(* we'll represent variables concretely as natural numbers *)
qualified type_synonym var = nat

(* a BGA term can express only variables and natural-number constructors *)
qualified datatype tm =
    tVar  var     (* a variable represented as a natural number *)
  | tNil          (* natural number zero, or boolean true *)
  | tSuc  tm      (* successor of natural number tx *)

(* a BGA formula can express equality, negation, disjunction, and the existential quantifier *)
qualified datatype fm =
    fVar  var     (* a variable represented as a natural number *)
  | fEq   tm tm   (* equality test for natural numbers, yielding a boolean *)
  | fNeg  fm      (* logical negation *)
  | fOr   fm fm   (* logical disjunction, non-strict in both arguments *)
  | fEx   var tm  (* existential quantifier, binding exactly one variable *)

(*
datatype tm
  = gVar var            (* a variable represented as a natural number *)
  | gNil                (* natural number zero, or boolean true *)
  | gSuc tm             (* successor of natural number tx *)
  | gPred tm            (* predecessor of natural number tx, clamping at zero *)
  | gEq tm tm           (* equality test for natural numbers, yielding a boolean *)
  | gNat tm             (* natural number dynamic type predicate *)
  | gTrue               (* boolean constant true *)
  | gFalse              (* boolean constant false *)
  | gBool tm            (* boolean dynamic type predicate *)
  | gNeg tm             (* logical negation *)
  | gOr tm tm           (* logical disjunction, non-strict in both arguments *)
  | gAnd tm tm          (* logical conjunction, non-strict in both arguments *)
  | gImp tm tm          (* logical implication, non-strict in both arguments *)
  | gIff tm tm          (* logical biconditional (if-and-only-if), strict in both arguments *)
  | gEx var tm          (* existential quantifier, binding the designated variable *)
  | gAll var tm         (* universal quantifier, binding the designated variable *)
  | gIf tm tm tm        (* if t1 (boolean) then t2 else t3 conditional expression *)
  | gLam var tm         (* lambda binder, binding the designated variable *)
  | gApp tm tm          (* apply function t1 to argument t2 *)
  | gFix tm             (* fixed-point Y combinator for recursive functions *)
  | gPar tm tm          (* evaluate t1 and t2 in parallel, yielding any result from either *)
*)

end (* context *)

end (* theory *)