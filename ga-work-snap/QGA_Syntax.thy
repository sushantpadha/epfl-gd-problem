section "Closed datatype syntax for quantified grounded arithmetic (QGA)"

(* XXX QGA_Types? *)
theory QGA_Syntax
  imports Coding
begin


locale qga
begin

subsection "HOL datatypes representing a syntactically-typed QGA terms/formulas"

(* terms and formulas share the same syntax in QGA *)
datatype tm =
    tmVar   nat           (* a variable represented as a natural number *)
  | tm0                   (* natural number constant zero *)
  | tmSuc   tm            (* successor of a natural number *)
  | tmPred  tm            (* predecessor of a natural number *)
  | tmIf    tm tm tm      (* if c then a else b *)
  | tmApp   tm tm         (* apply a coded computable function to one argument *)
  | tmEq    tm tm         (* equality test for natural numbers, yielding a boolean *)
  | tmNot   tm            (* logical negation *)
  | tmOr    tm tm         (* logical disjunction *)
  | tmAll   tm            (* universal quantifier *)

(* derived operators *)
definition tm1 :: "tm" where "tm1 \<equiv> tmSuc tm0"
definition tmNat :: "tm \<Rightarrow> tm" where "tmNat t \<equiv> tmEq t t"
definition tmTrue :: "tm \<Rightarrow> tm" where "tmTrue t \<equiv> tmEq t tm1"
definition tmFalse :: "tm \<Rightarrow> tm" where "tmFalse t \<equiv> tmEq t tm0"
definition tmBool :: "tm \<Rightarrow> tm" where "tmBool t \<equiv> tmOr (tmTrue t) (tmFalse t)"
definition tmNe :: "tm \<Rightarrow> tm \<Rightarrow> tm" where "tmNe a b \<equiv> tmNot (tmEq a b)"
definition tmAnd :: "tm \<Rightarrow> tm \<Rightarrow> tm" where "tmAnd p q \<equiv> tmNot (tmOr (tmNot p) (tmNot q))"
definition tmImp :: "tm \<Rightarrow> tm \<Rightarrow> tm" where "tmImp p q \<equiv> tmOr (tmNot p) q"
definition tmIff :: "tm \<Rightarrow> tm \<Rightarrow> tm" where "tmIff p q \<equiv> tmAnd (tmImp p q) (tmImp q p)"
definition tmEx :: "tm \<Rightarrow> tm" where "tmEx p \<equiv> tmNot (tmAll (tmNot p))"
definition tmIfz :: "tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm" where "tmIfz c a b \<equiv> tmIf (tmEq c tm0) a b"
definition tmBot :: "tm" where "tmBot \<equiv> tmApp tm0 tm0"

(* numerals in QGA syntax for the natural numbers *)
fun tmNum :: "nat \<Rightarrow> tm" where
    "tmNum (0) = tm0"
  | "tmNum (Suc i) = tmSuc (tmNum i)"


subsection "Term and formula operators needed to map QGA into the generic trm syntax"

(* operators *)
datatype topr = to0 | toSuc | toPred | toIf | toApp | toEq | toNot | toOr | toAll

fun topr_encode :: "topr \<Rightarrow> nat" where
    "topr_encode (to0) = 0"
  | "topr_encode (toSuc) = 1"
  | "topr_encode (toPred) = 2"
  | "topr_encode (toIf)  = 3"
  | "topr_encode (toApp)  = 4"
  | "topr_encode (toEq)  = 5"
  | "topr_encode (toNot)  = 6"
  | "topr_encode (toOr)  = 7"
  | "topr_encode (toAll)  = 8"

lemma topr_encode_inj: "inj topr_encode"
proof (intro injI)
  fix x y
  show "topr_encode x = topr_encode y \<Longrightarrow> x = y"
  proof (cases x)
    show "topr_encode x = topr_encode y \<Longrightarrow> x = to0 \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toSuc \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toPred \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toIf \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toApp \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toEq \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toNot \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toOr \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toAll \<Longrightarrow> x = y" by (cases y, auto)
  qed
qed

end (* locale qga_syntax *)


section "Coding of QGA syntax"

(* operator coding instantiations *)
instantiation qga.topr :: coding
begin

definition
  encode_topr_def: "\<lbrace>op\<rbrace> \<equiv> qga.topr_encode op"

lemma encode_topr_inj: "inj (encode::qga.topr \<Rightarrow> nat)"
  unfolding encode_topr_def
  by (rule qga.topr_encode_inj)

instance proof qed (rule encode_topr_inj)
end


end