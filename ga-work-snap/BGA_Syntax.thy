section "Closed datatype syntax for basic grounded arithmetic (BGA)"

theory BGA_Syntax
  imports Coding
begin


locale bga_syntax
begin

subsection "HOL datatypes representing a syntactically-typed BGA terms and formulas"

(* natural-number term syntax: using ifz instead of if allows us to avoid mutual recursion *)
datatype tm =
    tmVar   nat           (* a variable represented as a natural number *)
  | tm0                   (* natural number constant zero *)
  | tmSuc   tm            (* successor of a natural number *)
  | tmPred  tm            (* predecessor of a natural number *)
  | tmIfz   tm tm tm      (* if n=0 then a else b *)
  | tmApp2  nat tm tm     (* invoke a 2-argument recursive function by definition number *)

(* boolean formula syntax, directly supporting only equality testing and negation *)
(* XXX just make fmEq and fmNe primitive, with no negation? *)
datatype fm =
    fmEq    tm tm         (* equality test for natural numbers, yielding a boolean *)
  | fmNe    tm tm         (* not-equals test for natural numbers *)

(* BGA has only two types: natural numbers and booleans *)
datatype tp = tpNat | tpBool

(* the natural-number type predicate is just reflexive equality *)
definition fmNat :: "tm \<Rightarrow> fm" where "fmNat t \<equiv> fmEq t t"

(* numerals in BGA syntax for the natural numbers *)
fun tmNum :: "nat \<Rightarrow> tm" where
    "tmNum (0) = tm0"
  | "tmNum (Suc i) = tmSuc (tmNum i)"

(* tmBot is an always-meaningless term representing a nonterminating computation:
   since BGA leaves the predecessor of zero undefined, we define tmBot as that.
   An alternative I tried first was to define tmBot as a call to an undefined function,
   but that makes tmBot a function of the dfns list instead of a true constant, not ideal. *)
definition tmBot :: tm where "tmBot \<equiv> tmPred tm0"

(* similarly, fmBot is an always-ungrounded logical formula *)
definition fmBot :: fm where "fmBot \<equiv> fmNat tmBot"


(* how to complement a BGA formula without depending on logical negation syntax (yet). *)
fun fm_complement :: "fm \<Rightarrow> fm" where
    "fm_complement (fmEq a b) = fmNe a b"
  | "fm_complement (fmNe a b) = fmEq a b"

lemma inj_fm_complement: "inj fm_complement"
  by (metis bga_syntax.fm.exhaust bga_syntax.fm_complement.simps(1,2) inj_on_inverseI)

lemma surj_fm_complement: "surj fm_complement"
  by (metis bga_syntax.fm_complement.elims bga_syntax.fm_complement.simps(1,2) surj_def)

lemma bij_fm_complement: "bij fm_complement"
  by (simp add: bij_def inj_fm_complement surj_fm_complement)


subsection "Term and formula operators needed to map BGA into the generic trm syntax"


(* term and formula operators *)
datatype fopr = tfEq | tfNe
datatype topr = to0 | toSuc | toPred | toIfz | toApp2 nat

(* operator coding, using disjoint codes for formula and term operators *)
fun fopr_encode :: "fopr \<Rightarrow> nat" where
    "fopr_encode (tfEq) = 0"
  | "fopr_encode (tfNe) = 1"

fun topr_encode :: "topr \<Rightarrow> nat" where
    "topr_encode (to0) = 2"
  | "topr_encode (toSuc) = 3"
  | "topr_encode (toPred) = 4"
  | "topr_encode (toIfz)  = 5"
  | "topr_encode (toApp2 f) = 6+f"

(* determine the type of an operator code *)
definition oprtp :: "nat \<Rightarrow> tp" where
  "oprtp n \<equiv> if n < 2 then tpBool else tpNat"

lemma fopr_encode_inj: "inj fopr_encode"
proof (intro injI)
  fix x y
  show "fopr_encode x = fopr_encode y \<Longrightarrow> x = y"
  proof (cases x, simp)
    show "fopr_encode y = 0 \<Longrightarrow> tfEq = y" by (cases y, auto)
  next
    show "fopr_encode x = fopr_encode y \<Longrightarrow> x = tfNe \<Longrightarrow> x = y" by (cases y, auto)
  qed
qed

lemma topr_encode_inj: "inj topr_encode"
proof (intro injI)
  fix x y
  show "topr_encode x = topr_encode y \<Longrightarrow> x = y"
  proof (cases x, simp)
    show "topr_encode y = 2 \<Longrightarrow> x = to0 \<Longrightarrow> to0 = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toSuc \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toPred \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toIfz \<Longrightarrow> x = y" by (cases y, auto)
  next
    fix d
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toApp2 d \<Longrightarrow> x = y" by (cases y, auto)
  qed
qed

end (* locale bga_syntax *)


(* a particular BGA instance is parameterized by a list of function definitions,
   each represented by a term whose free variables are the function's formal parameters *)
locale bga = bga_syntax +
  fixes tm_dfns :: "tm list"


section "Coding of BGA syntax"

(* operator coding instantiations *)
instantiation bga_syntax.topr :: coding
begin

definition
  encode_topr_def: "\<lbrace>op\<rbrace> \<equiv> bga_syntax.topr_encode op"

lemma encode_topr_inj: "inj (encode::bga_syntax.topr \<Rightarrow> nat)"
  unfolding encode_topr_def
  by (rule bga_syntax.topr_encode_inj)

instance proof qed (rule encode_topr_inj)
end

instantiation bga_syntax.fopr :: coding
begin

definition
  encode_fopr_def: "\<lbrace>op\<rbrace> \<equiv> bga_syntax.fopr_encode op"

lemma encode_fopr_inj: "inj (encode::bga_syntax.fopr \<Rightarrow> nat)"
  unfolding encode_fopr_def
  by (rule bga_syntax.fopr_encode_inj)

instance proof qed (rule encode_fopr_inj)
end


context bga_syntax
begin

(* disjointness of the formula and term operators *)
lemma fopr_encode_lt: "fopr_encode f < 2" by (cases f, auto)
lemma topr_encode_ge: "topr_encode t \<ge> 2" by (cases t, auto)

lemma fopr_topr_encode_ne: "fopr_encode f \<noteq> topr_encode t"
  by (metis fopr_encode_lt topr_encode_ge linorder_not_le)

lemma oprtp_fopr_encode [simp]: "oprtp (fopr_encode f) = tpBool"
  by (simp add: fopr_encode_lt oprtp_def)
lemma oprtp_topr_encode [simp]: "oprtp (topr_encode t) = tpNat"
  by (simp add: dual_order.strict_iff_not oprtp_def topr_encode_ge)

lemma topr_eq_fopr [simp]: "\<lbrace>t::topr\<rbrace> = \<lbrace>f::fopr\<rbrace> \<longleftrightarrow> False"
  by (metis encode_fopr_def encode_topr_def fopr_topr_encode_ne)
lemma fopr_eq_topr [simp]: "\<lbrace>f::fopr\<rbrace> = \<lbrace>t::topr\<rbrace> \<longleftrightarrow> False"
  by (simp add: encode_fopr_def encode_topr_def fopr_topr_encode_ne)

end

end