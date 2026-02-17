section "Concrete target-logic syntax built piecemeal using the generic term syntax"

theory Syntax_Logic
  imports Syntax_TermCons
begin

text "For each target-language operator, we simply assume a fixed operator code (natural number),
      then build a suitable constructor for the generic term syntax.
      The key advantage of this approach over allowing arbitrary HOL types
      is that we avoid the type-variable-management hell that it's easy to get into that way.
      One disadvantage of this approach is that each of the operators assumed this way
      generally needs to be an actual, separate operator, and not an abbreviation.
      For this reason, we will generally assume operator codes below only for 'primitive' operators
      and not for those that we typically want to define in terms of others."

section "Pure logic syntax locales with no behavioral assumptions attached"

(* Syntactic convention: target-logic operators are the same as HOL's,
   and at the same precedence levels, but in bold, to disambiguate them from HOL's. *)

subsection "Variable syntax"

(* convenient notation for target-logic variables with arbitrary index *)
notation (input) trmVar ("\<^bold>v_" [191] 190)

(* abbreviations for a few target-logic variables with concrete numeral indices;
   these are redundant in principle but sometimes simplify syntax and reasoning *)
abbreviation trmVar0 :: "trm" ("\<^bold>v\<^sub>0") where "trmVar0 \<equiv> trmVar 0"
abbreviation trmVar1 :: "trm" ("\<^bold>v\<^sub>1") where "trmVar1 \<equiv> trmVar (Suc 0)"
abbreviation trmVar2 :: "trm" ("\<^bold>v\<^sub>2") where "trmVar2 \<equiv> trmVar (Suc (Suc 0))"


subsection "Classical logic syntax"

(* true and false boolean constants *)
locale trm_bool_true  = fixes trmTrue  :: "trm" ("\<^bold>\<T>")
locale trm_bool_false = fixes trmFalse :: "trm" ("\<^bold>\<F>")

(* propositional operator syntax with no behavioral assumptions *)
(* XXX rename neg to not since that's more specific to logic as opposed to numbers *)
locale trm_neg = fixes trmNeg :: tc1 ("\<^bold>\<not>_" [140] 140) (* XXX trm_not? *)
locale trm_and = fixes trmAnd :: tc2 (infixr "\<^bold>\<and>" 135)
locale trm_or =  fixes trmOr  :: tc2 (infixr "\<^bold>\<or>" 130)
locale trm_imp = fixes trmImp :: tc2 (infixr "\<^bold>\<longrightarrow>" 125)
locale trm_iff = fixes trmIff :: tc2 (infixr "\<^bold>\<longleftrightarrow>" 125)
locale trm_prop = trm_neg + trm_and + trm_or + trm_imp + trm_iff

(* propositional logic with equality (equals and not-equals) *)
locale trm_eq = fixes trmEq :: tc2 (infix "\<^bold>=" 150)
locale trm_ne = fixes trmNe :: tc2 (infix "\<^bold>\<noteq>" 150)
locale trm_preq = trm_prop + trm_eq + trm_ne

(* predicate logic: equality and quantifiers *)
(* XXX figure out a friendly binder syntax that automatically lifts the subterm *)
locale trm_all = fixes trmAll :: tc1 (*(binder "\<^bold>\<forall>" 110)*)
locale trm_ex  = fixes trmEx  :: tc1 (*(binder "\<^bold>\<exists>" 110)*)
locale trm_pred = trm_preq + trm_all + trm_ex

(* predicate logic with n-ary universal and existential quantifiers *)
locale trm_alln = fixes trmAlln :: "nat \<Rightarrow> trm \<Rightarrow> trm" (*(binder "\<^bold>\<forall>" 110)*)
locale trm_exn  = fixes trmExn  :: "nat \<Rightarrow> trm \<Rightarrow> trm" (*(binder "\<^bold>\<exists>" 110)*)


subsection "Grounded deduction syntax"

(* grounded propositional and predicate logic types *)
locale trm_type_true  = fixes trmTypeTrue   ::"trm \<Rightarrow> trm"   ("_ \<^bold>T" [105] 105)
locale trm_type_false = fixes trmTypeFalse  :: "trm \<Rightarrow> trm"  ("_ \<^bold>F" [105] 105)
locale trm_type_bool  = fixes trmTypeBool   :: "trm \<Rightarrow> trm"  ("_ \<^bold>B" [105] 105)
locale trm_type_obj   = fixes trmTypeObj    :: "trm \<Rightarrow> trm"  ("_ \<^bold>O" [105] 105)

(* full syntax for grounded propositional and predicate logic *)
locale trm_prop_gd = trm_type_true + trm_type_false + trm_type_bool + trm_prop
locale trm_pred_gd = trm_type_obj + trm_prop_gd + trm_pred

(* distributivity-of-substitution assumptions *)
locale trm_type_true_subm  = trm_type_true  + assumes trmTypeTrue_subm  [simp]: "M\<downharpoonright>(a \<^bold>T) = M\<downharpoonright>a \<^bold>T"
locale trm_type_false_subm = trm_type_false + assumes trmTypeFalse_subm [simp]: "M\<downharpoonright>(a \<^bold>F) = M\<downharpoonright>a \<^bold>F"
locale trm_type_bool_subm  = trm_type_bool  + assumes trmTypeBool_subm  [simp]: "M\<downharpoonright>(a \<^bold>B) = M\<downharpoonright>a \<^bold>B"
locale trm_type_obj_subm   = trm_type_obj   + assumes trmTypeObj_subm   [simp]: "M\<downharpoonright>(a \<^bold>O) = M\<downharpoonright>a \<^bold>O"

(* bottom (\<^bold>\<bottom>) is an always-ungrounded term representing a nonterminating computation *)
locale trm_bot = fixes trmBot :: "trm" ("\<^bold>\<bottom>")      (* nontermination as a term or formula *)
locale trm_bott = fixes trmBott :: "trm" ("\<^bold>\<bottom>\<^sub>t")   (* a non-terminating computation as a term *)
locale trm_botf = fixes trmBotf :: "trm" ("\<^bold>\<bottom>\<^sub>f")   (* a non-terminating or ungrounded formula *)


subsection "Locales for logical operators defined in terms of others in standard ways"

(* conjunction defined in terms of negation and disjunction *)
locale trm_and_def = trm_neg + trm_or
begin
definition trmAnd :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<and>" 135) where "a \<^bold>\<and> b \<equiv> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)"
sublocale trm_and trmAnd .
end

(* disjunction defined in terms of negation and conjunction *)
locale trm_or_def = trm_neg + trm_and
begin
definition trmOr :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<or>" 130) where "a \<^bold>\<or> b \<equiv> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b)"
sublocale trm_or trmOr .
end

(* implication defined in terms of negation and disjunction *)
locale trm_imp_def = trm_neg + trm_or
begin
definition trmImp :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<longrightarrow>" 125) where "a \<^bold>\<longrightarrow> b \<equiv> \<^bold>\<not>a \<^bold>\<or> b"
sublocale trm_imp trmImp .
end

(* biconditional (if-and-only-if) defined in terms of implication and conjunction *)
locale trm_iff_def = trm_and + trm_imp
begin
definition trmIff :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<longleftrightarrow>" 125) where "a \<^bold>\<longleftrightarrow> b \<equiv> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a)"
sublocale trm_iff trmIff .
end

(* inequality defined as negated equality *)
locale trm_ne_def = trm_neg + trm_eq
begin
definition trmNe :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infix "\<^bold>\<noteq>" 150) where "a \<^bold>\<noteq> b \<equiv> \<^bold>\<not>(a \<^bold>= b)"
sublocale trm_ne trmNe .
end

(* the existential quantifier defined in terms of the universal quantifier *)
locale trm_ex_def = trm_all + trm_neg
begin
definition trmEx :: tc1 where "trmEx p \<equiv> \<^bold>\<not>trmAll (\<^bold>\<not>p)"
sublocale trm_ex trmEx .
end

(* the universal quantifier defined in terms of the existential quantifier *)
locale trm_all_def = trm_ex + trm_neg
begin
definition trmAll :: tc1 where "trmAll p \<equiv> \<^bold>\<not>trmEx (\<^bold>\<not>p)"
sublocale trm_all trmAll .
end


subsection "Grounded deduction type predicates defined in terms of other primitives"

locale trm_type_true_def
begin
definition trmTypeTrue :: "trm \<Rightarrow> trm" ("_ \<^bold>T" [105] 105) where "a \<^bold>T \<equiv> a"
sublocale trm_type_true trmTypeTrue .
end

locale trm_type_false_def = trm_neg
begin
definition trmTypeFalse :: "trm \<Rightarrow> trm" ("_ \<^bold>F" [105] 105) where "a \<^bold>F \<equiv> \<^bold>\<not>a"
sublocale trm_type_false trmTypeFalse .
end

locale trm_type_bool_def = trm_neg + trm_or
begin
definition trmTypeBool :: "trm \<Rightarrow> trm" ("_ \<^bold>B" [105] 105) where "a \<^bold>B \<equiv> a \<^bold>\<or> \<^bold>\<not>a"
sublocale trm_type_bool trmTypeBool .
end

locale trm_type_obj_def = trm_eq
begin
definition trmTypeObj :: "trm \<Rightarrow> trm" ("_ \<^bold>O" [105] 105) where "a \<^bold>O \<equiv> a \<^bold>= a"
sublocale trm_type_obj trmTypeObj .
end

(* derive the substitution properties from underlying assumptions *)
(* XXX *)

(* this locale expresses the assumption that there is a term representing any object,
   i.e., simply that the domain of discourse is nonempty *)
locale trm_some_obj = fixes some_obj :: trm

(* the grounded boolean true constant defined in terms of the existence of any object *)
locale trm_bool_true_def = trm_some_obj + trm_type_obj
begin
definition trmTrue :: "trm" ("\<^bold>\<T>") where "trmTrue \<equiv> some_obj \<^bold>O"
sublocale trm_bool_true trmTrue .
end

(* the grounded boolean false constant defined in terms of the boolean true constant *)
locale trm_bool_false_def = trm_bool_true + trm_neg
begin
definition trmFalse :: "trm" ("\<^bold>\<F>") where "trmFalse \<equiv> \<^bold>\<not>\<^bold>\<T>"
sublocale trm_bool_false trmFalse .
end


subsection "Logic locales in which we take individual operators as primitives"

(* These locales assume fixed operator codes (natural numbers) for primitive operators,
   deriving trm constructors for those operators via the generic trmOpr constructor. *)

(* propositional operators as primitives *)
(* XXX definitions instead of abbreviations? *)
locale trm_neg_prim =
  fixes oprNeg :: opr
begin
definition trmNeg :: tc1 ("\<^bold>\<not>_" [140] 140) where "trmNeg a \<equiv> trmOpr oprNeg 0 [a]"
end

locale trm_or_prim =
  fixes oprOr :: opr
begin
definition trmOr :: tc2 (infixr "\<^bold>\<or>" 130) where "a \<^bold>\<or> b \<equiv> trmOpr oprOr 0 [a,b]"
end

locale trm_and_prim =
  fixes oprAnd :: opr
begin
definition trmAnd :: tc2 (infixr "\<^bold>\<and>" 135) where "a \<^bold>\<and> b \<equiv> trmOpr oprAnd 0 [a,b]"
end

locale trm_imp_prim =
  fixes oprImp :: opr
begin
definition trmImp :: tc2 (infixr "\<^bold>\<longrightarrow>" 125) where "a \<^bold>\<longrightarrow> b \<equiv> trmOpr oprImp 0 [a,b]"
end

locale trm_iff_prim =
  fixes oprIff :: opr
begin
definition trmIff :: tc2 (infixr "\<^bold>\<longleftrightarrow>" 125) where "a \<^bold>\<longleftrightarrow> b \<equiv> trmOpr oprIff 0 [a,b]"
end

(* The equality operator as a primitive *)
locale trm_eq_prim =
  fixes oprEq :: opr
begin
definition trmEq :: tc2 (infix "\<^bold>=" 150) where "a \<^bold>= b \<equiv> trmOpr oprEq 0 [a,b]"
end

(* The not-equals inequality operator as a primitive *)
locale trm_ne_prim =
  fixes oprNe :: opr
begin
definition trmNe :: tc2 (infix "\<^bold>\<noteq>" 150) where "a \<^bold>\<noteq> b \<equiv> trmOpr oprNe 0 [a,b]"
end

(* universal quantifier binding exactly one variable as a primitive *)
locale trm_all_prim =
  fixes oprAll :: opr
begin
definition trmAll :: tc1 where "trmAll c \<equiv> trmOpr oprAll 1 [c]"
end

(* existential quantifier binding exactly one variable as a primitive *)
locale trm_ex_prim =
  fixes oprEx :: opr
begin
definition trmEx :: tc1 where "trmEx c \<equiv> trmOpr oprEx 1 [c]"
end


subsection "Define all classical propositional logic operators in terms of negation and disjunction"

(* this locale represents a propositional logic in which negation and disjunction are primitive,
   with the other propositional operators defined in the standard fashion based on those two. *)
locale trm_prop_def = trm_neg_prim + trm_or_prim
begin

(* non-primitive propositional operators *)
definition trmAnd :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<and>" 135)  where "a \<^bold>\<and> b \<equiv> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)"
definition trmImp :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<longrightarrow>" 125) where "a \<^bold>\<longrightarrow> b \<equiv> \<^bold>\<not>a \<^bold>\<or> b"
definition trmIff :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<longleftrightarrow>" 125) where "a \<^bold>\<longleftrightarrow> b \<equiv> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a)"

interpretation trm_prop trmNeg trmAnd trmOr trmImp trmIff .

end


(* Classical equality and inequality, where only equality is primitive *)
locale trm_eq_def = trm_prop_def + trm_eq_prim
begin
definition trmNe :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infix "\<^bold>\<noteq>" 150) where "a \<^bold>\<noteq> b \<equiv> \<^bold>\<not>(a \<^bold>= b)"
end


(* grounded propositional type predicates defined with respect to negation and disjunction *)
locale trm_prop_def_types = trm_prop_def
begin

(* non-primitive boolean type predicates *)
definition trmTrue  :: "trm \<Rightarrow> trm" ("_ \<^bold>T" [101] 100) where "a \<^bold>T \<equiv> a"
definition trmFalse :: "trm \<Rightarrow> trm" ("_ \<^bold>F" [101] 100) where "a \<^bold>F \<equiv> \<^bold>\<not>a"
definition trmBool  :: "trm \<Rightarrow> trm" ("_ \<^bold>B" [101] 100) where "a \<^bold>B \<equiv> a \<^bold>\<or> \<^bold>\<not>a"

interpretation trm_type_true trmTrue .
interpretation trm_type_false trmFalse .
interpretation trm_type_bool trmBool .

end


(* Predicate logic with the universal quantifier defined based on the existential quantifier *)
locale trm_pred_def = trm_ex_prim + trm_neg
begin

abbreviation trmAll :: "trm \<Rightarrow> trm" (*(binder "\<^bold>\<forall>" 110)*) where 
  "trmAll c \<equiv> \<^bold>\<not>trmEx (\<^bold>\<not>c)"
end

(* Grounded equality and the grounded object-type predicate based on it *)
locale trm_gd_eq_def = trm_eq_def
begin
definition trmObj :: "trm \<Rightarrow> trm" ("_ \<^bold>O" [101] 100) where "a \<^bold>O \<equiv> a \<^bold>= a"
end


section "Logic syntax locales with term-constructor assumptions"

(* classical propositional operators *)
locale trm_neg_istc = trm_neg + assumes trmNeg_istc: "istc1 trmNeg"
begin
lemma trmNeg_sub1_dist [simp]: "[i\<Zpinj>s](\<^bold>\<not>a) = \<^bold>\<not>([i\<Zpinj>s]a)" by (simp add: istc1_sub1_distE trmNeg_istc)
lemma trmNeg_subm_dist [simp]: "M \<downharpoonright> (\<^bold>\<not>a) = \<^bold>\<not>(M \<downharpoonright> a)" by (simp add: istc1_subm_distE trmNeg_istc)
lemma trmNeg_free_dist [simp]: "free v (\<^bold>\<not>a) \<longleftrightarrow> free v a" by (simp add: istc1_free_distE trmNeg_istc)
lemma trmNeg_istc1I: "istc1 c \<Longrightarrow> istc1 (\<lambda>a. \<^bold>\<not>(c a))" by (simp add: istc1_istc1_comp trmNeg_istc)
lemma trmNeg_istc2I: "istc2 c \<Longrightarrow> istc2 (\<lambda>a b. \<^bold>\<not>(c a b))" by (simp add: istc2_istc1_comp trmNeg_istc)
end

locale trm_and_istc = trm_and + assumes trmAnd_istc: "istc2 trmAnd"
begin
lemma trmAnd_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>\<and> b) = ([i\<Zpinj>s]a \<^bold>\<and> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmAnd_istc)
lemma trmAnd_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>\<and> b) = (M\<downharpoonright>a \<^bold>\<and> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmAnd_istc)
lemma trmAnd_free_dist [simp]: "free v (a \<^bold>\<and> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmAnd_istc)
lemma trmAnd_istc1I: "istc1 c1 \<Longrightarrow> istc1 c2 \<Longrightarrow> istc2 (\<lambda>a b. c1 a \<^bold>\<and> c2 b)" by (simp add: istc1_istc2_comp trmAnd_istc)
lemma trmAnd_istc2I: "istc2 c1 \<Longrightarrow> istc2 c2 \<Longrightarrow> istc2 (\<lambda>a b. c1 a b \<^bold>\<and> c2 a b)" by (simp add: istc2_istc2_comp trmAnd_istc)
end

locale trm_or_istc = trm_or + assumes trmOr_istc: "istc2 trmOr"
begin
lemma trmOr_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>\<or> b) = ([i\<Zpinj>s]a \<^bold>\<or> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmOr_istc)
lemma trmOr_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>\<or> b) = (M\<downharpoonright>a \<^bold>\<or> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmOr_istc)
lemma trmOr_free_dist [simp]: "free v (a \<^bold>\<or> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmOr_istc)
lemma trmOr_istc1I: "istc1 c1 \<Longrightarrow> istc1 c2 \<Longrightarrow> istc2 (\<lambda>a b. c1 a \<^bold>\<or> c2 b)" by (simp add: istc1_istc2_comp trmOr_istc)
lemma trmOr_istc2I: "istc2 c1 \<Longrightarrow> istc2 c2 \<Longrightarrow> istc2 (\<lambda>a b. c1 a b \<^bold>\<or> c2 a b)" by (simp add: istc2_istc2_comp trmOr_istc)
end

locale trm_imp_istc = trm_imp + assumes trmImp_istc: "istc2 trmImp"
begin
lemma trmImp_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>\<longrightarrow> b) = ([i\<Zpinj>s]a \<^bold>\<longrightarrow> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmImp_istc)
lemma trmImp_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>\<longrightarrow> b) = (M\<downharpoonright>a \<^bold>\<longrightarrow> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmImp_istc)
lemma trmImp_free_dist [simp]: "free v (a \<^bold>\<longrightarrow> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmImp_istc)
end

locale trm_iff_istc = trm_iff + assumes trmIff_istc: "istc2 trmIff"
begin
lemma trmIff_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>\<longleftrightarrow> b) = ([i\<Zpinj>s]a \<^bold>\<longleftrightarrow> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmIff_istc)
lemma trmIff_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>\<longleftrightarrow> b) = (M\<downharpoonright>a \<^bold>\<longleftrightarrow> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmIff_istc)
lemma trmIff_free_dist [simp]: "free v (a \<^bold>\<longleftrightarrow> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmIff_istc)
end

locale trm_prop_istc = trm_neg_istc + trm_and_istc + trm_or_istc + trm_imp_istc + trm_iff_istc


(* classical propositional logic with equality *)
locale trm_eq_istc = trm_eq + assumes trmEq_istc: "istc2 trmEq"
begin
lemma trmEq_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>= b) = ([i\<Zpinj>s]a \<^bold>= [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmEq_istc)
lemma trmEq_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>= b) = (M\<downharpoonright>a \<^bold>= M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmEq_istc)
lemma trmEq_free_dist [simp]: "free v (a \<^bold>= b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmEq_istc)
lemma trmEq_fresh_dist [simp]: "fresh v (a \<^bold>= b) \<longleftrightarrow> fresh v a \<and> fresh v b" by (simp add: istc2_fresh_distE trmEq_istc)
end

locale trm_ne_istc = trm_ne + assumes trmNe_istc: "istc2 trmNe"
begin
lemma trmNe_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>\<noteq> b) = ([i\<Zpinj>s]a \<^bold>\<noteq> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmNe_istc)
lemma trmNe_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>\<noteq> b) = (M\<downharpoonright>a \<^bold>\<noteq> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmNe_istc)
lemma trmNe_free_dist [simp]: "free v (a \<^bold>\<noteq> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmNe_istc)
lemma trmNe_fresh_dist [simp]: "fresh v (a \<^bold>\<noteq> b) \<longleftrightarrow> fresh v a \<and> fresh v b" by (simp add: istc2_fresh_distE trmNe_istc)
end

locale trm_preq_istc = trm_prop_istc + trm_eq_istc + trm_ne_istc


(* grounded logic syntax *)

(* same operators with term constructor assumptions *)
locale trm_bot_istc = trm_bot + assumes trmBot_istc: "istc0 \<^bold>\<bottom>" begin
lemma trmBot_subm [simp]: "M\<downharpoonright>\<^bold>\<bottom> = \<^bold>\<bottom>" by (simp add: istc0_subm_distE trmBot_istc)
lemma trmBot_sub1 [simp]: "[i\<Zpinj>s]\<^bold>\<bottom> = \<^bold>\<bottom>" by (simp add: istc0_sub1_distE trmBot_istc)
lemma trmBot_free [simp]: "free i \<^bold>\<bottom> = False" by (simp add: sub1_trm_free_iff_ex_ne)
lemma trmBot_fresh [simp]: "fresh i \<^bold>\<bottom> = True" by (simp add: fresh_def)
end


subsection "Substitution within operators defined as primitives"

context trm_neg_prim begin
sublocale trm_neg_istc trmNeg by (unfold_locales, unfold trmNeg_def, simp)
end

context trm_and_prim begin
sublocale trm_and_istc trmAnd by (unfold_locales, unfold trmAnd_def, simp)
end

context trm_or_prim begin
sublocale trm_or_istc trmOr by (unfold_locales, unfold trmOr_def, simp)
end

context trm_imp_prim begin
sublocale trm_imp_istc trmImp by (unfold_locales, unfold trmImp_def, simp)
end

context trm_iff_prim begin
sublocale trm_iff_istc trmIff by (unfold_locales, unfold trmIff_def, simp)
end

context trm_eq_prim begin
sublocale trm_eq_istc trmEq by (unfold_locales, unfold trmEq_def, simp)
end

context trm_ne_prim begin
sublocale trm_ne_istc trmNe by (unfold_locales, unfold trmNe_def, simp)
end

(*
context trm_if_prim begin
sublocale trm_if_sub1 trmIf by (unfold_locales, simp)
sublocale trm_if_subm trmIf by (unfold_locales, simp)
end

context trm_app_prim begin
sublocale trm_app_sub1 trmApp by (simp add: sub1_opr_nb0 trm_app_sub1_def)
sublocale trm_app_subm trmApp by (simp add: subm_opr_nb0 trm_app_subm_def)
end
*)


subsection "Substitution in non-primitive logical operators defined in terms of others"

locale trm_and_def_istc = trm_and_def + trm_neg_istc + trm_or_istc
begin
sublocale trm_and_istc trmAnd
proof (unfold_locales)
  show "istc2 (\<^bold>\<and>)" by (unfold trmAnd_def, auto intro!: trmNeg_istc2I trmOr_istc1I trmNeg_istc)
qed
end

locale trm_or_def_istc = trm_or_def + trm_neg_istc + trm_and_istc
begin
sublocale trm_or_istc trmOr
proof (unfold_locales)
  show "istc2 (\<^bold>\<or>)" by (unfold trmOr_def, auto intro!: trmNeg_istc2I trmAnd_istc1I trmNeg_istc)
qed
end

locale trm_imp_def_istc = trm_imp_def + trm_neg_istc + trm_or_istc
begin
sublocale trm_imp_istc trmImp
proof (unfold_locales)
  show "istc2 (\<^bold>\<longrightarrow>)"
    by (unfold trmImp_def, auto intro!: trmNeg_istc2I trmOr_istc1I trmNeg_istc istc1_id)
qed
end

locale trm_iff_def_istc = trm_iff_def + trm_and_istc + trm_imp_istc
begin
sublocale trm_iff_istc trmIff
proof (unfold_locales)
  show "istc2 (\<^bold>\<longleftrightarrow>)"
  proof (unfold trmIff_def, auto intro!: trmAnd_istc2I trmImp_istc)
    show "istc2 (\<lambda>a b. b \<^bold>\<longrightarrow> a)" by (simp add: istc2_swap trmImp_istc)
  qed
qed
end

locale trm_ne_def_istc = trm_ne_def + trm_neg_istc + trm_eq_istc
begin
sublocale trm_ne_istc trmNe
proof (unfold_locales)
  show "istc2 (\<^bold>\<noteq>)" by (unfold trmNe_def, auto intro: trmNeg_istc2I trmEq_istc)
qed
end


section "Well-formed terms and formulas"

(* the wft predicate determines if a trm in generic syntax represents
   a well-formed term denoting an object in the domain of discourse *)
locale well_formed_term =
  fixes wft :: "trm \<Rightarrow> bool"
begin

(* well-formed term constructors *)
definition wft1 :: "tc1 \<Rightarrow> bool" where "wft1 c \<equiv> \<forall>a. wft (c a) \<longleftrightarrow> wft a"
definition wft2 :: "tc2 \<Rightarrow> bool" where "wft2 c \<equiv> \<forall>a b. wft (c a b) \<longleftrightarrow> wft a \<and> wft b"

end

(* variables are typically well-formed terms *)
locale trm_var_wft = well_formed_term +
  assumes wft_var [simp]: "wft (\<^bold>vi)"


(* the wft predicate determines if a trm in generic syntax represents
   a well-formed logical formula *)
locale well_formed_formula =
  fixes wff :: "trm \<Rightarrow> bool"
begin

(* well-formed formula constructors take formulas and yield formulas *)
definition wff1 :: "tc1 \<Rightarrow> bool" where "wff1 c \<equiv> \<forall>p. wff (c p) \<longleftrightarrow> wff p"
definition wff2 :: "tc2 \<Rightarrow> bool" where "wff2 c \<equiv> \<forall>p q. wff (c p q) \<longleftrightarrow> wff p \<and> wff q"

end

(* a system with well-formed predicates containing well-formed terms *)
locale well_formed_predicate = well_formed_term + well_formed_formula
begin

(* well-formed predicate constructors take terms as arguments and yield formulas *)
definition wfp1 :: "tc1 \<Rightarrow> bool" where "wfp1 c \<equiv> \<forall>p. wff (c p) \<longleftrightarrow> wft p"
definition wfp2 :: "tc2 \<Rightarrow> bool" where "wfp2 c \<equiv> \<forall>p q. wff (c p q) \<longleftrightarrow> wft p \<and> wft q"

end

(* a system in which well-formed predicates and terms have the same syntax: e.g., GD *)
locale well_formed_predterm = well_formed_predicate +
  assumes wff_iff_wfp: "wff a \<longleftrightarrow> wft a"

(* assume that substituting a wft into a wff yields a wff *)
locale well_formed_predicate_sub1 = well_formed_predicate +
  assumes wff_sub1: "wft t \<Longrightarrow> wff p \<Longrightarrow> wff ([i\<Zpinj>t]p)"

(* a type-generalized formulation that works but I realized wasn't as useful as I had thought
locale well_formed_formula =
  fixes well_formed_formula :: "trm \<Rightarrow> bool"
begin

(* generalize the notion of well-formed formula over arbitrary collections of trms *)
definition wff :: "'a::trms \<Rightarrow> bool" where
  "wff T \<equiv> \<forall>t\<in>trms T. well_formed_formula t"

lemma wff_trm: "wff t \<longleftrightarrow> well_formed_formula t"
  by (simp add: trms_trm_def wff_def)
lemma wff_trm_set: "wff S \<longleftrightarrow> (\<forall>t\<in>S. wff t)"
  by (meson trms_set_membE trms_set_membI wff_def)
lemma wff_trm_fset: "wff S \<longleftrightarrow> (\<forall>t |\<in>| S. wff t)"
  by (meson trms_fset_membE trms_fset_membI wff_def)
lemma wff_trm_list: "wff L \<longleftrightarrow> (\<forall>t\<in>set L. wff t)"
  by (meson trms_list_membE trms_list_membI wff_def)
lemma wff_trm_pair: "wff (a,b) \<longleftrightarrow> wff a \<and> wff b"
  by (simp add: ball_Un wff_def)

(* well-formed formula constructors *)
definition wff1 :: "tc1 \<Rightarrow> bool" where "wff1 c \<equiv> \<forall>p. wff (c p) \<longleftrightarrow> wff p"
definition wff2 :: "tc2 \<Rightarrow> bool" where "wff2 c \<equiv> \<forall>p q. wff (c p q) \<longleftrightarrow> wff p \<and> wff q"

end
*)

locale trmVar_wft = well_formed_term +
  assumes wft_trmVar: "wft (trmVar x)"

(* well-formed formula closure assumptions for classical propositional logic syntax *)
locale trm_bool_true_wff = well_formed_formula + trm_bool_true +
  assumes wff_trmTrue [simp]: "wff \<^bold>\<T>"
locale trm_bool_false_wff = well_formed_formula + trm_bool_false +
  assumes wff_trmFalse [simp]: "wff \<^bold>\<F>"
locale trm_neg_wff = well_formed_formula + trm_neg +
  assumes wff_trmNeg [simp]: "wff (\<^bold>\<not>p) \<longleftrightarrow> wff p"
locale trm_and_wff = well_formed_formula + trm_and +
  assumes wff_trmAnd [simp]: "wff (p \<^bold>\<and> q) \<longleftrightarrow> wff p \<and> wff q"
locale trm_or_wff = well_formed_formula + trm_or +
  assumes wff_trmOr [simp]: "wff (p \<^bold>\<or> q) \<longleftrightarrow> wff p \<and> wff q"
locale trm_imp_wff = well_formed_formula + trm_imp +
  assumes wff_trmImp [simp]: "wff (p \<^bold>\<longrightarrow> q) \<longleftrightarrow> wff p \<and> wff q"
locale trm_iff_wff = well_formed_formula + trm_iff +
  assumes wff_trmIff [simp]: "wff (p \<^bold>\<longleftrightarrow> q) \<longleftrightarrow> wff p \<and> wff q"
locale trm_prop_wff = trm_neg_wff + trm_and_wff + trm_or_wff + trm_imp_wff + trm_iff_wff

(* propositional logic with equality (equals and not-equals) *)
locale trm_eq_wff = well_formed_predicate + trm_eq +
  assumes wff_trmEq [simp]: "wff (a \<^bold>= b) \<longleftrightarrow> wft a \<and> wft b"
locale trm_ne_wff = well_formed_predicate + trm_ne +
  assumes wff_trmNe [simp]: "wff (a \<^bold>\<noteq> b) \<longleftrightarrow> wft a \<and> wft b"
locale trm_preq_wff = trm_prop_wff + trm_eq_wff + trm_ne_wff

(* predicate logic: equality and quantifiers *)
locale trm_all_wff = well_formed_formula + trm_all +
  assumes wff_trmAll [simp]: "wff (trmAll p) \<longleftrightarrow> wff p"
locale trm_ex_wff = well_formed_formula + trm_ex +
  assumes wff_trmEx [simp]: "wff (trmEx p) \<longleftrightarrow> wff p"
locale trm_pred_wff = trm_preq_wff + trm_all_wff + trm_ex_wff

(* grounded propositional and predicate logic types *)
locale trm_type_true_wff = well_formed_formula + trm_type_true +
  assumes wff_trmTypeTrue [simp]: "wff (a \<^bold>T) \<longleftrightarrow> wff a"
locale trm_type_false_wff = well_formed_formula + trm_type_false +
  assumes wff_trmTypeFalse [simp]: "wff (a \<^bold>F) \<longleftrightarrow> wff a"
locale trm_type_bool_wff = well_formed_formula + trm_type_bool +
  assumes wff_trmTypeBool [simp]: "wff (a \<^bold>B) \<longleftrightarrow> wff a"
locale trm_type_obj_wff = well_formed_predicate + trm_type_obj +
  assumes wff_trmTypeObj [simp]: "wff (a \<^bold>O) \<longleftrightarrow> wft a"

(* bottom represents an always-nonterminating computation or ungrounded formula *)
locale trm_bot_wft = well_formed_term + trm_bot + assumes "wft \<^bold>\<bottom>"
locale trm_bott_wft = well_formed_term + trm_bott + assumes "wft \<^bold>\<bottom>\<^sub>t"
locale trm_botf_wff = well_formed_formula + trm_botf + assumes "wff \<^bold>\<bottom>\<^sub>f"


section "Complementing formulas"

(* a system in which logical formulas can be complemented in some fashion,
   independently of how exactly that is done syntactically *)
locale complement =
  fixes complement :: "trm \<Rightarrow> trm"

(* normally we expect well-formed formulas to be closed under complement *)
locale complement_wff = well_formed_formula + complement +
  assumes complement_wff: "wff p \<Longrightarrow> wff (complement p)"

(* a system in which well-formed formulas may be complemented via logical negation *)
locale complement_neg = well_formed_formula + complement + trm_neg +
  assumes complement_neg: "wff p \<Longrightarrow> complement p \<equiv> \<^bold>\<not>p"

(* a system in which terms may be complemented by swapping equals with unequals *)
locale complement_eq = well_formed_formula + complement + trm_eq + trm_ne +
  assumes complement_eq: "wff (a \<^bold>= b) \<Longrightarrow> complement (a \<^bold>= b) = (a \<^bold>\<noteq> b)"
    and   complement_ne: "wff (a \<^bold>\<noteq> b) \<Longrightarrow> complement (a \<^bold>\<noteq> b) = (a \<^bold>= b)"


end
