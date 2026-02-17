section "Computable (constructive?) grounded arithmetic (CGA)"

theory CGA
  imports BGA
begin

text "Here we build a richer formulation of grounded arithmetic that includes
      conjunction/disjunction, quantification, and higher-order functions,
      but the domain of discourse is still only the natural numbers."


subsection "HOL datatypes representing syntactically-typed CGA terms and formulas"

(* this locale represents the BGA base on which we'll build CGA,
   simply adding assumptions that a few primitive-recursive functions are defined *)
locale cga_base = bga + 
  assumes rep_sub: "\<exists>c. pr2_rep (-) c"
    and   rep_mul: "\<exists>c. pr2_rep (*) c"  (* could avoid this assumption if we wanted to *)

locale cga = trm_dfns +
  assumes cga_base: "cga_base dfns"
begin

section "We define CGA's generic trm syntax by building it atop BGA"

(* XXX introduce cga locale here not above *)

(* we'll build on BGA as a base *)
interpretation b: bga dfns .

(* CGA will represent recursive functions in exactly as BGA does *)
abbreviation pr2_rep :: "n2f \<Rightarrow> tc2 \<Rightarrow> bool" where "pr2_rep \<equiv> b.pr2_rep"

(* XXX make this an extension locale in BGA.thy *)
definition trmSub :: "trm \<Rightarrow> trm \<Rightarrow> trm " (infixl "\<^bold>-" 165) where "(\<^bold>-) \<equiv> SOME c. pr2_rep (-) c"
definition trmMul :: "trm \<Rightarrow> trm \<Rightarrow> trm " (infixl "\<^bold>*" 165) where "(\<^bold>*) \<equiv> SOME c. pr2_rep (*) c"

lemma prf_rep_trmSub: "pr2_rep (-) trmSub"
  by (simp add: cga_base cga_base.rep_sub someI_ex trmSub_def)
lemma prf_rep_trmMul: "pr2_rep (*) trmMul"
  by (simp add: cga_base cga_base.rep_mul someI_ex trmMul_def)

(* the natural-number constructors are unmodified with respect to BGA and so just abbreviations *)
abbreviation trm0 :: trm ("\<^bold>0") where "\<^bold>0 \<equiv> b.trm0"
abbreviation trmSuc :: tc1 ("\<^bold>S _" [191] 190) where "\<^bold>S a \<equiv> b.trmSuc a"
abbreviation trmIfz :: tc3 ("_ \<^bold>\<zero>\<^bold>? _ \<^bold>: _" [101,100,100] 100) where "n \<^bold>\<zero>\<^bold>? a \<^bold>: b \<equiv> b.trmIfz n a b"

(* a convenient shorthand for the numeral 1 *)
(* XXX get from nat_cons *)
abbreviation trm1 :: trm ("\<^bold>1") where "\<^bold>1 \<equiv> \<^bold>S \<^bold>0"

(* CGA's predecessor clamps at zero, whereas BGA's native predecessor does not promise that *)
definition trmPred :: tc1 ("\<^bold>P _" [191] 190) where "\<^bold>P a \<equiv> a \<^bold>- \<^bold>1"

(* we encode CGA booleans as the natural numbers 0 and 1 in the underlying BGA *)
definition trmNeg :: tc1 ("\<^bold>\<not>_" [140] 140) where "\<^bold>\<not>a \<equiv> \<^bold>1 \<^bold>- a"
definition trmLe :: tc2 (infix "\<^bold>\<le>" 150) where "a \<^bold>\<le> b \<equiv> a \<^bold>- b \<^bold>\<zero>\<^bold>? \<^bold>1 \<^bold>: \<^bold>0"
definition trmEq :: tc2 (infix "\<^bold>=" 150) where "a \<^bold>= b \<equiv> (a \<^bold>\<le> b) \<^bold>* (b \<^bold>\<le> a)"
definition trmNe :: tc2 (infix "\<^bold>\<noteq>" 150) where "a \<^bold>\<noteq> b \<equiv> \<^bold>\<not>(a \<^bold>= b)"
definition trmIf :: tc3 ("_\<^bold>? _ \<^bold>: _" [101,100,100] 100) where "c\<^bold>? a \<^bold>: b \<equiv> c \<^bold>\<zero>\<^bold>? b \<^bold>: a"

(*
definition trmOr :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<or>" 130) where "a \<^bold>\<or> b \<equiv> ip.trmOr a b"
definition trmApp :: "nat \<Rightarrow> trm list \<Rightarrow> trm" where "trmApp d T \<equiv> trmOpr (oprApp d) 0 T"
*)


(* inference in CGA similarly builds on inferences in BGA *)
abbreviation entails :: "trm fset \<Rightarrow> trm \<Rightarrow> bool" (infix "\<turnstile>" 50) where "\<Gamma> \<turnstile> c \<equiv> b.entails \<Gamma> c"


(*
"pri_rep d f \<Longrightarrow> pr2fi f x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
*)
thm b.pri_rep_eqE

end (* locale cga *)


end (* theory *)