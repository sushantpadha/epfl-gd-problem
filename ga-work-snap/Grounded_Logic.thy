section "Grounded deduction as a target logic embedded within HOL"

theory Grounded_Logic
  imports Classical_Logic Function
begin


subsection "Propositional inference rules for grounded deduction"

text "This formulation focuses on completely defining each propositional operator,
      independently of all the others, as clearly and obviously as possible,
      each set of rules based solely on the underlying concepts of true and false.
      It therefore does not aim for minimalism and contains a lot of redundancy."

(* structural inference rules - same as in classical logic *)
locale gd_struct = ir_struct

(* rules for the boolean constants *)
locale gd_true = entails + trm_bool_true + trm_type_true +
  assumes ir_trueI: "\<Gamma> \<turnstile> \<^bold>\<T> \<^bold>T"                (* the true constant is a true value *)
locale gd_false = entails + trm_bool_false + trm_type_false +
  assumes ir_falseI: "\<Gamma> \<turnstile> \<^bold>\<F> \<^bold>F"                (* the false constant is a false value *)

(* basic true and false rules *)
locale gd_truth = entails + trm_type_true + trm_type_false +
  assumes ir_trueIE: "\<Gamma> \<turnstile> a \<^bold>T \<longleftrightarrow> \<Gamma> \<turnstile> a"               (* true introduction/elimination *)
    and   ir_falseE: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> c"   (* false elimination aka explosion *)
begin
lemma ir_trueI: "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T" unfolding ir_trueIE .
lemma ir_trueE: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a" unfolding ir_trueIE .
end

(* boolean type-predicate rules *)
locale gd_bool = entails + trm_type_true + trm_type_false + trm_type_bool +
  assumes ir_boolI1: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>B"              (* boolean introduction, true case *)
    and   ir_boolI2: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>B"              (* boolean introduction, false case *)
    and   ir_boolE: "\<Gamma> \<turnstile> a \<^bold>B \<Longrightarrow> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"  (* case analysis *)

(* grounded negation *)
locale gd_neg = entails + trm_type_true + trm_type_false + trm_neg +
  assumes ir_negIE1: "\<Gamma> \<turnstile> a \<^bold>T \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F"
    and   ir_negIE2: "\<Gamma> \<turnstile> a \<^bold>F \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T"
begin
lemma ir_negI1: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F" unfolding ir_negIE1 .
lemma ir_negE1: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T" unfolding ir_negIE1 .

lemma ir_negI2: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T" unfolding ir_negIE2 .
lemma ir_negE2: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>F" unfolding ir_negIE2 .

lemma ir_dnegI: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a \<^bold>T" by (intro ir_negI1 ir_negI2)
lemma ir_dnegE: "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T" by (auto dest: ir_negE1 ir_negE2)
end

(* grounded disjunction: the dual of conjunction *)
locale gd_disj = entails + trm_type_true + trm_type_false + trm_or +
  assumes ir_disjI1: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T"
    and   ir_disjI2: "\<Gamma> \<turnstile> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T"
    and   ir_disjE1: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T \<Longrightarrow> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
    and   ir_disjI3: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>F"
    and   ir_disjE2: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>F"
    and   ir_disjE3: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>F"

(* grounded conjunction: positive and negative cases *)
locale gd_conj = entails + trm_type_true + trm_type_false + trm_and +
  assumes ir_conjI1: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T"
    and   ir_conjE1: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T"
    and   ir_conjE2: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>T"
    and   ir_conjI2: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>F"
    and   ir_conjI3: "\<Gamma> \<turnstile> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>F"
    and   ir_conjE3: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>F \<Longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"

(* grounded material implication *)
locale gd_imp = entails + trm_type_true + trm_type_false + trm_imp +
  assumes ir_impI1: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T"                    (* true-case introduction *)
    and   ir_impI2: "\<Gamma> \<turnstile> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T"                    (* true-case introduction *)
    and   ir_impE1: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T \<Longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c" (* true-case elim *)
    and   ir_impI3: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>F"        (* false-case introduction *)
    and   ir_impE2: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T"                    (* false-case elimination *)
    and   ir_impE3: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>F"                    (* false-case elimination *)

(* grounded material biconditional *)
locale gd_iff = entails + trm_type_true + trm_type_false + trm_iff +
  assumes ir_iffI1: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T"
    and   ir_iffI2: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T"
    and   ir_iffE1: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T \<Longrightarrow> a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
    and   ir_iffI3: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>F"
    and   ir_iffI4: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>F"
    and   ir_iffE2: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>F \<Longrightarrow> a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> a \<^bold>F \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"


subsection "Derived propositional inference rules for grounded deduction"

text "We now derive a body of familiar propositional inference rules from those defined above,
      progressively building up from the structural rules alone, one operator at a time."


(* propositional boolean inferences building on the structural rules *)
locale gd_prop_truth = entails_wfp + gd_struct + gd_truth + trm_type_true_wff + trm_type_false_wff
begin

(* elimination of contradictory premises *)
lemma ir_falseE2: assumes w: "wff a" shows "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> b"
proof -
  have aF: "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (simp add: ir_hyp w)
  have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (simp add: ir_hyp w)
  then have aT: "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
  from aF and aT show "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_falseE)
qed

end


(* propositional inferences for the boolean type predicate *)
locale gd_prop_bool = gd_prop_truth + gd_bool
begin

(* target-logic elimination rules for true or false premises *)
lemma ir_trueE1: "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume aT: "\<Gamma> \<turnstile> a \<^bold>T" and aTc: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c"
  from aT have "\<Gamma> \<turnstile> a \<^bold>B" by (rule ir_boolI1)
  then show "\<Gamma> \<turnstile> c"
  proof (elim ir_boolE)
    from aTc show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c" .
  next
    have aF: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F"
      using aT entails_wff ir_hyp wff_trmTypeFalse wff_trmTypeTrue by blast
    from aT have aT': "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
    from aF and aT' show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_falseE)
  qed
qed

lemma ir_falseE1: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume aF: "\<Gamma> \<turnstile> a \<^bold>F" and aFc: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c"
  from aF have "\<Gamma> \<turnstile> a \<^bold>B" by (rule ir_boolI2)
  then show "\<Gamma> \<turnstile> c"
  proof (elim ir_boolE)
    from aFc show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" .
  next
    have aT: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
      using aF entails_wff ir_hyp wff_trmTypeFalse wff_trmTypeTrue by blast
    from aF have aF': "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_wk1)
    from aF' and aT show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_falseE)
  qed
qed

(* proof by contradiction *)
lemma ir_prf_contr: "\<Gamma> \<turnstile> a \<^bold>B \<Longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T"
proof -
  assume b: "\<Gamma> \<turnstile> a \<^bold>B" and h: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
  from b show "\<Gamma> \<turnstile> a \<^bold>T"
  proof (elim ir_boolE)
    show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" using entails_wff ir_hyp local.h by blast
    show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule h)
  qed
qed

(* refutation by contradiction *)
lemma ir_ref_contr: "\<Gamma> \<turnstile> a \<^bold>B \<Longrightarrow> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>F"
proof -
  assume b: "\<Gamma> \<turnstile> a \<^bold>B" and h: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F"
  from b show "\<Gamma> \<turnstile> a \<^bold>F"
  proof (elim ir_boolE)
    show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule h)
    show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" using entails_wff ir_hyp local.h by auto
  qed
qed

end


(* propositional negation inferences building on more-basic truth and structural rules *)
locale gd_prop_neg_truth = gd_prop_truth + gd_neg + trm_neg_wff
begin

(* the false predicate is equivalent to negation *)
lemma ir_false_eqvI: "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>F" 
proof -
  assume "\<Gamma> \<turnstile> \<^bold>\<not>a"
  then have "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T" by (rule ir_trueI)
  then show "\<Gamma> \<turnstile> a \<^bold>F" by (rule ir_negE2)
qed
lemma ir_false_eqvD: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a"
proof -
  assume "\<Gamma> \<turnstile> a \<^bold>F"
  then have "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T" by (rule ir_negI2)
  then show "\<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_trueE)
qed
lemma ir_false_eqvE: "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> (\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto dest: ir_false_eqvD)

(* elimination of contradictory premises *)
lemma ir_negE: assumes w: "wff a" shows "\<^bold>\<not>a \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c"
proof -
  have "\<^bold>\<not>a \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T"
    using entails_wff ir_hyp ir_negI1 w wff_trmTypeFalse wff_trmTypeTrue by blast
  then have aF: "\<^bold>\<not>a \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_negE2)
  have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
    using aF entails_wff ir_hyp wff_trmTypeFalse wff_trmTypeTrue by blast
  then have aT: "\<^bold>\<not>a \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
  from aF and aT show "\<^bold>\<not>a \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_falseE)
qed

end


(* boolean typing rules for negation rules *)
locale gd_prop_neg_type = gd_prop_bool + gd_neg (*+ trm_type_bool_wff + trm_neg_wff*)
begin

lemma ir_negTI: assumes w: "wff a" shows "\<Gamma> \<turnstile> a \<^bold>B \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>B"
proof (elim ir_boolE)
  have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (simp add: ir_hyp w)
  then have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F" by (rule ir_negI1)
  then show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>B" by (rule ir_boolI2)
next
  have "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (simp add: ir_hyp w)
  then have "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T" by (rule ir_negI2)
  then show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>B" by (rule ir_boolI1)
qed

lemma ir_negTD: assumes w: "wff a" shows "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>B \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>B"
proof (elim ir_boolE)
  have "\<^bold>\<not>a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T" using entails_wff ir_falseE2 ir_hyp w by blast
  then have "\<^bold>\<not>a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_negE2)
  then show "\<^bold>\<not>a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>B" by (rule ir_boolI2)
next
  have "\<^bold>\<not>a \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F" using entails_wff ir_falseE2 ir_hyp w by blast
  then have "\<^bold>\<not>a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_negE1)
  then show "\<^bold>\<not>a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>B" by (rule ir_boolI1)
qed

lemma ir_negTID: assumes w: "wff a" shows "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>B \<longleftrightarrow> \<Gamma> \<turnstile> a \<^bold>B"
  using ir_negTD ir_negTI w by blast

end


(* propositional disjunction deductions building upon more-basic rules *)
locale gd_prop_disj = gd_prop_neg_type + gd_disj + trm_or_wff
begin

(* target-logic elimination rule that combines conjE1 and conjE2 *)
lemma ir_disjE23: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>F \<Longrightarrow> a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>F" and aFbFc: "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c"

  from ab have "\<Gamma> \<turnstile> a \<^bold>F" by (rule ir_disjE2)
  then have bF_aF: "b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_wk1)
  from bF_aF and aFbFc have bFc: "b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_falseE1)

  from ab have bF: "\<Gamma> \<turnstile> b \<^bold>F" by (rule ir_disjE3)
  from bF and bFc show "\<Gamma> \<turnstile> c" by (rule ir_falseE1)
qed

(* the boolean type predicate is equivalent to disjunction and negation *)
lemma ir_bool_eqvI: assumes or: "\<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not>a \<^bold>T" shows "\<Gamma> \<turnstile> a \<^bold>B"
proof -
  from or show "\<Gamma> \<turnstile> a \<^bold>B"
  proof (rule ir_disjE1)
    have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
      using or entails_wff ir_falseE2 ir_hyp wff_trmTypeTrue by blast
    then show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>B" by (rule ir_boolI1)
  next
    have "\<^bold>\<not> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not> a \<^bold>T"
      using entails_wff ir_falseE2 ir_hyp or wff_trmTypeTrue by blast
    then have "\<^bold>\<not> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_negE2)
    then show "\<^bold>\<not> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>B" by (rule ir_boolI2)
  qed
qed

lemma ir_bool_eqvD: assumes "\<Gamma> \<turnstile> a \<^bold>B" shows "\<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not>a \<^bold>T"
proof -
  have aT: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
    by (meson assms entails_wff ir_falseE2 ir_hyp ir_trueI wff_trmTypeTrue)
  then have t: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not> a \<^bold>T" by (rule ir_disjI1)

  have "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F"
    using aT entails_wff ir_hyp wff_trmTypeFalse wff_trmTypeTrue by blast
  then have "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not> a \<^bold>T" by (rule ir_negI2)
  then have f: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not> a \<^bold>T" by (rule ir_disjI2)

  from t and f show "\<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not> a \<^bold>T" using assms ir_boolE by blast
qed

lemma ir_bool_eqvE: "\<Gamma> \<turnstile> a \<^bold>B \<Longrightarrow> (\<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not>a \<^bold>T \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto dest: ir_bool_eqvD)

lemma ir_bool_eqv: "\<Gamma> \<turnstile> a \<^bold>B \<longleftrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not>a \<^bold>T"
  by (intro iffI, auto simp: ir_bool_eqvI ir_bool_eqvD)

(* symmetry of disjunction *)
lemma ir_disj_sym: assumes or: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T" shows "\<Gamma> \<turnstile> b \<^bold>\<or> a \<^bold>T"
proof -
  have wa: "wff a" using entails_wff ir_falseE2 or by blast
  have wb: "wff b" using entails_wff ir_falseE2 or by blast
  from or show ?thesis
  proof (elim ir_disjE1)
    have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (simp add: ir_hyp wa)
    then show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<or> a \<^bold>T" by (rule ir_disjI2)
  next
    have "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T"  by (simp add: ir_hyp wb)
    then show "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<or> a \<^bold>T" by (rule ir_disjI1)
  qed
qed

(* disjunctive syllogism *)
lemma ir_disj_syl: assumes or: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T" and f: "\<Gamma> \<turnstile> a \<^bold>F" shows "\<Gamma> \<turnstile> b \<^bold>T"
proof -
  from or show ?thesis
  proof (elim ir_disjE1)
    from f have f: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_wk1)
    have t: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
      using entails_wff f ir_hyp wff_trmTypeFalse wff_trmTypeTrue by blast
    from f and t show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (rule ir_falseE)
  next
    have wb: "wff b" using entails_wff ir_falseE2 or by blast
    show "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (simp add: ir_hyp wb)
  qed
qed

(* analog to implication introduction that shifts a false premise into the conclusion *)
lemma ir_disjFI: assumes a: "\<Gamma> \<turnstile> a \<^bold>B" and b: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" shows "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T"
proof -
  from a show ?thesis
  proof (elim ir_boolE)
    from b show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T" by (rule ir_disjI2)
  next
    have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
      using b entails_wff ir_falseE2 ir_hyp wff_trmTypeTrue by blast
    then show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T" by (rule ir_disjI1)
  qed
qed

end

(* propositional conjunction deductions building on more-basic operators *)
locale gd_prop_conj = gd_prop_disj + gd_conj
begin

(* target-logic elimination rule that combines conjE1 and conjE2 *)
lemma ir_conjE12: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T \<Longrightarrow> a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T" and aTbTc: "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c"

  from ab have "\<Gamma> \<turnstile> a \<^bold>T" by (rule ir_conjE1)
  then have bT_aT: "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
  from bT_aT and aTbTc have bTc: "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_trueE1)

  from ab have bT: "\<Gamma> \<turnstile> b \<^bold>T" by (rule ir_conjE2)
  from bT and bTc show "\<Gamma> \<turnstile> c" by (rule ir_trueE1)
qed

(* de Morgan's laws *)
lemma ir_conj_eqvI: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T"
proof -
  assume or: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b \<^bold>F"
  from or have na: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F" by (rule ir_disjE2)
  from or have nb: "\<Gamma> \<turnstile> \<^bold>\<not>b \<^bold>F" by (rule ir_disjE3)
  from na have at: "\<Gamma> \<turnstile> a \<^bold>T" by (rule ir_negE1)
  from nb have bt: "\<Gamma> \<turnstile> b \<^bold>T" by (rule ir_negE1)
  from at and bt show "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T" by (rule ir_conjI1)
qed

lemma ir_conj_eqvD: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b \<^bold>F"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T"
  from ab have "\<Gamma> \<turnstile> a \<^bold>T" by (elim ir_conjE1)
  then have na: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F" by (rule ir_negI1)
  from ab have "\<Gamma> \<turnstile> b \<^bold>T" by (elim ir_conjE2)
  then have nb: "\<Gamma> \<turnstile> \<^bold>\<not>b \<^bold>F" by (rule ir_negI1)
  from na and nb show "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b \<^bold>F" by (intro ir_disjI3)
qed

lemma ir_conj_eqv: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<^bold>T \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b \<^bold>F"
  by (auto dest: ir_conj_eqvI ir_conj_eqvD)

lemma ir_disj_eqvI: assumes ab: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b \<^bold>F" shows "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T"
proof -
  from ab show ?thesis
  proof (elim ir_conjE3)
    have "\<^bold>\<not>a \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F"
      using assms entails_wff ir_falseE2 ir_hyp by blast
    then have "\<^bold>\<not>a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_negE1)
    then show "\<^bold>\<not>a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T" by (rule ir_disjI1)
  next
    have "\<^bold>\<not>b \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b \<^bold>F"
      using assms entails_wff ir_falseE2 ir_hyp wff_trmTypeFalse by blast
    then have "\<^bold>\<not>b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (rule ir_negE1)
    then show "\<^bold>\<not>b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T" by (rule ir_disjI2)
  qed
qed

lemma ir_disj_eqvD: assumes ab: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T" shows "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b \<^bold>F"
proof -
  from ab show ?thesis
  proof (elim ir_disjE1)
    have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T"
      using assms entails_wff ir_falseE2 ir_hyp by blast
    then have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>F" by (rule ir_negI1)
    then show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b \<^bold>F" by (rule ir_conjI2)
  next
    have "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T"
      using assms entails_wff ir_falseE2 ir_hyp wff_trmTypeTrue by blast
    then have "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b \<^bold>F" by (rule ir_negI1)
    then show "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b \<^bold>F" by (rule ir_conjI3)
  qed
qed

lemma ir_disj_eqv: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<^bold>T \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b \<^bold>F"
  by (auto dest: ir_disj_eqvI ir_disj_eqvD)

end


(* propositional implication building on more-basic operators *)
locale gd_prop_imp = gd_prop_conj + gd_imp
begin

(* the grounded version of classical implication introduction *)
lemma ir_impI: assumes a: "\<Gamma> \<turnstile> a \<^bold>B" and b: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" shows "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T"
proof -
  from a show ?thesis
  proof (elim ir_boolE)
    from b show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI2)
  next
    have "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F"
      by (meson a entails_wff ir_bool_eqvE ir_falseE2 ir_hyp ir_negIE1 wff_trmTypeFalse)
    then show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI1)
  qed
qed

(* classical implication elimination or modus ponens works unmodified *)
lemma ir_impE: assumes ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" and a: "\<Gamma> \<turnstile> a \<^bold>T" shows "\<Gamma> \<turnstile> b \<^bold>T"
proof -
  from ab show ?thesis
  proof (elim ir_impE1)
    from a have aT: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
    have aF: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F"
      using a entails_wff ir_hyp wff_trmTypeFalse wff_trmTypeTrue by blast
    from aF and aT show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (rule ir_falseE)
  next
    show "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T"
      using ab entails_wff ir_falseE2 ir_hyp wff_trmTypeTrue by blast
  qed
qed

(* false-case impE2 and impE3 rules combined into a target-logic elimination rule *)
lemma ir_impE23: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>F \<Longrightarrow> a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume abF: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>F" and aTbFc: "a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c"

  from abF have aT: "\<Gamma> \<turnstile> a \<^bold>T" by (rule ir_impE2)
  then have bF_aT: "b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
  from bF_aT and aTbFc have bFc: "b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_trueE1)

  from abF have bF: "\<Gamma> \<turnstile> b \<^bold>F" by (rule ir_impE3)
  from bF and bFc show "\<Gamma> \<turnstile> c" by (rule ir_falseE1)
qed

(* equivalence of "a implies b" and "not a or b" - a common definition of implication *)
lemma ir_imp_eqvI: assumes ab: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b \<^bold>T" shows "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T"
proof -
  from ab show ?thesis
  proof (elim ir_disjE1)
    have "\<^bold>\<not>a \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T"
      by (metis assms entails_wff ir_hyp wff_trmOr wff_trmTypeTrue)
    then have "\<^bold>\<not>a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_negE2)
    then show "\<^bold>\<not>a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI1)
  next
    have "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T"
      using assms entails_wff ir_falseE2 ir_hyp by blast
    then show "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI2)
  qed
qed

lemma ir_imp_eqvD: assumes ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" shows "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b \<^bold>T"
proof -
  from ab show ?thesis
  proof (elim ir_impE1)
    have "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F"
      using assms entails_wff ir_falseE2 ir_hyp wff_trmTypeTrue by blast
    then have "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>T" by (rule ir_negI2)
    then show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b \<^bold>T" by (rule ir_disjI1)
  next
    have "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T"
      using assms entails_wff ir_falseE2 ir_hyp wff_trmTypeTrue by blast
    then show "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b \<^bold>T" by (rule ir_disjI2)
  qed
qed

lemma ir_imp_eqv: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b \<^bold>T"
  by (auto dest: ir_imp_eqvI ir_imp_eqvD)

(* XXX contrapositive *)

end


(* propositional biconditional building on more-basic operators *)
locale gd_prop_iff = gd_prop_imp + gd_iff
begin

(* equivalence of "a iff b" with the two bidirectional implications it represents *)
lemma ir_iff_eqvI: "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T"
proof -
  assume conj: "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T"
  have wa: "wff a" using conj entails_wff ir_falseE2 by blast
  have wb: "wff b" using conj entails_wff ir_falseE2 by blast
  from conj have ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_conjE1)
  from conj have ba: "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_conjE2)
  from ba show "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T"
  proof (elim ir_impE1)
    have aT: "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (simp add: ir_hyp wa)
    from ab have "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_wk1)
    then show "a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T"
    proof (elim ir_impE1)
      have "b \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (simp add: ir_hyp wb)
      then have bT: "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (simp add: finsert_commute)
      from aT have "b \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
      then have aT': "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (simp add: finsert_commute)
      from aT' and bT have "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T" by (rule ir_iffI1)
      then show "b \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T" by (simp add: finsert_commute)
    next
      have aF: "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (simp add: ir_falseE2 wa)
      from aT have aT': "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
      from aF and aT' show "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T" by (rule ir_falseE)
    qed
  next
    have bF: "b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>F" by (simp add: ir_hyp wb)
    from ab have "b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_wk1)
    then show "b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T"
    proof (elim ir_impE1)
      have aF: "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (simp add: ir_hyp wa)
      from bF have bF': "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>F" by (rule ir_wk1)
      from aF and bF' show "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T" by (rule ir_iffI2)
    next
      have bT: "b \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (simp add: ir_hyp wb)
      from bF have bF': "b \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>F" by (rule ir_wk1)
      from bF' and bT show "b \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T" by (rule ir_falseE)
    qed
  qed
qed

lemma ir_iff_eqvD: assumes ab: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T" shows "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T"
proof -
  have wa: "wff a" using assms entails_wff ir_falseE2 wff_trmTypeTrue by blast
  have wb: "wff b" using assms entails_wff ir_falseE2 wff_trmTypeTrue by blast
  from ab show ?thesis
  proof (elim ir_iffE1)
    have "b \<^bold>T \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (simp add: ir_hyp wb)
    then have "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (simp add: finsert_commute)
    then have ab: "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI2)
    have "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (simp add: ir_hyp wa)
    then have ba: "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_impI2)
    from ab and ba show "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T" by (rule ir_conjI1)
  next
    have "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (simp add: ir_hyp wa)
    then have ab: "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI1)
    have "b \<^bold>F \<triangleright> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>F" by (simp add: ir_hyp wb)
    then have "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>F" by (simp add: finsert_commute)
    then have ba: "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_impI1)
    from ab and ba show "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T" by (rule ir_conjI1)
  qed
qed

lemma ir_iff_eqv: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<^bold>T \<longleftrightarrow> \<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T"
  by (auto dest: ir_iff_eqvI ir_iff_eqvD)

end

(* all the grounded propositional logic inferences wrapped up *)
locale gd_prop = gd_prop_iff



subsection "Minimalistic grounded propositional logic built from negation and disjunction"

(* We now define a more minimalistic formulation of grounded propositional logic,
   on which we will build the full rich formulation above with all the rules.
   These rules are fewer in number and avoid depending on the true and false type predicates,
   but are arguably a bit less natural and obvious than the formulation via type predicates.
   The assumed rules below are prefixed 'mr_' to disambiguate them
   from all the derived inference rules above we'll be importing via interpretation. *)
locale gd_neg_minimal = entails_neg +
  assumes mr_negE:    "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> c"
    and   mr_dnegI:   "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a"
    and   mr_dnegE:   "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a"

locale gd_or_minimal = entails + trm_neg + trm_or +
  assumes mr_disjI1:  "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b"
    and   mr_disjI2:  "\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b"
    and   mr_disjE1:  "\<Gamma> \<turnstile> a \<^bold>\<or> b \<Longrightarrow> a \<triangleright> \<Gamma>  \<turnstile> c \<Longrightarrow> b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
    and   mr_disjI3:  "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)"
    and   mr_disjE2:  "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a"
    and   mr_disjE3:  "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b"

locale bga_prop_minimal = well_formed_predterm + entails_wff + gd_struct + gd_neg_minimal +
                          trm_neg_wff
begin

definition trmTypeTrue :: "trm \<Rightarrow> trm" ("_ \<^bold>T" [101] 100) where "a \<^bold>T \<equiv> a"
definition trmTypeFalse :: "trm \<Rightarrow> trm" ("_ \<^bold>F" [101] 100) where "a \<^bold>F \<equiv> \<^bold>\<not>a"

(* truth predicate rules *)
sublocale gd_prop_truth wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse
proof (unfold_locales)
  fix \<Gamma> a
  show "(\<Gamma> \<turnstile> a \<^bold>T) = (\<Gamma> \<turnstile> a)"
    by (simp add: trmTypeTrue_def)
next
  fix \<Gamma> a c
  show "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> c"
    unfolding trmTypeFalse_def trmTypeTrue_def
    by (rule mr_negE)
next
  fix a
  show "wff (a \<^bold>T) = wff a"
    by (simp add: trmTypeTrue_def wff_iff_wfp)
next
  fix a
  show "wff (a \<^bold>F) = wff a"
    using trmTypeFalse_def wff_iff_wfp wff_trmNeg by auto
qed

(* negation truth rules *)
sublocale gd_prop_neg_truth wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmNeg
proof (unfold_locales)
  fix \<Gamma> a
  show "(\<Gamma> \<turnstile> a \<^bold>F) = (\<Gamma> \<turnstile> \<^bold>\<not> a \<^bold>T)"
    unfolding trmTypeTrue_def trmTypeFalse_def
    by (rule iffI)
next
  fix \<Gamma> a
  show "(\<Gamma> \<turnstile> a \<^bold>T) = (\<Gamma> \<turnstile> \<^bold>\<not> a \<^bold>F)"
    unfolding trmTypeTrue_def trmTypeFalse_def
  proof (rule iffI)
    show "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> a"
      by (rule mr_dnegI)
    show "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> a \<Longrightarrow> \<Gamma> \<turnstile> a"
      by (rule mr_dnegE)
  qed
qed

end

locale gd_prop_minimal = bga_prop_minimal + gd_or_minimal
begin

definition trmTypeBool :: "trm \<Rightarrow> trm" ("_ \<^bold>B" [101] 100) where "a \<^bold>B \<equiv> a \<^bold>\<or> \<^bold>\<not>a"

(* define the other logical operators based on negation and disjunction *)
sublocale trm_and_def trmNeg "(\<^bold>\<or>)" .
sublocale trm_imp_def trmNeg trmOr .
sublocale trm_iff_def trmAnd trmImp .

(* retrieve lost syntax *)
abbreviation trmIff' :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<longleftrightarrow>" 125) where "a \<^bold>\<longleftrightarrow> b \<equiv> trmIff a b"

(* boolean type predicate rules *)
sublocale gd_prop_bool wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool
proof (unfold_locales)
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> a \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>B"
    unfolding trmTypeTrue_def trmTypeBool_def
    by (rule mr_disjI1)
next
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> a \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>B"
    unfolding trmTypeFalse_def trmTypeBool_def
    by (rule mr_disjI2)
next
  fix \<Gamma> a c
  show "\<Gamma> \<turnstile> a \<^bold>B \<Longrightarrow> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
    unfolding trmTypeTrue_def trmTypeFalse_def trmTypeBool_def
    by (rule mr_disjE1)
qed

(* negation boolean typing rules *)
sublocale gd_prop_neg_type wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool trmNeg
  by (unfold_locales)

(* disjunction rules *)
sublocale gd_prop_disj wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool trmNeg "(\<^bold>\<or>)"
proof (unfold_locales, unfold trmTypeFalse_def trmTypeTrue_def)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b" by (rule mr_disjI1)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b" by (rule mr_disjI2)
next
  fix \<Gamma> a b c
  show "\<Gamma> \<turnstile> a \<^bold>\<or> b \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c" by (rule mr_disjE1)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not> a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not> (a \<^bold>\<or> b)" by (rule mr_disjI3)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not> (a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not> a" by (rule mr_disjE2)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not> (a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not> b" by (rule mr_disjE3)
next
  fix p q
  show "wff (p \<^bold>\<or> q) = (wff p \<and> wff q)"
    by (metis entails_wff ir_falseE2 trmTypeTrue_def)
qed

(* conjunction rules *)
sublocale gd_prop_conj wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)"
proof (unfold_locales, unfold trmTypeFalse_def trmTypeTrue_def trmAnd_def)
  fix \<Gamma> a b
  assume a: "\<Gamma> \<turnstile> a" and b: "\<Gamma> \<turnstile> b"
  from a have a': "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not>a" by (rule mr_dnegI)
  from b have b': "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not>b" by (rule mr_dnegI)
  from a' and b' show "\<Gamma> \<turnstile> \<^bold>\<not> (\<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b)" by (rule mr_disjI3)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> \<^bold>\<not> (\<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b)"
  then have "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> a" by (rule mr_disjE2)
  then show "\<Gamma> \<turnstile> a" by (rule mr_dnegE)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> \<^bold>\<not> (\<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b)"
  then have "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> b" by (rule mr_disjE3)
  then show "\<Gamma> \<turnstile> b" by (rule mr_dnegE)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> \<^bold>\<not> a"
  then have "\<Gamma> \<turnstile> \<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b" by (rule mr_disjI1)
  then show "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> (\<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b)" by (rule mr_dnegI)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> \<^bold>\<not> b"
  then have "\<Gamma> \<turnstile> \<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b" by (rule mr_disjI2)
  then show "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> (\<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b)" by (rule mr_dnegI)
next
  fix \<Gamma> a b c
  assume "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> (\<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b)"
  then have "\<Gamma> \<turnstile> \<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b" by (rule mr_dnegE)
  then show "\<Gamma> \<turnstile> \<^bold>\<not> \<^bold>\<not> (\<^bold>\<not> a \<^bold>\<or> \<^bold>\<not> b) \<Longrightarrow> \<^bold>\<not> a \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<^bold>\<not> b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c" by (rule mr_disjE1)
qed

(* implication rules *)
sublocale gd_prop_imp
  wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)"
proof (unfold_locales, unfold trmTypeTrue_def trmTypeFalse_def trmTypeBool_def trmImp_def)
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> \<^bold>\<not>a"
  then show "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule mr_disjI1)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> b"
  then show "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule mr_disjI2)
next
  fix \<Gamma> a b c
  assume "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" and "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> c" and "b \<triangleright> \<Gamma> \<turnstile> c"
  then show "\<Gamma> \<turnstile> c" by (rule mr_disjE1)
next
  fix \<Gamma> a b
  assume a: "\<Gamma> \<turnstile> a" and b: "\<Gamma> \<turnstile> \<^bold>\<not>b"
  from a have a': "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule mr_dnegI)
  from a' and b show "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> b)" by (rule mr_disjI3)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> b)"
  then have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule mr_disjE2)
  then show "\<Gamma> \<turnstile> a" by (rule mr_dnegE)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> b)"
  then show "\<Gamma> \<turnstile> \<^bold>\<not>b" by (rule mr_disjE3)
qed

(* biconditional rules *)
sublocale gd_prop_iff
  wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)" "(\<^bold>\<longleftrightarrow>)"
proof (unfold_locales, unfold trmIff_def)
  fix \<Gamma> a b
  assume aT: "\<Gamma> \<turnstile> a \<^bold>T" and bT: "\<Gamma> \<turnstile> b \<^bold>T"
  from bT have ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI2)
  from aT have ba: "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_impI2)
  from ab and ba show "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T" by (rule ir_conjI1)
next
  fix \<Gamma> a b
  assume aF: "\<Gamma> \<turnstile> a \<^bold>F" and bF: "\<Gamma> \<turnstile> b \<^bold>F"
  from aF have ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_impI1)
  from bF have ba: "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_impI1)
  from ab and ba show "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T" by (rule ir_conjI1)
next
  fix \<Gamma> a b c
  assume abbaT: "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>T" and
         aTbTc: "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c" and aFbFc: "a \<^bold>F \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c"
  from abbaT have abT: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>T" by (rule ir_conjE1)
  from abbaT have baT: "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_conjE2)
  from abT show "\<Gamma> \<turnstile> c"
  proof (elim ir_impE1)
    from baT have bT_baT: "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_wk1)
    then show "b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c"
    proof (elim ir_impE1)
      show "a \<^bold>T \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c" by (rule aTbTc)
    next
      show "b \<^bold>F \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c"
        using abT entails_wff ir_falseE2 wff_iff_wfp by blast
    qed
  next
    from baT have aF_baT: "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>T" by (rule ir_wk1)
    then show "a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c"
    proof (elim ir_impE1)
      from aFbFc show "b \<^bold>F \<triangleright> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (simp add: finsert_commute)
    next
      have "a \<^bold>F \<triangleright> a \<^bold>T \<triangleright> \<Gamma> \<turnstile> c"
        using aTbTc entails_wff ir_falseE2 wff_iff_wfp by blast
      then show "a \<^bold>T \<triangleright> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c"
        by (simp add: finsert_commute)
    qed
  qed
next
  fix \<Gamma> a b
  assume aT: "\<Gamma> \<turnstile> a \<^bold>T" and bF: "\<Gamma> \<turnstile> b \<^bold>F"
  from aT and bF have "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>F" by (rule ir_impI3)
  then show "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>F" by (rule ir_conjI2)
next
  fix \<Gamma> a b
  assume aF: "\<Gamma> \<turnstile> a \<^bold>F" and bT: "\<Gamma> \<turnstile> b \<^bold>T"
  from bT and aF have "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>F" by (rule ir_impI3)
  then show "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>F" by (rule ir_conjI3)
next
  fix \<Gamma> a b c
  assume aTbFc: "a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" and aFbTc: "a \<^bold>F \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c"
  show "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a) \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> c"
  proof (elim ir_conjE3)
    have abF: "a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<^bold>F"
      using aFbTc entails_wff ir_hyp ir_negE wff_iff_wfp by blast
    from abF have aT: "a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_impE2)
    then have aT': "b \<^bold>F \<triangleright> a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>T" by (rule ir_wk1)
    from abF have bF: "a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>F" by (rule ir_impE3)

    have eq: "a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> = a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma>" by (auto)
    from aTbFc have "a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_wk1)
    then have aTbFc': "a \<^bold>T \<triangleright> b \<^bold>F \<triangleright> a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (simp add: eq)
    from aT' and aTbFc' have bFc: "b \<^bold>F \<triangleright> a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_trueE1)
    from bF and bFc show c: "a \<^bold>\<longrightarrow> b \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_falseE1)
  next
    have baF: "b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a \<^bold>F"
      using aFbTc entails_wff ir_falseE2 ir_hyp wff_iff_wfp by blast
    from baF have bT: "b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> b \<^bold>T" by (rule ir_impE2)
    from baF have aF: "b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_impE3)
    then have aF': "b \<^bold>T \<triangleright> b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> a \<^bold>F" by (rule ir_wk1)

    have eq: "b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> a \<^bold>F \<triangleright> b \<^bold>T \<triangleright> \<Gamma> = a \<^bold>F \<triangleright> b \<^bold>T \<triangleright> b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma>" by (auto)
    from aFbTc have "b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> a \<^bold>F \<triangleright> b \<^bold>T \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_wk1)
    then have aFbTc': "a \<^bold>F \<triangleright> b \<^bold>T \<triangleright> b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (simp add: eq)
    from aF' and aFbTc' have bTc: "b \<^bold>T \<triangleright> b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_falseE1)
    from bT and bTc show c: "b \<^bold>\<longrightarrow> a \<^bold>F \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_trueE1)
  qed
qed

(* and this completes grounded propositional logic *)
sublocale gd_prop
  wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)" "(\<^bold>\<longleftrightarrow>)"
  by (unfold_locales)

end (* locale gd_prop_minimal *)


subsection "Grounded propositional logic with equality"

text "Again we first define the typical inference rules for equality and inequality
      purely piecemeal independently of any other operators."

(* this locale embodies the baseline assumption that at least one object exists *)
locale gd_obj_exists = entails + trm_type_obj +
  assumes obj_exists: "\<exists>a. \<emptyset> \<turnstile> a \<^bold>O"

(* grounded equality is reflexive only conditionally *)
locale gd_eq_refl = entails + trm_eq + trm_type_obj +
  assumes ir_eq_refl:   "\<Gamma> \<turnstile> a \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= a"

(* grounded equality is symmetric and transitive using the classical rules *)
locale gd_eq_sym = cl_eq_sym
locale gd_eq_trans = cl_eq_trans

(* substitution of equals for equals, exactly as in classical logic *)
locale gd_eq_subs = cl_eq_subs
locale gd_eq_subs_wff = cl_eq_subs_wff

locale gd_eq_rules = gd_eq_refl + gd_eq_sym + gd_eq_trans + gd_eq_subs

(* inference rules for not-equals *)
locale gd_neI = cl_neI
locale gd_neE = cl_neE
locale gd_ne_sym = cl_ne_sym

locale gd_ne_def = cl_ne_def

locale gd_ne_rules = gd_neI + gd_neE + gd_ne_sym

locale gd_preq = gd_prop + gd_eq_rules + gd_ne_rules + gd_obj_exists


(* derive a more complete set of equality rules from a minimal subset *)
locale gd_eq_minimal = well_formed_predicate + gd_eq_subs_wff + gd_eq_sym
begin

(* symmetrically reversed version of substitutional equality rule *)
(* XXX these work for classical logic too and could come from a cl_eq_minimal *)
lemma ir_eq_subsym: "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>b]c \<Longrightarrow> wff c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>a]c"
  using ir_eq_subs ir_eq_sym by blast

(* a metalogical rule to simplify the use of substitution of equals for equals *)
lemma ir_eq_subsE:
  assumes eq: "\<Gamma> \<turnstile> x \<^bold>= y" and cx: "\<Gamma> \<turnstile> c x" and wc: "wfp1 c" and dist: "sub1_dist1 c"
  shows "\<Gamma> \<turnstile> c y"
proof -
  have wcv: "wff (c (\<^bold>v0))"
    using assms(3) wfp1_def by auto
  from eq have "\<Gamma> \<turnstile> [0\<Zpinj>x]c (\<^bold>v0) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>y]c (\<^bold>v0)"
    using ir_eq_subs wcv by blast
  then have "\<Gamma> \<turnstile> c ([0\<Zpinj>x]\<^bold>v0) \<Longrightarrow> \<Gamma> \<turnstile> c ([0\<Zpinj>y]\<^bold>v0)" by (simp add: dist sub1_dist1E)
  then show "\<Gamma> \<turnstile> c y" by (simp add: cx)
qed

lemma ir_eq_subsymE:
  assumes eq: "\<Gamma> \<turnstile> x \<^bold>= y" and cy: "\<Gamma> \<turnstile> c y" and wc: "wfp1 c" and dist: "sub1_dist1 c"
  shows "\<Gamma> \<turnstile> c x"
  using cy dist eq ir_eq_subsE ir_eq_sym wc by blast

lemma ir_eq_subs_iffE: "\<Gamma> \<turnstile> x \<^bold>= y \<Longrightarrow> wfp1 c \<Longrightarrow> sub1_dist1 c \<Longrightarrow> \<Gamma> \<turnstile> c x \<longleftrightarrow> \<Gamma> \<turnstile> c y"
  using ir_eq_subsE ir_eq_sym by blast

(* anything that is equal to anything is equal to itself *)
lemma ir_eq_any_refl1: assumes eq: "\<Gamma> \<turnstile> a \<^bold>= b" shows "\<Gamma> \<turnstile> a \<^bold>= a"
proof -
  from eq have eqs: "\<Gamma> \<turnstile> b \<^bold>= a" using ir_eq_sym by blast
  obtain i where fa: "fresh i a" using fresh_trm_ex by blast
  from eq have "\<Gamma> \<turnstile> [i\<Zpinj>b](\<^bold>vi \<^bold>= a) \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>a](\<^bold>vi \<^bold>= a)"
    by (meson entails_wff eqs ir_eq_subs wff_trmEq wft_var)
  then have "\<Gamma> \<turnstile> b \<^bold>= a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= a" by (simp add: fa sub1_trm_fresh_eq)
  then show "\<Gamma> \<turnstile> a \<^bold>= a" by (simp add: eqs)
qed
lemma ir_eq_any_refl2: assumes eq: "\<Gamma> \<turnstile> a \<^bold>= b" shows "\<Gamma> \<turnstile> b \<^bold>= b"
  using eq ir_eq_any_refl1 ir_eq_sym by blast

(* equality is transitive *)
lemma ir_eq_trans: assumes ab: "\<Gamma> \<turnstile> a \<^bold>= b" and bc: "\<Gamma> \<turnstile> b \<^bold>= c"  shows "\<Gamma> \<turnstile> a \<^bold>= c"
proof -
  obtain i where fa: "fresh i a" and fb: "fresh i b" and fc: "fresh i c"
    using fresh_trm_ex3 by blast
  from bc have "\<Gamma> \<turnstile> [i\<Zpinj>b](a \<^bold>= \<^bold>vi) \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>c](a \<^bold>= \<^bold>vi)"
    by (meson ab entails_wff ir_eq_subs wff_trmEq wft_var)
  then show "\<Gamma> \<turnstile> a \<^bold>= c"
    by (simp add: ab fa sub1_trm_fresh_eq)
qed

end

locale gd_ne_minimal = gd_eq_minimal + trm_ne_istc + trm_ne_wff + gd_ne_sym
begin

(* common cases of equality substitution within inequalities *)
lemma ir_ne_eq_ne1: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= x \<Longrightarrow> \<Gamma> \<turnstile> x \<^bold>\<noteq> b"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b" and aeqx: "\<Gamma> \<turnstile> a \<^bold>= x"
  obtain i where f: "fresh i b" using fresh_trm_ex by blast
  have w: "wff (\<^bold>vi \<^bold>\<noteq> b)"
    using ab entails_wff by force
  from aeqx have "\<Gamma> \<turnstile> [i\<Zpinj>a](\<^bold>vi \<^bold>\<noteq> b) \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>x](\<^bold>vi \<^bold>\<noteq> b)"
    using ir_eq_subs w by blast
  then show "\<Gamma> \<turnstile> x \<^bold>\<noteq> b" by (simp add: f ab sub1_trm_fresh_eq)
qed
lemma ir_ne_eq_ne2: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= y \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<noteq> y"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b" and beqy: "\<Gamma> \<turnstile> b \<^bold>= y"
  obtain i where f: "fresh i a" using fresh_trm_ex by blast
  from beqy have "\<Gamma> \<turnstile> [i\<Zpinj>b](a \<^bold>\<noteq> \<^bold>vi) \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>y](a \<^bold>\<noteq> \<^bold>vi)"
    by (meson ab entails_wff ir_eq_subs wff_trmNe wft_var)
  then show "\<Gamma> \<turnstile> a \<^bold>\<noteq> y" by (simp add: f ab sub1_trm_fresh_eq)
qed
lemma ir_ne_eq_ne: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= x \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= y \<Longrightarrow> \<Gamma> \<turnstile> x \<^bold>\<noteq> y"
  using ir_ne_eq_ne1 ir_ne_eq_ne2 by blast

(* substitution of equals for equals within an inequality *)
lemma ir_ne_trans: assumes ab: "\<Gamma> \<turnstile> a \<^bold>= b" and bc: "\<Gamma> \<turnstile> b \<^bold>\<noteq> c"  shows "\<Gamma> \<turnstile> a \<^bold>\<noteq> c"
  using ab bc ir_eq_sym ir_ne_eq_ne1 by blast

end


context gd_preq
begin

(* the negation-based and equality-based formulations of consistency are equivalent *)
lemma "consistent_eq \<Gamma> \<longleftrightarrow> consistent \<Gamma>"
proof -
  have "\<not>consistent_eq \<Gamma> \<longleftrightarrow> \<not>consistent \<Gamma>"
  proof (intro iffI)
    assume "\<not> consistent_eq \<Gamma>"
    then obtain a and b where eq: "\<Gamma> \<turnstile> a \<^bold>= b" and ne: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b" using consistent_eq_def by blast
    then have "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>= b)" by (simp add: ir_neE)
    then show "\<not> consistent \<Gamma>" using eq prv_a_nprv_na by auto
  next
    assume "\<not> consistent \<Gamma>"
    then obtain p where p: "\<Gamma> \<turnstile> p" and np: "\<Gamma> \<turnstile> \<^bold>\<not>p" using consistent_def by blast
    then obtain a where "\<Gamma>  \<turnstile> a \<^bold>O" using obj_exists ir_wkempty by blast
    then have eq: "\<Gamma> \<turnstile> a \<^bold>= a" by (simp add: ir_eq_refl)
    have ne: "\<Gamma> \<turnstile> a \<^bold>\<noteq> a" using ir_falseE ir_negIE2 ir_trueIE np p by blast
    then show "\<not> consistent_eq \<Gamma>" using consistent_eq_def eq by auto
  qed
  then show ?thesis by simp
qed

end


subsection "Grounded propositional logic with computation"

(* grounded conditional formulated using substitution *)
locale gd_if = entails + trm_type_true + trm_type_false + trm_type_bool + trm_if +
  assumes ir_ifI1: "\<Gamma> \<turnstile> c \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> c \<^bold>? a \<^bold>: b] \<downharpoonright> p"
      and ir_ifI2: "\<Gamma> \<turnstile> c \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> b] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> c \<^bold>? a \<^bold>: b] \<downharpoonright> p"
      and ir_ifE:  "\<Gamma> \<turnstile> [0 \<mapsto> c \<^bold>? a \<^bold>: b] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> c \<^bold>B \<Longrightarrow>
                      c \<^bold>T \<triangleright> [0\<mapsto>a]\<downharpoonright>p \<triangleright> \<Gamma> \<turnstile> q \<Longrightarrow> c \<^bold>F \<triangleright> [0\<mapsto>b]\<downharpoonright>p \<triangleright> \<Gamma> \<turnstile> q \<Longrightarrow> \<Gamma> \<turnstile> q"

(* grounded conditional formulated using equality *)
locale gd_if_eqI1 = entails + trm_if + trm_eq + trm_type_obj + trm_type_true +
  assumes ir_if_eqI1: "\<Gamma> \<turnstile> c \<^bold>T \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= a"
locale gd_if_eqI2 = entails + trm_if + trm_eq + trm_type_obj + trm_type_false +
  assumes ir_if_eqI2: "\<Gamma> \<turnstile> c \<^bold>F \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= b"
locale gd_if_eqE = entails + trm_if + trm_eq + trm_type_obj + trm_type_true + trm_type_false +
  assumes ir_if_eqE: "\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x \<Longrightarrow> c \<^bold>T \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q \<Longrightarrow> c \<^bold>F \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q \<Longrightarrow> \<Gamma> \<turnstile> q"
locale gd_if_eq = gd_if_eqI1 + gd_if_eqI2 + gd_if_eqE

(* recursive definitions *)
locale gd_dfn = gd_prop + trm_dfn +
  assumes ir_app:     "trm_app a b \<Longrightarrow> \<Gamma> \<turnstile> [x\<mapsto>a]\<downharpoonright>p \<longleftrightarrow> \<Gamma> \<turnstile> [x\<mapsto>b]\<downharpoonright>p"
begin
end

locale gd_prop_if = gd_prop_iff + gd_if
locale gd_prop_if_eq = gd_prop_iff + gd_if_eq


locale gd_if_minimal = entails + trm_neg + trm_or + trm_if +
  assumes mr_ifI1:    "\<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> c \<^bold>? a \<^bold>: b] \<downharpoonright> p"
    and   mr_ifI2:    "\<Gamma> \<turnstile> \<^bold>\<not>c \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> b] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> c \<^bold>? a \<^bold>: b] \<downharpoonright> p"
    and   mr_ifE:     "\<Gamma> \<turnstile> [0 \<mapsto> c \<^bold>? a \<^bold>: b] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> c \<^bold>\<or> \<^bold>\<not>c \<Longrightarrow>
                         c \<triangleright> [0\<mapsto>a]\<downharpoonright>p \<triangleright> \<Gamma> \<turnstile> q \<Longrightarrow> \<^bold>\<not>c \<triangleright> [0\<mapsto>b]\<downharpoonright>p \<triangleright> \<Gamma> \<turnstile> q \<Longrightarrow> \<Gamma> \<turnstile> q" 

locale gd_comp_minimal = gd_prop_minimal + gd_if_minimal
begin

sublocale gd_prop_if
  wft wff "(\<turnstile>)" trmTypeTrue trmTypeFalse trmTypeBool trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)" "(\<^bold>\<longleftrightarrow>)" trmIf
proof (unfold_locales, unfold trmTypeTrue_def trmTypeFalse_def)
  show "\<And>\<Gamma> c a p b. \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p" by (rule mr_ifI1)
next
  show "\<And>\<Gamma> c a p b. \<Gamma> \<turnstile> \<^bold>\<not>c \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> b] \<downharpoonright> p \<Longrightarrow> \<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p" by (rule mr_ifI2)
next
  fix \<Gamma> c a b p q
  assume h1: "\<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p" and h2: "\<Gamma> \<turnstile> c \<^bold>B" and h3: "c \<triangleright> [0 \<mapsto> a] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q"
     and h4: "\<^bold>\<not>c \<triangleright> [0 \<mapsto> b] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q"
  from h2 have "\<Gamma> \<turnstile> c \<^bold>\<or> \<^bold>\<not>c" by (simp add: trmTypeBool_def)
  then show "\<Gamma> \<turnstile> q" using h1 h3 h4 mr_ifE by blast
qed

end


subsection "Grounded predicate logic"

locale gd_exI = entails + trm_ex + trm_type_obj +
  assumes ir_exI: "\<Gamma> \<turnstile> a \<^bold>O \<Longrightarrow> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b \<Longrightarrow> \<Gamma> \<turnstile> trmEx b"
locale gd_exE = entails + trm_ex + trm_type_obj +
  assumes ir_exE: "\<Gamma> \<turnstile> trmEx b \<Longrightarrow> \<^bold>v0 \<^bold>O \<triangleright> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c \<Longrightarrow> \<Gamma> \<turnstile> c"
locale gd_ex = gd_exI + gd_exE

locale gd_allI = entails + trm_all + trm_type_obj +
  assumes ir_allI: "\<^bold>v0 \<^bold>O \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> trmAll b"
locale gd_allE = entails + trm_all + trm_type_obj +
  assumes ir_allE: "\<Gamma> \<turnstile> trmAll b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>O \<Longrightarrow> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b"
locale gd_all = gd_allI + gd_allE

locale gd_pred = cl_ex + gd_all


subsection "Proof derivation rules for grounded propositional logic"

text "The functions defined in this section should be provably primitive recursive.
      This development assumes that negation and disjunction are primitive operators."

(* The structural inference rules for grounded deduction are the same as in classical logic *)
locale prf_gd_struct = prf_cl_struct

(* negation *)
locale prf_gd_neg = prf_derives + trm_neg_prim +
  assumes pr_negE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
    and   pr_dnegI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk>"
    and   pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>"

(* disjunction *)
locale prf_gd_disj = prf_derives + trm_neg_prim + trm_or_prim +
  assumes pr_disjI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
    and   pr_disjI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
    and   pr_disjE1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
    and   pr_disjI3: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>"
    and   pr_disjE2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>"
    and   pr_disjE3: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>"

locale prf_gd_prop = prf_gd_struct + prf_gd_neg + prf_gd_disj


locale prf_bga_prop = well_formed_predterm + prf_derives_wff + prf_derives_subm + prf_derives_mono +
                      prf_gd_struct + prf_gd_neg
begin

sublocale gd_struct wff entails
proof (unfold_locales)
  fix \<Gamma> c
  have D: "[] \<D>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" by (rule pr_hyp)
  from D show "c \<triangleright> \<Gamma> \<turnstile> c" by (intro entails_derivesI, auto)
next
  fix \<Gamma> c a
  show "\<Gamma> \<turnstile> c \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> c"
  proof (elim entails_containsE)
    fix P
    assume v: "valid P" and C: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
    from C have D: "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" by (rule pr_wk1)
    from v and D show "a \<triangleright> \<Gamma> \<turnstile> c" by (rule entails_derivesI)
  qed
qed

sublocale gd_neg_minimal "(\<turnstile>)" trmNeg
proof (unfold_locales)
  fix \<Gamma> a c
  show "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> c"
  proof (elim entails_containsE)
    fix P1 P2
    assume v1: "valid P1" and c1: "P1 \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>" and
           v2: "valid P2" and c2: "P2 \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>"
    from v1 and v2 have v': "valid (P1 @ P2)" by (rule valid_appendI)
    from c1 have c1': "P1 @ P2 \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>" by (rule contains_append1)
    from c2 have c2': "P1 @ P2 \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>" by (rule contains_append2)
    from c1' and c2' have d': "P1 @ P2 \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" by (rule pr_negE)
    from v' and d' show "\<Gamma> \<turnstile> c" by (rule entails_derivesI)
  qed
next
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a"
    by (meson entails_containsE entails_derivesI pr_dnegI)
next
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a"
    by (meson entails_containsE entails_derivesI pr_dnegE)
qed

sublocale bga_prop_minimal wft wff "(\<turnstile>)" trmNeg
  oops (* XXX  by (unfold_locales) *)

end

locale prf_gd_prop_minimal = prf_derives_subm + prf_bga_prop + prf_gd_prop
begin

sublocale gd_or_minimal "(\<turnstile>)" trmNeg "(\<^bold>\<or>)"
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b"
    by (auto elim: entails_containsE intro: entails_derivesI pr_disjI1)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b"
    by (auto elim: entails_containsE intro: entails_derivesI pr_disjI2)
next
  fix \<Gamma> a b c
  show "\<Gamma> \<turnstile> a \<^bold>\<or> b \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
  proof (elim entails_containsE)
    fix P1 P2 P3
    assume v1: "valid P1" and p1: "P1 \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>" and 
           v2: "valid P2" and p2: "P2 \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" and
           v3: "valid P3" and p3: "P3 \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"
    from v2 and v3 have v': "valid (P2 @ P3)" by (rule valid_appendI)
    from v1 and v' have v': "valid (P1 @ P2 @ P3)" by (rule valid_appendI)
    from p1 have p1': "P1 @ P2 @ P3 \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>" by (simp)
    from p2 have p2': "P1 @ P2 @ P3 \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" by (simp)
    from p3 have p3': "P1 @ P2 @ P3 \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" by (simp)
    from p1' and p2' and p3' have p': "P1 @ P2 @ P3 \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" by (rule pr_disjE1)
    from v' and p' show "\<Gamma> \<turnstile> c" by (rule entails_derivesI)
  qed
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)"
    by (meson entails_contains2E entails_derivesI pr_disjI3)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a"
    by (meson entails_containsE entails_derivesI pr_disjE2)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b"
    by (meson entails_containsE entails_derivesI pr_disjE3)
qed

sublocale gd_prop_minimal wft wff "(\<turnstile>)" trmNeg "(\<^bold>\<or>)"
  oops (* XXX  by (unfold_locales) *)

end


subsection "Proof derivation rules for grounded propositional logic with equality"

(* equality *)
locale prf_gd_eq_sym = prf_cl_eq_sym
locale prf_gd_eq_subs = prf_cl_eq_subs
locale prf_gd_eq_rules = prf_gd_eq_sym + prf_gd_eq_subs

(* not-equals *)
locale prf_gd_neI = prf_cl_neI
locale prf_gd_neE = prf_cl_neE
locale prf_gd_ne_sym = prf_cl_ne_sym
locale prf_gd_ne_rules = prf_gd_neI + prf_gd_neE + prf_gd_ne_sym

locale prf_bga_preq = prf_bga_prop + prf_gd_eq_rules + prf_gd_ne_sym


subsection "Proof derivation rules for grounded propositional logic with computation"

(* conditional *)
locale prf_gd_if = prf_derives + trm_neg_prim + trm_or_prim + trm_if_prim +
  assumes pr_ifI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> p\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk>"
    and   pr_ifI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> b] \<downharpoonright> p\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk>"
    and   pr_ifE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<or> \<^bold>\<not>c\<rbrakk>
                      \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> [0 \<mapsto> a] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> [0 \<mapsto> b] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>
                      \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk>"

(* conditional with equality *)
locale prf_gd_if_eq = prf_derives + trm_neg_prim + trm_or_prim + trm_eq_prim + trm_if_prim +
  assumes pr_if_eqI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= a\<rbrakk>"
    and   pr_if_eqI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk> \<Longrightarrow>  P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= b\<rbrakk>"
    and   pr_if_eqE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk>
                      \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright>  a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright>  b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>
                      \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk>"

(* recursive definition *)


subsection "Modeling of grounded propositional logic proof derivation rules"

(* since the structural rules are unmodified, the classical model still applies *)
locale prf_gd_model_struct = prf_cl_model_struct

(* grounded model for negation *)
locale prf_gd_model_neg = model_neg
begin

(* negation elimination preserves truth *)
lemma jt_negE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> jt \<Gamma> (c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and na: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>" and a: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and na and hs have sna: "tsat A (\<^bold>\<not>a)" by (elim pjtE)
  from pt and a and hs have sa: "tsat A a" by (elim pjtE)
  from sa and sna show "tsat A c" by (rule tsat_negE)
qed

(* double-negation introduction preserves truth *)
lemma jt_dnegI [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>\<not>\<^bold>\<not>a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and dn: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and dn and hs have sa: "tsat A a" by (elim pjtE)
  then have aB: "tbool A a" by (intro tboolI1)
  then have naB: "tbool A (\<^bold>\<not>a)" by (simp add: tbool_neg)
  from sa have "\<not>\<not>tsat A a" by (simp)
  with aB have nsna: "\<not>tsat A (\<^bold>\<not>a)" by (simp add: tsat_neg)
  from naB show "tsat A (\<^bold>\<not>\<^bold>\<not>a)" by (elim tboolE1, simp add: nsna)
qed

(* double-negation elimination preserves truth *)
lemma jt_dnegE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> jt \<Gamma> a"
proof (intro jtI)
  fix A
  assume pt: "pt P" and dn: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and dn and hs have snna: "tsat A (\<^bold>\<not>\<^bold>\<not>a)" by (elim pjtE)
  then have naB: "tbool A (\<^bold>\<not>a)" by (intro tboolI2)
  then have aB: "tbool A a" by (simp add: tbool_neg)
  from naB and snna have "\<not>tsat A (\<^bold>\<not>a)" by (simp add: tsat_neg)
  with aB show "tsat A a" by (simp add: tsat_neg)
qed

end


(* the grounded model for disjunction just extends the corresponding classical model *)
locale prf_gd_model_or = prf_cl_model_or + model_neg_or
begin

(* the negative-case disjunction introduction rules preserve truth *)
lemma jt_disjI3 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>\<not>(a \<^bold>\<or> b))"
proof (intro jtI)
  fix A
  assume pt: "pt P" and na: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>" and nb: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and na and hs have sna: "tsat A (\<^bold>\<not>a)" by (elim pjtE)
  from pt and nb and hs have snb: "tsat A (\<^bold>\<not>b)" by (elim pjtE)
  from sna and snb show "tsat A (\<^bold>\<not>(a \<^bold>\<or> b))" by (simp add: tsat_neg_or)
qed

lemma jt_disjE2 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>\<not>a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and nor: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and nor and hs have "tsat A (\<^bold>\<not>(a \<^bold>\<or> b))" by (elim pjtE)
  then show "tsat A (\<^bold>\<not>a)" by (simp add: tsat_neg_or)
qed

lemma jt_disjE3 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>\<not>b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and nor: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and nor and hs have "tsat A (\<^bold>\<not>(a \<^bold>\<or> b))" by (elim pjtE)
  then show "tsat A (\<^bold>\<not>b)" by (simp add: tsat_neg_or)
qed

end

locale prf_gd_model_ifI = model_if + model_neg
begin

lemma jt_ifI1 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> p\<rbrakk> \<Longrightarrow> jt \<Gamma> ([0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" and pa: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> p\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sat: "tsat A c" by (elim pjtE)
  from pt and pa and hs have "tsat A ([0\<mapsto>a]\<downharpoonright>p)" by (elim pjtE)
  then show "tsat A ([0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)" using sat tsat_if vboolI1 by presburger
qed

lemma jt_ifI2 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> b] \<downharpoonright> p\<rbrakk> \<Longrightarrow> jt \<Gamma> ([0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk>" and pa: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> b] \<downharpoonright> p\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sat: "tsat A (\<^bold>\<not>c)" by (elim pjtE)
  from pt and pa and hs have "tsat A ([0\<mapsto>b]\<downharpoonright>p)" by (elim pjtE)
  then show "tsat A ([0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)" by (metis sat tboolI2 tsat_if tsat_negE)
qed

end

locale prf_gd_model_ifE = model_if + model_neg + model_or
begin
lemma jt_ifE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<or> \<^bold>\<not>c)\<rbrakk>
                            \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> [0 \<mapsto> a] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> [0 \<mapsto> b] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>
                            \<Longrightarrow> jt \<Gamma> q"
proof (intro jtI)
  fix A
  assume pt: "pt P" and cond: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk>" and cb: "P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<or> \<^bold>\<not>c)\<rbrakk>"
                    and a: "P \<C>\<lbrakk>c \<triangleright> [0 \<mapsto> a] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>" and b: "P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> [0 \<mapsto> b] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>"
                    and hs: "hsat A \<Gamma>"
  have cond_sat: "tsat A ([0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)" using pt cond hs by (elim pjtE)
  have "tsat A (c \<^bold>\<or> \<^bold>\<not>c)" using pt cb hs by (elim pjtE)
  then have cbool: "tbool A c" by (simp add: tbool_eq tsat_or)
  show "tsat A q"
  proof (cases "tsat A c")
    case True
    then have "tsat A ([0 \<mapsto> a] \<downharpoonright> p)" by (metis cond_sat tsat_if vboolI1)
    then show ?thesis by (metis True a hs hsat_insert pjtE pt)
  next
    case False
    then have "tsat A (\<^bold>\<not>c)" using cbool tsat_neg by blast
    then have "tsat A ([0 \<mapsto> b] \<downharpoonright> p)"  by (metis False cbool cond_sat tsat_if)
    then show ?thesis by (metis \<open>tsat A (\<^bold>\<not>c)\<close> b hs hsat_insert pjtE pt)
  qed
qed

end

(* wrap up: truth preservation for the full grounded propositional logic *)
locale prf_gd_model_prop = prf_gd_model_struct + prf_gd_model_neg + prf_gd_model_or + 
                           prf_gd_model_ifI + prf_gd_model_ifE


subsection "Modeling of grounded propositional logic with equality"

locale prf_gd_model_eq = model_eq + model_subm
begin

(* symmetry of equality preserves truth *)
lemma jt_eq_sym [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> jt \<Gamma> (b \<^bold>= a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sna: "tsat A (a \<^bold>= b)" by (elim pjtE)
  then show "tsat A (b \<^bold>= a)"
    by (metis tbool_eq tsat_eq vboolI1)
qed

(* transitivity of equality preserves truth *)
lemma jt_eq_trans [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> jt \<Gamma> (a \<^bold>= c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and bc: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sab: "tsat A (a \<^bold>= b)" by (elim pjtE)
  from pt and bc and hs have sbc: "tsat A (b \<^bold>= c)" by (elim pjtE)
  from sab and sbc show "tsat A (a \<^bold>= c)"
    by (metis tbool_eq tsat_eq vboolI1)
qed

(* substitution of equals for equals preserves truth *)
lemma jt_eq_subs [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<Zpinj>b]p)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and pa: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sab: "tsat A (a \<^bold>= b)" by (elim pjtE)
  then have "val A a = val A b" using tsat_eq vboolI1 by blast
  then have eq: "subm_asn [i\<mapsto>a] A = subm_asn [i\<mapsto>b] A" using subm_asn_def by fastforce
  from pt and pa and hs have spa: "tsat A ([i\<Zpinj>a]p)" by (elim pjtE)
  then have "tsat A ([i\<mapsto>a]\<downharpoonright>p)" by (simp add: trm_sub1_eq_subm)
  then have "tsat (subm_asn [i\<mapsto>a] A) p" by (simp add: val_subm_asn_trm)
  then have "tsat (subm_asn [i\<mapsto>b] A) p" by (simp add: eq)
  then have "tsat A ([i \<mapsto> b] \<downharpoonright> p)" by (simp add: val_subm_asn_trm)
  then show "tsat A ([i\<Zpinj>b]p)" by (simp add: trm_sub1_eq_subm)
qed

end

locale prf_gd_model_ne = model_ne
begin

(* symmetry of not-equals preserves truth *)
lemma jt_ne_sym [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> jt \<Gamma> (b \<^bold>\<noteq> a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sna: "tsat A (a \<^bold>\<noteq> b)" by (elim pjtE)
  then show "tsat A (b \<^bold>\<noteq> a)"
    by (metis tbool_neE tbool_neI tsat_neE tsat_neI)
qed

end

locale prf_gd_model_if_eq = model_if_eq
begin

lemma jt_if_eqI1 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk> \<Longrightarrow> jt \<Gamma> ((c \<^bold>? a \<^bold>: b) \<^bold>= a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" and o: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and c and hs have tsc: "tsat A c" by (elim pjtE)
  from pt and o and hs have tsa: "tsat A (a \<^bold>= a)" by (elim pjtE)
  from tsc have tb: "tbool A c" by (simp add: vboolI1)
  from tsa have cmp: "tcmp A a" using tbool_eq vboolI1 by auto
  then have "tcmp A (c \<^bold>? a \<^bold>: b)" by (simp add: tsc vboolI1 vcmp_if_eq)
  then have "(if tsat A c then val A a else val A b) = val A (c \<^bold>? a \<^bold>: b)" by (simp add: tsat_if_eq)
  then have "val A a = val A (c \<^bold>? a \<^bold>: b)" by (simp add: tsc)
  then show "tsat A ((c\<^bold>? a \<^bold>: b) \<^bold>= a)" using cmp tbool_eq tsat_eq by simp
qed

lemma jt_if_eqI2 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<Longrightarrow> jt \<Gamma> ((c \<^bold>? a \<^bold>: b) \<^bold>= b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk>" and o: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and c and hs have tsc: "tsat A (\<^bold>\<not>c)" by (elim pjtE)
  from pt and o and hs have tsb: "tsat A (b \<^bold>= b)" by (elim pjtE)
  from tsc have tb: "tbool A c" by (simp add: tboolI2)
  from tsb have cmp: "tcmp A b" using tbool_eq vboolI1 by auto
  then have "tcmp A (c \<^bold>? a \<^bold>: b)" using tb tsat_negE tsc vcmp_if_eq by auto
  then have "(if tsat A c then val A a else val A b) = val A (c \<^bold>? a \<^bold>: b)" by (simp add: tsat_if_eq)
  then have "val A b = val A (c \<^bold>? a \<^bold>: b)" by (meson tsat_negE tsc)
  then show "tsat A ((c\<^bold>? a \<^bold>: b) \<^bold>= b)" using cmp tbool_eq tsat_eq by simp
qed

lemma jt_if_eqE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk>
                      \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> jt \<Gamma> q"
proof (intro jtI)
  fix A
  assume pt: "pt P" and "P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk>" and t: "P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>"
                    and f: "P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have eq: "tsat A ((c \<^bold>? a \<^bold>: b) \<^bold>= x)" by (elim pjtE)
  then have cmp: "tcmp A (c \<^bold>? a \<^bold>: b)" using tbool_eq vboolI1 by auto
  then have cbool: "tbool A c" by (simp add: vcmp_if_eq)
  show "tsat A q"
  proof (cases "tsat A c")
    case True
    then have "val A a = val A (c \<^bold>? a \<^bold>: b)" using cmp tsat_if_eq by force
    then have "tsat A (a \<^bold>= (c \<^bold>? a \<^bold>: b))" by (simp add: cmp tbool_eq tsat_eq)
    then have "tsat A (a \<^bold>= x)" by (metis eq tbool_eq tsat_eq vboolI1)
    then have "hsat A (c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma>)" by (simp add: True hs hsat_insert)
    then show ?thesis using pjtE pt t by blast
  next
    case False
    then have nc: "tsat A (\<^bold>\<not>c)" using cbool tsat_neg by blast
    then have "val A b = val A (c \<^bold>? a \<^bold>: b)" using False cmp tsat_if_eq by force
    then have "tsat A (b \<^bold>= (c \<^bold>? a \<^bold>: b))" by (simp add: cmp tbool_eq tsat_eq)
    then have "tsat A (b \<^bold>= x)" by (metis eq tbool_eq tsat_eq vboolI1)
    then have "hsat A (\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma>)" by (simp add: nc hs hsat_insert)
    then show ?thesis using pjtE pt f by blast
  qed
qed

end


subsection "Proof derivation rules for grounded predicate logic"

locale prf_gd_exI1 = prf_derives + trm_type_obj + trm_type_true + trm_ex +
  assumes pr_exI1: "P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> a \<^bold>O\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b \<^bold>T\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmEx b \<^bold>T\<rbrakk>"
(* formulation allowing quantification arbitrary variables, but complex and not quite correct...
   I don't think this is necessary because we can use substitution to swap/rename variables.
  assumes pr_eq_subs:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>O\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vi\<mapsto>a]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>v(Suc i)\<mapsto>\<^bold>v0]\<downharpoonright>trm_lift 0 1 c\<rbrakk>"
*)
locale prf_gd_exE1 = prf_derives + trm_type_obj + trm_type_true + trm_ex +
  assumes pr_exI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmEx b \<^bold>T\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v0 \<^bold>O \<triangleright> b \<^bold>T \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

locale prf_gd_exI2 = prf_derives + trm_type_obj + trm_type_false + trm_ex +
  assumes pr_exI2: "P \<C>\<lbrakk>\<^bold>v0 \<^bold>O \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> b \<^bold>F\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmEx b \<^bold>F\<rbrakk>"
locale prf_gd_exE2 = prf_derives + trm_type_obj + trm_type_false + trm_ex +
  assumes pr_exE2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmEx b \<^bold>F\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> a \<^bold>O\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b \<^bold>F\<rbrakk>"

locale prf_gd_ex = prf_gd_exI1 + prf_gd_exE1 + prf_gd_exI2 + prf_gd_exE2

locale prf_gd_allI1 = prf_derives + trm_type_obj + trm_type_true + trm_all +
  assumes pr_allI1: "P \<C>\<lbrakk>\<^bold>v0 \<^bold>O \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> b \<^bold>T\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmAll b \<^bold>T\<rbrakk>"
locale prf_gd_allE1 = prf_derives + trm_type_obj + trm_type_true + trm_all +
  assumes pr_allE1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmAll b \<^bold>T\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> a \<^bold>O\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b \<^bold>T\<rbrakk>"

locale prf_gd_allI2 = prf_derives + trm_type_obj + trm_type_false + trm_all +
  assumes pr_allI2: "P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> a \<^bold>O\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b \<^bold>F\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmAll b \<^bold>F\<rbrakk>"
locale prf_gd_allE2 = prf_derives + trm_type_obj + trm_type_false + trm_all +
  assumes pr_allI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmAll b \<^bold>F\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v0 \<^bold>O \<triangleright> b \<^bold>F \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

locale prf_gd_all = prf_gd_allI1 + prf_gd_allE1 + prf_gd_allI2 + prf_gd_allE2

locale prf_gd_pred = prf_gd_ex + prf_gd_all


subsection "Modeling of grounded predicate logic quantification and induction rules"

locale prf_gd_model_all = prf_gd_all (* + XXX *)
begin

(* XXX truth preservation proofs for universal quantifier inference rules *)

end

locale prf_gd_model_ex = prf_gd_ex (* + XXX *)
begin

(* XXX truth preservation proofs for existential quantifier inference rules *)

end


end (* theory *)