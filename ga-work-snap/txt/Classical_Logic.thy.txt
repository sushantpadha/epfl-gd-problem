section "Classical logic embedded in Isabelle/HOL using generic syntax"

theory Classical_Logic
  imports Inference Proof Model
begin


subsection "Propositional inference rules for classical logic"

text "This formulation focuses on completely defining each propositional operator,
      independently of all the others, as clearly and obviously as possible,
      each set of rules based solely on the underlying concepts of true and false.
      It therefore does not aim for minimalism and contains a lot of redundancy."

(* Structural inference rules.
   The precondition on ir_hype ensures that the existing hypotheses \<Gamma> are finite. *)
(* XXX use ir_struct *)
locale cl_struct = entails +
  assumes ir_hyp: "c \<triangleright> \<Gamma> \<turnstile> c"             (* prove c by hypothetical assumption *)
    and   ir_wk1: "\<Gamma> \<turnstile> c \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> c"   (* weaken by adding one hypothesis *)
(* we don't need contraction or reordering because our hypotheses are sets *)

(* negation *)
locale cl_neg = entails_neg +
  assumes ir_negI:  "a \<triangleright> \<Gamma> \<turnstile> b \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a" (* refutation by reductio ad absurdum *)
    and   ir_dnegE: "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a"                   (* double-negation elimination *)

(* conjunction *)
locale cl_conj = entails + trm_and +
  assumes ir_conjI:  "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<and> b"
    and   ir_conjE1: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<Longrightarrow> \<Gamma> \<turnstile> a"
    and   ir_conjE2: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<Longrightarrow> \<Gamma> \<turnstile> b"

(* disjunction *)
locale cl_disj = entails + trm_or +
  assumes ir_disjI1: "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b"
    and   ir_disjI2: "\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<or> b"
    and   ir_disjE:  "\<Gamma> \<turnstile> a \<^bold>\<or> b \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"

(* material implication *)
locale cl_imp = entails + trm_imp +
  assumes ir_impI: "a \<triangleright> \<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b"       (* deduction *)
    and   ir_impE: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<Longrightarrow> \<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> b" (* modus ponens *)

(* material biconditional *)
locale cl_iff = entails + trm_iff +
  assumes ir_iffI: "a \<triangleright> \<Gamma> \<turnstile> b \<Longrightarrow> b \<triangleright> \<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b"
    and   ir_iffE1: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<Longrightarrow> \<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> b"
    and   ir_iffE2: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b \<Longrightarrow> \<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> a"


subsection "Derived structural inference rules"

(* XXX should go away when cl_struct adopts ir_struct *)
context cl_struct
begin

(* generalization of weakening: we can introduce any finite set of hypotheses *)
lemma ir_weaken:  "\<Gamma> \<turnstile> c \<Longrightarrow> \<Delta> |\<union>| \<Gamma> \<turnstile> c"
proof -
  assume \<Gamma>: "\<Gamma> \<turnstile> c"
  show "\<Delta> |\<union>| \<Gamma> \<turnstile> c"
  proof (induction \<Delta>)
    show "{||} |\<union>| \<Gamma> \<turnstile> c" by (simp add: \<Gamma>)
  next
    fix a \<Delta>
    assume "\<Delta> |\<union>| \<Gamma> \<turnstile> c"
    then have "a \<triangleright> (\<Delta> |\<union>| \<Gamma>) \<turnstile> c" by (rule ir_wk1)
    then have "{|a|} |\<union>| (\<Delta> |\<union>| \<Gamma>) \<turnstile> c" by (auto intro: finsert_is_funion)
    then have "({|a|} |\<union>| \<Delta>) |\<union>| \<Gamma> \<turnstile> c" by (simp)
    then show "(a \<triangleright> \<Delta>) |\<union>| \<Gamma> \<turnstile> c" by (auto intro: finsert_is_funion)
  qed
qed

(* weaken the empty set, as we typically do while using axioms *)
lemma ir_wkempty: "\<emptyset> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  have "\<emptyset> \<turnstile> c \<Longrightarrow> \<Gamma> |\<union>| \<emptyset> \<turnstile> c" by (rule ir_weaken)
  then show "\<emptyset> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c" by (simp add: emptyset_fset_def)
qed

(* weaken by adding two new hypotheses *)
lemma ir_wk2: "\<Gamma> \<turnstile> c \<Longrightarrow> a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> c"
proof -
  assume "\<Gamma> \<turnstile> c"
  then have "b \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_wk1)
  then show "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_wk1)
qed

lemma ir_hyp_swap: "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<triangleright> a \<triangleright> \<Gamma> \<turnstile> c"
proof -
  have eq: "a \<triangleright> b \<triangleright> \<Gamma> = b \<triangleright> a \<triangleright> \<Gamma>" by (auto)
  then show "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> b \<triangleright> a \<triangleright> \<Gamma> \<turnstile> c" by (simp add: eq)
qed

end


subsection "Derived propositional inference rules"

text "We now derive a body of familiar propositional inference rules from those defined above,
      progressively building up from the structural rules alone, one operator at a time."

subsubsection "Negation"

locale cl_prop_neg = cl_struct + cl_neg
begin

(* double-negation introduction *)
lemma ir_dnegI: "\<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a"
proof -
  assume "\<Gamma> \<turnstile> a"
  then have a: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_wk1)
  have na: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_hyp)
  from a and na show "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_negI)
qed

(* contradiction elimination or explosion (ex falso quodlibet) *)
lemma ir_contrE: "\<^bold>\<not>a \<triangleright> a \<triangleright> \<Gamma> \<turnstile> c"
proof -
  have "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  then have "\<^bold>\<not>a \<triangleright> a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_wk1)
  then have a: "\<^bold>\<not>c \<triangleright> \<^bold>\<not>a \<triangleright> a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_wk1)

  have "\<^bold>\<not>a \<triangleright> a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_hyp)
  then have na: "\<^bold>\<not>c \<triangleright> \<^bold>\<not>a \<triangleright> a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_wk1)

  from a and na have "\<^bold>\<not>a \<triangleright> a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>c" by (rule ir_negI)
  then show "\<^bold>\<not>a \<triangleright> a \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_dnegE)
qed

lemma ir_negE: "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume na: "\<Gamma> \<turnstile> \<^bold>\<not>a" and a: "\<Gamma> \<turnstile> a"
  from a have nc_a: "\<^bold>\<not>c \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_wk1)
  from na have nc_na: "\<^bold>\<not>c \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_wk1)
  from nc_a and nc_na have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>c" by (rule ir_negI)
  then show "\<Gamma> \<turnstile> c" by (rule ir_dnegE)
qed

(* proof by reduction to absurdity (reductio ad absurdum) *)
lemma ir_reduct: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> b \<Longrightarrow> \<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> a"
proof -
  assume b: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> b" and nb: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b"
  from b and nb have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_negI)
  then show "\<Gamma> \<turnstile> a" by (rule ir_dnegE)
qed

end


subsubsection "Disjunction"

locale cl_prop_disj = cl_prop_neg + cl_disj
begin

(* symmetry of disjunction *)
lemma ir_disj_sym: assumes or: "\<Gamma> \<turnstile> a \<^bold>\<or> b" shows "\<Gamma> \<turnstile> b \<^bold>\<or> a"
proof -
  from or show "\<Gamma> \<turnstile> b \<^bold>\<or> a"
  proof (elim ir_disjE)
    have "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
    then show "a \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<or> a" by (rule ir_disjI2)
  next
    have "b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)
    then show "b \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<or> a" by (rule ir_disjI1)
  qed
qed

(* disjunctive syllogism *)
lemma ir_disj_syl: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> b"
proof (elim ir_disjE)
  assume "\<Gamma> \<turnstile> \<^bold>\<not>a"
  then have a_f: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_wk1)
  have a_t: "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  from a_f and a_t show "a \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_negE)
next
  show "b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)
qed

(* law of excluded middle (tertium non datur) *)
lemma ir_lem: "\<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not>a"
proof -
  have nh: "\<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a)" by (rule ir_hyp)

  from nh have a_nh: "a \<triangleright> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a)" by (rule ir_wk1)
  have "a \<triangleright> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  then have a_h: "a \<triangleright> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<or> \<^bold>\<not>a)" by (rule ir_disjI1)
  from a_h and a_nh have nh_na: "\<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_negI)

  from nh have na_nh: "\<^bold>\<not>a \<triangleright> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a)" by (rule ir_wk1)
  have "\<^bold>\<not>a \<triangleright> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_hyp)
  then have na_h: "\<^bold>\<not>a \<triangleright> \<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<or> \<^bold>\<not>a)" by (rule ir_disjI2)
  from na_h and na_nh have nh_nna: "\<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_negI)

  from nh_na and nh_nna have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>(a \<^bold>\<or> \<^bold>\<not>a)" by (rule ir_negI)
  then show "\<Gamma> \<turnstile> a \<^bold>\<or> \<^bold>\<not>a" by (rule ir_dnegE)
qed

(* case analysis *)
lemma ir_case: "a \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume a_c: "a \<triangleright> \<Gamma> \<turnstile> c" and na_c: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> c"
  from ir_lem and a_c and na_c show "\<Gamma> \<turnstile> c" by (rule ir_disjE)
qed

(* negative-case disjunction rules *)
lemma ir_disjI3: "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)"
proof -
  assume na: "\<Gamma> \<turnstile> \<^bold>\<not>a" and nb: "\<Gamma> \<turnstile> \<^bold>\<not>b"
  have ab_ab: "(a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<or> b)" by (rule ir_hyp)

  have a_ab_a: "a \<triangleright> (a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  from na have a_ab_na: "a \<triangleright> (a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_wk2)
  from a_ab_na and a_ab_a have a_ab_c: "a \<triangleright> (a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)" by (rule ir_negE)

  have b_ab_b: "b \<triangleright> (a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)
  from nb have b_ab_nb: "b \<triangleright> (a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b" by (rule ir_wk2)
  from b_ab_nb and b_ab_b have b_ab_c: "b \<triangleright> (a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)" by (rule ir_negE)

  from ab_ab and a_ab_c and b_ab_c have ab_c: "(a \<^bold>\<or> b) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)" by (rule ir_disjE)
  from ab_ab and ab_c show "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)" by (rule ir_negI)
qed

lemma ir_disjE2: "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a"
proof -
  assume nor: "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)"
  then have a_nab: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)" by (rule ir_wk1)
  have "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  then have a_ab: "a \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b" by (rule ir_disjI1)
  from a_ab and a_nab show "\<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_negI)
qed

lemma ir_disjE3: "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b) \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b"
proof -
  assume nor: "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)"
  then have b_nab: "b \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)" by (rule ir_wk1)
  have "b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)
  then have b_ab: "b \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b" by (rule ir_disjI2)
  from b_ab and b_nab show "\<Gamma> \<turnstile> \<^bold>\<not>b" by (rule ir_negI)
qed

end


subsubsection "Conjunction"

locale cl_prop_conj = cl_prop_disj + cl_conj
begin

(* symmetry of conjunction *)
lemma ir_conj_sym: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>\<and> a"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<and> b"
  from ab have a: "\<Gamma> \<turnstile> a" by (rule ir_conjE1)
  from ab have b: "\<Gamma> \<turnstile> b" by (rule ir_conjE2)
  from b and a show "\<Gamma> \<turnstile> b \<^bold>\<and> a" by (rule ir_conjI)
qed

(* negative-case conjunction rules *)
lemma ir_conjI2: "\<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b)"
proof -
  assume na: "\<Gamma> \<turnstile> \<^bold>\<not>a"
  then have ab_na: "(a \<^bold>\<and> b) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_wk1)
  have "(a \<^bold>\<and> b) \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<and> b)" by (rule ir_hyp)
  then have ab_a: "(a \<^bold>\<and> b) \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_conjE1)
  from ab_a and ab_na show "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b)" by (rule ir_negI)
qed

lemma ir_conjI3: "\<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b)"
proof -
  assume nb: "\<Gamma> \<turnstile> \<^bold>\<not>b"
  then have ab_nb: "(a \<^bold>\<and> b) \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b" by (rule ir_wk1)
  have "(a \<^bold>\<and> b) \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<and> b)" by (rule ir_hyp)
  then have ab_b: "(a \<^bold>\<and> b) \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_conjE2)
  from ab_b and ab_nb show "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b)" by (rule ir_negI)
qed

lemma ir_conjE3: "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b) \<Longrightarrow> \<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<^bold>\<not>b \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume nab: "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b)" and na_c: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> c" and nb_c: "\<^bold>\<not>b \<triangleright> \<Gamma> \<turnstile> c"

  have a_b_a: "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  have "b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)
  then have a_b_b: "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_wk1)
  from a_b_a and a_b_b have a_b_ab: "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> (a \<^bold>\<and> b)" by (rule ir_conjI)

  from nab have "b \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b)" by (rule ir_wk1)
  then have a_b_nab: "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<and> b)" by (rule ir_wk1)

  from a_b_nab and a_b_ab have a_b_c: "a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_negE)

  from na_c have "b \<triangleright> \<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_wk1)
  then have na_b_c: "\<^bold>\<not>a \<triangleright> b \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_hyp_swap)

  from a_b_c and na_b_c have b_c: "b \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_case)
  from b_c and nb_c show "\<Gamma> \<turnstile> c" by (rule ir_case)
qed

(* De Morgan's laws *)
lemma ir_conj_ndisj: "\<Gamma> \<turnstile> a \<^bold>\<and> b \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)"
proof (intro iffI)
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<and> b"
  from ab have "\<Gamma> \<turnstile> a" by (rule ir_conjE1)
  then have dna: "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_dnegI)
  from ab have "\<Gamma> \<turnstile> b" by (rule ir_conjE2)
  then have dnb: "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>b" by (rule ir_dnegI)
  from dna and dnb show "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)" by (rule ir_disjI3)
next
  assume nnanb: "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)"
  from nnanb have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_disjE2)
  then have a: "\<Gamma> \<turnstile> a" by (rule ir_dnegE)
  from nnanb have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>b" by (rule ir_disjE3)
  then have b: "\<Gamma> \<turnstile> b" by (rule ir_dnegE)
  from a and b show "\<Gamma> \<turnstile> a \<^bold>\<and> b" by (rule ir_conjI)
qed

lemma ir_disj_nconj: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b)"
proof (intro iffI)
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<or> b"

  have "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  then have "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_dnegI)
  then have a_nnanb: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b)" by (rule ir_conjI2)

  have "b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)
  then have "b \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>b" by (rule ir_dnegI)
  then have b_nnanb: "b \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b)" by (rule ir_conjI3)

  from ab and a_nnanb and b_nnanb show "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b)" by (rule ir_disjE)
next
  assume nnanb: "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<and> \<^bold>\<not>b)"

  have "\<^bold>\<not>\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_hyp)
  then have "\<^bold>\<not>\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_dnegE)
  then have nna: "\<^bold>\<not>\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b" by (rule ir_disjI1)

  have "\<^bold>\<not>\<^bold>\<not>b \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>b" by (rule ir_hyp)
  then have "\<^bold>\<not>\<^bold>\<not>b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_dnegE)
  then have nnb: "\<^bold>\<not>\<^bold>\<not>b \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<or> b" by (rule ir_disjI2)

  from nnanb and nna and nnb show "\<Gamma> \<turnstile> a \<^bold>\<or> b" by (rule ir_conjE3)
qed

end


subsubsection "Implication"

locale cl_prop_imp = cl_prop_conj + cl_imp
begin

(* modus tollens *)
lemma ir_impE2: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b" and nb: "\<Gamma> \<turnstile> \<^bold>\<not>b"
  from ab have a_ab: "a \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b" by (rule ir_wk1)
  have a_a: "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  from a_ab and a_a have a_b: "a \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_impE)
  from nb have a_nb: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b" by (rule ir_wk1)
  from a_b and a_nb show "\<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_negI)
qed

(* equivalence of "a implies b" and "not a or b" - a common definition of implication *)
lemma ir_imp_disj: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<longleftrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b"
proof (intro iffI)
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b"
  then have a_ab: "a \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b" by (rule ir_wk1)
  have a_a: "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  from a_ab and a_a have "a \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_impE)
  then have a_naorb: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule ir_disjI2)
  have "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_hyp)
  then have na_naorb: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule ir_disjI1)
  from a_naorb and na_naorb show "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule ir_case)
next
  assume ab: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b"
  then have a_c: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule ir_wk1)
  have "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  then have a_a: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_dnegI)
  from a_c and a_a have a_b: "a \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_disj_syl)
  then show "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b" by (rule ir_impI)
qed

(* false-case rules *)

(* constructive dilemma - disjunctive modus ponens *)
lemma ir_imp_const: "\<Gamma> \<turnstile> a \<^bold>\<or> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> c \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> d \<Longrightarrow> \<Gamma> \<turnstile> c \<^bold>\<or> d"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<or> b" and ac: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> c" and bd: "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> d"

  from ac have a_ac: "a \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> c" by (rule ir_wk1)
  have a_a: "a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_hyp)
  from a_ac and a_a have "a \<triangleright> \<Gamma> \<turnstile> c" by (rule ir_impE)
  then have a_cd: "a \<triangleright> \<Gamma> \<turnstile> c \<^bold>\<or> d" by (rule ir_disjI1)

  from bd have b_bd: "b \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> d" by (rule ir_wk1)
  have b_b: "b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)
  from b_bd and b_b have "b \<triangleright> \<Gamma> \<turnstile> d" by (rule ir_impE)
  then have b_cd: "b \<triangleright> \<Gamma> \<turnstile> c \<^bold>\<or> d" by (rule ir_disjI2)

  from ab and a_cd and b_cd show "\<Gamma> \<turnstile> c \<^bold>\<or> d" by (rule ir_disjE)
qed

(* destructive dilemma - disjunctive modus tollens *)
lemma ir_imp_dest: "\<Gamma> \<turnstile> \<^bold>\<not>c \<^bold>\<or> \<^bold>\<not>d \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> c \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> d \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b"
proof -
  assume cd: "\<Gamma> \<turnstile> \<^bold>\<not>c \<^bold>\<or> \<^bold>\<not>d" and ac: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> c" and bd: "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> d"

  from ac have nc_ac: "\<^bold>\<not>c \<triangleright> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> c" by (rule ir_wk1)
  have nc_nc: "\<^bold>\<not>c \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>c" by (rule ir_hyp)
  from nc_ac and nc_nc have "\<^bold>\<not>c \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_impE2)
  then have nc_ab: "\<^bold>\<not>c \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b" by (rule ir_disjI1)

  from bd have nd_bd: "\<^bold>\<not>d \<triangleright> \<Gamma> \<turnstile> b \<^bold>\<longrightarrow> d" by (rule ir_wk1)
  have nd_nd: "\<^bold>\<not>d \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>d" by (rule ir_hyp)
  from nd_bd and nd_nd have "\<^bold>\<not>d \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b" by (rule ir_impE2)
  then have nd_ab: "\<^bold>\<not>d \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b" by (rule ir_disjI2)

  from cd and nc_ab and nd_ab show "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b" by (rule ir_disjE)
qed

end


subsubsection "Biconditional"

locale cl_prop_iff = cl_prop_imp + cl_iff
begin

(* false-case rules *)

(* a few other good standard rules: https://en.wikipedia.org/wiki/List_of_rules_of_inference *)

end


(* wrap-up: all standard propositional rules including substitution *)
locale cl_prop = cl_prop_iff + trm_prop_istc


subsection "Minimalistic classical propositional logic built from negation and disjunction"

(* This locale represents a more minimalistic formulation of classical propositional logic,
   in which we assume that only logical negation and disjunction are considered primitive,
   while conjunction, implication, and biconditional are defined in terms of those. *)
locale cl_prop_minimal = entails_subm + trm_neg_istc + trm_or_istc + 
                         cl_struct + cl_neg + cl_disj
begin

(* negation *)
sublocale cl_prop_neg "(\<turnstile>)" trmNeg
  by (unfold_locales)

(* disjunction *)
sublocale cl_prop_disj "(\<turnstile>)" trmNeg "(\<^bold>\<or>)"
  by (unfold_locales)

(* conjunction *)
sublocale trm_and_def_istc trmNeg "(\<^bold>\<or>)"
  by (unfold_locales)
sublocale cl_prop_conj "(\<turnstile>)" trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)"
proof (unfold_locales)
  fix \<Gamma> a b
  assume a: "\<Gamma> \<turnstile> a" and b: "\<Gamma> \<turnstile> b"
  from a have a': "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_dnegI)
  from b have b': "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>b" by (rule ir_dnegI)
  from a' and b' have "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)" by (rule ir_disjI3)
  then show "\<Gamma> \<turnstile> a \<^bold>\<and> b" unfolding trmAnd_def .
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> a \<^bold>\<and> b"
  then have "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)" unfolding trmAnd_def .
  then have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a" by (rule ir_disjE2)
  then show "\<Gamma> \<turnstile> a" by (rule ir_dnegE)
next
  fix \<Gamma> a b
  assume "\<Gamma> \<turnstile> a \<^bold>\<and> b"
  then have "\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>\<not>a \<^bold>\<or> \<^bold>\<not>b)" unfolding trmAnd_def .
  then have "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>b" by (rule ir_disjE3)
  then show "\<Gamma> \<turnstile> b" by (rule ir_dnegE)
qed

(* implication *)
sublocale trm_imp_def_istc trmNeg trmOr
  by (unfold_locales)
sublocale cl_prop_imp "(\<turnstile>)" trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)"
proof (unfold_locales)
  fix \<Gamma> a b
  assume a_b: "a \<triangleright> \<Gamma> \<turnstile> b"
  then have a_ab: "a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule ir_disjI2)
  have "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_hyp)
  then have na_ab: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule ir_disjI1)
  from a_ab and na_ab have "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" by (rule ir_case)
  then show "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b" unfolding trmImp_def .
next
  fix \<Gamma> a b
  assume ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b" and a: "\<Gamma> \<turnstile> a"
  from ab have or: "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>\<or> b" unfolding trmImp_def .

  from a have na_a: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> a" by (rule ir_wk1)
  have na_na: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>a" by (rule ir_hyp)
  from na_na and na_a have na_b: "\<^bold>\<not>a \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_negE)

  have b_b: "b \<triangleright> \<Gamma> \<turnstile> b" by (rule ir_hyp)

  from or and na_b and b_b show "\<Gamma> \<turnstile> b" by (rule ir_disjE)
qed

(* biconditional *)
sublocale trm_iff_def_istc trmAnd trmImp
  by (unfold_locales)
(* Work around Isabelle locales quirk: we inherit the syntax in the above two cases
   apparently because the sublocale parameters are direct parameters to this locale.
   But one parameter for iff is only indirectly derived from this locale's parameters,
   so we apparently don't inherit the syntax and must hack slightly to get it back. *)
notation trmIff (infixr "\<^bold>\<longleftrightarrow>" 125)
sublocale cl_prop_iff "(\<turnstile>)" trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)" "(\<^bold>\<longleftrightarrow>)"
proof (unfold_locales)
  fix \<Gamma> a b
  assume a_b: "a \<triangleright> \<Gamma> \<turnstile> b" and b_a: "b \<triangleright> \<Gamma> \<turnstile> a"
  from a_b have ab: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b" by (rule ir_impI)
  from b_a have ba: "\<Gamma> \<turnstile> b \<^bold>\<longrightarrow> a" by (rule ir_impI)
  from ab and ba have "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a)" by (rule ir_conjI)
  then show "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b" unfolding trmIff_def .
next
  fix \<Gamma> a b
  assume iff: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b" and a: "\<Gamma> \<turnstile> a"
  from iff have "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a)" unfolding trmIff_def .
  then have ab: "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b)" by (rule ir_conjE1)
  from ab and a show "\<Gamma> \<turnstile> b" by (rule ir_impE)
next
  fix \<Gamma> a b
  assume iff: "\<Gamma> \<turnstile> a \<^bold>\<longleftrightarrow> b" and b: "\<Gamma> \<turnstile> b"
  from iff have "\<Gamma> \<turnstile> (a \<^bold>\<longrightarrow> b) \<^bold>\<and> (b \<^bold>\<longrightarrow> a)" unfolding trmIff_def .
  then have ba: "\<Gamma> \<turnstile> (b \<^bold>\<longrightarrow> a)" by (rule ir_conjE2)
  from ba and b show "\<Gamma> \<turnstile> a" by (rule ir_impE)
qed

(* wrap-up: cl_prop_minimal fully supports all the propositional operators in cl_prop *)
sublocale cl_prop "(\<turnstile>)" trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)" "(\<^bold>\<longleftrightarrow>)"
  by (unfold_locales)

end


subsection "Inference rules for equality (equals and not-equals)"

text "Again we first define the typical inference rules for equality and inequality
      purely piecemeal independently of any other operators."

(* a standard axiomatization of equality as an equivalence relation *)
locale cl_eq_axioms = entails + trm_imp + trm_eq +
  assumes ax_refl:  "\<emptyset> \<turnstile> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>0"                           (* equality: reflexivity *)
    and   ax_sym:   "\<emptyset> \<turnstile> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>1 \<^bold>= \<^bold>v\<^sub>0"               (* equality: symmetry *)
    and   ax_trans: "\<emptyset> \<turnstile> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>1 \<^bold>= \<^bold>v\<^sub>2 \<^bold>\<longrightarrow> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>2"   (* equality: transitivity *)

(* the standard inference rule for substituting equals for equals *)
locale cl_eq_subs = well_formed_formula + entails + trm_eq_istc +
  assumes ir_eq_subs:   "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>a]c \<Longrightarrow> wff c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>b]c"

(* a simplified version with the substitution variable constrained to be \<^bold>v\<^sub>0 *)
locale cl_eq_subs0 = well_formed_formula + entails + trm_eq_istc +
  assumes ir_eq_subs0:  "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>a]c \<Longrightarrow> wff c \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>b]c"

(* reflexivity, symmetry, and transitivity of equality *)
locale cl_eq_refl = entails + trm_eq +
  assumes ir_eq_refl:   "\<Gamma> \<turnstile> a \<^bold>= a"
locale cl_eq_sym = entails + trm_eq +
  assumes ir_eq_sym:    "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= a"
locale cl_eq_trans = entails + trm_eq +   (* derivable from cl_eq_subs *)
  assumes ir_eq_trans:  "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= c \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= c"

(* inference rules for equality *)
locale cl_eq_rules = cl_eq_subs + cl_eq_refl + cl_eq_sym

(* inference rules embodying the usual definition of not-equals *)
locale cl_neI = entails_eq + entails_neg +
  assumes ir_neI: "\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>= b) \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<noteq> b"
locale cl_neE = entails_eq + entails_neg +
  assumes ir_neE: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>= b)"
locale cl_neIE = cl_neI + cl_neE

(* inference rules for not-equals, typically derived using proof by contradiction *)
locale cl_ne_sym = entails + trm_ne +
  assumes ir_ne_sym: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>\<noteq> a"

locale cl_ne_rules = cl_neI + cl_neE

(* derive transitivity of equality from substitution of equals for equals *)
locale cl_eq_subs_wff = well_formed_term + entails_wff + trm_var_wft + trm_eq_wff + cl_eq_subs
begin

sublocale cl_eq_trans "(\<turnstile>)" "(\<^bold>=)"
proof (unfold_locales)
  fix \<Gamma> a b c
  assume ab: "\<Gamma> \<turnstile> a \<^bold>= b" and bc: "\<Gamma> \<turnstile> b \<^bold>= c"
  obtain i where fa: "fresh i a" and fb: "fresh i b" and fc: "fresh i c"
    using fresh_trm_ex3 by blast
  have w: "wff (a \<^bold>= \<^bold>vi)" using ab entails_wff by force
  from bc have "\<Gamma> \<turnstile> [i\<Zpinj>b](a \<^bold>= \<^bold>vi) \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>c](a \<^bold>= \<^bold>vi)"
    using w ir_eq_subs by blast
  then show "\<Gamma> \<turnstile> a \<^bold>= c"
    by (simp add: ab fa sub1_trm_fresh_eq)
qed

end


(* not-equals defined in the usual way via negation and equality *)
locale cl_ne_def = entails + trm_ne_def
begin
sublocale cl_neI entails trmEq trmNe trmNeg
  by (unfold_locales, simp add: trm_ne_def.trmNe_def)
sublocale cl_neE entails trmEq trmNe trmNeg
  by (unfold_locales, simp add: trm_ne_def.trmNe_def)
end

(* how to derive equality inference rules from the standard axiomatization of equality *)
locale cl_eq_axioms_rules = entails_subm + trm_imp_subm + trm_eq_subm + 
                            cl_struct + cl_imp + cl_eq_axioms
begin

(* expand the axioms into inference rules *)
lemma ir_eq_refl: "\<Gamma> \<turnstile> a \<^bold>= a"
proof -
  have "\<emptyset> \<turnstile> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>0" by (rule ax_refl)
  then have "[0\<mapsto>a]\<downharpoonright>\<emptyset> \<turnstile> [0\<mapsto>a]\<downharpoonright>(\<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>0)" by (rule entails_subm)
  then have refl: "\<emptyset> \<turnstile> a \<^bold>= a" by (simp add: emptyset_fset_def)
  from refl show "\<Gamma> \<turnstile> a \<^bold>= a" by (rule ir_wkempty)
qed

lemma ir_eq_sym: "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= a"
proof -
  assume eq: "\<Gamma> \<turnstile> a \<^bold>= b"
  have "\<emptyset> \<turnstile> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>1 \<^bold>= \<^bold>v\<^sub>0" by (rule ax_sym)
  then have "[0\<mapsto>a,1\<mapsto>b]\<downharpoonright>\<emptyset> \<turnstile> [0\<mapsto>a,1\<mapsto>b]\<downharpoonright>(\<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>1 \<^bold>= \<^bold>v\<^sub>0)" by (rule entails_subm)
  then have sym: "\<emptyset> \<turnstile> a \<^bold>= b \<^bold>\<longrightarrow> b \<^bold>= a" by (simp add: emptyset_fset_def)
  from sym have imp: "\<Gamma> \<turnstile> a \<^bold>= b \<^bold>\<longrightarrow> b \<^bold>= a" by (rule ir_wkempty)
  from imp and eq show "\<Gamma> \<turnstile> b \<^bold>= a" by (rule ir_impE)
qed

lemma ir_eq_trans: "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= c \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= c"
proof -
  assume ab: "\<Gamma> \<turnstile> a \<^bold>= b" and bc: "\<Gamma> \<turnstile> b \<^bold>= c"
  have "\<emptyset> \<turnstile> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>1 \<^bold>= \<^bold>v\<^sub>2 \<^bold>\<longrightarrow> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>2" by (rule ax_trans)
  then have "[0\<mapsto>a,1\<mapsto>b,2\<mapsto>c]\<downharpoonright>\<emptyset> \<turnstile> [0\<mapsto>a,1\<mapsto>b,2\<mapsto>c]\<downharpoonright>(\<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>1 \<^bold>= \<^bold>v\<^sub>2 \<^bold>\<longrightarrow> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>2)" 
    by (rule entails_subm)
  then have trans: "\<emptyset> \<turnstile> a \<^bold>= b \<^bold>\<longrightarrow> b \<^bold>= c \<^bold>\<longrightarrow> a \<^bold>= c" by (simp add: emptyset_fset_def)
  from trans have imp: "\<Gamma> \<turnstile> a \<^bold>= b \<^bold>\<longrightarrow> b \<^bold>= c \<^bold>\<longrightarrow> a \<^bold>= c" by (rule ir_wkempty)
  from imp and ab have imp': "\<Gamma> \<turnstile> b \<^bold>= c \<^bold>\<longrightarrow> a \<^bold>= c" by (rule ir_impE)
  from imp' and bc show "\<Gamma> \<turnstile> a \<^bold>= c" by (rule ir_impE)
qed

end

(* all rules for the full classical propositional logic with equality *)
locale cl_preq = well_formed_term + entails_wff +
                 cl_prop + cl_eq_rules + cl_eq_subs_wff + cl_ne_rules + trm_preq_subm
begin

lemma ir_ne_sym: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>\<noteq> a"
  by (meson ir_eq_sym ir_hyp ir_impE2 ir_impI ir_neE ir_neI)

(* In a system with not-equals elimination and classical negation introduction,
   the negation-based and equality-based formulations of consistency are equivalent *)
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
    (* XXX this is an abuse of the overly-weak typing in our current formulation;
       we should really use an assumption that "something exists" and use that something *)
    have eq: "\<Gamma> \<turnstile> p \<^bold>= p" by (simp add: ir_eq_refl)
    have ne: "\<Gamma> \<turnstile> p \<^bold>\<noteq> p" using ir_negE np p by blast
    then show "\<not> consistent_eq \<Gamma>" using consistent_eq_def eq by auto
  qed
  then show ?thesis by simp
qed

end


(* same but formulated more minimalistically based on disjunction, negation, and equality *)
locale cl_preq_minimal = well_formed_term + entails_wff +
                         cl_prop_minimal + cl_eq_rules + trm_eq_subm + trm_ne_def_subm +
                         trm_var_wft + trm_eq_wff
begin

sublocale cl_preq wft wff "(\<turnstile>)" trmNeg "(\<^bold>\<or>)" "(\<^bold>\<and>)" "(\<^bold>\<longrightarrow>)" "(\<^bold>\<longleftrightarrow>)" "(\<^bold>=)" "(\<^bold>\<noteq>)"
proof (unfold_locales, auto)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<noteq> b" by (simp add: trmNe_def)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>= b" by (simp add: trmNe_def)
qed

end


subsection "Inference rules for classical predicate logic (quantifiers)"

locale cl_exI = entails + trm_ex +
  assumes ir_exI: "\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b \<Longrightarrow> \<Gamma> \<turnstile> trmEx b"
locale cl_exE = entails + trm_ex +
  assumes ir_exE: "\<Gamma> \<turnstile> trmEx b \<Longrightarrow> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c \<Longrightarrow> \<Gamma> \<turnstile> c"
locale cl_ex = cl_exI + cl_exE

locale cl_allI = entails + trm_all +
  assumes ir_allI: "\<upharpoonleft>\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> trmAll b"
locale cl_allE = entails + trm_all +
  assumes ir_allE: "\<Gamma> \<turnstile> trmAll b \<Longrightarrow> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b"
locale cl_all = cl_allI + cl_allE

locale cl_pred = cl_ex + cl_all


subsection "Proof derivation rules for classical propositional logic"

text "The functions defined in this section should be provably primitive recursive.
      This development assumes that negation and disjunction are primitive operators."

(* Standard structural inference rules.
   We need reordering and contraction here because our hypotheses are lists not sets. *)
locale prf_cl_struct = prf_derives +
  assumes pr_hyp:     "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> a\<rbrakk>"
    and   pr_wk1:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"

(* negation *)
locale prf_cl_neg = prf_derives + trm_neg +
  assumes pr_negI:  "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>"
    and   pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>"

(* disjunction *)
locale prf_cl_disj = prf_derives + trm_or +
  assumes pr_disjI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
    and   pr_disjI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
    and   pr_disjE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

(* material implication *)
locale prf_cl_impI = prf_derives + trm_imp +
  assumes pr_impI: "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b\<rbrakk>"             (* deduction *)
locale prf_cl_impE = prf_derives + trm_imp +
  assumes pr_impE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk>"   (* modus ponens *)
locale prf_cl_imp = prf_cl_impI + prf_cl_impE

(* proof derivation rules to derive classical propositional logic from negation and disjunction *)
locale prf_cl_prop_rules = prf_cl_struct + prf_cl_neg + prf_cl_disj


subsection "Propositional logic in terms of proof derivation rules"

(* a full propositional logic based on the proof derivation rules for negation and disjunction *)
locale prf_cl_prop_minimal = prf_derives_subm + prf_derives_mono + prf_cl_prop_rules +
                             trm_neg_istc + trm_or_istc
begin

sublocale cl_struct entails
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

sublocale cl_neg "(\<turnstile>)" trmNeg
proof (unfold_locales)
  fix \<Gamma> a b
  show "a \<triangleright> \<Gamma> \<turnstile> b \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a"
  proof (elim entails_containsE)
    fix P1 P2
    assume v1: "valid P1" and c1: "P1 \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk>" and
           v2: "valid P2" and c2: "P2 \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>"
    from v1 and v2 have v': "valid (P1 @ P2)" by (rule valid_appendI)
    from c1 have c1': "P1 @ P2 \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk>" by (rule contains_append1)
    from c2 have c2': "P1 @ P2 \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>" by (rule contains_append2)
    from c1' and c2' have d': "P1 @ P2 \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>" by (rule pr_negI)
    from v' and d' show "\<Gamma> \<turnstile> \<^bold>\<not>a" by (rule entails_derivesI)
  qed
next
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a \<Longrightarrow> \<Gamma> \<turnstile> a"
    by (auto elim: entails_containsE intro: entails_derivesI pr_dnegE)
qed

sublocale cl_disj "(\<turnstile>)" "(\<^bold>\<or>)"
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
    from p1' and p2' and p3' have p': "P1 @ P2 @ P3 \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" by (rule pr_disjE)
    from v' and p' show "\<Gamma> \<turnstile> c" by (rule entails_derivesI)
  qed
qed

(* wrap-up: derive the full propositional logic in terms of entailment *)
sublocale cl_prop_minimal "(\<turnstile>)" trmNeg "(\<^bold>\<or>)"
  by (unfold_locales)

end


subsection "Proof derivation rules for equality and inequality"

(* equals *)
locale prf_cl_eq_refl = prf_derives + trm_eq + 
  assumes pr_eq_refl: "P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>"
begin
sublocale cl_eq_refl entails "(\<^bold>=)"
proof (unfold_locales)
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> a \<^bold>= a"
    using entails_derivesI pr_eq_refl valid.simps(1) by blast
qed
end

locale prf_cl_eq_sym = prf_derives + trm_eq + 
  assumes pr_eq_sym: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
begin
sublocale cl_eq_sym entails "(\<^bold>=)"
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= a" by (meson entails_containsE entails_derivesI pr_eq_sym)
qed
end

(* substitution of equals for equals *)
locale prf_cl_eq_subs = well_formed_formula + prf_derives_mono + trm_eq_istc + 
  assumes pr_eq_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> wff p \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]p\<rbrakk>"
begin
sublocale cl_eq_subs wff entails "(\<^bold>=)"
proof (unfold_locales)
  fix \<Gamma> a b i c
  show "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>a]c \<Longrightarrow> wff c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>b]c"
    by (meson entails_contains2E entails_derivesI pr_eq_subs)
qed
end

locale prf_cl_eq_subs0 = well_formed_formula + prf_derives_mono + trm_eq_istc + 
  assumes pr_eq_subs0: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0\<Zpinj>a]p\<rbrakk> \<Longrightarrow> wff p \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [0\<Zpinj>b]p\<rbrakk>"
begin
sublocale cl_eq_subs0 wff entails "(\<^bold>=)"
proof (unfold_locales)
  fix \<Gamma> a b i c
  show "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>a]c \<Longrightarrow> wff c \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>b]c"
    by (meson entails_contains2E entails_derivesI pr_eq_subs0)
qed
end

(* not-equals *)
locale prf_cl_neI = prf_derives + trm_eq + trm_ne + trm_neg + 
  assumes pr_neI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>= b)\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
begin
sublocale cl_neI entails "(\<^bold>=)" "(\<^bold>\<noteq>)" trmNeg
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<noteq> b" by (meson entails_containsE entails_derivesI pr_neI)
qed
end

locale prf_cl_neE = prf_derives + trm_eq + trm_ne + trm_neg + 
  assumes pr_neE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>= b)\<rbrakk>"
begin
sublocale cl_neE entails "(\<^bold>=)" "(\<^bold>\<noteq>)" trmNeg
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<^bold>= b" by (meson entails_containsE entails_derivesI pr_neE)
qed
end

locale prf_cl_ne_sym = prf_derives + trm_ne +
  assumes pr_ne_sym: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>\<noteq> a\<rbrakk>"
begin
sublocale cl_ne_sym entails "(\<^bold>\<noteq>)"
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>\<noteq> a" by (meson entails_containsE entails_derivesI pr_ne_sym)
qed
end

locale prf_cl_ne_rules = prf_cl_neI + prf_cl_neE  (* ne_sym is readily derivable *)


subsection "Sobociński's minimalist axiomatization of classical logic"

locale prf_clax = prf_cl_struct + prf_derives_sub1 + trm_neg_istc + trm_imp_istc + prf_cl_impE +
  assumes pr_cl_sobo1: "P \<D>\<lbrakk>\<emptyset> \<turnstile> (\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1) \<^bold>\<longrightarrow> \<^bold>\<not>\<^bold>v1 \<^bold>\<longrightarrow> (\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v2)\<rbrakk>"
    and   pr_cl_sobo2: "P \<D>\<lbrakk>\<emptyset> \<turnstile> \<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1 \<^bold>\<longrightarrow> \<^bold>v2 \<^bold>\<longrightarrow> \<^bold>v0\<rbrakk>"
    and   pr_cl_sobo3: "P \<D>\<lbrakk>\<emptyset> \<turnstile> (\<^bold>\<not>\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1) \<^bold>\<longrightarrow> (\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1) \<^bold>\<longrightarrow> \<^bold>v1\<rbrakk>"
begin

lemma ir_sobo1: "\<Gamma> \<turnstile> a \<^bold>\<longrightarrow> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<longrightarrow> c"
proof -
  have "\<emptyset> \<turnstile> (\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1) \<^bold>\<longrightarrow> \<^bold>\<not>\<^bold>v1 \<^bold>\<longrightarrow> (\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v2)"
    using entails_derivesI pr_cl_sobo1 valid.simps(1) by presburger
  then have "[2\<Zpinj>c][1\<Zpinj>b][0\<Zpinj>a]\<emptyset> \<turnstile> [2\<Zpinj>c][1\<Zpinj>b][0\<Zpinj>a]((\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1) \<^bold>\<longrightarrow> \<^bold>\<not>\<^bold>v1 \<^bold>\<longrightarrow> (\<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v2))"
    oops
(*
  then have "\<emptyset> \<turnstile> [2\<Zpinj>c][1\<Zpinj>b]((a \<^bold>\<longrightarrow> \<^bold>v1) \<^bold>\<longrightarrow> (\<^bold>\<not>\<^bold>v1 \<^bold>\<longrightarrow> (a \<^bold>\<longrightarrow> \<^bold>v2)))" by (simp add: sub1_var_ne)
  then have "\<emptyset> \<turnstile> [2\<Zpinj>c][1\<Zpinj>b]((a \<^bold>\<longrightarrow> \<^bold>v1) \<^bold>\<longrightarrow> (\<^bold>\<not>\<^bold>v1 \<^bold>\<longrightarrow> (a \<^bold>\<longrightarrow> \<^bold>v2)))" by (simp add: sub1_var_ne)
*)
 (* we really need multi-variable substitution already to make instantiation convenient *)

(* ... *)

end


subsection "Modeling of propositional logic proof derivation rules"

(* standard classical model for the structural rules *)
locale prf_cl_model_struct = model_true
begin

(* proof by hypothesis preserves truth *)
lemma jt_hyp [intro]: "pt P \<Longrightarrow> jt (a \<triangleright> \<Gamma>) a"
proof (intro jtI)
  fix A
  assume pt: "pt P" and hs: "hsat A (a \<triangleright> \<Gamma>)"
  then show "tsat A a" by (elim hsatE, auto)
qed

(* weakening preserves truth *)
lemma jt_wk1 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> jt (a \<triangleright> \<Gamma>) c"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" and hs: "hsat A (a \<triangleright> \<Gamma>)"
  then have "hsat A \<Gamma>" by (intro hsatI, auto elim: hsatE)
  with pt and c show "tsat A c" by (elim pjtE)
qed

end


(* standard classical model for negation *)
locale prf_cl_model_neg = model_true + trm_neg +
  assumes tsat_neg: "tsat A (\<^bold>\<not>a) = (\<not>tsat A a)"
begin

(* negation introduction preserves truth *)
lemma jt_negI: "pt P \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>\<not>a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and b: "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk>" and nb: "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>" and hs: "hsat A \<Gamma>"
  show "tsat A (\<^bold>\<not>a)"
  proof (cases "tsat A a")
    assume "tsat A a"
    with hs have hs': "hsat A (a \<triangleright> \<Gamma>)" by (intro hsat_insert)
    from pt and b and hs' have sb: "tsat A b" by (elim pjtE)
    from pt and nb and hs' have snb: "tsat A (\<^bold>\<not>b)" by (elim pjtE)
    from sb and snb show "tsat A (\<^bold>\<not>a)" by (simp add: tsat_neg)
  next
    assume "\<not>tsat A a"
    then show "tsat A (\<^bold>\<not>a)" by (simp add: tsat_neg)
  qed
qed

(* double-negation elimination preserves truth *)
lemma jt_dnegE: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> jt \<Gamma> a"
proof (intro jtI)
  fix A
  assume pt: "pt P" and dn: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and dn and hs have "tsat A (\<^bold>\<not>\<^bold>\<not>a)" by (elim pjtE)
  then show "tsat A a" by (simp add: tsat_neg)
qed

end


(* standard classical model for disjunction *)
locale prf_cl_model_or = model_or
begin

(* disjunction introduction rules preserve truth *)
lemma jt_disjI1 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> jt \<Gamma> (a \<^bold>\<or> b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and a: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and a and hs have "tsat A a" by (elim pjtE)
  then show "tsat A (a \<^bold>\<or> b)" by (simp add: tsat_or)
qed

lemma jt_disjI2 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> jt \<Gamma> (a \<^bold>\<or> b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and a: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and a and hs have "tsat A b" by (elim pjtE)
  then show "tsat A (a \<^bold>\<or> b)" by (simp add: tsat_or)
qed

(* disjunction elimination preserves truth *)
lemma jt_disjE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> jt \<Gamma> c"
proof (intro jtI)
  fix A
  assume pt: "pt P" and or: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>" and a: "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" and b: "P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" and
         hs: "hsat A \<Gamma>"
  from pt and or and hs have "tsat A (a \<^bold>\<or> b)" by (elim pjtE)
  then have "tsat A a \<or> tsat A b" by (simp add: tsat_or)
  then show "tsat A c"
  proof (elim disjE)
    assume "tsat A a"
    with hs have hs': "hsat A (a \<triangleright> \<Gamma>)" by (intro hsat_insert)
    from pt and a and hs' show "tsat A c" by (elim pjtE)
  next
    assume "tsat A b"
    with hs have hs': "hsat A (b \<triangleright> \<Gamma>)" by (intro hsat_insert)
    from pt and b and hs' show "tsat A c" by (elim pjtE)
  qed
qed

end


(* wrap up: truth preservation for the full classical propositional logic *)
locale prf_cl_model_prop = prf_cl_model_struct + prf_cl_model_neg + prf_cl_model_or


subsection "Proof derivation rules for propositional logic with equality"

text "At this level we don't bother with axioms but go straight to inference rules.
      These formulations assume that equality is a primitive operator."

(* the standard inference rule for substituting equals for equals *)
locale prf_eq_subs = prf_derives + trm_eq +
  assumes pr_eq_subs:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]c\<rbrakk>"
locale prf_eq_subs0 = prf_derives + trm_eq +
  assumes pr_eq_subs0:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0\<Zpinj>a]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [0\<Zpinj>b]c\<rbrakk>"

(* inference rules for equality as an equivalence relation, typically derived *)
locale prf_eq_rules = prf_derives + trm_eq +
  assumes pr_eq_refl:   "P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>"
    and   pr_eq_sym:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
    and   pr_eq_trans:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>"

(* proof derivation rules sufficient to derive classical propositional logic with equality *)
locale prf_cl_preq_rules = prf_cl_prop_rules + prf_eq_subs + prf_eq_rules

(* derive propositional logic with equality from a minimal set of proof derivation rules *)
locale prf_cl_preq_minimal = well_formed_term + prf_derives_wff +
                             prf_cl_prop_minimal + prf_cl_preq_rules +
                             trm_neg_istc + trm_eq_istc +
                             trm_var_wft + trm_eq_wff
begin

sublocale trm_ne_def_istc trmNeg trmEq
  by (unfold_locales)

sublocale cl_eq_subs wff "(\<turnstile>)" "(\<^bold>=)"
proof (unfold_locales)
  fix \<Gamma> a b i c
  show "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>a]c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>b]c"
  proof (elim entails_containsE)
    fix P1 P2
    assume v1: "valid P1" and p1: "P1 \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and 
           v2: "valid P2" and p2: "P2 \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]c\<rbrakk>"
    from v1 and v2 have v': "valid (P1 @ P2)" by (rule valid_appendI)
    from p1 have p1': "P1 @ P2 \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" by (simp)
    from p2 have p2': "P1 @ P2 \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]c\<rbrakk>" by (simp)
    from p1' and p2' have p': "P1 @ P2 \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]c\<rbrakk>" by (rule pr_eq_subs)
    from v' and p' show "\<Gamma> \<turnstile> [i\<Zpinj>b]c" by (rule entails_derivesI)
  qed
qed

sublocale cl_eq_rules wff "(\<turnstile>)" "(\<^bold>=)"
proof (unfold_locales)
  fix \<Gamma> a
  have "[] \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>" by (rule pr_eq_refl)
  then show "\<Gamma> \<turnstile> a \<^bold>= a"
    by (intro entails_derivesI, auto)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>= a"
    by (auto elim: entails_containsE intro: entails_derivesI pr_eq_sym)
qed

sublocale cl_ne_rules "(\<turnstile>)" "(\<^bold>=)" "(\<^bold>\<noteq>)" trmNeg
  by (simp add: cl_neE_def cl_neI.intro cl_ne_rules_def trm_ne_def.trmNe_def)

(* wrap-up: derive the full propositional logic with equality *)
sublocale cl_preq_minimal wft wff "(\<turnstile>)" trmNeg "(\<^bold>\<or>)" "(\<^bold>=)"
  by (unfold_locales, auto)

end


(* this locale provides a fixed derives predicate defining a concrete set of
   proof derivation rules for classical logic with equality
   (though this could be minimized further if we wanted to) *)
locale prf_cl_preq_derives = trm_neg_istc + trm_or_istc + trm_eq_istc
begin

inductive derives :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<D>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    pr_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>M\<downharpoonright>\<Gamma> \<turnstile> M\<downharpoonright>c\<rbrakk>"
  | pr_hyp: "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> a\<rbrakk>"
  | pr_wk1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"
  | pr_negI:  "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>"
  | pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>"
  | pr_disjI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_eq_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]c\<rbrakk> \<Longrightarrow> wff c \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]c\<rbrakk>"
  | pr_eq_refl: "P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>"
  | pr_eq_sym:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
  | pr_eq_trans: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>"

(* prove that proof derivation is monotonic (judgments may be added to proofs), as required *)
sublocale prf_derives_mono derives
proof (unfold_locales)
  fix P P' H c
  show "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> set P \<subseteq> set P' \<Longrightarrow> P' \<D>\<lbrakk>H \<turnstile> c\<rbrakk>"
    by (cases rule: derives.cases, auto intro: derives.intros)
qed

(* just need wft and wff notions to get this working again...

sublocale prf_derives_wff wff derives
  sorry (* XXX
proof (unfold_locales)
qed
*)

(* XXX wft *)

(* import the full propositional logic with equality *)
sublocale prf_cl_prop_minimal derives trmNeg trmOr
  by (unfold_locales, auto intro: derives.intros)
sublocale prf_cl_preq_minimal wft wff derives trmNeg trmOr trmEq
  by (unfold_locales, auxto intro: derives.intros)
*)

end


subsection "Modeling of propositional logic with equality"

(*
(* the standard inference rule for substituting equals for equals *)
locale prf_eq_subs = prf_derives + trm_eq +
  assumes pr_eq_subs:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vi\<mapsto>a]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vi\<mapsto>b]\<downharpoonright>c\<rbrakk>"

(* inference rules for equality as an equivalence relation, typically derived *)
locale prf_eq_rules = prf_derives + trm_eq +
  assumes pr_eq_refl:   "P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>"
    and   pr_eq_sym:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
    and   pr_eq_trans:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>"
*)

(* standard  model for equality *)
locale prf_cl_model_eq = model_true + model_subm + trm_eq +
  assumes tsat_eq: "tsat A (a \<^bold>= b) \<longleftrightarrow> (val A a = val A b)"
begin

(* reflexivity of equality preserves truth *)
lemma jt_eq_refl: "pt P \<Longrightarrow> jt \<Gamma> (a \<^bold>= a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and hs: "hsat A \<Gamma>"
  then show "tsat A (a \<^bold>= a)" by (simp add: tsat_eq)
qed

(* symmetry of equality preserves truth *)
lemma jt_eq_sym: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> jt \<Gamma> (b \<^bold>= a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have "tsat A (a \<^bold>= b)" by (elim pjtE)
  then show "tsat A (b \<^bold>= a)" by (simp add: tsat_eq)
qed

(* transitivity of equality preserves truth *)
lemma jt_eq_trans: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> jt \<Gamma> (a \<^bold>= c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and bc: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sab: "tsat A (a \<^bold>= b)" by (elim pjtE)
  from pt and bc and hs have sbc: "tsat A (b \<^bold>= c)" by (elim pjtE)
  from sab and sbc show "tsat A (a \<^bold>= c)" by (simp add: tsat_eq)
qed

(* substitution of equals for equals preserves truth *)
lemma jt_eq_subs: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>a]\<downharpoonright>p\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<mapsto>b]\<downharpoonright>p)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and pa: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>a]\<downharpoonright>p\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sab: "tsat A (a \<^bold>= b)" by (elim pjtE)
  then have "val A a = val A b" by (simp add: tsat_eq)
  then have eq: "subm_asn [i\<mapsto>a] A = subm_asn [i\<mapsto>b] A" using subm_asn_def by fastforce
  from pt and pa and hs have spa: "tsat A ([i\<mapsto>a]\<downharpoonright>p)" by (elim pjtE)
  then have "tsat (subm_asn [i\<mapsto>a] A) p" by (simp add: val_subm_asn_trm)
  then have "tsat (subm_asn [i\<mapsto>b] A) p" by (simp add: eq)
  then show "tsat A ([i \<mapsto> b] \<downharpoonright> p)" by (simp add: val_subm_asn_trm)
qed

end


subsection "Proof derivation rules for classical predicate logic with quantifiers"

locale prf_cl_exI = prf_derives + trm_ex +
  assumes pr_exI: "P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmEx b\<rbrakk>"

locale prf_cl_exE = prf_derives + trm_ex +
  assumes pr_exI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmEx b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

locale prf_cl_ex = prf_cl_exI + prf_cl_exE

locale prf_cl_allI = prf_derives + trm_all +
  assumes pr_allI: "P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmAll b\<rbrakk>"

locale prf_cl_allE = prf_derives + trm_all +
  assumes pr_allE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmAll b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>a]\<downharpoonright>b\<rbrakk>"

locale prf_cl_all = prf_cl_allI + prf_cl_allE

locale prf_cl_pred = prf_derives_mono + prf_cl_ex + prf_cl_all
begin

sublocale cl_pred entails trmEx trmAll
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<upharpoonleft>\<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> b \<Longrightarrow> \<Gamma> \<turnstile> trmEx b"
    by (metis entails_containsE entails_derivesI prf_cl_exI_axioms prf_cl_exI_def)
next
  fix \<Gamma> b c
  show "\<Gamma> \<turnstile> trmEx b \<Longrightarrow> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c \<Longrightarrow> \<Gamma> \<turnstile> c"
  proof (elim entails_containsE)
    fix Pb Pc
    assume vb: "valid Pb" and pb: "Pb \<C>\<lbrakk>\<Gamma> \<turnstile> trmEx b\<rbrakk>" and 
           vc: "valid Pc" and pc: "Pc \<C>\<lbrakk>b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c\<rbrakk>"
    have v: "valid (Pb@Pc)" by (simp add: valid_appendI vb vc)
    have pb': "Pb@Pc \<C>\<lbrakk>\<Gamma> \<turnstile> trmEx b\<rbrakk>" using pb by auto
    have pc': "Pb@Pc \<C>\<lbrakk>b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c\<rbrakk>" using pc by auto
    then show "\<Gamma> \<turnstile> c"
      using entails_derivesI pb' pr_exI v by blast
  qed
next
  fix \<Gamma> b
  show "\<upharpoonleft>\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> trmAll b"
    by (meson entails_containsE entails_derivesI pr_allI)
next
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> trmAll b \<Longrightarrow> \<upharpoonleft>\<Gamma> \<turnstile> [0 \<mapsto> a] \<downharpoonright> b"
    by (metis entails_containsE entails_derivesI prf_cl_allE.pr_allE prf_cl_allE_axioms)
qed


end (* prf_cl_pred *)

end