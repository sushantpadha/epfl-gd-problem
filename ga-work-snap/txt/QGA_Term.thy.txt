section "Injection of quantified GA syntax into the generic term syntax"

theory QGA_Term
  imports QGA_Syntax Syntax_Logic Arithmetic
begin

context qga
begin

abbreviation opr0     :: opr where "opr0 \<equiv> \<lbrace>to0\<rbrace>"
abbreviation oprSuc   :: opr where "oprSuc \<equiv> \<lbrace>toSuc\<rbrace>"
abbreviation oprPred  :: opr where "oprPred \<equiv> \<lbrace>toPred\<rbrace>"
abbreviation oprIf    :: opr where "oprIf \<equiv> \<lbrace>toIf\<rbrace>"
abbreviation oprApp   :: opr where "oprApp \<equiv> \<lbrace>toApp\<rbrace>"
abbreviation oprEq    :: opr where "oprEq \<equiv> \<lbrace>toEq\<rbrace>"
abbreviation oprNot   :: opr where "oprNot \<equiv> \<lbrace>toNot\<rbrace>"
abbreviation oprOr    :: opr where "oprOr \<equiv> \<lbrace>toOr\<rbrace>"
abbreviation oprAll   :: opr where "oprAll \<equiv> \<lbrace>toAll\<rbrace>"

(* recursive function injecting the tm type into generic trm syntax *)
fun tm_to_trm :: "tm \<Rightarrow> trm" where
    "tm_to_trm (tmVar v) = trmVar v"
  | "tm_to_trm (tm0) = trmOpr \<lbrace>to0\<rbrace> 0 []"
  | "tm_to_trm (tmSuc a) = trmOpr \<lbrace>toSuc\<rbrace> 0 [tm_to_trm a]"
  | "tm_to_trm (tmPred a) = trmOpr \<lbrace>toPred\<rbrace> 0 [tm_to_trm a]"
  | "tm_to_trm (tmIf c a b) = trmOpr \<lbrace>toIf\<rbrace> 0 [tm_to_trm c,tm_to_trm a,tm_to_trm b]"
  | "tm_to_trm (tmApp f b) = trmOpr \<lbrace>toApp\<rbrace> 0 [tm_to_trm f,tm_to_trm b]"
  | "tm_to_trm (tmEq a b) = trmOpr \<lbrace>toEq\<rbrace> 0 [tm_to_trm a,tm_to_trm b]"
  | "tm_to_trm (tmNot p) = trmOpr \<lbrace>toNot\<rbrace> 0 [tm_to_trm p]"
  | "tm_to_trm (tmOr p q) = trmOpr \<lbrace>toOr\<rbrace> 0 [tm_to_trm p,tm_to_trm q]"
  | "tm_to_trm (tmAll p) = trmOpr \<lbrace>toAll\<rbrace> 1 [tm_to_trm p]"

(* recognize well-formed terms in the range of this injection *)
definition wft :: "trm \<Rightarrow> bool" where "wft t \<equiv> t \<in> range tm_to_trm"
definition wff :: "trm \<Rightarrow> bool" where "wff t \<equiv> wft t"

(* our inverse conversions yields the bottom term given out-of-range inputs *)
definition tm_of_trm :: "trm \<Rightarrow> tm" where
  "tm_of_trm t \<equiv> if wft t then the_inv tm_to_trm t else tmBot"


(* these constitute BGA's notion of well-formed term and formula, respectively *)
sublocale well_formed_predterm wft wff
  by (unfold_locales, simp add: wff_def)


subsection "Injectiveness"

lemma tm_to_trm_inj: "tm_to_trm a = tm_to_trm b \<Longrightarrow> a = b"
proof (induction a arbitrary: b)
  fix i b
  show "tm_to_trm (tmVar i) = tm_to_trm b \<Longrightarrow> tmVar i = b" by (cases b, auto)
next
  fix b
  show "tm_to_trm tm0 = tm_to_trm b \<Longrightarrow> tm0 = b" by (cases b, auto)
next
  fix a b
  show "(\<And>b. tm_to_trm a = tm_to_trm b \<Longrightarrow> a = b) \<Longrightarrow>
           tm_to_trm (tmSuc a) = tm_to_trm b \<Longrightarrow> tmSuc a = b" by (cases b, auto)
next
  fix a b
  show "(\<And>b. tm_to_trm a = tm_to_trm b \<Longrightarrow> a = b) \<Longrightarrow>
           tm_to_trm (tmPred a) = tm_to_trm b \<Longrightarrow> tmPred a = b" by (cases b, auto)
next
  fix a1 a2 a3 b
  show "(\<And>b. tm_to_trm a1 = tm_to_trm b \<Longrightarrow> a1 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm a2 = tm_to_trm b \<Longrightarrow> a2 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm a3 = tm_to_trm b \<Longrightarrow> a3 = b) \<Longrightarrow>
       tm_to_trm (tmIf a1 a2 a3) = tm_to_trm b \<Longrightarrow> tmIf a1 a2 a3 = b" by (cases b, auto)
next
  fix a1 a2 b
  show "(\<And>b. tm_to_trm a1 = tm_to_trm b \<Longrightarrow> a1 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm a2 = tm_to_trm b \<Longrightarrow> a2 = b) \<Longrightarrow>
       tm_to_trm (tmApp a1 a2) = tm_to_trm b \<Longrightarrow> tmApp a1 a2 = b" by (cases b, auto)
next
  fix a1 a2 b
  show "(\<And>b. tm_to_trm a1 = tm_to_trm b \<Longrightarrow> a1 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm a2 = tm_to_trm b \<Longrightarrow> a2 = b) \<Longrightarrow>
       tm_to_trm (tmEq a1 a2) = tm_to_trm b \<Longrightarrow> tmEq a1 a2 = b" by (cases b, auto)
next
  fix a b
  show "(\<And>b. tm_to_trm a = tm_to_trm b \<Longrightarrow> a = b) \<Longrightarrow>
           tm_to_trm (tmNot a) = tm_to_trm b \<Longrightarrow> tmNot a = b" by (cases b, auto)
next
  fix a1 a2 b
  show "(\<And>b. tm_to_trm a1 = tm_to_trm b \<Longrightarrow> a1 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm a2 = tm_to_trm b \<Longrightarrow> a2 = b) \<Longrightarrow>
       tm_to_trm (tmOr a1 a2) = tm_to_trm b \<Longrightarrow> tmOr a1 a2 = b" by (cases b, auto)
next
  fix a b
  show "(\<And>b. tm_to_trm a = tm_to_trm b \<Longrightarrow> a = b) \<Longrightarrow>
           tm_to_trm (tmAll a) = tm_to_trm b \<Longrightarrow> tmAll a = b" by (cases b, auto)
qed


lemma inj_tm_to_trm: "inj tm_to_trm" by (simp add: tm_to_trm_inj injI)

(* bijectiveness *)
lemma tm_of_to_trm [simp]: "tm_of_trm (tm_to_trm t) = t"
  by (simp add: inj_tm_to_trm wft_def the_inv_f_f tm_of_trm_def)
lemma tm_to_of_trm: "wft t \<Longrightarrow> tm_to_trm (tm_of_trm t) = t"
  by (simp add: f_the_inv_into_f inj_tm_to_trm wft_def tm_of_trm_def)
lemma bij_betw_tm_to_trm: "bij_betw tm_to_trm UNIV {t. wft t}"
  by (simp add: inj_on_imp_bij_betw inj_tm_to_trm wft_def)


subsection "Tests for well-formed BGA terms and formulas"

lemma wftI: "t = tm_to_trm t' \<Longrightarrow> wft t" by (simp add: wft_def)
lemma wftE: "wft t \<Longrightarrow> (\<And>t'. t = tm_to_trm t' \<Longrightarrow> P) \<Longrightarrow> P" by (metis tm_to_of_trm)

lemma wft_var: "wft (\<^bold>vi)" by (metis wft_def range_eqI tm_to_trm.simps(1))

lemma wft_opr: "wft (trmOpr op 0 T) \<Longrightarrow> \<forall>t\<in>set T. wft t"
proof (elim wftE)
  fix t'
  show "trmOpr op 0 T = tm_to_trm t' \<Longrightarrow> \<forall>t\<in>set T. wft t"
    by (cases t', auto intro: wftI)
qed

end


(* instantiate the tm and fm types as trm collections,
   so we'll get the use of functions like free, lift, etc. *)
instantiation qga.tm :: trms begin
definition trms_qga_tm_def: "trms t \<equiv> {qga.tm_to_trm t}"
definition trms_map_qga_tm_def:
  "trms_map f t \<equiv> qga.tm_of_trm (trms_map f (qga.tm_to_trm t))"
instance proof qed
end


subsection "Closed formulation of the operators for grounded arithmetic"

(* our formulation of GA assumes a fixed list of recursive definitions *)
(* XXX make this instead refine the bgat_dfns_wf locale and define dfns instead of assuming it? *)

context qga
begin

(* term constructors for the primitive operators *)
sublocale trm_nat_zero_prim opr0 .
sublocale trm_nat_suc_prim oprSuc .
sublocale trm_nat_pred_prim oprPred .
sublocale trm_eq_prim oprEq .
sublocale trm_if_prim oprIf .
sublocale trm_app_prim oprApp .
sublocale trm_neg_prim oprNot .
sublocale trm_or_prim oprOr .
sublocale trm_all_prim oprAll .

(* recover lost HOL convenience notation *)
notation trm0 ("\<^bold>0")
notation trmSuc ("\<^bold>S _" [191] 190)
notation trmPred ("\<^bold>P _" [191] 190)
notation trmEq (infix "\<^bold>=" 150)
notation trmIf ("_ \<^bold>? _ \<^bold>: _" [101,100,100] 100)
notation trmApp ("_\<^bold>[_\<^bold>]" [196,0] 195)
notation trmNeg ("\<^bold>\<not>_" [140] 140)
notation trmOr (infixr "\<^bold>\<or>" 130)

(* non-primitive operators based on the above primitives *)
sublocale trm_nat_cons_istc trm0 trmSuc by (unfold_locales)
notation trm_num ("\<^bold>n_" [191] 190)

sublocale trm_type_nat_def_istc trmEq by (unfold_locales)
notation trmNat ("_ \<^bold>N" [101] 100)

(* the unequals operator \<noteq> is defined non-primitively as "not equals" in QGA,
   unlike in BGA where unequals is primitive *)
sublocale trm_ne_def trmNeg trmEq .
notation trmNe (infix "\<^bold>\<noteq>" 150)

(* the boolean true and false constants *)
sublocale trm_bool_def_nat trm0 trmEq trmNe .

(* the existential quantifier defined in terms of the universal quantifier *)
sublocale trm_ex_def trmAll trmNeg .

(* standard BGA term representing an unconditionally nonterminating computation,
   by invoking the standard step function \<lbrace>sfiBot\<rbrace>=0 that always returns zero *)
definition trmBot :: trm ("\<^bold>\<bottom>") where "\<^bold>\<bottom> \<equiv> (\<^bold>n\<lbrace>sfiBot\<rbrace>)\<^bold>[\<^bold>0\<^bold>]"

lemma trmBot_eq: "trmBot = \<^bold>0\<^bold>[\<^bold>0\<^bold>]"
  by (simp add: encode_sfiBot trmBot_def)

(* reverse conversions for individual primitive constructors *)
lemma tm_of_trm_var [simp]: "tm_of_trm (trmVar v) = tmVar v"
  by (metis tm_to_trm.simps(1) tm_of_to_trm)
lemma tm_of_trm_nil [simp]: "tm_of_trm (\<^bold>0) = tm0"
  by (metis tm_to_trm.simps(2) tm_of_to_trm trm0_def)
lemma tm_of_trm_suc: "wft t \<Longrightarrow> tm_of_trm (\<^bold>S t) = tmSuc (tm_of_trm t)"
  by (metis qga.tm_to_trm.simps(3) tm_of_to_trm tm_to_of_trm trmSuc_def)
lemma tm_of_trm_pred: "wft t \<Longrightarrow> tm_of_trm (\<^bold>P t) = tmPred (tm_of_trm t)"
  by (metis qga.tm_to_trm.simps(4) tm_of_to_trm trmPred_def wftE)
lemma tm_of_trm_if: "wft c \<Longrightarrow> wft a \<Longrightarrow> wft b
                      \<Longrightarrow> tm_of_trm (c \<^bold>? a \<^bold>: b) = tmIf (tm_of_trm c) (tm_of_trm a) (tm_of_trm b)"
  by (metis qga.tm_to_trm.simps(5) tm_to_of_trm tm_to_trm_inj trm_if_prim.trmIf_def
      wftI)
lemma tm_of_trm_app: "wft f \<Longrightarrow> wft a \<Longrightarrow> tm_of_trm (f\<^bold>[a\<^bold>]) = tmApp (tm_of_trm f) (tm_of_trm a)"
  by (metis qga.tm_to_trm.simps(6) tm_of_to_trm tm_to_of_trm trmApp_def)
lemma tm_of_trm_eq: "wft a \<Longrightarrow> wft b \<Longrightarrow> tm_of_trm (a \<^bold>= b) = tmEq (tm_of_trm a) (tm_of_trm b)"
  by (metis qga.tm_to_trm.simps(7) tm_of_to_trm tm_to_of_trm trmEq_def)
lemma tm_of_trm_not: "wft p \<Longrightarrow> tm_of_trm (\<^bold>\<not>p) = tmNot (tm_of_trm p)"
  by (metis qga.tm_to_trm.simps(8) tm_of_to_trm tm_to_of_trm trmNeg_def)
lemma tm_of_trm_or: "wft p \<Longrightarrow> wft q \<Longrightarrow> tm_of_trm (p \<^bold>\<or> q) = tmOr (tm_of_trm p) (tm_of_trm q)"
  by (metis qga.tm_to_trm.simps(9) tm_of_to_trm tm_to_of_trm trmOr_def)
lemma tm_of_trm_all: "wft p \<Longrightarrow> tm_of_trm (trmAll p) = tmAll (tm_of_trm p)"
  by (metis qga.tm_to_trm.simps(10) tm_of_to_trm tm_to_of_trm trmAll_def)

(* wft predicates for individual constructors *)
lemma wft_0: "wft (\<^bold>0)"
  by (metis tm_to_trm.simps(2) trm0_def wftI)

lemma wft_suc: "wft (\<^bold>S t) \<longleftrightarrow> wft t"
  by (metis list.set_intros(1) qga.tm.distinct(39) tmBot_def tm_of_trm_def tm_of_trm_suc
      trm_nat_suc_prim.trmSuc_def wft_opr)

lemma wft_pred: "wft (\<^bold>P t) \<longleftrightarrow> wft t"
  by (metis wftI wft_opr list.set_intros(1) tm_to_of_trm tm_to_trm.simps(4)
      trm_nat_pred_prim.trmPred_def)

lemma wft_if: "wft (c \<^bold>? a \<^bold>: b) \<longleftrightarrow> wft c \<and> wft a \<and> wft b"
proof (intro iffI)
  show "wft c \<and> wft a \<and> wft b \<Longrightarrow> wft (c \<^bold>? a \<^bold>: b)"
    by (metis tm.simps(70) tmBot_def tm_of_trm_def tm_of_trm_if)
next
  assume "wft (c \<^bold>? a \<^bold>: b)"
  then have "\<forall>t\<in>set [c,a,b]. wft t" by (metis wft_opr trmIf_def)
  then show "wft c \<and> wft a \<and> wft b" by simp
qed

lemma wft_app: "wft (f\<^bold>[a\<^bold>]) \<longleftrightarrow> wft f \<and> wft a"
proof (intro iffI)
  show "wft f \<and> wft a \<Longrightarrow> wft (f\<^bold>[a\<^bold>])"
    by (metis qga.tm_to_trm.simps(6) trm_app_prim.trmApp_def wftE wftI)
next
  assume "wft (f\<^bold>[a\<^bold>])"
  then have "\<forall>t\<in>set [f,a]. wft t" by (metis wft_opr trmApp_def)
  then show "wft f \<and> wft a" by simp
qed

lemma wft_eq: "wft (a \<^bold>= b) \<longleftrightarrow> wft a \<and> wft b"
proof (intro iffI)
  show "wft a \<and> wft b \<Longrightarrow> wft (a \<^bold>= b)"
    by (metis qga.tm.distinct(71) tmBot_def tm_of_trm_def tm_of_trm_eq)
next
  assume "wft (a \<^bold>= b)"
  then have "\<forall>t\<in>set [a,b]. wft t" by (metis wft_opr trmEq_def)
  then show "wft (a \<^bold>= b) \<Longrightarrow> wft a \<and> wft b" by simp
qed

lemma wft_not: "wft (\<^bold>\<not>a) \<longleftrightarrow> wft a"
  by (metis list.set_intros(1) qga.tm.distinct(73) tmBot_def tm_of_trm_def tm_of_trm_not
      trm_neg_prim.trmNeg_def wft_opr)

lemma wft_or: "wft (a \<^bold>\<or> b) \<longleftrightarrow> wft a \<and> wft b"
proof (intro iffI)
  show "wft a \<and> wft b \<Longrightarrow> wft (a \<^bold>\<or> b)"
    by (metis qga.tm.distinct(75) tmBot_def tm_of_trm_def tm_of_trm_or)
next
  assume "wft (a \<^bold>\<or> b)"
  then have "\<forall>t\<in>set [a,b]. wft t" by (metis wft_opr trmOr_def)
  then show "wft (a \<^bold>\<or> b) \<Longrightarrow> wft a \<and> wft b" by simp
qed

lemma wft_all: "wft (trmAll a) \<longleftrightarrow> wft a"
proof (intro iffI)
  assume "wft (trmAll a)"
  then have "wft (trmOpr oprAll (Suc 0) [a])" by (simp add: trmAll_def)
  then show "wft a"
    by (smt (verit) One_nat_def nth_Cons_0 qga.tm_to_trm.elims tm_to_of_trm trm.distinct(1)
        trm.inject(2) wftI zero_neq_one)
next
  show "wft a \<Longrightarrow> wft (trmAll a)"
    by (metis qga.tm_to_trm.simps(10) trm_all_prim.trmAll_def wftE wftI)
qed

end


subsection "Free and fresh variables in QGA syntax"

context qga
begin

(* free variables *)
lemma free_tm_iff [simp]: "free v (tm_to_trm t) \<longleftrightarrow> free v t"
  by (simp add: free_def trms_qga_tm_def trms_trm_def)

lemma free_tmVar_eq: "free v (tmVar v) \<longleftrightarrow> True"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmVar_ne: "vr \<noteq> v \<Longrightarrow> free v (tmVar vr) \<longleftrightarrow> False"
  by (simp add: free_def trms_qga_tm_def)

lemma free_tm0: "free v (tm0) \<longleftrightarrow> False"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmSuc: "free v (tmSuc a) \<longleftrightarrow> free v a"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmPred: "free v (tmPred a) \<longleftrightarrow> free v a"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmIf: "free v (tmIf c a b) \<longleftrightarrow> free v c \<or> free v a \<or> free v b"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmApp: "free v (tmApp f a) \<longleftrightarrow> free v f \<or> free v a"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmEq: "free v (tmEq a b) \<longleftrightarrow> free v a \<or> free v b"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmNot: "free v (tmNot p) \<longleftrightarrow> free v p"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmOr: "free v (tmOr p q) \<longleftrightarrow> free v p \<or> free v q"
  by (simp add: free_def trms_qga_tm_def)
lemma free_tmAll: "free v (tmAll p) \<longleftrightarrow> free (Suc v) p"
  by (simp add: free_def trms_qga_tm_def)


(* fresh variables *)
lemma fresh_tm_iff [simp]: "fresh v (tm_to_trm t) \<longleftrightarrow> fresh v t"
  by (simp add: fresh_def)

lemma fresh_tmVar [simp]: "fresh v (tmVar vr) \<longleftrightarrow> vr < v"
  by (metis tm_to_trm.simps(1) fresh_tm_iff fresh_trm_var)

lemma fresh_tm0 [simp]: "fresh v (tm0) \<longleftrightarrow> True"
  using free_tm0 freshI by blast
lemma fresh_tmSuc [simp]: "fresh v (tmSuc a) \<longleftrightarrow> fresh v a"
  by (simp add: free_tmSuc fresh_def)
lemma fresh_tmPred [simp]: "fresh v (tmPred a) \<longleftrightarrow> fresh v a"
  by (simp add: free_tmPred fresh_def)
lemma fresh_tmIf [simp]: "fresh v (tmIf c a b) \<longleftrightarrow> fresh v c \<and> fresh v a \<and> fresh v b"
  by (metis tm_to_trm.simps(5) fresh_tm_iff trmIf_def trmIf_fresh_dist)
lemma fresh_tmApp [simp]: "fresh v (tmApp f a) \<longleftrightarrow> fresh v f \<and> fresh v a"
  by (meson free_tmApp fresh_def)
lemma fresh_tmEq [simp]: "fresh v (tmEq a b) \<longleftrightarrow> fresh v a \<and> fresh v b"
  by (meson free_tmEq fresh_def)
lemma fresh_tmNot [simp]: "fresh v (tmNot p) \<longleftrightarrow> fresh v p"
  by (simp add: free_tmNot fresh_def)
lemma fresh_tmOr [simp]: "fresh v (tmOr p q) \<longleftrightarrow> fresh v p \<and> fresh v q"
  by (meson free_tmOr freshE freshI)
lemma fresh_tmAll [simp]: "fresh v (tmAll p) \<longleftrightarrow> fresh (Suc v) p"
proof (intro iffI)
  show "fresh v (tmAll p) \<Longrightarrow> fresh (Suc v) p"
    by (metis Suc_eq_plus1 fresh_tm_iff fresh_trm_fresh list.set_intros(1) tm_to_trm.simps(10)
        trm_fresh_opr)
  show "fresh (Suc v) p \<Longrightarrow> fresh v (tmAll p)"
    by (simp add: Suc_le_lessD free_tmAll fresh_def less_Suc_eq_le)
qed

end


subsection "Lifting terms in QGA syntax"

(*
context bga
begin

(* lifting BGA syntax of trm type *)
lemma lift_trm0 [simp]: "lift v n \<^bold>0 = \<^bold>0" by (simp add: lift_trm_closed)
lemma lift_trmSuc: "lift v n (\<^bold>S a) = \<^bold>S (lift v n a)"
  by (unfold lift_trm_eq trmSuc_def, auto)
lemma lift_trmPred: "lift v n (\<^bold>P a) = \<^bold>P (lift v n a)"
  by (unfold lift_trm_eq trmPred_def, auto)
lemma lift_trmIfz: "lift v n (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) = lift v n c \<^bold>\<zero>\<^bold>? lift v n a \<^bold>: lift v n b"
  by (unfold lift_trm_eq trmIfz_def, auto)
lemma lift_trmApp2: "lift v n (d\<^bold>[a,b\<^bold>]) = d\<^bold>[lift v n a, lift v n b\<^bold>]"
  by (unfold lift_trm_eq trmApp2_def, auto)

lemma lift_trmEq: "lift v n (a \<^bold>= b) = (lift v n a \<^bold>= lift v n b)"
  by (unfold lift_trm_eq trmEq_def, auto)
lemma lift_trmNe: "lift v n (a \<^bold>\<noteq> b) = (lift v n a \<^bold>\<noteq> lift v n b)"
  by (unfold lift_trm_eq trmNe_def, auto)


(* lifting BGA syntax of tm and fm types *)

lemma tm_to_trm_lift: "tm_to_trm (lift v n t) = lift v n (tm_to_trm t)"
proof (induction t)
  fix i
  show "tm_to_trm (lift v n (tmVar i)) = lift v n (tm_to_trm (tmVar i))"
    by (metis bga.tm_to_trm.simps(1) lift_def lift_trm_var tm_of_to_trm trms_map_qga_tm_def)
next
  show "tm_to_trm (lift v n tm0) = lift v n (tm_to_trm tm0)"
    by (metis bga.tm_to_trm.simps(2) lift_def lift_trm0 tm_of_to_trm trm_nat_zero_prim.trm0_def
        trms_map_qga_tm_def)
next
  fix t
  show "tm_to_trm (lift v n t) = lift v n (tm_to_trm t) \<Longrightarrow>
         tm_to_trm (lift v n (tmSuc t)) = lift v n (tm_to_trm (tmSuc t))"
    by (metis lift_def lift_trmSuc tm_of_to_trm tm_to_trm.simps(3) trm_nat_suc_prim.trmSuc_def
        trms_map_qga_tm_def)
next
  fix t
  show "tm_to_trm (lift v n t) = lift v n (tm_to_trm t) \<Longrightarrow>
         tm_to_trm (lift v n (tmPred t)) = lift v n (tm_to_trm (tmPred t))"
    by (metis lift_def lift_trmPred tm_of_to_trm tm_to_trm.simps(4) trm_defs(3)
        trms_map_qga_tm_def)
next
  fix t1 t2 t3
  show "tm_to_trm (lift v n t1) = lift v n (tm_to_trm t1) \<Longrightarrow>
       tm_to_trm (lift v n t2) = lift v n (tm_to_trm t2) \<Longrightarrow>
       tm_to_trm (lift v n t3) = lift v n (tm_to_trm t3) \<Longrightarrow>
       tm_to_trm (lift v n (tmIfz t1 t2 t3)) = lift v n (tm_to_trm (tmIfz t1 t2 t3))"
    by (metis bga.lift_trmIfz bga.tm_of_trm_ifz wft_def lift_def rangeI tm_to_trm.simps(5) trm_defs(6)
        trms_map_qga_tm_def)
next
  fix d t1 t2
  show "tm_to_trm (lift v n t1) = lift v n (tm_to_trm t1) \<Longrightarrow>
       tm_to_trm (lift v n t2) = lift v n (tm_to_trm t2) \<Longrightarrow>
       tm_to_trm (lift v n (tmApp2 d t1 t2)) = lift v n (tm_to_trm (tmApp2 d t1 t2))"
    by (metis lift_def lift_trmApp2 tm_of_to_trm tm_to_trm.simps(6) trm_defs(7)
        trms_map_qga_tm_def)
qed

lemma fm_to_trm_lift: "fm_to_trm (lift v n f) = lift v n (fm_to_trm f)"
proof (induction f)
  fix a b
  show "fm_to_trm (lift v n (fmEq a b)) = lift v n (fm_to_trm (fmEq a b))"
    by (metis bga.trm_defs(4) fm_of_trm_eq fm_to_trm.simps(1) wft_def lift_def lift_trmEq rangeI
        tm_of_to_trm tm_to_trm_lift trms_map_bga_fm_def)
next
  fix a b
  show "fm_to_trm (lift v n (fmNe a b)) = lift v n (fm_to_trm (fmNe a b))"
    by (metis bga.trm_defs(5) fm_of_trm_ne fm_to_trm.simps(2) wft_def lift_def lift_trmNe rangeI
        tm_of_to_trm tm_to_trm_lift trms_map_bga_fm_def)
qed

lemma lift_tmVar_lt: "vr < v \<Longrightarrow> lift v n (tmVar vr) = tmVar vr"
  by (simp add: lift_def trms_map_qga_tm_def trms_map_trm_def)
lemma lift_tmVar_ge: "vr \<ge> v \<Longrightarrow> lift v n (tmVar vr) = tmVar (vr+n)"
  by (simp add: lift_def trms_map_qga_tm_def trms_map_trm_def)

lemma lift_tm0: "lift v n (tm0) = tm0"
  using lift_trm0 tm_to_trm_inj tm_to_trm_lift trm_defs(1) by auto
lemma lift_tmSuc: "lift v n (tmSuc a) = tmSuc (lift v n a)"
  using lift_trmSuc tm_to_trm_inj tm_to_trm_lift trm_defs(2) by auto
lemma lift_tmPred: "lift v n (tmPred a) = tmPred (lift v n a)"
  using lift_trmPred tm_to_trm_inj tm_to_trm_lift trm_defs(3) by auto
lemma lift_tmIfz: "lift v n (tmIfz c a b) = tmIfz (lift v n c) (lift v n a) (lift v n b)"
  using bga.lift_trmIfz tm_to_trm_inj tm_to_trm_lift trm_defs(6) by auto
lemma lift_tmApp2: "lift v n (tmApp2 d a b) = tmApp2 d (lift v n a) (lift v n b)"
  using injD inj_tm_to_trm lift_trmApp2 tm_to_trm_lift trm_defs(7) by fastforce

lemma lift_fmEq: "lift v n (fmEq a b) = fmEq (lift v n a) (lift v n b)"
  using fm_to_trm_inj fm_to_trm_lift lift_trmEq tm_to_trm_lift trmEq_def by auto
lemma lift_fmNeg: "lift v n (fmNe a b) = fmNe (lift v n a) (lift v n b)"
  using fm_to_trm_inj fm_to_trm_lift lift_trmNe tm_to_trm_lift trmNe_def by auto

(* lifting a BGA term or formula yields a BGA term or formula *)
lemma wft_liftI: "wft t \<Longrightarrow> wft (lift v n t)"
  by (metis wftE wftI tm_to_trm_lift)
lemma isfm_liftI: "isfm t \<Longrightarrow> isfm (lift v n t)"
  by (metis isfmE isfmI fm_to_trm_lift)

end
*)


subsection "Instantiate QGA syntax types as class trm"

(*
instantiation qga.tm :: trm
begin

definition to_trm_tm_def [simp]: "to_trm t \<equiv> qga.tm_to_trm t"
definition of_trm_tm_def [simp]: "of_trm t \<equiv> qga.tm_of_trm t"

lemma "trms t = {qga.tm_to_trm t}"
  by (simp add: trms_qga_tm_def)

lemma inj_to_trm_tm: "inj (to_trm :: bga_syntax.tm \<Rightarrow> trm)"
  using bga.inj_tm_to_trm to_trm_tm_def by presburger

lemma trms_map_def_tm: "trms_map f t = bga.tm_of_trm (f (bga.tm_to_trm t))"
  by (simp add: trms_map_qga_tm_def trms_map_trm_def)

lemma trms_map_tm_to_trm_eq: "f (bga.tm_to_trm t) = bga.tm_to_trm ta
                              \<Longrightarrow> trms_map f (bga.tm_to_trm t) = bga.tm_to_trm ta"
  by (simp add: trms_map_trm_def)

instance proof qed (unfold to_trm_tm_def, auto simp: bga.inj_tm_to_trm trms_qga_tm_def trms_map_tm_to_trm_eq bga.tm_to_trm_lift bga.tm_of_to_trm)

end
*)


section "Substitution within QGA syntax"

(*
context bga
begin

subsection "Single-variable substitution"

(* single-variable substitution is closed under BGA term syntax *)
lemma wft_sub1: "wft (to_trm s) \<Longrightarrow> wft a \<Longrightarrow> wft ([v\<Zpinj>s]a)"
proof (elim wftE)
  fix ts ta
  show "to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> wft ([v\<Zpinj>s]a)"
  proof (induction ta arbitrary: a)
    fix x a
    show "to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmVar x) \<Longrightarrow> wft ([v\<Zpinj>s]a)"
      by (metis UNIV_I bga.tm_to_trm.simps(1) image_iff wft_def sub1_def trm_sub1.simps(1)
          trms_map_trm_def)
  next
    fix a
    show "to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm tm0 \<Longrightarrow> wft ([v\<Zpinj>s]a)"
      by (metis free_tm0 free_tm_iff wftI sub1_trm_nfree_eq)
  next
    fix ta a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> wft ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmSuc ta) \<Longrightarrow> wft ([v\<Zpinj>s]a)"
      using bga.trm_defs(2) wft_suc by force
  next
    fix ta a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> wft ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmPred ta) \<Longrightarrow> wft ([v\<Zpinj>s]a)"
      using bga.wft_pred trm_defs(3) by auto
  next
    fix ta1 ta2 ta3 a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta1 \<Longrightarrow> wft ([v\<Zpinj>s]a)) \<Longrightarrow>
       (\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta2 \<Longrightarrow> wft ([v\<Zpinj>s]a)) \<Longrightarrow>
       (\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta3 \<Longrightarrow> wft ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmIfz ta1 ta2 ta3) \<Longrightarrow> wft ([v\<Zpinj>s]a)"
      using wft_ifz trm_ifz_prim.trmIfz_def by force
  next
    fix x1a ta1 ta2 a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta1 \<Longrightarrow> wft ([v\<Zpinj>s]a)) \<Longrightarrow>
       (\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta2 \<Longrightarrow> wft ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmApp2 x1a ta1 ta2) \<Longrightarrow> wft ([v\<Zpinj>s]a)"
      using bga.wft_app2 trm_defs(7) by force
  qed
qed

(*
lemma "wft ([v\<Zpinj>s]a) \<Longrightarrow> wft a \<Longrightarrow> wft (to_trm s)"
proof (elim wftE)
  fix tr ta
  show "[v\<Zpinj>s]a = tm_to_trm tr \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> wft (to_trm s)"
  proof (induction ta arbitrary: a)
    fix x a
    show "[v\<Zpinj>s]a = tm_to_trm tr \<Longrightarrow> a = tm_to_trm (tmVar x) \<Longrightarrow> wft (to_trm s)"
      oops
*)

lemma isfm_sub1: "wft (to_trm s) \<Longrightarrow> isfm a \<Longrightarrow> isfm ([v\<Zpinj>s]a)"
proof (elim isfmE)
  fix f
  show "wft (to_trm s) \<Longrightarrow> a = fm_to_trm f \<Longrightarrow> isfm ([v\<Zpinj>s]a)"
  proof (cases f)
    fix x y
    assume s: "wft (to_trm s)" and "a = fm_to_trm f" and "f = fmEq x y"
    then have a: "a = trmEq (tm_to_trm x) (tm_to_trm y)"
      by (simp add: trm_eq_prim.trmEq_def)
    have x: "wft ([v\<Zpinj>s] tm_to_trm x)" by (simp add: s wftI wft_sub1)
    have y: "wft ([v\<Zpinj>s] tm_to_trm y)" by (simp add: s wftI wft_sub1)
    show "isfm ([v\<Zpinj>s]a)"
      by (metis a x y bga.fm_to_trm.simps(1) isfmI tm_to_of_trm trmEq_def trmEq_sub1_dist)
  next
    fix x y
    assume s: "wft (to_trm s)" and "a = fm_to_trm f" and "f = fmNe x y"
    then have a: "a = trmNe (tm_to_trm x) (tm_to_trm y)"
      by (simp add: trm_ne_prim.trmNe_def)
    have x: "wft ([v\<Zpinj>s] tm_to_trm x)" by (simp add: s wftI wft_sub1)
    have y: "wft ([v\<Zpinj>s] tm_to_trm y)" by (simp add: s wftI wft_sub1)
    show "isfm ([v\<Zpinj>s]a)"
      by (metis a x y bga.fm_to_trm.simps(2) isfmI tm_to_of_trm trmNe_def trmNe_sub1_dist)
  qed
qed


lemma sub1_tm_def: "[v\<Zpinj>s](a::tm) = tm_of_trm ([v\<Zpinj>s] (tm_to_trm a))"
  by (simp add: sub1_def trms_map_qga_tm_def)
lemma sub1_fm_def: "[v\<Zpinj>s](a::fm) = fm_of_trm ([v\<Zpinj>s] (fm_to_trm a))"
  by (simp add: sub1_def trms_map_bga_fm_def)

(* single-variable substitution distributes across conversion to trm *)
lemma sub1_tm_to_trm: "wft (to_trm a) \<Longrightarrow> [i\<Zpinj>a] tm_to_trm t = tm_to_trm ([i\<Zpinj>a]t)"
  by (simp add: wftI wft_sub1 sub1_tm_def tm_to_of_trm)
lemma sub1_fm_to_trm: "wft (to_trm a) \<Longrightarrow> [i\<Zpinj>a] fm_to_trm p = fm_to_trm ([i\<Zpinj>a]p)"
  by (simp add: fm_to_of_trm isfmI isfm_sub1 sub1_fm_def)

lemma sub1_tm_nfree_eq: "\<not>free i (t::tm) \<Longrightarrow> [i\<Zpinj>b]t = t"
  by (simp add: sub1_tm_def sub1_trm_nfree_eq)
lemma sub1_tm_fresh_eq: "fresh i (t::tm) \<Longrightarrow> [i\<Zpinj>b]t = t"
  by (simp add: sub1_tm_def sub1_trm_fresh_eq)

lemma sub1_fm_nfree_eq: "\<not>free i (f::fm) \<Longrightarrow> [i\<Zpinj>b]f = f"
  by (simp add: sub1_fm_def sub1_trm_nfree_eq)
lemma sub1_fm_fresh_eq: "fresh i (f::fm) \<Longrightarrow> [i\<Zpinj>b]f = f"
  by (simp add: sub1_fm_def sub1_trm_fresh_eq)

lemma sub1_tmVar_eq: "i = v \<Longrightarrow> [i\<Zpinj>s]tmVar v = s"
  by (simp add: sub1_def trms_map_qga_tm_def trms_map_trm_def)
lemma sub1_tmVar_ne: "i \<noteq> v \<Longrightarrow> [i\<Zpinj>s]tmVar v = tmVar v"
  by (simp add: sub1_def trms_map_qga_tm_def trms_map_trm_def)

lemma sub1_tm0 [simp]: "[i\<Zpinj>s]tm0 = tm0"
  by (metis free_tm0 free_tm_iff sub1_tm_def sub1_trm_nfree_eq tm_of_to_trm)

lemma sub1_tmSuc [simp]: "[i\<Zpinj>(s::tm)]tmSuc a = tmSuc ([i\<Zpinj>s]a)"
proof -
  have "[i\<Zpinj>s]tmSuc a = tm_of_trm ([i\<Zpinj>s]trmSuc (tm_to_trm a))"
    by (simp add: sub1_tm_def trmSuc_def)
  also have "... = tm_of_trm (trmSuc ([i\<Zpinj>s] tm_to_trm a))" by simp
  also have "... = tmSuc (tm_of_trm ([i\<Zpinj>s] tm_to_trm a))"
    by (simp add: wftI wft_sub1 tm_of_trm_suc)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_tmPred [simp]: "[i\<Zpinj>(s::tm)]tmPred a = tmPred ([i\<Zpinj>s]a)"
proof -
  have "[i\<Zpinj>s]tmPred a = tm_of_trm ([i\<Zpinj>s]trmPred (tm_to_trm a))"
    by (simp add: sub1_tm_def trmPred_def)
  also have "... = tm_of_trm (trmPred ([i\<Zpinj>s] tm_to_trm a))" by simp
  also have "... = tmPred (tm_of_trm ([i\<Zpinj>s] tm_to_trm a))"
    by (simp add: wftI wft_sub1 tm_of_trm_pred)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_tmIfz [simp]: "[i\<Zpinj>(s::tm)]tmIfz c a b = tmIfz ([i\<Zpinj>s]c) ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
proof -
  have "[i\<Zpinj>s]tmIfz c a b = tm_of_trm ([i\<Zpinj>s]trmIfz (tm_to_trm c) (tm_to_trm a) (tm_to_trm b))"
    by (simp add: sub1_tm_def trmIfz_def)
  also have "... = tm_of_trm (trmIfz ([i\<Zpinj>s] tm_to_trm c) ([i\<Zpinj>s] tm_to_trm a) ([i\<Zpinj>s] tm_to_trm b))"
    by simp
  also have "... = tmIfz (tm_of_trm ([i\<Zpinj>s] tm_to_trm c)) (tm_of_trm ([i\<Zpinj>s] tm_to_trm a)) (tm_of_trm ([i\<Zpinj>s] tm_to_trm b))"
    by (simp add: wftI wft_sub1 tm_of_trm_ifz)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_tmApp2 [simp]: "[i\<Zpinj>(s::tm)]tmApp2 d a b = tmApp2 d ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
proof -
  have "[i\<Zpinj>s]tmApp2 d a b = tm_of_trm ([i\<Zpinj>s]trmApp2 d (tm_to_trm a) (tm_to_trm b))"
    by (simp add: sub1_tm_def trmApp2_def)
  also have "... = tm_of_trm (trmApp2 d ([i\<Zpinj>s] tm_to_trm a) ([i\<Zpinj>s] tm_to_trm b))"
    by simp
  also have "... = tmApp2 d (tm_of_trm ([i\<Zpinj>s] tm_to_trm a)) (tm_of_trm ([i\<Zpinj>s] tm_to_trm b))"
    by (simp add: wftI wft_sub1 tm_of_trm_app2)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_fmEq [simp]: "[i\<Zpinj>(s::tm)]fmEq a b = fmEq ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  by (metis bga.fm_of_trm_eq bga.fm_to_trm.simps(1) wftI wft_sub1 sub1_fm_def sub1_tm_def
      to_trm_tm_def trmEq_sub1_dist trm_eq_prim.trmEq_def)

lemma sub1_fmNe [simp]: "[i\<Zpinj>(s::tm)]fmNe a b = fmNe ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  by (metis bga.fm_of_trm_ne bga.fm_to_trm.simps(2) wftI wft_sub1 sub1_fm_def sub1_tm_def
      to_trm_tm_def trmNe_sub1_dist trm_ne_prim.trmNe_def)


subsection "Multi-variable substitution"

(* all substitutions in a substitution map represent well-formed BGA terms *)
definition subm_istm :: "(var \<rightharpoonup> trm) \<Rightarrow> bool" where
  "subm_istm M \<equiv> \<forall>i s. M i = Some s \<longrightarrow> wft s"

lemma wft_subm: "subm_istm M \<Longrightarrow> wft a \<Longrightarrow> wft (M \<downharpoonright> a)"
proof (elim wftE)
  fix ta
  assume "subm_istm M"
  then have M: "\<And>i s. M i = Some s \<Longrightarrow> wft s" by (simp add: subm_wft_def)
  show "a = tm_to_trm ta \<Longrightarrow> wft (M \<downharpoonright> a)"
  proof (induction ta arbitrary: a)
    fix x a
    show "a = tm_to_trm (tmVar x) \<Longrightarrow> wft (M \<downharpoonright> a)"
      by (metis M bga.tm_to_trm.simps(1) wftI not_Some_eq subm_trm_var_None subm_trm_var_Some)
  next
    fix a
    show " a = tm_to_trm tm0 \<Longrightarrow> wft (M \<downharpoonright> a)"
      using wft_0 trm0_def by auto
  next
    fix ta a
    show "(\<And>a. a = tm_to_trm ta \<Longrightarrow> wft (M \<downharpoonright> a)) \<Longrightarrow> a = tm_to_trm (tmSuc ta) \<Longrightarrow> wft (M \<downharpoonright> a)"
      using wft_suc trmSuc_def by auto
  next
    fix ta a
    show "(\<And>a. a = tm_to_trm ta \<Longrightarrow> wft (M \<downharpoonright> a)) \<Longrightarrow> a = tm_to_trm (tmPred ta) \<Longrightarrow> wft (M \<downharpoonright> a)"
      using wft_pred trmPred_def by force
  next
    fix ta1 ta2 ta3 a
    show "(\<And>a. a = tm_to_trm ta1 \<Longrightarrow> wft (M \<downharpoonright> a)) \<Longrightarrow>
       (\<And>a. a = tm_to_trm ta2 \<Longrightarrow> wft (M \<downharpoonright> a)) \<Longrightarrow>
       (\<And>a. a = tm_to_trm ta3 \<Longrightarrow> wft (M \<downharpoonright> a)) \<Longrightarrow>
       a = tm_to_trm (tmIfz ta1 ta2 ta3) \<Longrightarrow> wft (M \<downharpoonright> a)"
      using wft_ifz trmIfz_def by force
  next
    fix x1a ta1 ta2 a
    show "(\<And>a. a = tm_to_trm ta1 \<Longrightarrow> wft (M \<downharpoonright> a)) \<Longrightarrow>
       (\<And>a. a = tm_to_trm ta2 \<Longrightarrow> wft (M \<downharpoonright> a)) \<Longrightarrow>
       a = tm_to_trm (tmApp2 x1a ta1 ta2) \<Longrightarrow> wft (M \<downharpoonright> a)"
      using wft_app2 trm_defs(7) by auto
  qed
qed

lemma isfm_subm: "subm_istm M \<Longrightarrow> isfm a \<Longrightarrow> isfm (M \<downharpoonright> a)"
proof (elim isfmE)
  fix f
  assume M: "subm_istm M" and a: "a = fm_to_trm f"
  show "isfm (M \<downharpoonright> a)"
  proof (cases f)
    fix x y
    assume "f = fmEq x y"
    then have a: "a = trmEq (tm_to_trm x) (tm_to_trm y)" by (simp add: a trmEq_def)
    have x: "wft (M \<downharpoonright> tm_to_trm x)" using M wftI wft_subm by auto
    have y: "wft (M \<downharpoonright> tm_to_trm y)" using M wftI wft_subm by auto
    show "isfm (M \<downharpoonright> a)"
      by (metis a bga.fm_to_trm.simps(1) isfmI tm_to_of_trm trmEq_def trmEq_subm_dist x y)
  next
    fix x y
    assume "f = fmNe x y"
    then have a: "a = trmNe (tm_to_trm x) (tm_to_trm y)" by (simp add: a trmNe_def)
    have x: "wft (M \<downharpoonright> tm_to_trm x)" using M wftI wft_subm by auto
    have y: "wft (M \<downharpoonright> tm_to_trm y)" using M wftI wft_subm by auto
    show "isfm (M \<downharpoonright> a)"
      by (metis a bga.fm_to_trm.simps(2) isfmI tm_to_of_trm trmNe_def trmNe_subm_dist x y)
  qed
qed

lemma subm_tm_def: "M \<downharpoonright> (a::tm) = tm_of_trm (M \<downharpoonright> (tm_to_trm a))"
  by (simp add: subm_def trms_map_qga_tm_def)
lemma subm_fm_def: "M \<downharpoonright> (a::fm) = fm_of_trm (M \<downharpoonright> (fm_to_trm a))"
  by (simp add: subm_def trms_map_bga_fm_def)

lemma subm_tmVar_Some: "M v = Some (to_trm s) \<Longrightarrow> M \<downharpoonright> tmVar v = s"
  by (simp add: subm_tm_def subm_trm_var_Some)
lemma subm_tmVar_None: "M v = None \<Longrightarrow> M \<downharpoonright> tmVar v = tmVar v"
  by (simp add: subm_tm_def subm_trm_var_None)

lemma subm_tm0 [simp]: "M \<downharpoonright> tm0 = tm0"
  by (metis bga.tm_to_trm.simps(2) subm_tm_def tm_of_to_trm trm0_def trm0_subm)

lemma subm_tmSuc [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> tmSuc a = tmSuc (M \<downharpoonright> a)"
proof -
  assume M: "subm_istm M"
  have "M \<downharpoonright> tmSuc a = tm_of_trm (M \<downharpoonright> trmSuc (tm_to_trm a))" by (simp add: subm_tm_def trmSuc_def)
  also have "... = tm_of_trm (trmSuc (M \<downharpoonright> tm_to_trm a))" by simp
  also have "... = tmSuc (tm_of_trm (M \<downharpoonright> tm_to_trm a))"
    by (simp add: M wftI wft_subm tm_of_trm_suc)
  finally show ?thesis by (simp add: subm_tm_def)
qed

lemma subm_tmPred [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> tmPred a = tmPred (M \<downharpoonright> a)"
proof -
  assume M: "subm_istm M"
  have "M \<downharpoonright> tmPred a = tm_of_trm (M \<downharpoonright> trmPred (tm_to_trm a))" by (simp add: subm_tm_def trmPred_def)
  also have "... = tm_of_trm (trmPred (M \<downharpoonright> tm_to_trm a))" by simp
  also have "... = tmPred (tm_of_trm (M \<downharpoonright> tm_to_trm a))"
    by (simp add: M wftI wft_subm tm_of_trm_pred)
  finally show ?thesis by (simp add: subm_tm_def)
qed

lemma subm_tmIfz [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> tmIfz c a b = tmIfz (M \<downharpoonright> c) (M \<downharpoonright> a) (M \<downharpoonright> b)"
proof -
  assume M: "subm_istm M"
  have "M \<downharpoonright> tmIfz c a b = tm_of_trm (M \<downharpoonright> trmIfz (tm_to_trm c) (tm_to_trm a) (tm_to_trm b))"
    by (simp add: subm_tm_def trmIfz_def)
  also have "... = tm_of_trm (trmIfz (M \<downharpoonright> tm_to_trm c) (M \<downharpoonright> tm_to_trm a) (M \<downharpoonright> tm_to_trm b))"
    by simp
  also have "... = tmIfz (tm_of_trm (M \<downharpoonright> tm_to_trm c)) (tm_of_trm (M \<downharpoonright> tm_to_trm a)) (tm_of_trm (M \<downharpoonright> tm_to_trm b))"
    using M wftI wft_subm tm_of_trm_ifz by force
  finally show ?thesis by (simp add: subm_tm_def)
qed

lemma subm_tmApp2 [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> tmApp2 d a b = tmApp2 d (M \<downharpoonright> a) (M \<downharpoonright> b)"
proof -
  assume M: "subm_istm M"
  have "M \<downharpoonright> tmApp2 d a b = tm_of_trm (M \<downharpoonright> trmApp2 d (tm_to_trm a) (tm_to_trm b))"
    by (simp add: subm_tm_def trmApp2_def)
  also have "... = tm_of_trm (trmApp2 d (M \<downharpoonright> tm_to_trm a) (M \<downharpoonright> tm_to_trm b))"
    by simp
  also have "... = tmApp2 d (tm_of_trm (M \<downharpoonright> tm_to_trm a)) (tm_of_trm (M \<downharpoonright> tm_to_trm b))"
    using M wftI wft_subm tm_of_trm_app2 by auto
  finally show ?thesis by (simp add: subm_tm_def)
qed

lemma subm_fmEq [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> fmEq a b = fmEq (M \<downharpoonright> a) (M \<downharpoonright> b)"
  using fm_of_trm_eq wftI wft_subm subm_fm_def subm_tm_def trmEq_def by auto

lemma subm_fmNe [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> fmNe a b = fmNe (M \<downharpoonright> a) (M \<downharpoonright> b)"
  using fm_of_trm_ne wftI wft_subm subm_fm_def subm_tm_def trmNe_def by auto

end
*)


section "Numerals in QGA syntax"

(*
context qga
begin

lemma wft_num: "wft (\<^bold>ni)"
proof (induction i)
  show "wft (\<^bold>n0)"
    by (metis bga.tm_to_trm.simps(2) wftI local.trm_num_0 trm0_def)
next
  fix i
  show "wft (\<^bold>ni) \<Longrightarrow> wft (\<^bold>nSuc i)"
    by (metis bga.tm_to_trm.simps(3) wftI local.trm_num_suc tm_to_of_trm trmSuc_def)
qed

lemma tm_of_trm_num: "tm_of_trm (\<^bold>ni) = tmNum i"
proof (induction i, auto)
  fix i
  show "tm_of_trm (\<^bold>ni) = tmNum i \<Longrightarrow> tm_of_trm (\<^bold>S (\<^bold>ni)) = tmSuc (tmNum i)"
    by (simp add: wft_num tm_of_trm_suc)
qed

lemma tm_to_trm_num: "tm_to_trm (tmNum i) = \<^bold>ni"
  by (metis wft_num tm_of_trm_num tm_to_of_trm)

lemma fresh_tmNum: "fresh v (tmNum n)"
  by (metis fresh_tm_iff tm_to_trm_num trm_num_fresh)

end
*)


section "Always-ungrounded BGA terms"

(*
context qga
begin

(* the bottom term *)
lemma tm_to_trm_bot: "tm_to_trm tmBot = \<^bold>\<bottom>\<^sub>t"
  by (simp add: tmBot_def trm0_def trmBott_def trmPred_def)
lemma tm_of_trm_bot: "tm_of_trm \<^bold>\<bottom>\<^sub>t = tmBot" by (metis bga.tm_to_trm_bot tm_of_to_trm)

lemma wft_bot: "wft \<^bold>\<bottom>\<^sub>t" by (metis tm_to_trm_bot wftI)

(* the bottom formula *)
lemma fm_to_trm_bot: "fm_to_trm fmBot = \<^bold>\<bottom>\<^sub>f"
  by (simp add: fmBot_def fmNat_def tm_to_trm_bot trmBotf_def trmEq_def trmNat_def)
lemma fm_of_trm_bot: "fm_of_trm \<^bold>\<bottom>\<^sub>f = fmBot"
  by (metis fm_to_trm_bot fm_of_to_trm)

lemma isfm_bot: "isfm \<^bold>\<bottom>\<^sub>f" by (metis fm_to_trm_bot isfmI)

end
*)


end