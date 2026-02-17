section "Injection of BGA syntax into the generic term syntax"

theory BGA_Term
  imports BGA_Syntax Syntax_Logic Arithmetic
begin

context bga
begin

abbreviation opr0     :: opr where "opr0 \<equiv> \<lbrace>to0\<rbrace>"
abbreviation oprS     :: opr where "oprS \<equiv> \<lbrace>toSuc\<rbrace>"
abbreviation oprP     :: opr where "oprP \<equiv> \<lbrace>toPred\<rbrace>"
abbreviation oprIfz   :: opr where "oprIfz \<equiv> \<lbrace>toIfz\<rbrace>"
abbreviation oprApp2  :: "nat \<Rightarrow> opr" where "oprApp2 d \<equiv> \<lbrace>toApp2 d\<rbrace>"

abbreviation oprEq    :: opr where "oprEq \<equiv> \<lbrace>tfEq\<rbrace>"
abbreviation oprNe    :: opr where "oprNe \<equiv> \<lbrace>tfNe\<rbrace>"

(* define recursive functions injecting the tm and fm types into trm syntax *)
fun tm_to_trm :: "tm \<Rightarrow> trm" where
    "tm_to_trm (tmVar v) = trmVar v"
  | "tm_to_trm (tm0) = trmOpr \<lbrace>to0\<rbrace> 0 []"
  | "tm_to_trm (tmSuc a) = trmOpr \<lbrace>toSuc\<rbrace> 0 [tm_to_trm a]"
  | "tm_to_trm (tmPred a) = trmOpr \<lbrace>toPred\<rbrace> 0 [tm_to_trm a]"
  | "tm_to_trm (tmIfz n a b) = trmOpr \<lbrace>toIfz\<rbrace> 0 [tm_to_trm n,tm_to_trm a,tm_to_trm b]"
  | "tm_to_trm (tmApp2 d a b) = trmOpr \<lbrace>toApp2 d\<rbrace> 0 [tm_to_trm a,tm_to_trm b]"

fun fm_to_trm :: "fm \<Rightarrow> trm" where
    "fm_to_trm (fmEq a b) = trmOpr \<lbrace>tfEq\<rbrace> 0 [tm_to_trm a, tm_to_trm b]"
  | "fm_to_trm (fmNe a b) = trmOpr \<lbrace>tfNe\<rbrace> 0 [tm_to_trm a, tm_to_trm b]"

(* recognize trms in the range of these injections *)
definition istm :: "trm \<Rightarrow> bool" where "istm t \<equiv> t \<in> range tm_to_trm"
definition isfm :: "trm \<Rightarrow> bool" where "isfm t \<equiv> t \<in> range fm_to_trm"

(* our inverse conversions yield bottom terms/formulas given out-of-range inputs *)
definition tm_of_trm :: "trm \<Rightarrow> tm" where
  "tm_of_trm t \<equiv> if istm t then the_inv tm_to_trm t else tmBot"
definition fm_of_trm :: "trm \<Rightarrow> fm" where
  "fm_of_trm t \<equiv> if isfm t then the_inv fm_to_trm t else fmBot"

(* these constitute BGA's notion of well-formed term and formula, respectively *)
sublocale well_formed_term istm .
sublocale well_formed_formula isfm .

(* determine the BGA type of a trm, if it has one *)
definition trmtp :: "trm \<Rightarrow> tp option" where
  "trmtp t \<equiv> if istm t then Some tpNat else if isfm t then Some tpBool else None"

(* determine whether a trm is has a particular BGA type *)
abbreviation trmis :: "trm \<Rightarrow> tp \<Rightarrow> bool" where
  "trmis t tp \<equiv> trmtp t = Some tp"

(* determine whether a trm is well-typed with either BGA type *)
abbreviation trmwt :: "trm \<Rightarrow> bool" where
  "trmwt t \<equiv> trmtp t \<noteq> None"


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
       tm_to_trm (tmIfz a1 a2 a3) = tm_to_trm b \<Longrightarrow> tmIfz a1 a2 a3 = b" by (cases b, auto)
next
  fix d a1 a2 b
  show "(\<And>b. tm_to_trm a1 = tm_to_trm b \<Longrightarrow> a1 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm a2 = tm_to_trm b \<Longrightarrow> a2 = b) \<Longrightarrow>
       tm_to_trm (tmApp2 d a1 a2) = tm_to_trm b \<Longrightarrow> tmApp2 d a1 a2 = b" by (cases b, auto)
qed

lemma fm_to_trm_inj:
  shows "fm_to_trm p = fm_to_trm q \<Longrightarrow> p = q"
proof (induction p arbitrary: q)
  fix a b q
  show "fm_to_trm (fmEq a b) = fm_to_trm q \<Longrightarrow> fmEq a b = q"
    by (cases q, auto intro: tm_to_trm_inj)
next
  fix a b q
  show "fm_to_trm (fmNe a b) = fm_to_trm q \<Longrightarrow> fmNe a b = q"
    by (cases q, auto intro: tm_to_trm_inj)
qed

lemma inj_tm_to_trm: "inj tm_to_trm" by (simp add: tm_to_trm_inj injI)
lemma inj_fm_to_trm: "inj fm_to_trm" by (simp add: fm_to_trm_inj injI)

(* bijectiveness *)
lemma tm_of_to_trm [simp]: "tm_of_trm (tm_to_trm t) = t"
  by (simp add: inj_tm_to_trm istm_def the_inv_f_f tm_of_trm_def)
lemma fm_of_to_trm [simp]: "fm_of_trm (fm_to_trm t) = t"
  by (simp add: fm_of_trm_def inj_fm_to_trm isfm_def the_inv_f_f)

lemma tm_to_of_trm: "istm t \<Longrightarrow> tm_to_trm (tm_of_trm t) = t"
  by (simp add: f_the_inv_into_f inj_tm_to_trm istm_def tm_of_trm_def)
lemma fm_to_of_trm: "isfm t \<Longrightarrow> fm_to_trm (fm_of_trm t) = t"
  by (simp add: f_the_inv_into_f inj_fm_to_trm isfm_def fm_of_trm_def)

lemma bij_betw_tm_to_trm: "bij_betw tm_to_trm UNIV {t. istm t}"
  by (simp add: inj_on_imp_bij_betw inj_tm_to_trm istm_def)
lemma bij_betw_fm_to_trm: "bij_betw fm_to_trm UNIV {t. isfm t}"
  by (simp add: inj_on_imp_bij_betw inj_fm_to_trm isfm_def)

lemma tm_of_trm_eqE: "tm_of_trm t = t' \<Longrightarrow>
                      (istm t \<Longrightarrow> t = tm_to_trm t' \<Longrightarrow> P) \<Longrightarrow>
                      (\<not>istm t \<Longrightarrow> t' = tmBot \<Longrightarrow> P) \<Longrightarrow> P"
  using tm_of_trm_def tm_to_of_trm by force


(* free variables represent only natural numbers, not booleans *)
lemma fm_to_trm_ne_var: "fm_to_trm f \<noteq> trmVar i" by (cases f, auto)

lemma tm_to_trm_oprtp: "tm_to_trm t = trmOpr op b T \<Longrightarrow> oprtp op = tpNat"
proof (cases t, auto)
  show "t = tm0 \<Longrightarrow> op = \<lbrace>to0\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = [] \<Longrightarrow> oprtp \<lbrace>to0\<rbrace> = tpNat"
    using encode_topr_def oprtp_topr_encode by presburger
next
  fix x3
  show "t = tmSuc x3 \<Longrightarrow> op = \<lbrace>toSuc\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = [tm_to_trm x3] \<Longrightarrow> oprtp \<lbrace>toSuc\<rbrace> = tpNat"
    using encode_topr_def oprtp_topr_encode by presburger
next
  fix x4
  show "t = tmPred x4 \<Longrightarrow> op = \<lbrace>toPred\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = [tm_to_trm x4] \<Longrightarrow> oprtp \<lbrace>toPred\<rbrace> = tpNat"
    using encode_topr_def oprtp_topr_encode by presburger
next
  fix x51 x52 x53
  show "t = tmIfz x51 x52 x53 \<Longrightarrow>
       op = \<lbrace>toIfz\<rbrace> \<Longrightarrow>
       b = 0 \<Longrightarrow> T = [tm_to_trm x51, tm_to_trm x52, tm_to_trm x53] \<Longrightarrow> oprtp \<lbrace>toIfz\<rbrace> = tpNat"
    using encode_topr_def oprtp_topr_encode by presburger
next
  fix x61 x62 x63
  show "t = tmApp2 x61 x62 x63 \<Longrightarrow>
       op = \<lbrace>toApp2 x61\<rbrace> \<Longrightarrow>
       b = 0 \<Longrightarrow> T = [tm_to_trm x62, tm_to_trm x63] \<Longrightarrow> oprtp \<lbrace>toApp2 x61\<rbrace> = tpNat"
    using encode_topr_def oprtp_topr_encode by presburger
qed

lemma fm_to_trm_oprtp: "fm_to_trm f = trmOpr op b T \<Longrightarrow> oprtp op = tpBool"
proof (cases f, auto)
  show "oprtp \<lbrace>tfEq\<rbrace> = tpBool" using encode_fopr_def oprtp_fopr_encode by presburger
next
  show "oprtp \<lbrace>tfNe\<rbrace> = tpBool" using encode_fopr_def oprtp_fopr_encode by presburger
qed


subsection "Tests for well-formed BGA terms and formulas"

lemma istmI: "t = tm_to_trm t' \<Longrightarrow> istm t" by (simp add: istm_def)
lemma istmE: "istm t \<Longrightarrow> (\<And>t'. t = tm_to_trm t' \<Longrightarrow> P) \<Longrightarrow> P" by (metis tm_to_of_trm)

lemma isfmI: "t = fm_to_trm f \<Longrightarrow> isfm t" by (simp add: isfm_def)
lemma isfmE: "isfm t \<Longrightarrow> (\<And>f. t = fm_to_trm f \<Longrightarrow> P) \<Longrightarrow> P" by (metis fm_to_of_trm)

lemma istm_var: "istm (\<^bold>vi)" by (metis istm_def range_eqI tm_to_trm.simps(1))
lemma isfm_var: "\<not>isfm (\<^bold>vi)" by (metis fm_to_trm_ne_var image_iff isfm_def)

lemma istm_opr: "istm (trmOpr op 0 T) \<Longrightarrow> \<forall>t\<in>set T. istm t"
proof (elim istmE)
  fix t'
  show "trmOpr op 0 T = tm_to_trm t' \<Longrightarrow> \<forall>t\<in>set T. istm t"
    by (cases t', auto intro: istmI)
qed

lemma isfm_opr: "isfm (trmOpr op 0 T) \<Longrightarrow> \<forall>t\<in>set T. istm t"
proof (elim isfmE)
  fix t'
  show "trmOpr op 0 T = fm_to_trm t' \<Longrightarrow> \<forall>t\<in>set T. istm t"
    by (cases t', auto intro: istmI)
qed

(* no generic trm represents both a BGA term and a BGA formula *)
lemma istm_isfm_distinct: "istm t \<Longrightarrow> isfm t \<Longrightarrow> P"
proof (cases t)
  fix i
  show "istm t \<Longrightarrow> isfm t \<Longrightarrow> t = \<^bold>vi \<Longrightarrow> P" by (simp add: isfm_var)
next
  fix op b T
  show "istm t \<Longrightarrow> isfm t \<Longrightarrow> t = trmOpr op b T \<Longrightarrow> P"
    by (metis tp.distinct(1) fm_to_trm_oprtp image_iff isfm_def istm_def tm_to_trm_oprtp)
qed

lemma tm_to_trm_ne_fm_to_trm: "tm_to_trm t \<noteq> fm_to_trm f"
  using isfm_def istm_def istm_isfm_distinct by blast

(* trmtp *)
lemma trmtp_eq_nat_iff_istm: "trmtp t = Some tpNat \<longleftrightarrow> istm t"
  by (simp add: trmtp_def)
lemma trmtp_eq_bool_iff_istm: "trmtp t = Some tpBool \<longleftrightarrow> isfm t"
  using istm_isfm_distinct trmtp_def by auto
lemma trmtp_eq_none: "trmtp t = None \<longleftrightarrow> \<not>istm t \<and> \<not>isfm t"
  by (simp add: trmtp_def)

end


(* instantiate the tm and fm types as trm collections,
   so we'll get the use of functions like free, lift, etc. *)
instantiation bga_syntax.tm :: trms begin
definition trms_bga_tm_def: "trms t \<equiv> {bga.tm_to_trm t}"
definition trms_map_bga_tm_def:
  "trms_map f t \<equiv> bga.tm_of_trm (trms_map f (bga.tm_to_trm t))"
instance proof qed
end

instantiation bga_syntax.fm :: trms begin
definition trms_bga_fm_def: "trms t \<equiv> {bga.fm_to_trm t}"
definition trms_map_bga_fm_def:
  "trms_map f t \<equiv> bga.fm_of_trm (trms_map f (bga.fm_to_trm t))"
instance proof qed
end



subsection "Closed formulation of the operators for grounded arithmetic"

(* our formulation of GA assumes a fixed list of recursive definitions *)
(* XXX make this instead refine the bgat_dfns_wf locale and define dfns instead of assuming it? *)
context bga
begin

(* term constructors for the primitive operators *)
sublocale trm_nat_zero_prim opr0 .
sublocale trm_nat_suc_prim oprS .
sublocale trm_nat_pred_prim oprP .
sublocale trm_eq_prim oprEq .
sublocale trm_ne_prim oprNe .
sublocale trm_ifz_prim oprIfz .
sublocale trm_app2_prim oprApp2 .

(* recover lost HOL convenience notation *)
notation trm0 ("\<^bold>0")
notation trmSuc ("\<^bold>S _" [191] 190)
notation trmPred ("\<^bold>P _" [191] 190)
notation trmEq (infix "\<^bold>=" 150)
notation trmNe (infix "\<^bold>\<noteq>" 150)
notation trmIfz ("_ \<^bold>\<zero>\<^bold>? _ \<^bold>: _" [101,100,100] 100)
notation trmApp2 ("_\<^bold>[_, _\<^bold>]" [196,0] 195)

lemmas trm_defs = trm0_def trmSuc_def trmPred_def trmEq_def trmNe_def trmIfz_def trmApp2_def


(* recursive definitions in the generic trm syntax *)
definition dfns :: "trm list" where "dfns \<equiv> map tm_to_trm tm_dfns"
sublocale trm_dfns dfns .

(* definition d is a valid k-ary function with body b *)
definition tm_dfn_is :: "dfn \<Rightarrow> nat \<Rightarrow> tm \<Rightarrow> bool" where
  "tm_dfn_is d k b \<equiv> d < length tm_dfns \<and> tm_dfns ! d = b \<and> fresh k b"


(* non-primitive operators based on the above primitives *)
sublocale trm_nat_cons_istc trm0 trmSuc by (unfold_locales)
notation trm_num ("\<^bold>n_" [191] 190)

sublocale trm_type_nat_def_istc trmEq by (unfold_locales)
notation trmNat ("_ \<^bold>N" [101] 100)

(* the boolean true and false constants *)
sublocale trm_bool_def_nat trm0 trmEq trmNe .

(* standard BGA terms and formulas representing a nonterminating computation:
   we need separate ones for terms and formulas since BGA terms and formulas are disjoint *)
definition trmBott :: trm ("\<^bold>\<bottom>\<^sub>t") where "\<^bold>\<bottom>\<^sub>t \<equiv> \<^bold>P \<^bold>0"
definition trmBotf :: trm ("\<^bold>\<bottom>\<^sub>f") where "\<^bold>\<bottom>\<^sub>f \<equiv> \<^bold>\<bottom>\<^sub>t \<^bold>N"


(* reverse conversions for individual primitive constructors *)
lemma tm_of_trm_var [simp]: "tm_of_trm (trmVar v) = tmVar v"
  by (metis bga.tm_to_trm.simps(1) tm_of_to_trm)
lemma tm_of_trm_nil [simp]: "tm_of_trm (\<^bold>0) = tm0"
  by (metis bga.tm_to_trm.simps(2) tm_of_to_trm trm0_def)
lemma tm_of_trm_suc: "istm t \<Longrightarrow> tm_of_trm (\<^bold>S t) = tmSuc (tm_of_trm t)"
  by (metis tm_of_to_trm tm_to_of_trm tm_to_trm.simps(3) trm_defs(2))
lemma tm_of_trm_pred: "istm t \<Longrightarrow> tm_of_trm (\<^bold>P t) = tmPred (tm_of_trm t)"
  by (metis tm_of_to_trm tm_to_of_trm tm_to_trm.simps(4) trm_defs(3))
lemma tm_of_trm_ifz: "istm c \<Longrightarrow> istm a \<Longrightarrow> istm b
                      \<Longrightarrow> tm_of_trm (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) = tmIfz (tm_of_trm c) (tm_of_trm a) (tm_of_trm b)"
  by (metis tm_of_to_trm tm_to_of_trm tm_to_trm.simps(5) trmIfz_def)
lemma tm_of_trm_app2: "istm a \<Longrightarrow> istm b \<Longrightarrow> tm_of_trm (d\<^bold>[a,b\<^bold>]) = tmApp2 d (tm_of_trm a) (tm_of_trm b)"
  by (metis bga.tm_to_trm.simps(6) tm_of_to_trm tm_to_of_trm trmApp2_def)

lemma fm_of_trm_eq: "istm a \<Longrightarrow> istm b \<Longrightarrow> fm_of_trm (a \<^bold>= b) = fmEq (tm_of_trm a) (tm_of_trm b)"
  by (metis fm_of_to_trm fm_to_trm.simps(1) tm_to_of_trm trm_eq_prim.trmEq_def)
lemma fm_of_trm_ne: "istm a \<Longrightarrow> istm b \<Longrightarrow> fm_of_trm (a \<^bold>\<noteq> b) = fmNe (tm_of_trm a) (tm_of_trm b)"
  by (metis fm_of_to_trm fm_to_trm.simps(2) istmE tm_of_to_trm trm_ne_prim.trmNe_def)

(* istm predicates for individual constructors *)
lemma istm_0: "istm (\<^bold>0)"
  by (metis bga.tm_to_trm.simps(2) istmI trm0_def)

lemma istm_suc: "istm (\<^bold>S t) \<longleftrightarrow> istm t"
  by (metis bga.istmE bga.istmI istm_opr list.set_intros(1) tm_to_trm.simps(3)
      trm_nat_suc_prim.trmSuc_def)

lemma istm_pred: "istm (\<^bold>P t) \<longleftrightarrow> istm t"
  by (metis istmI istm_opr list.set_intros(1) tm_to_of_trm tm_to_trm.simps(4)
      trm_nat_pred_prim.trmPred_def)

lemma istm_ifz: "istm (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<longleftrightarrow> istm c \<and> istm a \<and> istm b"
proof (intro iffI)
  show "istm c \<and> istm a \<and> istm b \<Longrightarrow> istm (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
    by (metis istmE istmI tm_to_trm.simps(5) trm_ifz_prim.trmIfz_def)
next
  assume "istm (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
  then have "\<forall>t\<in>set [c,a,b]. istm t" by (metis istm_opr trmIfz_def)
  then show "istm c \<and> istm a \<and> istm b" by simp
qed

lemma istm_app2: "istm (d\<^bold>[a,b\<^bold>]) \<longleftrightarrow> istm a \<and> istm b"
proof (intro iffI)
  show "istm a \<and> istm b \<Longrightarrow> istm (d\<^bold>[a, b\<^bold>])"
    by (metis bga.tm_to_trm.simps(6) istmI tm_to_of_trm trmApp2_def)
next
  assume "istm (d\<^bold>[a, b\<^bold>])"
  then have "\<forall>t\<in>set [a,b]. istm t" by (metis istm_opr trmApp2_def)
  then show "istm a \<and> istm b" by simp
qed

lemma isfm_eq: "isfm (a \<^bold>= b) \<longleftrightarrow> istm a \<and> istm b"
proof (intro iffI)
  show "istm a \<and> istm b \<Longrightarrow> isfm (a \<^bold>= b)"
    by (metis bga.fm_to_trm.simps(1) isfmI tm_to_of_trm trm_eq_prim.trmEq_def)
next
  assume "isfm (a \<^bold>= b)"
  then have "\<forall>t\<in>set [a,b]. istm t" by (metis isfm_opr trmEq_def)
  then show "isfm (a \<^bold>= b) \<Longrightarrow> istm a \<and> istm b" by simp
qed

lemma isfm_ne: "isfm (a \<^bold>\<noteq> b) \<longleftrightarrow> istm a \<and> istm b"
proof (intro iffI)
  show "istm a \<and> istm b \<Longrightarrow> isfm (a \<^bold>\<noteq> b)"
    by (metis bga.fm_to_trm.simps(2) isfmI tm_to_of_trm trm_ne_prim.trmNe_def)
next
  assume "isfm (a \<^bold>\<noteq> b)"
  then have "\<forall>t\<in>set [a,b]. istm t" by (metis isfm_opr trmNe_def)
  then show "isfm (a \<^bold>\<noteq> b) \<Longrightarrow> istm a \<and> istm b" by simp
qed

end


subsection "Free and fresh variables in BGA syntax"

context bga
begin

(* free variables *)
lemma free_tm_iff [simp]: "free v (tm_to_trm t) \<longleftrightarrow> free v t"
  by (simp add: free_def trms_bga_tm_def trms_trm_def)
lemma free_fm_iff [simp]: "free v (fm_to_trm f) \<longleftrightarrow> free v f"
  by (simp add: free_def trms_bga_fm_def trms_trm_def)

lemma free_tmVar_eq: "free v (tmVar v) \<longleftrightarrow> True"
  by (simp add: free_def trms_bga_tm_def)
lemma free_tmVar_ne: "vr \<noteq> v \<Longrightarrow> free v (tmVar vr) \<longleftrightarrow> False"
  by (simp add: free_def trms_bga_tm_def)

lemma free_tm0: "free v (tm0) \<longleftrightarrow> False"
  by (simp add: free_def trms_bga_tm_def)
lemma free_tmSuc: "free v (tmSuc a) \<longleftrightarrow> free v a"
  by (simp add: free_def trms_bga_tm_def)
lemma free_tmPred: "free v (tmPred a) \<longleftrightarrow> free v a"
  by (simp add: free_def trms_bga_tm_def)
lemma free_tmIfz: "free v (tmIfz c a b) \<longleftrightarrow> free v c \<or> free v a \<or> free v b"
  by (simp add: free_def trms_bga_tm_def)
lemma free_tmApp2: "free v (tmApp2 d a b) \<longleftrightarrow> free v a \<or> free v b"
  by (simp add: free_def trms_bga_tm_def)

lemma free_fmEq: "free v (fmEq a b) \<longleftrightarrow> free v a \<or> free v b"
  by (metis bga.fm_to_trm.simps(1) free_fm_iff free_tm_iff trmEq_def trmEq_free_dist)
lemma free_fmNe: "free v (fmNe a b) \<longleftrightarrow> free v a \<or> free v b"
  by (metis bga.fm_to_trm.simps(2) free_fm_iff free_tm_iff trmNe_def trmNe_free_dist)


(* fresh variables *)
lemma fresh_tm_iff [simp]: "fresh v (tm_to_trm t) \<longleftrightarrow> fresh v t"
  by (simp add: fresh_def)
lemma fresh_fm_iff [simp]: "fresh v (fm_to_trm f) \<longleftrightarrow> fresh v f"
  by (simp add: fresh_def)

lemma fresh_tmVar [simp]: "fresh v (tmVar vr) \<longleftrightarrow> vr < v"
  by (metis bga.tm_to_trm.simps(1) fresh_tm_iff fresh_trm_var)

lemma fresh_tm0 [simp]: "fresh v (tm0) \<longleftrightarrow> True"
  using free_tm0 freshI by blast
lemma fresh_tmSuc [simp]: "fresh v (tmSuc a) \<longleftrightarrow> fresh v a"
  by (simp add: free_tmSuc fresh_def)
lemma fresh_tmPred [simp]: "fresh v (tmPred a) \<longleftrightarrow> fresh v a"
  by (simp add: free_tmPred fresh_def)
lemma fresh_tmIfz [simp]: "fresh v (tmIfz c a b) \<longleftrightarrow> fresh v c \<and> fresh v a \<and> fresh v b"
  by (metis bga.tm_to_trm.simps(5) fresh_tm_iff trmIfz_def trmIfz_fresh_dist)
lemma fresh_tmApp2 [simp]: "fresh v (tmApp2 d a b) \<longleftrightarrow> fresh v a \<and> fresh v b"
  by (meson free_tmApp2 fresh_def)

lemma fresh_fmEq [simp]: "fresh v (fmEq a b) \<longleftrightarrow> fresh v a \<and> fresh v b"
  by (meson free_fmEq fresh_def)
lemma fresh_fmNe [simp]: "fresh v (fmNe a b) \<longleftrightarrow> fresh v a \<and> fresh v b"
  by (meson free_fmNe fresh_def)

end


subsection "Lifting terms in BGA syntax"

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
    by (metis bga.tm_to_trm.simps(1) lift_def lift_trm_var tm_of_to_trm trms_map_bga_tm_def)
next
  show "tm_to_trm (lift v n tm0) = lift v n (tm_to_trm tm0)"
    by (metis bga.tm_to_trm.simps(2) lift_def lift_trm0 tm_of_to_trm trm_nat_zero_prim.trm0_def
        trms_map_bga_tm_def)
next
  fix t
  show "tm_to_trm (lift v n t) = lift v n (tm_to_trm t) \<Longrightarrow>
         tm_to_trm (lift v n (tmSuc t)) = lift v n (tm_to_trm (tmSuc t))"
    by (metis lift_def lift_trmSuc tm_of_to_trm tm_to_trm.simps(3) trm_nat_suc_prim.trmSuc_def
        trms_map_bga_tm_def)
next
  fix t
  show "tm_to_trm (lift v n t) = lift v n (tm_to_trm t) \<Longrightarrow>
         tm_to_trm (lift v n (tmPred t)) = lift v n (tm_to_trm (tmPred t))"
    by (metis lift_def lift_trmPred tm_of_to_trm tm_to_trm.simps(4) trm_defs(3)
        trms_map_bga_tm_def)
next
  fix t1 t2 t3
  show "tm_to_trm (lift v n t1) = lift v n (tm_to_trm t1) \<Longrightarrow>
       tm_to_trm (lift v n t2) = lift v n (tm_to_trm t2) \<Longrightarrow>
       tm_to_trm (lift v n t3) = lift v n (tm_to_trm t3) \<Longrightarrow>
       tm_to_trm (lift v n (tmIfz t1 t2 t3)) = lift v n (tm_to_trm (tmIfz t1 t2 t3))"
    by (metis bga.lift_trmIfz bga.tm_of_trm_ifz istm_def lift_def rangeI tm_to_trm.simps(5) trm_defs(6)
        trms_map_bga_tm_def)
next
  fix d t1 t2
  show "tm_to_trm (lift v n t1) = lift v n (tm_to_trm t1) \<Longrightarrow>
       tm_to_trm (lift v n t2) = lift v n (tm_to_trm t2) \<Longrightarrow>
       tm_to_trm (lift v n (tmApp2 d t1 t2)) = lift v n (tm_to_trm (tmApp2 d t1 t2))"
    by (metis lift_def lift_trmApp2 tm_of_to_trm tm_to_trm.simps(6) trm_defs(7)
        trms_map_bga_tm_def)
qed

lemma fm_to_trm_lift: "fm_to_trm (lift v n f) = lift v n (fm_to_trm f)"
proof (induction f)
  fix a b
  show "fm_to_trm (lift v n (fmEq a b)) = lift v n (fm_to_trm (fmEq a b))"
    by (metis bga.trm_defs(4) fm_of_trm_eq fm_to_trm.simps(1) istm_def lift_def lift_trmEq rangeI
        tm_of_to_trm tm_to_trm_lift trms_map_bga_fm_def)
next
  fix a b
  show "fm_to_trm (lift v n (fmNe a b)) = lift v n (fm_to_trm (fmNe a b))"
    by (metis bga.trm_defs(5) fm_of_trm_ne fm_to_trm.simps(2) istm_def lift_def lift_trmNe rangeI
        tm_of_to_trm tm_to_trm_lift trms_map_bga_fm_def)
qed

lemma lift_tmVar_lt: "vr < v \<Longrightarrow> lift v n (tmVar vr) = tmVar vr"
  by (simp add: lift_def trms_map_bga_tm_def trms_map_trm_def)
lemma lift_tmVar_ge: "vr \<ge> v \<Longrightarrow> lift v n (tmVar vr) = tmVar (vr+n)"
  by (simp add: lift_def trms_map_bga_tm_def trms_map_trm_def)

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
lemma istm_liftI: "istm t \<Longrightarrow> istm (lift v n t)"
  by (metis istmE istmI tm_to_trm_lift)
lemma isfm_liftI: "isfm t \<Longrightarrow> isfm (lift v n t)"
  by (metis isfmE isfmI fm_to_trm_lift)

end


subsection "Instantiate BGA syntax types as class trm"

instantiation bga_syntax.tm :: trm
begin

definition to_trm_tm_def [simp]: "to_trm t \<equiv> bga.tm_to_trm t"
definition of_trm_tm_def [simp]: "of_trm t \<equiv> bga.tm_of_trm t"

lemma "trms t = {bga.tm_to_trm t}"
  by (simp add: trms_bga_tm_def)

lemma inj_to_trm_tm: "inj (to_trm :: bga_syntax.tm \<Rightarrow> trm)"
  using bga.inj_tm_to_trm to_trm_tm_def by presburger

lemma trms_map_def_tm: "trms_map f t = bga.tm_of_trm (f (bga.tm_to_trm t))"
  by (simp add: trms_map_bga_tm_def trms_map_trm_def)

lemma trms_map_tm_to_trm_eq: "f (bga.tm_to_trm t) = bga.tm_to_trm ta
                              \<Longrightarrow> trms_map f (bga.tm_to_trm t) = bga.tm_to_trm ta"
  by (simp add: trms_map_trm_def)

instance proof qed (unfold to_trm_tm_def, auto simp: bga.inj_tm_to_trm trms_bga_tm_def trms_map_tm_to_trm_eq bga.tm_to_trm_lift bga.tm_of_to_trm)

end

instantiation bga_syntax.fm :: trm
begin

definition to_trm_fm_def [simp]: "to_trm f \<equiv> bga.fm_to_trm f"
definition of_trm_fm_def [simp]: "of_trm f \<equiv> bga.fm_of_trm f"

lemma "trms f = {bga.fm_to_trm f}"
  by (simp add: trms_bga_fm_def)

lemma inj_to_trm_fm: "inj (to_trm :: bga_syntax.fm \<Rightarrow> trm)"
  using bga.inj_fm_to_trm to_trm_fm_def by presburger

lemma trms_map_def_fm: "trms_map f t = bga.fm_of_trm (f (bga.fm_to_trm t))"
  by (simp add: bga.fm_of_trm_def trms_map_bga_fm_def trms_map_trm_def)

instance proof qed (unfold to_trm_fm_def, auto simp: bga.inj_fm_to_trm trms_bga_fm_def
                                          bga.fm_to_trm_lift bga.fm_of_to_trm trms_map_trm_def)

end


section "Substitution within BGA syntax"

context bga
begin

subsection "Single-variable substitution"

(* single-variable substitution is closed under BGA term syntax *)
lemma istm_sub1: "istm (to_trm s) \<Longrightarrow> istm a \<Longrightarrow> istm ([v\<Zpinj>s]a)"
proof (elim istmE)
  fix ts ta
  show "to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> istm ([v\<Zpinj>s]a)"
  proof (induction ta arbitrary: a)
    fix x a
    show "to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmVar x) \<Longrightarrow> istm ([v\<Zpinj>s]a)"
      by (metis UNIV_I bga.tm_to_trm.simps(1) image_iff istm_def sub1_def trm_sub1.simps(1)
          trms_map_trm_def)
  next
    fix a
    show "to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm tm0 \<Longrightarrow> istm ([v\<Zpinj>s]a)"
      by (metis free_tm0 free_tm_iff istmI sub1_trm_nfree_eq)
  next
    fix ta a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> istm ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmSuc ta) \<Longrightarrow> istm ([v\<Zpinj>s]a)"
      using bga.trm_defs(2) istm_suc by force
  next
    fix ta a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> istm ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmPred ta) \<Longrightarrow> istm ([v\<Zpinj>s]a)"
      using bga.istm_pred trm_defs(3) by auto
  next
    fix ta1 ta2 ta3 a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta1 \<Longrightarrow> istm ([v\<Zpinj>s]a)) \<Longrightarrow>
       (\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta2 \<Longrightarrow> istm ([v\<Zpinj>s]a)) \<Longrightarrow>
       (\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta3 \<Longrightarrow> istm ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmIfz ta1 ta2 ta3) \<Longrightarrow> istm ([v\<Zpinj>s]a)"
      using istm_ifz trm_ifz_prim.trmIfz_def by force
  next
    fix x1a ta1 ta2 a
    show "(\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta1 \<Longrightarrow> istm ([v\<Zpinj>s]a)) \<Longrightarrow>
       (\<And>a. to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm ta2 \<Longrightarrow> istm ([v\<Zpinj>s]a)) \<Longrightarrow>
       to_trm s = tm_to_trm ts \<Longrightarrow> a = tm_to_trm (tmApp2 x1a ta1 ta2) \<Longrightarrow> istm ([v\<Zpinj>s]a)"
      using bga.istm_app2 trm_defs(7) by force
  qed
qed

(*
lemma "istm ([v\<Zpinj>s]a) \<Longrightarrow> istm a \<Longrightarrow> istm (to_trm s)"
proof (elim istmE)
  fix tr ta
  show "[v\<Zpinj>s]a = tm_to_trm tr \<Longrightarrow> a = tm_to_trm ta \<Longrightarrow> istm (to_trm s)"
  proof (induction ta arbitrary: a)
    fix x a
    show "[v\<Zpinj>s]a = tm_to_trm tr \<Longrightarrow> a = tm_to_trm (tmVar x) \<Longrightarrow> istm (to_trm s)"
      oops
*)

lemma isfm_sub1: "istm (to_trm s) \<Longrightarrow> isfm a \<Longrightarrow> isfm ([v\<Zpinj>s]a)"
proof (elim isfmE)
  fix f
  show "istm (to_trm s) \<Longrightarrow> a = fm_to_trm f \<Longrightarrow> isfm ([v\<Zpinj>s]a)"
  proof (cases f)
    fix x y
    assume s: "istm (to_trm s)" and "a = fm_to_trm f" and "f = fmEq x y"
    then have a: "a = trmEq (tm_to_trm x) (tm_to_trm y)"
      by (simp add: trm_eq_prim.trmEq_def)
    have x: "istm ([v\<Zpinj>s] tm_to_trm x)" by (simp add: s istmI istm_sub1)
    have y: "istm ([v\<Zpinj>s] tm_to_trm y)" by (simp add: s istmI istm_sub1)
    show "isfm ([v\<Zpinj>s]a)"
      by (metis a x y bga.fm_to_trm.simps(1) isfmI tm_to_of_trm trmEq_def trmEq_sub1_dist)
  next
    fix x y
    assume s: "istm (to_trm s)" and "a = fm_to_trm f" and "f = fmNe x y"
    then have a: "a = trmNe (tm_to_trm x) (tm_to_trm y)"
      by (simp add: trm_ne_prim.trmNe_def)
    have x: "istm ([v\<Zpinj>s] tm_to_trm x)" by (simp add: s istmI istm_sub1)
    have y: "istm ([v\<Zpinj>s] tm_to_trm y)" by (simp add: s istmI istm_sub1)
    show "isfm ([v\<Zpinj>s]a)"
      by (metis a x y bga.fm_to_trm.simps(2) isfmI tm_to_of_trm trmNe_def trmNe_sub1_dist)
  qed
qed


lemma sub1_tm_def: "[v\<Zpinj>s](a::tm) = tm_of_trm ([v\<Zpinj>s] (tm_to_trm a))"
  by (simp add: sub1_def trms_map_bga_tm_def)
lemma sub1_fm_def: "[v\<Zpinj>s](a::fm) = fm_of_trm ([v\<Zpinj>s] (fm_to_trm a))"
  by (simp add: sub1_def trms_map_bga_fm_def)

(* single-variable substitution distributes across conversion to trm *)
lemma sub1_tm_to_trm: "istm (to_trm a) \<Longrightarrow> [i\<Zpinj>a] tm_to_trm t = tm_to_trm ([i\<Zpinj>a]t)"
  by (simp add: istmI istm_sub1 sub1_tm_def tm_to_of_trm)
lemma sub1_fm_to_trm: "istm (to_trm a) \<Longrightarrow> [i\<Zpinj>a] fm_to_trm p = fm_to_trm ([i\<Zpinj>a]p)"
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
  by (simp add: sub1_def trms_map_bga_tm_def trms_map_trm_def)
lemma sub1_tmVar_ne: "i \<noteq> v \<Longrightarrow> [i\<Zpinj>s]tmVar v = tmVar v"
  by (simp add: sub1_def trms_map_bga_tm_def trms_map_trm_def)

lemma sub1_tm0 [simp]: "[i\<Zpinj>s]tm0 = tm0"
  by (metis free_tm0 free_tm_iff sub1_tm_def sub1_trm_nfree_eq tm_of_to_trm)

lemma sub1_tmSuc [simp]: "[i\<Zpinj>(s::tm)]tmSuc a = tmSuc ([i\<Zpinj>s]a)"
proof -
  have "[i\<Zpinj>s]tmSuc a = tm_of_trm ([i\<Zpinj>s]trmSuc (tm_to_trm a))"
    by (simp add: sub1_tm_def trmSuc_def)
  also have "... = tm_of_trm (trmSuc ([i\<Zpinj>s] tm_to_trm a))" by simp
  also have "... = tmSuc (tm_of_trm ([i\<Zpinj>s] tm_to_trm a))"
    by (simp add: istmI istm_sub1 tm_of_trm_suc)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_tmPred [simp]: "[i\<Zpinj>(s::tm)]tmPred a = tmPred ([i\<Zpinj>s]a)"
proof -
  have "[i\<Zpinj>s]tmPred a = tm_of_trm ([i\<Zpinj>s]trmPred (tm_to_trm a))"
    by (simp add: sub1_tm_def trmPred_def)
  also have "... = tm_of_trm (trmPred ([i\<Zpinj>s] tm_to_trm a))" by simp
  also have "... = tmPred (tm_of_trm ([i\<Zpinj>s] tm_to_trm a))"
    by (simp add: istmI istm_sub1 tm_of_trm_pred)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_tmIfz [simp]: "[i\<Zpinj>(s::tm)]tmIfz c a b = tmIfz ([i\<Zpinj>s]c) ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
proof -
  have "[i\<Zpinj>s]tmIfz c a b = tm_of_trm ([i\<Zpinj>s]trmIfz (tm_to_trm c) (tm_to_trm a) (tm_to_trm b))"
    by (simp add: sub1_tm_def trmIfz_def)
  also have "... = tm_of_trm (trmIfz ([i\<Zpinj>s] tm_to_trm c) ([i\<Zpinj>s] tm_to_trm a) ([i\<Zpinj>s] tm_to_trm b))"
    by simp
  also have "... = tmIfz (tm_of_trm ([i\<Zpinj>s] tm_to_trm c)) (tm_of_trm ([i\<Zpinj>s] tm_to_trm a)) (tm_of_trm ([i\<Zpinj>s] tm_to_trm b))"
    by (simp add: istmI istm_sub1 tm_of_trm_ifz)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_tmApp2 [simp]: "[i\<Zpinj>(s::tm)]tmApp2 d a b = tmApp2 d ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
proof -
  have "[i\<Zpinj>s]tmApp2 d a b = tm_of_trm ([i\<Zpinj>s]trmApp2 d (tm_to_trm a) (tm_to_trm b))"
    by (simp add: sub1_tm_def trmApp2_def)
  also have "... = tm_of_trm (trmApp2 d ([i\<Zpinj>s] tm_to_trm a) ([i\<Zpinj>s] tm_to_trm b))"
    by simp
  also have "... = tmApp2 d (tm_of_trm ([i\<Zpinj>s] tm_to_trm a)) (tm_of_trm ([i\<Zpinj>s] tm_to_trm b))"
    by (simp add: istmI istm_sub1 tm_of_trm_app2)
  finally show ?thesis by (simp add: sub1_tm_def)
qed

lemma sub1_fmEq [simp]: "[i\<Zpinj>(s::tm)]fmEq a b = fmEq ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  by (metis bga.fm_of_trm_eq bga.fm_to_trm.simps(1) istmI istm_sub1 sub1_fm_def sub1_tm_def
      to_trm_tm_def trmEq_sub1_dist trm_eq_prim.trmEq_def)

lemma sub1_fmNe [simp]: "[i\<Zpinj>(s::tm)]fmNe a b = fmNe ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  by (metis bga.fm_of_trm_ne bga.fm_to_trm.simps(2) istmI istm_sub1 sub1_fm_def sub1_tm_def
      to_trm_tm_def trmNe_sub1_dist trm_ne_prim.trmNe_def)


subsection "Multi-variable substitution"

(* all substitutions in a substitution map represent well-formed BGA terms *)
definition subm_istm :: "(var \<rightharpoonup> trm) \<Rightarrow> bool" where
  "subm_istm M \<equiv> \<forall>i s. M i = Some s \<longrightarrow> istm s"

lemma istm_subm: "subm_istm M \<Longrightarrow> istm a \<Longrightarrow> istm (M \<downharpoonright> a)"
proof (elim istmE)
  fix ta
  assume "subm_istm M"
  then have M: "\<And>i s. M i = Some s \<Longrightarrow> istm s" by (simp add: subm_istm_def)
  show "a = tm_to_trm ta \<Longrightarrow> istm (M \<downharpoonright> a)"
  proof (induction ta arbitrary: a)
    fix x a
    show "a = tm_to_trm (tmVar x) \<Longrightarrow> istm (M \<downharpoonright> a)"
      by (metis M bga.tm_to_trm.simps(1) istmI not_Some_eq subm_trm_var_None subm_trm_var_Some)
  next
    fix a
    show " a = tm_to_trm tm0 \<Longrightarrow> istm (M \<downharpoonright> a)"
      using istm_0 trm0_def by auto
  next
    fix ta a
    show "(\<And>a. a = tm_to_trm ta \<Longrightarrow> istm (M \<downharpoonright> a)) \<Longrightarrow> a = tm_to_trm (tmSuc ta) \<Longrightarrow> istm (M \<downharpoonright> a)"
      using istm_suc trmSuc_def by auto
  next
    fix ta a
    show "(\<And>a. a = tm_to_trm ta \<Longrightarrow> istm (M \<downharpoonright> a)) \<Longrightarrow> a = tm_to_trm (tmPred ta) \<Longrightarrow> istm (M \<downharpoonright> a)"
      using istm_pred trmPred_def by force
  next
    fix ta1 ta2 ta3 a
    show "(\<And>a. a = tm_to_trm ta1 \<Longrightarrow> istm (M \<downharpoonright> a)) \<Longrightarrow>
       (\<And>a. a = tm_to_trm ta2 \<Longrightarrow> istm (M \<downharpoonright> a)) \<Longrightarrow>
       (\<And>a. a = tm_to_trm ta3 \<Longrightarrow> istm (M \<downharpoonright> a)) \<Longrightarrow>
       a = tm_to_trm (tmIfz ta1 ta2 ta3) \<Longrightarrow> istm (M \<downharpoonright> a)"
      using istm_ifz trmIfz_def by force
  next
    fix x1a ta1 ta2 a
    show "(\<And>a. a = tm_to_trm ta1 \<Longrightarrow> istm (M \<downharpoonright> a)) \<Longrightarrow>
       (\<And>a. a = tm_to_trm ta2 \<Longrightarrow> istm (M \<downharpoonright> a)) \<Longrightarrow>
       a = tm_to_trm (tmApp2 x1a ta1 ta2) \<Longrightarrow> istm (M \<downharpoonright> a)"
      using istm_app2 trm_defs(7) by auto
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
    have x: "istm (M \<downharpoonright> tm_to_trm x)" using M istmI istm_subm by auto
    have y: "istm (M \<downharpoonright> tm_to_trm y)" using M istmI istm_subm by auto
    show "isfm (M \<downharpoonright> a)"
      by (metis a bga.fm_to_trm.simps(1) isfmI tm_to_of_trm trmEq_def trmEq_subm_dist x y)
  next
    fix x y
    assume "f = fmNe x y"
    then have a: "a = trmNe (tm_to_trm x) (tm_to_trm y)" by (simp add: a trmNe_def)
    have x: "istm (M \<downharpoonright> tm_to_trm x)" using M istmI istm_subm by auto
    have y: "istm (M \<downharpoonright> tm_to_trm y)" using M istmI istm_subm by auto
    show "isfm (M \<downharpoonright> a)"
      by (metis a bga.fm_to_trm.simps(2) isfmI tm_to_of_trm trmNe_def trmNe_subm_dist x y)
  qed
qed

lemma subm_tm_def: "M \<downharpoonright> (a::tm) = tm_of_trm (M \<downharpoonright> (tm_to_trm a))"
  by (simp add: subm_def trms_map_bga_tm_def)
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
    by (simp add: M istmI istm_subm tm_of_trm_suc)
  finally show ?thesis by (simp add: subm_tm_def)
qed

lemma subm_tmPred [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> tmPred a = tmPred (M \<downharpoonright> a)"
proof -
  assume M: "subm_istm M"
  have "M \<downharpoonright> tmPred a = tm_of_trm (M \<downharpoonright> trmPred (tm_to_trm a))" by (simp add: subm_tm_def trmPred_def)
  also have "... = tm_of_trm (trmPred (M \<downharpoonright> tm_to_trm a))" by simp
  also have "... = tmPred (tm_of_trm (M \<downharpoonright> tm_to_trm a))"
    by (simp add: M istmI istm_subm tm_of_trm_pred)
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
    using M istmI istm_subm tm_of_trm_ifz by force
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
    using M istmI istm_subm tm_of_trm_app2 by auto
  finally show ?thesis by (simp add: subm_tm_def)
qed

lemma subm_fmEq [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> fmEq a b = fmEq (M \<downharpoonright> a) (M \<downharpoonright> b)"
  using fm_of_trm_eq istmI istm_subm subm_fm_def subm_tm_def trmEq_def by auto

lemma subm_fmNe [simp]: "subm_istm M \<Longrightarrow> M \<downharpoonright> fmNe a b = fmNe (M \<downharpoonright> a) (M \<downharpoonright> b)"
  using fm_of_trm_ne istmI istm_subm subm_fm_def subm_tm_def trmNe_def by auto

end


section "Recursive definitions"

context bga
begin

(* all definitions are well-formed terms in BGA syntax *)
lemma dfn_is_istm: "dfn_is d k t \<Longrightarrow> istm t"
  using dfn_is_def dfns_def istmI by auto

(* correspondence of tm_dfn_is and dfn_is *)
lemma tm_dfn_is_dfn_is: "tm_dfn_is d k b \<longleftrightarrow> dfn_is d k (tm_to_trm b)"
proof (intro iffI)
  assume d: "tm_dfn_is d k b"
  have lt: "d < length dfns" using bga.dfns_def bga.tm_dfn_is_def d by auto
  have eq: "dfns ! d = tm_to_trm b" using d dfns_def tm_dfn_is_def by force
  have fr: "fresh k (tm_to_trm b)" using d tm_dfn_is_def by auto
  show "dfn_is d k (tm_to_trm b)" using dfn_is_def eq fr lt by blast
next
  assume d: "dfn_is d k (tm_to_trm b)"
  have lt: "d < length tm_dfns" using d dfn_is_def dfns_def by auto
  have eq: "tm_dfns ! d = b" using bga.dfns_def d dfn_is_def tm_to_trm_inj by auto
  have fr: "fresh k b" using d dfn_is_def by auto
  show "tm_dfn_is d k b" by (simp add: eq fr lt tm_dfn_is_def)
qed

lemma length_tm_dfns: "length tm_dfns = length dfns" by (simp add: dfns_def)

lemma tm_dfn_isI: "d < length tm_dfns \<Longrightarrow> tm_dfns ! d = b \<Longrightarrow> fresh k b \<Longrightarrow> tm_dfn_is d k b"
  using tm_dfn_is_def by auto
lemma tm_dfn_isE: "tm_dfn_is d k b \<Longrightarrow>
                  (d < length tm_dfns \<Longrightarrow> tm_dfns ! d = b \<Longrightarrow> fresh k b \<Longrightarrow> P) \<Longrightarrow> P"
  using tm_dfn_is_def by auto

end


section "Numerals in BGA syntax"

context bga
begin

lemma istm_num: "istm (\<^bold>ni)"
proof (induction i)
  show "istm (\<^bold>n0)"
    by (metis bga.tm_to_trm.simps(2) istmI local.trm_num_0 trm0_def)
next
  fix i
  show "istm (\<^bold>ni) \<Longrightarrow> istm (\<^bold>nSuc i)"
    by (metis bga.tm_to_trm.simps(3) istmI local.trm_num_suc tm_to_of_trm trmSuc_def)
qed

lemma tm_of_trm_num: "tm_of_trm (\<^bold>ni) = tmNum i"
proof (induction i, auto)
  fix i
  show "tm_of_trm (\<^bold>ni) = tmNum i \<Longrightarrow> tm_of_trm (\<^bold>S (\<^bold>ni)) = tmSuc (tmNum i)"
    by (simp add: istm_num tm_of_trm_suc)
qed

lemma tm_to_trm_num: "tm_to_trm (tmNum i) = \<^bold>ni"
  by (metis istm_num tm_of_trm_num tm_to_of_trm)

lemma fresh_tmNum: "fresh v (tmNum n)"
  by (metis fresh_tm_iff tm_to_trm_num trm_num_fresh)

end


section "Always-ungrounded BGA terms and formulas"

context bga
begin

(* the bottom term *)
lemma tm_to_trm_bot: "tm_to_trm tmBot = \<^bold>\<bottom>\<^sub>t"
  by (simp add: tmBot_def trm0_def trmBott_def trmPred_def)
lemma tm_of_trm_bot: "tm_of_trm \<^bold>\<bottom>\<^sub>t = tmBot" by (metis bga.tm_to_trm_bot tm_of_to_trm)

lemma istm_bot: "istm \<^bold>\<bottom>\<^sub>t" by (metis tm_to_trm_bot istmI)

(* the bottom formula *)
lemma fm_to_trm_bot: "fm_to_trm fmBot = \<^bold>\<bottom>\<^sub>f"
  by (simp add: fmBot_def fmNat_def tm_to_trm_bot trmBotf_def trmEq_def trmNat_def)
lemma fm_of_trm_bot: "fm_of_trm \<^bold>\<bottom>\<^sub>f = fmBot"
  by (metis fm_to_trm_bot fm_of_to_trm)

lemma isfm_bot: "isfm \<^bold>\<bottom>\<^sub>f" by (metis fm_to_trm_bot isfmI)

end


section "Complementing well-formed formulas in BGA syntax"

context bga (* XXX bga_syntax *)
begin

(* compute the complement of a well-formed formula by swapping equals with unequals. 
   we don't call this trmNeg in part because it doesn't behave as a term constructor:
   e.g., it fails subm_dist1 since it can't represent all trm substitution maps. *)
definition complement :: "trm \<Rightarrow> trm" where
  "complement t \<equiv> if isfm t then fm_to_trm (fm_complement (fm_of_trm t)) else t"

lemma isfm_complement: "isfm (complement t) \<longleftrightarrow> isfm t"
proof (intro iffI)
  show "isfm t \<Longrightarrow> isfm (complement t)"
    using complement_def isfmI by auto
next
  show "isfm (complement t) \<Longrightarrow> isfm t"
    by (metis complement_def)
qed

lemma inj_complement: "inj complement"
proof (intro injI)
  fix x y
  assume eq: "complement x = complement y"
  show "x = y"
  proof (cases "isfm x")
    assume x: "isfm x"
    show "x = y"
    proof (cases "isfm y")
      assume y: "isfm y"
      have "fm_to_trm (fm_complement (fm_of_trm x)) = fm_to_trm (fm_complement (fm_of_trm y))"
        using complement_def eq x y by auto
      then have "fm_complement (fm_of_trm x) = fm_complement (fm_of_trm y)"
        by (simp add: fm_to_trm_inj)
      then have "fm_of_trm x = fm_of_trm y"
        by (simp add: inj_eq inj_fm_complement)
      then show "x = y"
        by (metis fm_to_of_trm x y)
    next
      show "\<not> isfm y \<Longrightarrow> x = y"
        using complement_def eq isfm_complement by force
    qed
  next
    assume nx: "\<not> isfm x"
    then have cx: "complement x = x" by (simp add: complement_def)
    show "x = y"
    proof (cases "isfm y")
      show "isfm y \<Longrightarrow> x = y"
        using cx eq isfm_complement nx by auto
    next
      assume ny: "\<not> isfm y"
      then have cy: "complement y = y" by (simp add: complement_def)
      show "x = y" using cx cy eq by presburger
    qed
  qed
qed

lemma bij_complement: "bij complement"
  by (metis bij_def bij_fm_complement complement_def fm_of_to_trm fm_to_of_trm inj_complement isfmI
      surj_def)

sublocale complement_eq isfm complement trmEq trmNe
proof (unfold_locales)
  fix a b
  show "isfm (a \<^bold>= b) \<Longrightarrow> complement (a \<^bold>= b) = a \<^bold>\<noteq> b"
    by (simp add: complement_def fm_of_trm_eq isfm_eq tm_to_of_trm trm_ne_prim.trmNe_def)
next
  fix a b
  show "isfm (a \<^bold>\<noteq> b) \<Longrightarrow> complement (a \<^bold>\<noteq> b) = a \<^bold>= b"
    by (metis bga_syntax.fm_complement.simps(2) complement_def fm_of_trm_eq fm_of_trm_ne fm_to_of_trm
        isfm_eq isfm_ne)
qed

end


end