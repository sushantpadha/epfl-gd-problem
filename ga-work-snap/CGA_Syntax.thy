section "Closed datatype syntax for computable grounded arithmetic (CGA)"

theory CGA_Syntax
  imports Function
begin

subsection "HOL datatypes representing syntactically-typed CGA terms and formulas"

(* a particular CGA instance is parameterized by a list of function definitions,
   each represented by a term whose free variables are the function's formal parameters *)
(*
locale bga_dfns = bga_types +
  fixes tm_dfns :: "tm list"
begin
end
*)

(* XXX rename cga_syntax *)
locale cga = trm_dfns
begin

(* XXX put this syntax stuff in a cga_syntax locale? *)

(* CGA has only two types: natural numbers and booleans *)
datatype tp = tpNat | tpBool

(* recursive functions are indexed by natural numbers *)
type_synonym dfn = nat

(* this mutually-recursive formulation of CGA makes the traditional term/formula distinction,
   where terms attempt to compute natural numbers while formulas attempt to compute booleans. *)
datatype tm =
    tmVar   var           (* a variable represented as a natural number *)
  | tmNil                 (* natural number zero, or boolean true *)
  | tmSuc   tm            (* successor of natural number tx *)
  | tmPred  tm            (* predecessor of natural number tx *)
  | tmIf    fm tm tm      (* if c then a else b *)
  | tmApp   dfn "tm list" (* invoke a defined function with list of argument terms *)
                          (* XXX 2-argument or k-argument? *)
  (* | tmLam XXX lambda expressions *)
and fm =
    fmEq    tm tm         (* equality test for natural numbers, yielding a boolean *)
  | fmNeg   fm            (* logical negation *)
  | fmOr    fm fm         (* logical disjunction, non-strict in both arguments *)
  (* | fmEx fm  XXX quantifiers *)

end

(* a particular CGA instance is parameterized by a list of function definitions,
   each represented by a term whose free variables are the function's formal parameters *)
(*
locale bga_dfns = bga_types +
  fixes tm_dfns :: "tm list"
begin
end
*)

subsection "Term and formula operators needed to map CGA into the generic trm syntax"

context cga
begin

(* term and formula operators *)
datatype fopr = tfEq | tfNeg | tfOr
datatype topr = to0 | toSuc | toPred | toIf | toApp nat

(* operator coding, using disjoint codes for formula and term operators *)
fun fopr_encode :: "fopr \<Rightarrow> nat" where
    "fopr_encode (tfEq) = 0"
  | "fopr_encode (tfNeg) = 1"
  | "fopr_encode (tfOr) = 2"

fun topr_encode :: "topr \<Rightarrow> nat" where
    "topr_encode (to0) = 3"
  | "topr_encode (toSuc) = 4"
  | "topr_encode (toPred) = 5"
  | "topr_encode (toIf)  = 6"
  | "topr_encode (toApp f) = 7+f"

(* determine the type of an operator code *)
definition oprtp :: "opr \<Rightarrow> tp" where
  "oprtp n \<equiv> if n < 3 then tpBool else tpNat"

lemma fopr_encode_inj: "inj fopr_encode"
proof (intro injI)
  fix x y
  show "fopr_encode x = fopr_encode y \<Longrightarrow> x = y"
  proof (cases x, simp)
    show "fopr_encode y = 0 \<Longrightarrow> tfEq = y" by (cases y, auto)
  next
    show "fopr_encode x = fopr_encode y \<Longrightarrow> x = tfNeg \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "fopr_encode x = fopr_encode y \<Longrightarrow> x = tfOr \<Longrightarrow> x = y" by (cases y, auto)
  qed
qed

lemma topr_encode_inj: "inj topr_encode"
proof (intro injI)
  fix x y
  show "topr_encode x = topr_encode y \<Longrightarrow> x = y"
  proof (cases x, simp)
    show "topr_encode y = 3 \<Longrightarrow> x = to0 \<Longrightarrow> to0 = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toSuc \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toPred \<Longrightarrow> x = y" by (cases y, auto)
  next
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toIf \<Longrightarrow> x = y" by (cases y, auto)
  next
    fix d
    show "topr_encode x = topr_encode y \<Longrightarrow> x = toApp d \<Longrightarrow> x = y" by (cases y, auto)
  qed
qed

end

(* operator coding instantiations *)
instantiation cga.topr :: coding
begin

definition
  encode_topr_def: "\<lbrace>op\<rbrace> \<equiv> cga.topr_encode op"

lemma encode_topr_inj: "inj (encode::cga.topr \<Rightarrow> nat)"
  unfolding encode_topr_def
  by (rule cga.topr_encode_inj)

instance proof qed (rule encode_topr_inj)
end

instantiation cga.fopr :: coding
begin

definition
  encode_fopr_def: "\<lbrace>op\<rbrace> \<equiv> cga.fopr_encode op"

lemma encode_fopr_inj: "inj (encode::cga.fopr \<Rightarrow> nat)"
  unfolding encode_fopr_def
  by (rule cga.fopr_encode_inj)

instance proof qed (rule encode_fopr_inj)
end

context cga
begin

(* disjointness of the formula and term operators *)
lemma fopr_encode_lt: "fopr_encode f < 3" by (cases f, auto)
lemma topr_encode_ge: "topr_encode t \<ge> 3" by (cases t, auto)

lemma fopr_topr_encode_ne: "fopr_encode f \<noteq> topr_encode t"
  by (metis cga.fopr_encode_lt cga.topr_encode_ge linorder_not_le)

lemma oprtp_fopr_encode [simp]: "oprtp (fopr_encode f) = tpBool"
  by (simp add: fopr_encode_lt oprtp_def)
lemma oprtp_topr_encode [simp]: "oprtp (topr_encode t) = tpNat"
  by (simp add: dual_order.strict_iff_not oprtp_def topr_encode_ge)

lemma topr_eq_fopr [simp]: "\<lbrace>t::topr\<rbrace> = \<lbrace>f::fopr\<rbrace> \<longleftrightarrow> False"
  by (metis encode_fopr_def encode_topr_def fopr_topr_encode_ne)
lemma fopr_eq_topr [simp]: "\<lbrace>f::fopr\<rbrace> = \<lbrace>t::topr\<rbrace> \<longleftrightarrow> False"
  by (simp add: encode_fopr_def encode_topr_def fopr_topr_encode_ne)

end

subsection "Injections of CGA term and formula types into the generic syntax"

context cga
begin

abbreviation opr0   :: opr where "opr0 \<equiv> \<lbrace>to0\<rbrace>"
abbreviation oprS   :: opr where "oprS \<equiv> \<lbrace>toSuc\<rbrace>"
abbreviation oprP   :: opr where "oprP \<equiv> \<lbrace>toPred\<rbrace>"
abbreviation oprIf  :: opr where "oprIf \<equiv> \<lbrace>toIf\<rbrace>"
abbreviation oprApp :: "nat \<Rightarrow> opr" where "oprApp d \<equiv> \<lbrace>toApp d\<rbrace>"

abbreviation oprEq  :: opr where "oprEq \<equiv> \<lbrace>tfEq\<rbrace>"
abbreviation oprNeg :: opr where "oprNeg \<equiv> \<lbrace>tfNeg\<rbrace>"
abbreviation oprOr  :: opr where "oprOr \<equiv> \<lbrace>tfOr\<rbrace>"

(* define mutually recursive functions injecting the tm and fm types into trm syntax *)
fun tm_to_trm :: "tm \<Rightarrow> trm" and fm_to_trm :: "fm \<Rightarrow> trm" where
    "tm_to_trm (tmVar v) = trmVar v"
  | "tm_to_trm (tmNil) = trmOpr \<lbrace>to0\<rbrace> 0 []"
  | "tm_to_trm (tmSuc a) = trmOpr \<lbrace>toSuc\<rbrace> 0 [tm_to_trm a]"
  | "tm_to_trm (tmPred a) = trmOpr \<lbrace>toPred\<rbrace> 0 [tm_to_trm a]"
  | "tm_to_trm (tmIf c a b) = trmOpr \<lbrace>toIf\<rbrace> 0 [fm_to_trm c,tm_to_trm a,tm_to_trm b]"
  | "tm_to_trm (tmApp d A) = trmOpr \<lbrace>toApp d\<rbrace> 0 (map tm_to_trm A)"
  | "fm_to_trm (fmEq tx ty) = trmOpr \<lbrace>tfEq\<rbrace> 0 [tm_to_trm tx, tm_to_trm ty]"
  | "fm_to_trm (fmNeg fx) = trmOpr \<lbrace>tfNeg\<rbrace> 0 [fm_to_trm fx]"
  | "fm_to_trm (fmOr fx fy) = trmOpr \<lbrace>tfOr\<rbrace> 0 [fm_to_trm fx, fm_to_trm fy]"

(* recognize trms in the range of these injections *)
definition istm :: "trm \<Rightarrow> bool" where "istm t \<equiv> t \<in> range tm_to_trm"
definition isfm :: "trm \<Rightarrow> bool" where "isfm t \<equiv> t \<in> range fm_to_trm"

abbreviation tm_of_trm :: "trm \<Rightarrow> tm" where "tm_of_trm t \<equiv> the_inv tm_to_trm t"
abbreviation fm_of_trm :: "trm \<Rightarrow> fm" where "fm_of_trm t \<equiv> the_inv fm_to_trm t"

(* determine the CGA type of a trm, if it has one *)
definition trmtp :: "trm \<Rightarrow> tp option" where
  "trmtp t \<equiv> if istm t then Some tpNat else if isfm t then Some tpBool else None"

(* determine whether a trm is has a particular CGA type *)
abbreviation trmis :: "trm \<Rightarrow> tp \<Rightarrow> bool" where
  "trmis t tp \<equiv> trmtp t = Some tp"

(* determine whether a trm is well-typed with either CGA type *)
abbreviation trmwt :: "trm \<Rightarrow> bool" where
  "trmwt t \<equiv> trmtp t \<noteq> None"

(* because the tm and fm datatypes are mutually recursive,
   we need to prove properties like this by simultaneous induction on terms and formulas *)
lemma to_trm_inj:
  shows "tm_to_trm a = tm_to_trm b \<Longrightarrow> a = b"
    and "fm_to_trm p = fm_to_trm q \<Longrightarrow> p = q"
proof (induction a and p arbitrary: b and q)
  fix i b
  show "tm_to_trm (tmVar i) = tm_to_trm b \<Longrightarrow> tmVar i = b" by (cases b, auto)
next
  fix b
  show "tm_to_trm tmNil = tm_to_trm b \<Longrightarrow> tmNil = b" by (cases b, auto)
next
  fix x b
  show "(\<And>b. tm_to_trm x = tm_to_trm b \<Longrightarrow> x = b) \<Longrightarrow>
           tm_to_trm (tmSuc x) = tm_to_trm b \<Longrightarrow> tmSuc x = b" by (cases b, auto)
next
  fix x b
  show "(\<And>b. tm_to_trm x = tm_to_trm b \<Longrightarrow> x = b) \<Longrightarrow>
           tm_to_trm (tmPred x) = tm_to_trm b \<Longrightarrow> tmPred x = b" by (cases b, auto)
next
  fix x1 x2 x3 b
  show "(\<And>q. fm_to_trm x1 = fm_to_trm q \<Longrightarrow> x1 = q) \<Longrightarrow>
       (\<And>b. tm_to_trm x2 = tm_to_trm b \<Longrightarrow> x2 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm x3 = tm_to_trm b \<Longrightarrow> x3 = b) \<Longrightarrow>
       tm_to_trm (tmIf x1 x2 x3) = tm_to_trm b \<Longrightarrow> tmIf x1 x2 x3 = b" by (cases b, auto)
next
  fix d A b
  assume ih: "\<And>a b. a \<in> set A \<Longrightarrow> tm_to_trm a = tm_to_trm b \<Longrightarrow> a = b" and
         b: "tm_to_trm (tmApp d A) = tm_to_trm b"
  from b obtain B where b': "b = tmApp d B" by (cases b, auto)
  have "map tm_to_trm A = map tm_to_trm B \<Longrightarrow> A = B"
    by (metis ih list.inj_map_strong)
  then show "tmApp d A = b"
    using b b' by auto
next
  fix x1 x2 q
  show "(\<And>b. tm_to_trm x1 = tm_to_trm b \<Longrightarrow> x1 = b) \<Longrightarrow>
       (\<And>b. tm_to_trm x2 = tm_to_trm b \<Longrightarrow> x2 = b) \<Longrightarrow>
       fm_to_trm (fmEq x1 x2) = fm_to_trm q \<Longrightarrow> fmEq x1 x2 = q" by (cases q, auto)
next
  fix x q
  show "(\<And>q. fm_to_trm x = fm_to_trm q \<Longrightarrow> x = q) \<Longrightarrow>
           fm_to_trm (fmNeg x) = fm_to_trm q \<Longrightarrow> fmNeg x = q" by (cases q, auto)
next
  fix x1 x2 q
  show "(\<And>q. fm_to_trm x1 = fm_to_trm q \<Longrightarrow> x1 = q) \<Longrightarrow>
       (\<And>q. fm_to_trm x2 = fm_to_trm q \<Longrightarrow> x2 = q) \<Longrightarrow>
       fm_to_trm (fmOr x1 x2) = fm_to_trm q \<Longrightarrow> fmOr x1 x2 = q" by (cases q, auto)
qed

lemma tm_to_trm_inj: "inj tm_to_trm" by (simp add: cga.to_trm_inj(1) injI)
lemma fm_to_trm_inj: "inj fm_to_trm" by (simp add: cga.to_trm_inj(2) injI)

(* XXX instantiate class trm instead
sublocale tm: syntax_trm_inj "tm_to_trm" by (unfold_locales, simp add: tm_to_trm_inj)
sublocale fm: syntax_trm_inj "fm_to_trm" by (unfold_locales, rule fm_to_trm_inj)
*)

(* bijectiveness *)
lemma tm_of_to_trm [simp]: "tm_of_trm (tm_to_trm t) = t" by (simp add: the_inv_f_f tm_to_trm_inj)
lemma fm_of_to_trm [simp]: "fm_of_trm (fm_to_trm t) = t" by (simp add: the_inv_f_f fm_to_trm_inj)

lemma tm_to_of_trm: "istm t \<Longrightarrow> tm_to_trm (tm_of_trm t) = t"
  by (simp add: f_the_inv_into_f istm_def tm_to_trm_inj)
lemma fm_to_of_trm: "isfm t \<Longrightarrow> fm_to_trm (fm_of_trm t) = t"
  by (simp add: f_the_inv_into_f isfm_def fm_to_trm_inj)


(* free variables represent only natural numbers, not booleans *)
lemma fm_to_trm_ne_var: "fm_to_trm f \<noteq> trmVar i" by (cases f, auto)

lemma istm_var: "istm (\<^bold>vi)" by (metis istm_def range_eqI tm_to_trm.simps(1))
lemma isfm_var: "\<not>isfm (\<^bold>vi)" by (metis fm_to_trm_ne_var image_iff isfm_def)

lemma tm_to_trm_oprtp: "tm_to_trm t = trmOpr op b T \<Longrightarrow> oprtp op = tpNat"
proof (cases t, auto)
  show "t = tmNil \<Longrightarrow> op = \<lbrace>to0\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = [] \<Longrightarrow> oprtp \<lbrace>to0\<rbrace> = tpNat"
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
  show "t = tmIf x51 x52 x53 \<Longrightarrow>
       op = \<lbrace>toIf\<rbrace> \<Longrightarrow>
       b = 0 \<Longrightarrow> T = [fm_to_trm x51, tm_to_trm x52, tm_to_trm x53] \<Longrightarrow> oprtp \<lbrace>toIf\<rbrace> = tpNat"
    using encode_topr_def oprtp_topr_encode by presburger
next
  fix x61 x62
  show "t = tmApp x61 x62 \<Longrightarrow>
       op = \<lbrace>toApp x61\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = map tm_to_trm x62 \<Longrightarrow> oprtp \<lbrace>toApp x61\<rbrace> = tpNat"
    using encode_topr_def oprtp_topr_encode by presburger
qed

lemma fm_to_trm_oprtp: "fm_to_trm f = trmOpr op b T \<Longrightarrow> oprtp op = tpBool"
proof (cases f, auto)
  fix x11 x12
  show "f = fmEq x11 x12 \<Longrightarrow>
       op = \<lbrace>tfEq\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = [tm_to_trm x11, tm_to_trm x12] \<Longrightarrow> oprtp \<lbrace>tfEq\<rbrace> = tpBool"
    using encode_fopr_def oprtp_fopr_encode by presburger
next
  fix x2
  show "f = fmNeg x2 \<Longrightarrow> op = \<lbrace>tfNeg\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = [fm_to_trm x2] \<Longrightarrow> oprtp \<lbrace>tfNeg\<rbrace> = tpBool"
    using encode_fopr_def oprtp_fopr_encode by presburger
next
  fix x31 x32
  show "f = fmOr x31 x32 \<Longrightarrow>
       op = \<lbrace>tfOr\<rbrace> \<Longrightarrow> b = 0 \<Longrightarrow> T = [fm_to_trm x31, fm_to_trm x32] \<Longrightarrow> oprtp \<lbrace>tfOr\<rbrace> = tpBool"
    using encode_fopr_def oprtp_fopr_encode by presburger
qed

(* no generic trm represents both a CGA term and a CGA formula *)
lemma istm_isfm_distinct: "istm t \<Longrightarrow> isfm t \<Longrightarrow> P"
proof (cases t)
  fix i
  show "istm t \<Longrightarrow> isfm t \<Longrightarrow> t = \<^bold>vi \<Longrightarrow> P" by (simp add: isfm_var)
next
  fix op b T
  show "istm t \<Longrightarrow> isfm t \<Longrightarrow> t = trmOpr op b T \<Longrightarrow> P"
    by (metis cga.tp.distinct(1) fm_to_trm_oprtp image_iff isfm_def istm_def tm_to_trm_oprtp)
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
instantiation cga.tm :: trms begin
definition trms_bga_tm_def: "trms t \<equiv> {cga.tm_to_trm t}"
definition trms_map_bga_tm_def:
  "trms_map f t \<equiv> cga.tm_of_trm (trms_map f (cga.tm_to_trm t))"
instance proof qed
end

instantiation cga.fm :: trms begin
definition trms_bga_fm_def: "trms t \<equiv> {cga.fm_to_trm t}"
definition trms_map_bga_fm_def:
  "trms_map f t \<equiv> cga.fm_of_trm (trms_map f (cga.fm_to_trm t))"
instance proof qed
end


subsection "Definitions as well-typed CGA terms"

context cga
begin

(* predicate: definition d represents well-formed CGA term t *)
definition dfn_is_tm :: "dfn \<Rightarrow> tm \<Rightarrow> bool" where
  "dfn_is_tm i t \<equiv> i < length dfns \<and> dfns ! i = tm_to_trm t"

end

(* this locale represents a CGA instance all of whose definitions are well-typed *)
locale bga_dfns_wt = cga +
  assumes dfns_wt: "\<forall>i < length dfns. trmwt (dfns ! i)"


subsection "Closed datatype formulation of basic grounded arithmetic (CGA)"

context cga
begin

(* a closed HOL datatype exactly representing the well-formed CGA terms *)
(* XXX this cgat stuff is probably deprecated by tm/fm above and to be deleted *)
datatype cgat =
    cgatVar var
  | cgat0
  | cgatSuc cgat
  | cgatPred cgat
  | cgatEq cgat cgat
  | cgatNot cgat
  | cgatOr cgat cgat
  | cgatIf cgat cgat cgat
  | cgatApp nat "cgat list"

(* CGA terms can have one of two types *)
datatype cgatype = bgaNat | bgaBool

(* free variables in cgat terms *)
fun cgat_free :: "var \<Rightarrow> cgat \<Rightarrow> bool" where
    "cgat_free i (cgatVar j) = (i = j)"
  | "cgat_free i (cgat0) = False"
  | "cgat_free i (cgatSuc a) = cgat_free i a"
  | "cgat_free i (cgatPred a) = cgat_free i a"
  | "cgat_free i (cgatEq a b) = (cgat_free i a \<or> cgat_free i b)"
  | "cgat_free i (cgatNot a) = cgat_free i a"
  | "cgat_free i (cgatOr a b) = (cgat_free i a \<or> cgat_free i b)"
  | "cgat_free i (cgatIf c a b) = (cgat_free i c \<or> cgat_free i a \<or> cgat_free i b)"
  | "cgat_free i (cgatApp d T) = (\<exists>t \<in> set T. cgat_free i t)"

definition cgat_fresh :: "var \<Rightarrow> cgat \<Rightarrow> bool" where
    "cgat_fresh i t \<equiv> \<forall>j\<ge>i. \<not>cgat_free j t"

end

end