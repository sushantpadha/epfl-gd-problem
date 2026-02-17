section "Operational semantics of BGA"

theory BGA_Semantics
  imports Grounded_Logic BGA_Proof
begin

context bga
begin

(* a reduction step count for the operational semantics is just a natural number *)
type_synonym step = nat

subsection "Operational semantics formulated over closed BGA term and formula syntax"

inductive ost :: "asn \<Rightarrow> step \<Rightarrow> tm \<Rightarrow> any \<Rightarrow> bool" where
    ost_varI:  "ost A (Suc sp) (tmVar i) r" if "A i = Suc r"
  | ost_0I:    "ost A (Suc sp) (tm0) 0"
  | ost_sucI:  "ost A (Suc sp) (tmSuc a) (Suc ra)" if "ost A sp a ra"
  | ost_predI: "ost A (Suc sp) (tmPred a) ra" if "ost A sp a (Suc ra)"
  | ost_ifzI1: "ost A (Suc sp) (tmIfz c a b) ra" if "ost A sp c (0)" and "ost A sp a ra"
  | ost_ifzI2: "ost A (Suc sp) (tmIfz c a b) rb" if "ost A sp c (Suc n)" and "ost A sp b rb"
  | ost_app2I: "ost A (Suc sp) (tmApp2 d a b) r" if "tm_dfn_is d 2 c" and
                                                    "ost A sp a ra" and "ost A sp b rb" and
                                                    "ost (asn2 (Suc ra) (Suc rb)) sp c r"

inductive osf :: "asn \<Rightarrow> step \<Rightarrow> fm \<Rightarrow> any \<Rightarrow> bool" where
    osf_eqI:   "osf A (Suc sp) (fmEq a b) \<lbrace>na = nb\<rbrace>" if "ost A sp a na" and "ost A sp b nb"
  | osf_neI:   "osf A (Suc sp) (fmNe a b) \<lbrace>na \<noteq> nb\<rbrace>" if "ost A sp a na" and "ost A sp b nb"


(* nothing gets reduced in zero steps *)
lemma ost_step0 [simp]: "ost A 0 t r = False"
  using ost.cases by blast
lemma osf_step0 [simp]: "osf A 0 f r = False"
  by (simp add: bga.osf.simps)


subsection "Operational semantics formulated over the generic term syntax"

(* a concrete fully-reduced arithmetic value 
datatype val = vN nat | vB bool
*)

(* inductive reduction semantics for natural-number terms *)
(* note that os assigns semantic values to some syntactically invalid terms,
   such as (a \<^bold>\<or> b) where a is true and b is syntactically invalid (\<not>vt a) *)
(* XXX should we replace asn with fasn and just use codable finite assignments throughout? *)
(* XXX future simplification: support only if-zero-else not general if-then-else *)
(* XXX future simplification: constrain semantics to 2-argument function application only *)
inductive os :: "asn \<Rightarrow> step \<Rightarrow> trm \<Rightarrow> any \<Rightarrow> bool" where
    os_varI:  "os A (Suc sp) (\<^bold>vi) r" if "A i = Suc r"
  | os_0I:    "os A (Suc sp) (\<^bold>0) 0"
  | os_sucI:  "os A (Suc sp) (\<^bold>S a) (Suc ra)" if "os A sp a ra"
  | os_predI: "os A (Suc sp) (\<^bold>P a) ra" if "os A sp a (Suc ra)"
(*| os_predI2: "os A (Suc sp) (\<^bold>P a) 0" if "os A sp a 0"  need? *)
  | os_eqI:   "os A (Suc sp) (a \<^bold>= b) \<lbrace>na = nb\<rbrace>" if "os A sp a na" and "os A sp b nb"
  | os_neI:   "os A (Suc sp) (a \<^bold>\<noteq> b) \<lbrace>na \<noteq> nb\<rbrace>" if "os A sp a na" and "os A sp b nb"
(*| os_negI:  "os A (Suc sp) (\<^bold>\<not>a) \<lbrace>\<not>ra\<rbrace>" if "os A sp a \<lbrace>ra\<rbrace>" - removed from BGA *)
(*| "os A (Suc sp) (a \<^bold>\<or> b) \<lbrace>True\<rbrace>" if "os A sp a \<lbrace>True\<rbrace>"   - removed disjunction from BGA
  | "os A (Suc sp) (a \<^bold>\<or> b) \<lbrace>True\<rbrace>" if "os A sp b \<lbrace>True\<rbrace>"
  | "os A (Suc sp) (a \<^bold>\<or> b) \<lbrace>False\<rbrace>" if "os A sp a \<lbrace>False\<rbrace>" and "os A sp b \<lbrace>False\<rbrace>"*)
  | os_ifzI1: "os A (Suc sp) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) ra" if "os A sp c (0)" and "os A sp a ra"
  | os_ifzI2: "os A (Suc sp) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) rb" if "os A sp c (Suc n)" and "os A sp b rb"
  | os_app2I: "os A (Suc sp) ((d\<^bold>[a,b\<^bold>])) r" if "dfn_is d 2 c" and
                                              "os A sp a ra" and "os A sp b rb" and
                                              "os (asn2 (Suc ra) (Suc rb)) sp c r"

abbreviation app_args :: "asn \<Rightarrow> step \<Rightarrow> trm list \<Rightarrow> bool" where
    "app_args A s T \<equiv> \<forall>i<length T. \<exists>r. A i = Suc r \<and> os A s (T!i) r"

(* operational semantics of the closed BGA syntax types *)
definition tm_os :: "asn \<Rightarrow> step \<Rightarrow> tm \<Rightarrow> any \<Rightarrow> bool" where
  "tm_os A s t r \<equiv> os A s (tm_to_trm t) r"
definition fm_os :: "asn \<Rightarrow> step \<Rightarrow> fm \<Rightarrow> any \<Rightarrow> bool" where
  "fm_os A s t r \<equiv> os A s (fm_to_trm t) r"


(* nothing gets reduced in zero steps *)
lemma os_step0 [simp]: "os A 0 t r = False"
  by (intro iffI, cases rule: os.cases, auto)

(* reduction under the empty assignment implies reduction under any assignment *)
lemma os_asn0: "os A s t r \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' s t r"
proof (induction rule: os.induct)
  fix A i r sp
  show "A i = Suc r \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' (Suc sp) (trmVar i) r" by (simp add: asn0_def)
next
  fix A sp
  show "os A' (Suc sp) \<^bold>0 0" by (simp add: os_0I)
next
  fix A sp a ra
  show "(A = A\<^sub>0 \<Longrightarrow> os A' sp a ra) \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' (Suc sp) (\<^bold>S a) (Suc ra)"
    by (simp add: os_sucI)
next
  fix A sp a ra
  show "(A = A\<^sub>0 \<Longrightarrow> os A' sp a (Suc ra)) \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' (Suc sp) (\<^bold>P a) ra"
    by (simp add: os_predI)
next
  fix A sp a na b nb
  show "(A = A\<^sub>0 \<Longrightarrow> os A' sp a na) \<Longrightarrow>
        (A = A\<^sub>0 \<Longrightarrow> os A' sp b nb) \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' (Suc sp) (a \<^bold>= b) \<lbrace>na = nb\<rbrace>"
    using os_eqI by auto
next
  fix A sp a na b nb
  show "(A = A\<^sub>0 \<Longrightarrow> os A' sp a na) \<Longrightarrow>
        (A = A\<^sub>0 \<Longrightarrow> os A' sp b nb) \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' (Suc sp) (a \<^bold>\<noteq> b) \<lbrace>na \<noteq> nb\<rbrace>"
    using os_neI by auto
next
  fix A sp c a ra b
  show "(A = A\<^sub>0 \<Longrightarrow> os A' sp c 0) \<Longrightarrow>
        (A = A\<^sub>0 \<Longrightarrow> os A' sp a ra) \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' (Suc sp) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) ra"
    using os_ifzI1 by auto
next
  fix A sp c n b rb a
  show "(A = A\<^sub>0 \<Longrightarrow> os A' sp c (Suc n)) \<Longrightarrow>
        (A = A\<^sub>0 \<Longrightarrow> os A' sp b rb) \<Longrightarrow> A = A\<^sub>0 \<Longrightarrow> os A' (Suc sp) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) rb"
    using os_ifzI2 by auto
next
  fix d c A sp a ra b rb r
  show "dfn_is d 2 c \<Longrightarrow> (A = A\<^sub>0 \<Longrightarrow> os A' sp a ra) \<Longrightarrow> (A = A\<^sub>0 \<Longrightarrow> os A' sp b rb) \<Longrightarrow>
        os (asn2 (Suc ra) (Suc rb)) sp c r \<Longrightarrow>
        (asn2 (Suc ra) (Suc rb) = A\<^sub>0 \<Longrightarrow> os A' sp c r) \<Longrightarrow> A = A\<^sub>0
        \<Longrightarrow> os A' (Suc sp) (d\<^bold>[a, b\<^bold>]) r"
    using os_app2I by blast
qed

(* two assignments reduce a term identically if they agree on all the free variables in the term *)
lemma os_equiv_asn_imp: "\<forall>i. trm_free i t \<longrightarrow> A i = A' i \<Longrightarrow> os A s t r \<Longrightarrow> os A' s t r"
proof (induction s arbitrary: t r, simp)
  fix s t r
  assume ih: "\<And>t r. \<forall>i. trm_free i t \<longrightarrow> A i = A' i \<Longrightarrow> os A s t r \<Longrightarrow> os A' s t r" and
         freq: "\<forall>i. trm_free i t \<longrightarrow> A i = A' i"
  have ih': "\<And>i op T t'. t = trmOpr op 0 T \<Longrightarrow> t' \<in> set T \<Longrightarrow> trm_free i t' \<Longrightarrow> A i = A' i"
    using freq trm_free_opr by auto
  show "os A (Suc s) t r \<Longrightarrow> os A' (Suc s) t r"
  proof (cases rule: os.cases, auto)
    (* variable *)
    fix i
    show "A i = Suc r \<Longrightarrow> t = \<^bold>vi \<Longrightarrow> os A' (Suc s) (\<^bold>vi) r"
      by (simp add: freq os.intros(1))
  next
    (* zero *)
    show "os A' (Suc s) \<^bold>0 0"
      by (simp add: freq os.intros(2))
  next
    (* successor *)
    fix a raa
    show "r = Suc raa \<Longrightarrow> os A s a raa \<Longrightarrow> t = \<^bold>S a \<Longrightarrow> os A' (Suc s) (\<^bold>S a) (Suc raa)"
      using freq ih os.intros trmSuc_def by auto
  next
    (* predecessor *)
    fix a
    show "os A s a (Suc r) \<Longrightarrow> t = \<^bold>P a \<Longrightarrow> os A' (Suc s) (\<^bold>P a) r"
      using freq ih os.intros(4) trmPred_def by auto
  next
    (* clamping predecessor *)
(*
    fix a
    show "os A (Suc s) (\<^bold>P a) 0 \<Longrightarrow> r = 0 \<Longrightarrow> os A s a 0 \<Longrightarrow> t = \<^bold>P a \<Longrightarrow> os A' (Suc s) (\<^bold>P a) 0"
      using freq ih os.intros(5) trmPred_def by simp
*)
  next
    (* equality *)
    fix a na b nb
    assume t: "t = a \<^bold>= b" and a: "os A s a na" and b: "os A s b nb" and r: "r = \<lbrace>na = nb\<rbrace>"
    from a have a': "os A' s a na" using ih ih' t trmEq_def by fastforce
    from b have b': "os A' s b nb" using ih ih' t trmEq_def by fastforce
    show "os A' (Suc s) (a \<^bold>= b) \<lbrace>na = nb\<rbrace>" by (simp add: a' b' os_eqI)
  next
    (* inequality *)
    fix a na b nb
    assume t: "t = a \<^bold>\<noteq> b" and a: "os A s a na" and b: "os A s b nb" and r: "r = \<lbrace>na \<noteq> nb\<rbrace>"
    from a have a': "os A' s a na" using ih ih' t trmNe_def by fastforce
    from b have b': "os A' s b nb" using ih ih' t trmNe_def by fastforce
    show "os A' (Suc s) (a \<^bold>\<noteq> b) \<lbrace>na \<noteq> nb\<rbrace>" by (simp add: a' b' os_neI)
  next
(*
    (* negation *)
    fix a raa
    show "r = \<lbrace>\<not> raa\<rbrace> \<Longrightarrow> os A s a \<lbrace>raa\<rbrace> \<Longrightarrow> t = \<^bold>\<not>a \<Longrightarrow> os A' (Suc s) (\<^bold>\<not>a) \<lbrace>\<not> raa\<rbrace>"
      using ih ih' os_negI trmNeg_def by auto
  next
    (* disjunction: left-side true case *)
    fix a b
    show "r = \<lbrace>True\<rbrace> \<Longrightarrow> os A s a \<lbrace>True\<rbrace> \<Longrightarrow> t = a \<^bold>\<or> b \<Longrightarrow> os A' (Suc s) (a \<^bold>\<or> b) \<lbrace>True\<rbrace>"
      by (metis ih ih' list.set_intros(1) os.intros(8) trmOr_def)
  next
    (* disjunction: right-side true case *)
    fix a b
    show "r = \<lbrace>True\<rbrace> \<Longrightarrow> os A s b \<lbrace>True\<rbrace> \<Longrightarrow> t = a \<^bold>\<or> b \<Longrightarrow> os A' (Suc s) (a \<^bold>\<or> b) \<lbrace>True\<rbrace>"
      by (metis ih ih' list.set_intros(1) list.set_intros(2) os.intros(9) trmOr_def)
  next
    (* disjunction: false case *)
    fix a b
    show "r = \<lbrace>False\<rbrace> \<Longrightarrow> os A s a \<lbrace>False\<rbrace> \<Longrightarrow> os A s b \<lbrace>False\<rbrace> \<Longrightarrow> t = a \<^bold>\<or> b \<Longrightarrow> os A' (Suc s) (a \<^bold>\<or> b) \<lbrace>False\<rbrace>"
      using ih ih' os.intros(10) trmOr_def by fastforce
*)
  next
    (* if-zero: true case *)
    fix c a b
    show "os A s c 0 \<Longrightarrow> os A s a r \<Longrightarrow> t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<Longrightarrow> os A' (Suc s) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) r"
      using freq ih os_ifzI1 trmIfz_def by auto
  next
    (* if-zero: false case *)
    fix c a b n
    show "os A s c (Suc n) \<Longrightarrow> os A s b r \<Longrightarrow> t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<Longrightarrow> os A' (Suc s) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) r"
      by (metis os_ifzI2 ih ih' list.set_intros(1,2) trmIfz_def)
  next
    (* function application *)
    fix d c a raa b rb
    show "dfn_is d 2 c \<Longrightarrow>
       os A s a raa \<Longrightarrow>
       os A s b rb \<Longrightarrow>
       os (asn2 (Suc raa) (Suc rb)) s c r \<Longrightarrow> t = d\<^bold>[a, b\<^bold>] \<Longrightarrow> os A' (Suc s) (d\<^bold>[a, b\<^bold>]) r"
      by (metis os_app2I free_trm freq ih trmApp2_free_dist)
  qed
qed

lemma os_equiv_asn: "\<forall>i. trm_free i t \<longrightarrow> A i = A' i \<Longrightarrow> os A s t r \<longleftrightarrow> os A' s t r"
  by (metis os_equiv_asn_imp)

(* the operational semantics is monotonic with step count *)
lemma os_mono_Suc: "os A s t r \<Longrightarrow> os A (Suc s) t r"
proof (induction s arbitrary: A t r, simp)
  fix A s t r
  assume ih: "\<And>A t r. os A s t r \<Longrightarrow> os A (Suc s) t r"
  show "os A (Suc s) t r \<Longrightarrow> os A (Suc (Suc s)) t r"
    by (cases rule: os.cases, auto intro: os.intros dest: ih)
qed

lemma free_vars_os_iff: "\<forall>i \<in> free_vars (t::trm). A i = A' i \<Longrightarrow> os A s t r \<longleftrightarrow> os A' s t r"
  by (simp add: free_trm free_vars_memb os_equiv_asn)

lemma os_mono_delta: "os A s t r \<Longrightarrow> os A (s+d) t r"
  by (induction d, auto intro: os_mono_Suc)

lemma os_mono: "os A s t r \<Longrightarrow> s \<le> s' \<Longrightarrow> os A s' t r"
  using nat_le_iff_add os_mono_delta by auto

(* only valid terms ever get reduced (not anymore)
lemma os_vt: "os A s t r \<Longrightarrow> vt t"
  by (induction rule: os.induct, auto intro: vt.intros simp: trm_app_def)
*)

(* elimination rules for specific operators in the operational semantics *)
lemma os_varE: "os A s (\<^bold>vi) r \<Longrightarrow> (\<And>sp. s = Suc sp \<Longrightarrow> A i = Suc r \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_0E: "os A s (\<^bold>0) r \<Longrightarrow> (\<And>sp. s = Suc sp \<Longrightarrow> r = 0 \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_sucE: "os A s (\<^bold>S a) r \<Longrightarrow> (\<And>sp rp. s = Suc sp \<Longrightarrow> os A sp a rp \<Longrightarrow> r = Suc rp \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_predE: "os A s (\<^bold>P a) r \<Longrightarrow>
                 (\<And>sp. s = Suc sp \<Longrightarrow> os A sp a (Suc r) \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_eqE: "os A s (a \<^bold>= b) r \<Longrightarrow>
               (\<And>sp na nb. s = Suc sp \<Longrightarrow> os A sp a na \<Longrightarrow> os A sp b nb \<Longrightarrow> r = \<lbrace>na = nb\<rbrace> \<Longrightarrow> P) 
               \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_neE: "os A s (a \<^bold>\<noteq> b) r \<Longrightarrow>
               (\<And>sp na nb. s = Suc sp \<Longrightarrow> os A sp a na \<Longrightarrow> os A sp b nb \<Longrightarrow> r = \<lbrace>na \<noteq> nb\<rbrace> \<Longrightarrow> P) 
               \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

(*
lemma os_negE: "os A s (\<^bold>\<not>a) r \<Longrightarrow> 
                (\<And>sp ra. s = Suc sp \<Longrightarrow> os A sp a \<lbrace>ra\<rbrace> \<Longrightarrow> r = \<lbrace>\<not> ra\<rbrace> \<Longrightarrow> P) 
                \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_orE: "os A s (a \<^bold>\<or> b) r \<Longrightarrow>
               (\<And>sp. s = Suc sp \<Longrightarrow> os A sp a \<lbrace>True\<rbrace> \<Longrightarrow> r = \<lbrace>True\<rbrace> \<Longrightarrow> P) \<Longrightarrow>
               (\<And>sp. s = Suc sp \<Longrightarrow> os A sp b \<lbrace>True\<rbrace> \<Longrightarrow> r = \<lbrace>True\<rbrace> \<Longrightarrow> P) \<Longrightarrow>
               (\<And>sp. s = Suc sp \<Longrightarrow> os A sp a \<lbrace>False\<rbrace> \<Longrightarrow> os A sp b \<lbrace>False\<rbrace> \<Longrightarrow> r = \<lbrace>False\<rbrace> \<Longrightarrow> P)
               \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_or_trueE: "os A s (a \<^bold>\<or> b) \<lbrace>True\<rbrace> \<Longrightarrow>
                    (\<And>sp. s = Suc sp \<Longrightarrow> os A sp a \<lbrace>True\<rbrace> \<Longrightarrow> P) \<Longrightarrow>
                    (\<And>sp. s = Suc sp \<Longrightarrow> os A sp b \<lbrace>True\<rbrace> \<Longrightarrow> P)
                    \<Longrightarrow> P"
  using os_orE by blast

lemma os_or_falseE: "os A s (a \<^bold>\<or> b) \<lbrace>False\<rbrace> \<Longrightarrow>
                     (\<And>sp. s = Suc sp \<Longrightarrow> os A sp a \<lbrace>False\<rbrace> \<Longrightarrow> os A sp b \<lbrace>False\<rbrace> \<Longrightarrow> P)
                     \<Longrightarrow> P"
  using os_orE by blast
*)

lemma os_ifzE: "os A s (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) r \<Longrightarrow>
               (\<And>sp. s = Suc sp \<Longrightarrow> os A sp c (0) \<Longrightarrow> os A sp a r \<Longrightarrow> P) \<Longrightarrow>
               (\<And>sp n. s = Suc sp \<Longrightarrow> os A sp c (Suc n) \<Longrightarrow> os A sp b r \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

lemma os_app2E: "os A s (d\<^bold>[a,b\<^bold>]) r \<Longrightarrow>
                (\<And>sp ra rb c. s = Suc sp \<Longrightarrow> dfn_is d 2 c \<Longrightarrow> os A sp a ra \<Longrightarrow> os A sp b rb \<Longrightarrow>
                               os (asn2 (Suc ra) (Suc rb)) sp c r \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

(* the operational semantics is deterministic aka consistent aka single-valued *)
lemma os_single_valued: "single_valuedp (os A s)"
proof (induction s arbitrary: A)
  fix A
  show "single_valuedp (os A 0)"
    by (intro single_valuedpI, cases rule: os.cases, auto)
next
  fix sp A
  assume h: "\<And>A. single_valuedp (os A sp)"
  then have ih: "\<And>A t r r'. os A sp t r \<Longrightarrow> os A sp t r' \<Longrightarrow> r = r'" by (rule single_valuedpD)
  show "single_valuedp (os A (Suc sp))"
  proof (intro single_valuedpI, cases rule: os.cases, simp)
    (* variable reference *)
    fix x y z i
    show "os A (Suc sp) x z \<Longrightarrow> x = \<^bold>vi \<Longrightarrow> A i = Suc y \<Longrightarrow> y = z"
      by (auto elim: os_varE)
  next
    (* successor *)
    fix x y z
    show "os A (Suc sp) x z \<Longrightarrow> x = \<^bold>0 \<Longrightarrow> y = 0 \<Longrightarrow> y = z"
      by (auto elim: os_0E)
  next
    (* successor *)
    fix x y z sp' xp yp
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc sp' \<Longrightarrow> x = \<^bold>S xp \<Longrightarrow> y = Suc yp \<Longrightarrow> os A sp' xp yp \<Longrightarrow> y = z"
      by (metis ih nat.inject os_sucE)
  next
    (* predecessor *)
    fix x y z sp' xs
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc sp' \<Longrightarrow> x = \<^bold>P xs \<Longrightarrow> os A sp' xs (Suc y) \<Longrightarrow> y = z"
      by (metis Zero_not_Suc ih nat.sel(2) os_predE)
  next
    (* clamping predecessor *)
(*
    fix x y z sp' xs
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc sp' \<Longrightarrow> x = \<^bold>P xs \<Longrightarrow> y = 0 \<Longrightarrow> os A sp' xs 0 \<Longrightarrow> y = z"
      by (metis Suc_inject Suc_neq_Zero ih os_predE)
*)
  next
    (* equality *)
    fix x y z sp' a na b nb
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc sp' \<Longrightarrow> x = a \<^bold>= b \<Longrightarrow> y = \<lbrace>na = nb\<rbrace> \<Longrightarrow>
          os A sp' a na \<Longrightarrow> os A sp' b nb \<Longrightarrow> y = z"
      by (metis Suc_inject ih os_eqE)
  next
    (* inequality *)
    fix x y z sp' a na b nb
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc sp' \<Longrightarrow> x = a \<^bold>\<noteq> b \<Longrightarrow> y = \<lbrace>na \<noteq> nb\<rbrace> \<Longrightarrow>
          os A sp' a na \<Longrightarrow> os A sp' b nb \<Longrightarrow> y = z"
      by (metis Suc_inject ih os_neE)
  next
(*
    (* logical negation *)
    fix x y z spa a ra
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc spa \<Longrightarrow> x = \<^bold>\<not>a \<Longrightarrow> y = \<lbrace>\<not> ra\<rbrace> \<Longrightarrow> os A spa a \<lbrace>ra\<rbrace> \<Longrightarrow> y = z"
      by (smt (verit, del_insts) bga.os_negE ih nat.inject)
  next
    (* disjunction: left-side true case *)
    fix x y z spa a b
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc spa \<Longrightarrow> x = a \<^bold>\<or> b \<Longrightarrow> y = \<lbrace>True\<rbrace> \<Longrightarrow> os A spa a \<lbrace>True\<rbrace> \<Longrightarrow> y = z"
      by (metis Suc_inject ih os_orE)
  next
    (* disjunction: right-side true case *)
    fix x y z spa b a
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc spa \<Longrightarrow> x = a \<^bold>\<or> b \<Longrightarrow> y = \<lbrace>True\<rbrace> \<Longrightarrow> os A spa b \<lbrace>True\<rbrace> \<Longrightarrow> y = z"
      by (metis Suc_inject ih os_orE)
  next
    (* disjunction: false case *)
    fix x y z spa a b
    show "os A (Suc sp) x z \<Longrightarrow>
       Suc sp = Suc spa \<Longrightarrow> x = a \<^bold>\<or> b \<Longrightarrow> y = \<lbrace>False\<rbrace> \<Longrightarrow> os A spa a \<lbrace>False\<rbrace> \<Longrightarrow> os A spa b \<lbrace>False\<rbrace> \<Longrightarrow> y = z"
      by (smt (verit, del_insts) Suc_inject ih os_orE)
*)
  next
    (* if conditional: true case *)
    fix x y z spa c a b
    assume osz: "os A (Suc sp) x z" and spa: "Suc sp = Suc spa" and ifz: "x = c \<^bold>\<zero>\<^bold>? a \<^bold>: b" and
           osc: "os A spa c 0" and osa: "os A spa a y"
    have osc': "os A sp c 0" using osc spa by auto
    have osa': "os A sp a y" using osa spa by auto
    show "y = z"
      by (smt (verit, del_insts) add_is_0 ifz ih nat.sel(2) not_less_eq_eq os_ifzE osa' osc' osz
          plus_1_eq_Suc)
  next
    (* if conditional: false case *)
    fix x y z spa c n b a
    assume osz: "os A (Suc sp) x z" and spa: "Suc sp = Suc spa" and ifz: "x = c \<^bold>\<zero>\<^bold>? a \<^bold>: b" and
           osc: "os A spa c (Suc n)" and osb: "os A spa b y"
    have osc': "os A sp c (Suc n)" using osc spa by auto
    have osb': "os A sp b y" using osb spa by auto
    show "y = z"
      by (metis (full_types) Zero_not_Suc h osz ifz nat.sel(2) os_ifzE osb' osc single_valuedpD spa)
  next
    (* recursive function application *)
    fix x y z d c spa a ra b rb
    show "os A (Suc sp) x z \<Longrightarrow> Suc sp = Suc spa \<Longrightarrow> x = d\<^bold>[a, b\<^bold>] \<Longrightarrow> dfn_is d 2 c \<Longrightarrow>
       os A spa a ra \<Longrightarrow> os A spa b rb \<Longrightarrow> os (asn2 (Suc ra) (Suc rb)) spa c y \<Longrightarrow> y = z"
      by (metis (no_types, lifting) dfn_isE local.h nat.inject os_app2E single_valuedpD)
  qed
qed

(* the binding level is zero for all operators in BGA *)
lemma os_opr_nbE: "os A s (trmOpr op nb T) r \<Longrightarrow> (nb = 0 \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: os.cases, auto simp: trm_defs)

(* substitution within operator terms *)
lemma os_opr_subm: "os A s (M \<downharpoonright> trmOpr op nb T) r = os A s (trmOpr op nb (map (\<lambda>t. M\<downharpoonright>t) T)) r"
proof (intro iffI)
  show "os A s (M \<downharpoonright> trmOpr op nb T) r \<Longrightarrow> os A s (trmOpr op nb (map ((\<downharpoonright>) M) T)) r"
    by (metis map_eq_conv os_opr_nbE subm_trm_def trm_subm.simps(2) trm_subm_lift_0)
next
  show "os A s (trmOpr op nb (map ((\<downharpoonright>) M) T)) r \<Longrightarrow> os A s (M \<downharpoonright> trmOpr op nb T) r"
    by (metis map_eq_conv os_opr_nbE subm_trm_def trm_subm.simps(2) trm_subm_lift_0)
qed

(* the standard bottom term and formula never reduce to anything *)
lemma not_os_trmBott: "\<not>os A s \<^bold>\<bottom>\<^sub>t r"
  by (metis Suc_neq_Zero bga.trmBott_def os_0E os_predE)
lemma not_os_trmBotf: "\<not>os A s \<^bold>\<bottom>\<^sub>f r"
  by (metis bga.os_eqE bga.trmBotf_def not_os_trmBott trm_type_nat_def.trmNat_def)

(* the operational semantics is expressible by a primitive-recursive step function
lemma os_stepfun: "\<exists>f. \<forall>L s t r. os (fasn_asn L) s t r \<longleftrightarrow> sfr f \<lbrace>(L,t)\<rbrace> s r"
  sorry
*)

(*
lemma derives_SeqE: "P \<P>\<lbrakk>\<emptyset> \<turnstile> a \<^bold>= \<^bold>n(Suc r)\<rbrakk> \<Longrightarrow> \<exists>a'. P \<C>\<lbrakk>\<emptyset> \<turnstile> a' \<^bold>= \<^bold>nr\<rbrakk>"
proof -
  assume "P \<P>\<lbrakk>\<emptyset> \<turnstile> a \<^bold>= \<^bold>n(Suc r)\<rbrakk>"
  then have "P \<P>\<lbrakk>\<emptyset> \<turnstile> a \<^bold>= \<^bold>S (\<^bold>nr)\<rbrakk>" by simp
  then obtain P' where P': "P' \<D>\<lbrakk>\<emptyset> \<turnstile> a \<^bold>= \<^bold>S (\<^bold>nr)\<rbrakk> \<and> P = (\<emptyset>, a \<^bold>= \<^bold>S (\<^bold>nr))#P'" by (meson prf_derives.provesE)
  (* then have "P' \<D>\<lbrakk>\<emptyset> \<turnstile> a \<^bold>= \<^bold>n(Suc r)\<rbrakk>" by simp *)
  then show ?thesis sorry
qed

lemma wf_has_proof: "wf t ty \<Longrightarrow> trm_closed t \<Longrightarrow> (ty = bgaNat \<longrightarrow> (\<forall>s r. os A s t r \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> t \<^bold>= \<^bold>nr\<rbrakk>))
                                               \<and> (ty = bgaBool \<longrightarrow> (\<forall>s. (os A s t \<lbrace>True\<rbrace> \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> t\<rbrakk>))
                                                                     \<and> (os A s t \<lbrace>False\<rbrace> \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not>t\<rbrakk>)))))"
proof (induct rule: wf.induct, intro conjI impI allI, auto)
  fix i r
  assume "trm_closed (\<^bold>vi)"
  then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>vi \<^bold>= \<^bold>nr\<rbrakk>"  using trm_fresh_def by fastforce
next
  fix s r
  assume "os A s \<^bold>0 r"
  then have "r = 0" using bga.os_0E by blast
  then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>0 \<^bold>= \<^bold>nr\<rbrakk>"
    by (metis bga.pr_0 trm_num_0 provesI valid.simps(1))
next
  fix a s r
  assume ih: "(trm_closed a \<Longrightarrow> \<forall>s r. os A s a r \<longrightarrow> (\<exists>P. proves P \<emptyset> (a \<^bold>= trm_num r)))" and "trm_closed (\<^bold>S a)" and step: "os A s (\<^bold>S a) r"
  then have "trm_closed a" using trmSuc_def trm_closed_opr0 by auto
  then have ih: "\<forall>s r. os A s a r \<longrightarrow> (\<exists>P. proves P \<emptyset> (a \<^bold>= trm_num r))" using ih by simp
  from step obtain r' s' where h: "r = Suc r' \<and> s = Suc s' \<and> os A s' a r'" by (meson os_sucE)
  then obtain P where "P \<P>\<lbrakk>\<emptyset> \<turnstile> a \<^bold>= \<^bold>nr'\<rbrakk>" using ih by blast
  then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S a \<^bold>= \<^bold>nr\<rbrakk>"
    by (metis bga.pr_suc_eqI trm_num_suc local.h prf_derives.proves_containsE provesI
        proves_valid)
next
  fix a s r
  assume ih: "(trm_closed a \<Longrightarrow> \<forall>s r. os A s a r \<longrightarrow> (\<exists>P. proves P \<emptyset> (a \<^bold>= trm_num r)))" and "trm_closed (\<^bold>P a)"
    and step: "os A s (\<^bold>P a) r"
  then have "trm_closed a" using trmPred_def trm_closed_opr0 by auto
  then have ih: "\<forall>s r. os A s a r \<longrightarrow> (\<exists>P. proves P \<emptyset> (a \<^bold>= trm_num r))" using ih by simp
  from step show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>P a \<^bold>= \<^bold>nr\<rbrakk>"
  proof (cases rule: os.cases, auto simp: trm_defs)
    fix sp
    assume "s = Suc sp" and "os A sp a (Suc r)" and "os A (Suc sp) (trmPred a) r"
    then obtain P where "P \<P>\<lbrakk>\<emptyset> \<turnstile> a \<^bold>= \<^bold>n(Suc r)\<rbrakk>" using ih by blast
(*
    then obtain a' where "P \<C>\<lbrakk>\<emptyset> \<turnstile> a' \<^bold>= \<^bold>nr\<rbrakk>" sorry
    then show "\<exists>P. proves P \<emptyset> (ip.trmEq (ip.trmPred a) (trm_nat_cons.trm_num ip.trm0 trmSuc r))" sorry *)
      oops

(* lemma wf_bool_has_proof: "wf t bgaBool \<Longrightarrow> (\<And>s. (os A s t \<lbrace>True\<rbrace> \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> t\<rbrakk>))
 *                                              \<and> (os A s t \<lbrace>False\<rbrace> \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not>t\<rbrakk>)))" *)
*)


subsection "Relationship of closed-syntax and generic-syntax formulations"

lemma ost_imp_os: "ost A s t r \<Longrightarrow> os A s (tm_to_trm t) r"
proof (induction rule: ost.induct)
  fix A i r sp
  show "A i = Suc r \<Longrightarrow> os A (Suc sp) (tm_to_trm (tmVar i)) r"
    by (simp add: os_varI)
next
  fix A sp
  show "os A (Suc sp) (tm_to_trm tm0) 0"
    using bga.os_0I trm0_def by auto
next
  fix A sp a ra
  show "ost A sp a ra \<Longrightarrow> os A sp (tm_to_trm a) ra \<Longrightarrow> os A (Suc sp) (tm_to_trm (tmSuc a)) (Suc ra)"
    using bga.os_sucI trm_nat_suc_prim.trmSuc_def by force
next
  fix A sp a ra
  show "ost A sp a (Suc ra) \<Longrightarrow>
       os A sp (tm_to_trm a) (Suc ra) \<Longrightarrow> os A (Suc sp) (tm_to_trm (tmPred a)) ra"
    using bga.os_predI trmPred_def by auto
next
  fix A sp c a ra b
  show "ost A sp c 0 \<Longrightarrow>
       os A sp (tm_to_trm c) 0 \<Longrightarrow>
       ost A sp a ra \<Longrightarrow> os A sp (tm_to_trm a) ra \<Longrightarrow> os A (Suc sp) (tm_to_trm (tmIfz c a b)) ra"
    using bga.os_ifzI1 trm_ifz_prim.trmIfz_def by force
next
  fix A sp c n b rb a
  show "ost A sp c (Suc n) \<Longrightarrow>
       os A sp (tm_to_trm c) (Suc n) \<Longrightarrow>
       ost A sp b rb \<Longrightarrow> os A sp (tm_to_trm b) rb \<Longrightarrow> os A (Suc sp) (tm_to_trm (tmIfz c a b)) rb"
    using bga.os_ifzI2 trm_ifz_prim.trmIfz_def by force
next
  fix d c A sp a ra b rb r
  show "tm_dfn_is d 2 c \<Longrightarrow>
       ost A sp a ra \<Longrightarrow>
       os A sp (tm_to_trm a) ra \<Longrightarrow>
       ost A sp b rb \<Longrightarrow>
       os A sp (tm_to_trm b) rb \<Longrightarrow>
       ost (asn2 (Suc ra) (Suc rb)) sp c r \<Longrightarrow>
       os (asn2 (Suc ra) (Suc rb)) sp (tm_to_trm c) r \<Longrightarrow> os A (Suc sp) (tm_to_trm (tmApp2 d a b)) r"
    using os_app2I tm_dfn_is_dfn_is trm_defs(7) by auto
qed

lemma os_imp_ost: "os A s t r \<Longrightarrow> t = tm_to_trm tm \<Longrightarrow> ost A s tm r"
proof (induction arbitrary: tm rule: os.induct)
  fix A i r sp tm
  show "A i = Suc r \<Longrightarrow> trmVar i = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm r"
    by (metis bga.ost_varI bga.tm_to_trm.simps(1) tm_to_trm_inj)
next
  fix A sp tm
  show "\<^bold>0 = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm 0"
    using ost_0I tm_of_trm_nil by auto
next
  fix A sp a ra tm
  show "os A sp a ra \<Longrightarrow>
       (\<And>tm. a = tm_to_trm tm \<Longrightarrow> ost A sp tm ra) \<Longrightarrow>
       \<^bold>S a = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm (Suc ra)"
    by (metis istmI istm_suc ost_sucI tm_of_to_trm tm_of_trm_suc tm_to_of_trm)
next
  fix A sp a ra tm
  show "os A sp a (Suc ra) \<Longrightarrow>
       (\<And>tm. a = tm_to_trm tm \<Longrightarrow> ost A sp tm (Suc ra)) \<Longrightarrow>
       \<^bold>P a = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm ra"
    by (metis istmI istm_pred ost_predI tm_of_to_trm tm_of_trm_pred tm_to_of_trm)
next
  fix A sp a na b nb tm
  show "os A sp a na \<Longrightarrow>
       (\<And>tm. a = tm_to_trm tm \<Longrightarrow> ost A sp tm na) \<Longrightarrow>
       os A sp b nb \<Longrightarrow>
       (\<And>tm. b = tm_to_trm tm \<Longrightarrow> ost A sp tm nb) \<Longrightarrow>
       a \<^bold>= b = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm \<lbrace>na = nb\<rbrace>"
    by (metis fm_to_trm_bot fm_to_trm_oprtp istm_0 istm_isfm_distinct tm_to_trm_oprtp trmBotf_def
        trmEq_def trmNat_def trmtp_eq_bool_iff_istm trmtp_eq_nat_iff_istm)
next
  fix A sp a na b nb tm
  show "os A sp a na \<Longrightarrow>
       (\<And>tm. a = tm_to_trm tm \<Longrightarrow> ost A sp tm na) \<Longrightarrow>
       os A sp b nb \<Longrightarrow>
       (\<And>tm. b = tm_to_trm tm \<Longrightarrow> ost A sp tm nb) \<Longrightarrow>
       a \<^bold>\<noteq> b = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm \<lbrace>na \<noteq> nb\<rbrace>"
    by (metis encode_fopr_def oprtp_fopr_encode tm_to_trm_oprtp tp.simps(2)
        trm_ne_prim.trmNe_def)
next
  fix A sp c a ra b tm
  show "os A sp c 0 \<Longrightarrow>
       (\<And>tm. c = tm_to_trm tm \<Longrightarrow> ost A sp tm 0) \<Longrightarrow>
       os A sp a ra \<Longrightarrow>
       (\<And>tm. a = tm_to_trm tm \<Longrightarrow> ost A sp tm ra) \<Longrightarrow>
       c \<^bold>\<zero>\<^bold>? a \<^bold>: b = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm ra"
    by (metis bga.ost_ifzI1 istmI istm_ifz tm_of_to_trm tm_of_trm_ifz tm_to_of_trm)
next
  fix A sp c n b rb a tm
  show "os A sp c (Suc n) \<Longrightarrow>
       (\<And>tm. c = tm_to_trm tm \<Longrightarrow> ost A sp tm (Suc n)) \<Longrightarrow>
       os A sp b rb \<Longrightarrow>
       (\<And>tm. b = tm_to_trm tm \<Longrightarrow> ost A sp tm rb) \<Longrightarrow>
       c \<^bold>\<zero>\<^bold>? a \<^bold>: b = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm rb"
    by (metis bga.ost_ifzI2 istmI istm_ifz tm_of_to_trm tm_of_trm_ifz tm_to_of_trm)
next
  fix d c A sp a ra b rb r tm
  show "dfn_is d 2 c \<Longrightarrow>
       os A sp a ra \<Longrightarrow>
       (\<And>tm. a = tm_to_trm tm \<Longrightarrow> ost A sp tm ra) \<Longrightarrow>
       os A sp b rb \<Longrightarrow>
       (\<And>tm. b = tm_to_trm tm \<Longrightarrow> ost A sp tm rb) \<Longrightarrow>
       os (asn2 (Suc ra) (Suc rb)) sp c r \<Longrightarrow>
       (\<And>tm. c = tm_to_trm tm \<Longrightarrow> ost (asn2 (Suc ra) (Suc rb)) sp tm r) \<Longrightarrow>
       d\<^bold>[a, b\<^bold>] = tm_to_trm tm \<Longrightarrow> ost A (Suc sp) tm r"
    by (metis dfn_is_istm istmI istm_app2 ost_app2I tm_dfn_is_dfn_is tm_of_to_trm tm_of_trm_app2
        tm_to_of_trm)
qed

lemma os_iff_ost: "os A s (tm_to_trm t) r \<longleftrightarrow> ost A s t r"
  using os_imp_ost ost_imp_os by blast

lemma ost_iff_os: "istm t \<Longrightarrow> ost A s (tm_of_trm t) r \<longleftrightarrow> os A s t r"
  by (metis os_iff_ost tm_to_of_trm)

lemma osf_imp_os: "osf A s f r \<Longrightarrow> os A s (fm_to_trm f) r"
proof (induction rule: osf.induct)
  fix A sp a na b nb
  show "ost A sp a na \<Longrightarrow> ost A sp b nb \<Longrightarrow> os A (Suc sp) (fm_to_trm (fmEq a b)) \<lbrace>na = nb\<rbrace>"
    using bga.os_eqI ost_imp_os trmEq_def by auto
next
  fix A sp a na b nb
  show "ost A sp a na \<Longrightarrow> ost A sp b nb \<Longrightarrow> os A (Suc sp) (fm_to_trm (fmNe a b)) \<lbrace>na \<noteq> nb\<rbrace>"
    using bga.os_neI ost_imp_os trmNe_def by auto
qed

lemma os_imp_osf: "os A s (fm_to_trm f) r \<Longrightarrow> osf A s f r"
proof (cases rule: os.cases)
  fix sp a na b nb
  assume sp: "s = Suc sp" and eq: "fm_to_trm f = a \<^bold>= b" and r: "r = \<lbrace>na = nb\<rbrace>" and
         osa: "os A sp a na" and osb: "os A sp b nb"
  then obtain ta tb where a: "a = tm_to_trm ta" and b: "b = tm_to_trm tb"
    by (metis isfmI isfm_eq istmE)
  have osta: "ost A sp ta na" using a os_iff_ost osa by auto
  have ostb: "ost A sp tb nb" using b os_iff_ost osb by auto
  show "osf A s f r"
    by (metis a b osf_eqI eq fm_of_to_trm fm_of_trm_eq isfmI isfm_eq osta ostb r sp
        tm_of_to_trm)
next
  fix sp a na b nb
  assume sp: "s = Suc sp" and ne: "fm_to_trm f = a \<^bold>\<noteq> b" and r: "r = \<lbrace>na \<noteq> nb\<rbrace>" and
         osa: "os A sp a na" and osb: "os A sp b nb"
  then obtain ta tb where a: "a = tm_to_trm ta" and b: "b = tm_to_trm tb"
    by (metis isfmI isfm_ne istmE)
  have osta: "ost A sp ta na" using a os_iff_ost osa by auto
  have ostb: "ost A sp tb nb" using b os_iff_ost osb by auto
  show "osf A s f r"
    by (metis a b osf_neI ne fm_of_to_trm fm_of_trm_ne isfmI isfm_ne osta ostb r sp
        tm_of_to_trm)
next
  (* the remaining cases all assume the impossible *)
  fix i sp
  show "fm_to_trm f = trmVar i \<Longrightarrow> osf A s f r"
    using fm_to_trm_ne_var by blast
next
  fix sp
  show "fm_to_trm f = \<^bold>0 \<Longrightarrow> osf A s f r"
    by (metis istmE istm_0 tm_to_trm_ne_fm_to_trm)
next
  fix sp a ra
  show "fm_to_trm f = \<^bold>S a \<Longrightarrow> osf A s f r"
    by (metis bga_syntax.tp.simps(2) fm_to_trm_oprtp istmE istm_bot istm_suc tm_to_trm_oprtp
        trmSuc_def)
next
  fix sp a
  show "fm_to_trm f = \<^bold>P a \<Longrightarrow> osf A s f r"
    by (metis bga_syntax.tp.simps(2) fm_to_trm_oprtp istm_bot istm_pred tm_to_of_trm tm_to_trm_oprtp
        trmPred_def)
next
  fix sp c a b
  show "fm_to_trm f = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<Longrightarrow> osf A s f r"
    by (metis bga_syntax.tp.simps(2) fm_to_trm_oprtp istmE istm_ifz istm_var tm_to_trm_oprtp
        trmIfz_def)
next
  fix sp c n b a
  show "fm_to_trm f = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<Longrightarrow> osf A s f r"
    by (metis bga_syntax.tp.simps(1) fm_to_trm_oprtp istmI istm_ifz tm_of_trm_eqE tm_to_trm_oprtp
        trmIfz_def)
next
  fix d c sp a ra b rb
  show "fm_to_trm f = d\<^bold>[a, b\<^bold>] \<Longrightarrow> osf A s f r"
    by (metis bga_syntax.tp.simps(2) fm_to_trm_oprtp istmE istm_app2 istm_bot tm_to_trm_oprtp
        trmApp2_def)
qed

lemma os_iff_osf: "os A s (fm_to_trm f) r \<longleftrightarrow> osf A s f r"
  by (meson os_imp_osf osf_imp_os)

lemma osf_iff_os: "isfm t \<Longrightarrow> osf A s (fm_of_trm t) r \<longleftrightarrow> os A s t r"
  by (metis os_iff_osf fm_to_of_trm)


subsection "Semantic values in a model defined by the operational semantics"

(* proof of truth preservation with respect to operational semantics *)

definition val :: "asn \<Rightarrow> trm \<Rightarrow> any" where
  "val A t \<equiv> if \<exists>r s. os A s t r then Suc (SOME r. \<exists>s. os A s t r) else 0"

definition nvi :: "asn \<Rightarrow> trm \<Rightarrow> step \<Rightarrow> bool" where
  "nvi A t s \<equiv> \<nexists>r. os A s t r"

definition vtrue :: "any \<Rightarrow> bool" where "vtrue v \<equiv> v = \<lbrace>Some True\<rbrace>"
definition vfalse :: "any \<Rightarrow> bool" where "vfalse v \<equiv> v = \<lbrace>Some False\<rbrace>"
(* definition vbool :: "any \<Rightarrow> bool" where "vbool v \<equiv> \<exists>b::bool. v = \<lbrace>b\<rbrace>" *)
definition vcmp :: "any \<Rightarrow> bool" where "vcmp v \<equiv> v \<noteq> 0"

definition tcmpin :: "asn \<Rightarrow> trm \<Rightarrow> nat \<Rightarrow> bool" where
  "tcmpin A t s \<equiv> \<exists>r. os A s t r"


(* syntactically invalid terms always get the value 0 (\<bottom>) - not true anymore
lemma val_not_vt: "\<not>vt t \<Longrightarrow> val A t = 0"
  using val_def os_vt by auto
*)

lemma val_eq_nzI: "os A s t r \<Longrightarrow> val A t = Suc r"
proof -
  assume os: "os A s t r"
  from os have "\<exists>s. os A s t r" by (intro exI)
  then have s: "(SOME r. \<exists>s. os A s t r) = r"
  proof (elim some_equality)
    fix r'
    show " \<exists>s. os A s t r' \<Longrightarrow> r' = r"
      by (metis Suc_leD not_less_eq_eq os os_mono os_single_valued single_valuedp_def)
  qed
  from os have "\<exists>r s. os A s t r" by (intro exI)
  then show "val A t = Suc r" by (simp add: val_def s)
qed

lemma val_eq_zI: "\<nexists>r s. os A s t r \<Longrightarrow> val A t = 0"
  by (simp add: val_def)

lemma val_eq_nzE: "val A t = Suc r \<Longrightarrow> (\<And>s. os A s t r \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis Suc_inject Zero_not_Suc val_eq_nzI val_eq_zI)

lemma val_eq_zE: "val A t = 0 \<Longrightarrow> ((\<And>r s P. os A s t r \<Longrightarrow> P) \<Longrightarrow> P) \<Longrightarrow> P"
  using bga.val_eq_nzI by fastforce

lemma val_eqI: "(\<And>r. (\<exists>s. os A s t r) = (\<exists>s. os A' s t' r)) \<Longrightarrow> val A t = val A' t'"
  using val_def by presburger

lemma val_eqE: "val A t = val A' t' \<Longrightarrow> (\<exists>s. os A s t r) \<longleftrightarrow> (\<exists>s. os A' s t' r)"
  by (metis val_eq_nzE val_eq_nzI)

lemma val_eq_iff: "val A t = val A' t' \<longleftrightarrow> (\<forall>r. (\<exists>s. os A s t r) \<longleftrightarrow> (\<exists>s. os A' s t' r))"
  by (metis val_eq_nzE val_eq_nzI val_eq_zI)

lemma val_var: "val A (\<^bold>vi) = A i"
  by (metis bga.os.intros(1) bga.os_varE not0_implies_Suc val_eq_nzI val_eq_zI)

lemma val_opr_subm: "val A (M \<downharpoonright> trmOpr op nb T) = val A (trmOpr op nb (map (\<lambda>t. M\<downharpoonright>t) T))"
  using bga.val_def os_opr_subm by presburger

lemma free_vars_val_eq: "\<forall>i \<in> free_vars (t::trm). A i = A' i \<Longrightarrow> val A t = val A' t"
  using free_vars_os_iff val_eqI by presburger

lemma free_vars_val_eq_2: "fresh 2 (t::trm) \<Longrightarrow> A 0 = A' 0 \<Longrightarrow> A 1 = A' 1 \<Longrightarrow> val A t = val A' t"
  by (metis One_nat_def free_vars_memb free_vars_val_eq fresh_def less_2_cases_iff)

(* val introduction rules for the individual operators *)
lemma val_0: "val A (\<^bold>0) = Suc 0"
  using os.intros(2) val_eq_nzI by blast

lemma val_suc: "val A a = Suc ra \<Longrightarrow> val A (\<^bold>S a) = Suc (Suc ra)"
  by (meson bga.os.intros(3) bga.val_eq_nzI val_eq_nzE)

lemma val_num: "val A (\<^bold>nx) = Suc x"
  by (induction x, auto simp: val_0 val_suc)

lemma val_pred: "val A a = Suc (Suc ra) \<Longrightarrow> val A (\<^bold>P a) = Suc ra"
  by (meson bga.os.intros(4) bga.val_eq_nzI val_eq_nzE)

lemma val_eq: "val A a = Suc ra \<Longrightarrow> val A b = Suc rb \<Longrightarrow> val A (a \<^bold>= b) = Suc \<lbrace>ra = rb\<rbrace>"
proof (elim val_eq_nzE)
  fix sa sb
  assume sa: "os A sa a ra" and sb: "os A sb b rb"
  from sa have sa': "os A (max sa sb) a ra" by (elim os_mono, simp)
  from sb have sb': "os A (max sa sb) b rb" by (elim os_mono, simp)
  show "val A (a \<^bold>= b) = Suc \<lbrace>ra = rb\<rbrace>"
    using os_eqI sa' sb' val_eq_nzI by blast
qed

lemma val_ne: "val A a = Suc ra \<Longrightarrow> val A b = Suc rb \<Longrightarrow> val A (a \<^bold>\<noteq> b) = Suc \<lbrace>ra \<noteq> rb\<rbrace>"
proof (elim val_eq_nzE)
  fix sa sb
  assume sa: "os A sa a ra" and sb: "os A sb b rb"
  from sa have sa': "os A (max sa sb) a ra" by (elim os_mono, simp)
  from sb have sb': "os A (max sa sb) b rb" by (elim os_mono, simp)
  show "val A (a \<^bold>\<noteq> b) = Suc \<lbrace>ra \<noteq> rb\<rbrace>"
    using os_neI sa' sb' val_eq_nzI by blast
qed

(*
lemma val_neg: "val A a = Suc \<lbrace>ra\<rbrace> \<Longrightarrow> val A (\<^bold>\<not>a) = Suc \<lbrace>\<not>ra\<rbrace>"
  by (meson bga.val_eq_nzI os_negI val_eq_nzE)

lemma val_or_true: "vt a \<Longrightarrow> vt b \<Longrightarrow> val A a = Suc \<lbrace>True\<rbrace> \<or> val A b = Suc \<lbrace>True\<rbrace> \<Longrightarrow> val A (a \<^bold>\<or> b) = Suc \<lbrace>True\<rbrace>"
  by (meson bga.os.intros(8) os.intros(9) val_eq_nzE val_eq_nzI)

lemma val_or_false: "val A a = Suc \<lbrace>False\<rbrace> \<Longrightarrow> val A b = Suc \<lbrace>False\<rbrace> \<Longrightarrow> val A (a \<^bold>\<or> b) = Suc \<lbrace>False\<rbrace>"
  by (meson bga.val_eq_nzI linorder_linear os.intros(10) os_mono val_eq_nzE)
*)

lemma val_ifz_0: "val A c = Suc 0 \<Longrightarrow> val A a = Suc ra \<Longrightarrow> val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) = Suc ra"
  by (meson bga.val_eq_nzI le_add2 nat_le_iff_add os_ifzI1 os_mono val_eq_nzE)

lemma val_ifz_suc: "val A c = Suc (Suc n) \<Longrightarrow> val A b = Suc rb \<Longrightarrow> val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) = Suc rb"
  by (meson bga.os_mono_delta le_add2 os_ifzI2 os_mono val_eq_nzE val_eq_nzI)

(*lemma val_app: "vt (trmApp d T) \<Longrightarrow> trm_app d T tb \<Longrightarrow> val A tb = Suc r \<Longrightarrow> val A (trmApp d T) = Suc r"*)

lemma val_bott [simp]: "val A \<^bold>\<bottom>\<^sub>t = 0" by (simp add: not_os_trmBott val_eq_zI)
lemma val_botf [simp]: "val A \<^bold>\<bottom>\<^sub>f = 0" by (simp add: not_os_trmBotf val_eq_zI)


sublocale model val
proof (unfold_locales)
  fix A i
  show "val A (trmVar i) = A i"
    by (simp add: val_var)
next
  fix A A' t
  show "asn_equiv A A' t \<Longrightarrow> val A t = val A' t"
    by (simp add: asn_equiv_def free_vars_val_eq)
qed

lemma val_subm_asn_eq_val_asn2: "fresh 2 t \<Longrightarrow> val (subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A) t = val (asn2 (val A x) (val A y)) t"
  by (simp add: asn2_def free_vars_val_eq_2 subm_asn_eqI1)


(* how we semantically model term reductions to boolean truth values *)
sublocale model_bool val vtrue vfalse
  by (unfold_locales, simp add: encode_eq vfalse_def vtrue_def)

lemma tsat_os: "tsat A t \<longleftrightarrow> (\<exists>s. os A s t \<lbrace>True\<rbrace>)"
proof (intro iffI)
  assume "tsat A t"
  then have "val A t = \<lbrace>Some True\<rbrace>" unfolding vtrue_def .
  then have "val A t = Suc \<lbrace>True\<rbrace>" by (simp add: encode_option_def)
  then show "tsat A t \<Longrightarrow> \<exists>s. os A s t \<lbrace>True\<rbrace>" by (meson val_eq_nzE)
next
  show "\<exists>s. os A s t \<lbrace>True\<rbrace> \<Longrightarrow> tsat A t"
    by (metis encode_option_def option.simps(5) val_eq_nzI vtrue_def)
qed
lemma tsat_osE: "tsat A t \<Longrightarrow> (\<And>s. os A s t \<lbrace>True\<rbrace> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: tsat_os)

lemma tfalse_os: "tfalse A t \<longleftrightarrow> (\<exists>s. os A s t \<lbrace>False\<rbrace>)"
  by (metis encode_option_def option.simps(5) val_eq_nzE val_eq_nzI vfalse_def)
lemma tbool_os: "tbool A t \<longleftrightarrow> (\<exists>s b. os A s t \<lbrace>b::bool\<rbrace>)"
  by (metis (full_types) tfalse_os tsat_os vbool_def)

(*
lemma tsat_neg_os: "tsat A (\<^bold>\<not>t) \<longleftrightarrow> (\<exists>s. os A s t \<lbrace>False\<rbrace>)"
  by (smt (verit, del_insts) os_negE tsat_os val_eq_nzE val_eq_nzI val_neg)
lemma tsat_neg_osE: "tsat A (\<^bold>\<not>t) \<Longrightarrow> (\<And>s. os A s t \<lbrace>False\<rbrace> \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: tsat_neg_os)

sublocale model_neg val vtrue vfalse trmNeg
proof (unfold_locales, auto)
  fix A a
  show "tbool A (\<^bold>\<not>a) \<Longrightarrow> tbool A a"
    by (meson os_negE tbool_os)
next
  fix A a
  show "tbool A a \<Longrightarrow> tbool A (\<^bold>\<not>a)"
    by (meson bga.tbool_os bga.val_eq_nzI bga.val_neg val_eq_nzE)
next
  fix A a
  show "tbool A a \<Longrightarrow> tsat A (\<^bold>\<not>a) \<Longrightarrow> tsat A a \<Longrightarrow> False"
    using tfalse_os tsat_neg_os vtrue_vfalseE by blast
next
  fix A a
  show "tbool A a \<Longrightarrow> \<not> tsat A a \<Longrightarrow> tsat A (\<^bold>\<not>a)"
    by (simp add: tbool_or tfalse_os tsat_neg_os)
qed

sublocale model_or val vtrue vfalse trmNeg trmOr
proof (unfold_locales)
  fix A a b
  show "tsat A (a \<^bold>\<or> b) = (tsat A a \<or> tsat A b)"
    by (meson bga.os.intros(8) bga.os.intros(9) os_or_trueE tsat_os)
qed

sublocale model_neg_or val vtrue vfalse trmNeg trmOr
proof (unfold_locales, auto)
  fix A a b
  show "tsat A (\<^bold>\<not>(a \<^bold>\<or> b)) \<Longrightarrow> tsat A (\<^bold>\<not>a)"
    by (metis encode_boolE one_neq_zero os_orE tfalse_os tsat_neg_tfalse)
next
  fix A a b
  show "tsat A (\<^bold>\<not>(a \<^bold>\<or> b)) \<Longrightarrow> tsat A (\<^bold>\<not>b)"
    by (metis encode_boolE one_neq_zero os_orE tfalse_os tsat_neg_tfalse)
next
  fix A a b
  show "tsat A (\<^bold>\<not>a) \<Longrightarrow> tsat A (\<^bold>\<not>b) \<Longrightarrow> tsat A (\<^bold>\<not>(a \<^bold>\<or> b))"
  proof (elim tsat_neg_osE)
    fix sa sb
    assume sa: "os A sa a \<lbrace>False\<rbrace>" and sb: "os A sb b \<lbrace>False\<rbrace>"
    from sa have sa': "os A (max sa sb) a \<lbrace>False\<rbrace>" by (elim os_mono, simp)
    from sb have sb': "os A (max sa sb) b \<lbrace>False\<rbrace>" by (elim os_mono, simp)
    show "tsat A (\<^bold>\<not>(a \<^bold>\<or> b))"
      using bga.tsat_neg_os os.intros(10) sa' sb' by blast
  qed
qed

lemma val_and_trueE: "vtrue (val A (t1 \<^bold>\<and> t2)) \<Longrightarrow> vtrue (val A t1) \<and> vtrue (val A t2)"
proof -
  assume "vtrue (val A (t1 \<^bold>\<and> t2))"
  then have "vfalse (val A (\<^bold>\<not>t1 \<^bold>\<or> \<^bold>\<not>t2))" by (simp add: trmAnd_def tsat_neg_tfalse)
  then obtain s where "os A s (\<^bold>\<not>t1 \<^bold>\<or> \<^bold>\<not>t2) \<lbrace>False\<rbrace>" using tfalse_os by blast
  then show "vtrue (val A t1) \<and> vtrue (val A t2)"
  proof (elim os_or_falseE)
    fix sp
    assume nt1: "os A sp (\<^bold>\<not>t1) \<lbrace>False\<rbrace>" and nt2: "os A sp (\<^bold>\<not>t2) \<lbrace>False\<rbrace>"
    from nt1 have tt1: "os A sp t1 \<lbrace>True\<rbrace>" by (metis (full_types) bga.os_mono_Suc os_negE)
    from nt2 have tt2: "os A sp t2 \<lbrace>True\<rbrace>" by (metis (full_types) bga.os_mono_Suc os_negE)
    from tt1 tt2 show "vtrue (val A t1) \<and> vtrue (val A t2)" using tsat_os by blast
  qed
qed
*)


(* how we semantically model the non-reduction of a term to a boolean truth value *)
sublocale model_bool_nvi val vtrue vfalse nvi
proof (unfold_locales)
  fix A t
  show "\<forall>i. nvi A t i \<Longrightarrow> \<not> tbool A t"
    by (simp add: bga.nvi_def tbool_os)
qed

(* satisfaction under the empty assignment implies satisfaction under any assignment *)
sublocale model_asn0 val vtrue
proof (unfold_locales)
  fix A c
  show "tsat A\<^sub>0 c \<Longrightarrow> tsat A c"
    by (meson bga.os_asn0 tsat_os)
qed


subsection "Consistent substitution of terms for variables"

(* XXX is this proof unnecessary if we rely on model equivalence instead? *)

(* convert term substitutions to equivalent assignment substitutions *)
lemma subm_trm_asn: "os A s (M \<downharpoonright> t) r \<Longrightarrow> os (subm_asn M A) s t r"
proof (induction s arbitrary: t r, simp)
  fix sp t r
  assume ih: "\<And>t r. os A sp (M \<downharpoonright> t) r \<Longrightarrow> os (subm_asn M A) sp t r"
  show "os A (Suc sp) (M \<downharpoonright> t) r \<Longrightarrow> os (subm_asn M A) (Suc sp) t r"
  proof (cases t)
    fix i
    show "os A (Suc sp) (M \<downharpoonright> t) r \<Longrightarrow> t = \<^bold>vi \<Longrightarrow> os (subm_asn M A) (Suc sp) t r"
      by (smt (verit, ccfv_threshold) bga.val_eq_nzI os.intros(1) subm_asn_eqE subm_trm_var_None subm_trm_var_Some val_var)
  next
    fix op nb T
    assume os: "os A (Suc sp) (M \<downharpoonright> t) r" and opr: "t = trmOpr op nb T"
    then have nb: "nb = 0"
      by (meson bga.os_opr_nbE bga.os_opr_subm)
    from os show "os (subm_asn M A) (Suc sp) t r"
    proof (cases rule: os.cases)
      fix i
      show "M \<downharpoonright> t = \<^bold>vi \<Longrightarrow> A i = Suc r \<Longrightarrow> os (subm_asn M A) (Suc sp) t r"
        by (simp add: nb opr subm_opr_nb0)
    next
      show "M \<downharpoonright> t = \<^bold>0 \<Longrightarrow> r = 0 \<Longrightarrow> os (subm_asn M A) (Suc sp) t r"
        by (metis bga.os.intros(2) list.map_disc_iff nb opr subm_opr_nb0 trm.inject(2) trm0_def)
    next
      (* successor *)
      fix ma ra
      assume Mt: "M \<downharpoonright> t = \<^bold>S ma" and os: "os A sp ma ra" and r: "r = Suc ra"
      then have "\<exists>a. t = \<^bold>S a \<and> ma = M \<downharpoonright> a"
        using nb opr subm_opr_nb0 trmSuc_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a
        assume t: "t = \<^bold>S a" and ma: "ma = M \<downharpoonright> a"
        with os have os': "os A sp (M \<downharpoonright> a) ra" by (simp)
        then have "os (subm_asn M A) sp a ra" by (rule ih)
        then have "os (subm_asn M A) (Suc sp) (\<^bold>S a) (Suc ra)"
          using os.intros(3) by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: r t)
      qed
    next
      (* predecessor *)
      fix ma
      assume Mt: "M \<downharpoonright> t = \<^bold>P ma" and os: "os A sp ma (Suc r)"
      then have "\<exists>a. t = \<^bold>P a \<and> ma = M \<downharpoonright> a"
        using nb opr subm_opr_nb0 trm_defs(3) by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a
        assume t: "t = \<^bold>P a" and ma: "ma = M \<downharpoonright> a"
        with os have os': "os A sp (M \<downharpoonright> a) (Suc r)" by (simp)
        then have "os (subm_asn M A) sp a (Suc r)" by (rule ih)
        then have "os (subm_asn M A) (Suc sp) (\<^bold>P a) r"
          using os.intros(4) by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: t)
      qed
    next
      (* clamping predecessor *)
(*
      fix ma
      assume Mt: "M \<downharpoonright> t = \<^bold>P ma" and r: "r = 0" and os: "os A sp ma 0"
      then have "\<exists>a. t = \<^bold>P a \<and> ma = M \<downharpoonright> a"
        using nb opr subm_opr_nb0 trm_defs(3) by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a
        assume t: "t = \<^bold>P a" and ma: "ma = M \<downharpoonright> a"
        then have "os (subm_asn M A) sp a 0" using os ih by simp
        then show "os (subm_asn M A) (Suc sp) t r" using t r os.intros(5) by simp
      qed
*)
    next
      (* equality *)
      fix ma na mb nb
      assume "M \<downharpoonright> t = ma \<^bold>= mb" and r: "r = \<lbrace>na = nb\<rbrace>" and osa: "os A sp ma na" and osb: "os A sp mb nb"
      then have "\<exists>a b. t = a \<^bold>= b \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb opr subm_opr_nb0 trm_defs(4) by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a b
        assume t: "t = a \<^bold>= b" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        from osa have "os A sp (M \<downharpoonright> a) na" by (simp add: ma)
        then have osa': "os (subm_asn M A) sp a na" by (rule ih)
        from osb have "os A sp (M \<downharpoonright> b) nb" by (simp add: mb)
        then have osb': "os (subm_asn M A) sp b nb" by (rule ih)
        have "os (subm_asn M A) (Suc sp) (a \<^bold>= b) r"
          by (simp add: os_eqI osa' osb' r)
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: t)
      qed
    next
      (* inequality *)
      fix ma na mb nb
      assume "M \<downharpoonright> t = ma \<^bold>\<noteq> mb" and r: "r = \<lbrace>na \<noteq> nb\<rbrace>" and osa: "os A sp ma na" and osb: "os A sp mb nb"
      then have "\<exists>a b. t = a \<^bold>\<noteq> b \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb opr subm_opr_nb0 trm_defs(5) by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a b
        assume t: "t = a \<^bold>\<noteq> b" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        from osa have "os A sp (M \<downharpoonright> a) na" by (simp add: ma)
        then have osa': "os (subm_asn M A) sp a na" by (rule ih)
        from osb have "os A sp (M \<downharpoonright> b) nb" by (simp add: mb)
        then have osb': "os (subm_asn M A) sp b nb" by (rule ih)
        have "os (subm_asn M A) (Suc sp) (a \<^bold>\<noteq> b) r"
          by (simp add: os_neI osa' osb' r)
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: t)
      qed
    next
(*
      (* negation *)
      fix ma ra
      assume Mt: "M \<downharpoonright> t = \<^bold>\<not>ma" and os: "os A sp ma \<lbrace>ra\<rbrace>" and r: "r = \<lbrace>\<not> ra\<rbrace>"
      then have "\<exists>a. t = \<^bold>\<not>a \<and> ma = M \<downharpoonright> a"
        using nb opr subm_opr_nb0 trmNeg_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a
        assume t: "t = \<^bold>\<not>a" and ma: "ma = M \<downharpoonright> a"
        with os have os': "os A sp (M \<downharpoonright> a) \<lbrace>ra\<rbrace>" by (simp)
        then have "os (subm_asn M A) sp a \<lbrace>ra\<rbrace>" by (rule ih)
        then have "os (subm_asn M A) (Suc sp) (\<^bold>\<not>a) \<lbrace>\<not> ra\<rbrace>"
          using os.intros by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: r t)
      qed
    next
      (* disjunction: left-hand true case *)
      fix ma mb
      assume Mt: "M \<downharpoonright> t = ma \<^bold>\<or> mb" and os: "os A sp ma \<lbrace>True\<rbrace>" and r: "r = \<lbrace>True\<rbrace>"
      then have "\<exists>a b. t = a \<^bold>\<or> b \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb nb opr subm_opr_nb0 trmOr_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a b
        assume t: "t = a \<^bold>\<or> b" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        with os have os': "os A sp (M \<downharpoonright> a) \<lbrace>True\<rbrace>" by (simp)
        then have "os (subm_asn M A) sp a \<lbrace>True\<rbrace>" by (rule ih)
        then have "os (subm_asn M A) (Suc sp) (a \<^bold>\<or> b) \<lbrace>True\<rbrace>"
          using os.intros by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: r t)
      qed
    next
      (* disjunction: right-hand true case *)
      fix ma mb
      assume Mt: "M \<downharpoonright> t = ma \<^bold>\<or> mb" and os: "os A sp mb \<lbrace>True\<rbrace>" and r: "r = \<lbrace>True\<rbrace>"
      then have "\<exists>a b. t = a \<^bold>\<or> b \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb nb opr subm_opr_nb0 trmOr_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a b
        assume t: "t = a \<^bold>\<or> b" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        with os have os': "os A sp (M \<downharpoonright> b) \<lbrace>True\<rbrace>" by (simp)
        then have "os (subm_asn M A) sp b \<lbrace>True\<rbrace>" by (rule ih)
        then have "os (subm_asn M A) (Suc sp) (a \<^bold>\<or> b) \<lbrace>True\<rbrace>"
          using os.intros by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: r t)
      qed
    next
      (* disjunction: false case *)
      fix ma mb
      assume Mt: "M \<downharpoonright> t = ma \<^bold>\<or> mb" and osa: "os A sp ma \<lbrace>False\<rbrace>" and osb: "os A sp mb \<lbrace>False\<rbrace>" and r: "r = \<lbrace>False\<rbrace>"
      then have "\<exists>a b. t = a \<^bold>\<or> b \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb nb opr subm_opr_nb0 trmOr_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a b
        assume t: "t = a \<^bold>\<or> b" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        from osa have "os A sp (M \<downharpoonright> a) \<lbrace>False\<rbrace>" by (simp add: ma)
        then have osa': "os (subm_asn M A) sp a \<lbrace>False\<rbrace>" by (rule ih)
        from osb have "os A sp (M \<downharpoonright> b) \<lbrace>False\<rbrace>" by (simp add: mb)
        then have osb': "os (subm_asn M A) sp b \<lbrace>False\<rbrace>" by (rule ih)
        from osa' and osb' have "os (subm_asn M A) (Suc sp) (a \<^bold>\<or> b) \<lbrace>False\<rbrace>"
          using os.intros by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: r t)
      qed
*)
    next
      (* if-zero: zero case *)
      fix mc ma mb
      assume Mt: "M \<downharpoonright> t = mc \<^bold>\<zero>\<^bold>? ma \<^bold>: mb" and osc: "os A sp mc 0" and osa: "os A sp ma r"
      then have "\<exists>c a b. t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<and> mc = M \<downharpoonright> c \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb nb opr subm_opr_nb0 trmIfz_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix c a b
        assume t: "t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b" and mc: "mc = M \<downharpoonright> c" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        from osc have "os A sp (M \<downharpoonright> c) 0" by (simp add: mc)
        then have osc': "os (subm_asn M A) sp c 0" by (rule ih)
        from osa have "os A sp (M \<downharpoonright> a) r" by (simp add: ma)
        then have osa': "os (subm_asn M A) sp a r" by (rule ih)
        from osc' and osa' have "os (subm_asn M A) (Suc sp) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) r"
          using os.intros by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: t)
      qed
    next
      (* if-zero: successor case *)
      fix mc ma mb n
      assume Mt: "M \<downharpoonright> t = mc \<^bold>\<zero>\<^bold>? ma \<^bold>: mb" and osc: "os A sp mc (Suc n)" and osb: "os A sp mb r"
      then have "\<exists>c a b. t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<and> mc = M \<downharpoonright> c \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb nb opr subm_opr_nb0 trmIfz_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix c a b
        assume t: "t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b" and mc: "mc = M \<downharpoonright> c" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        from osc have "os A sp (M \<downharpoonright> c) (Suc n)" by (simp add: mc)
        then have osc': "os (subm_asn M A) sp c (Suc n)" by (rule ih)
        from osb have "os A sp (M \<downharpoonright> b) r" by (simp add: mb)
        then have osb': "os (subm_asn M A) sp b r" by (rule ih)
        from osc' and osb' have "os (subm_asn M A) (Suc sp) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) r"
          using os.intros by auto
        then show "os (subm_asn M A) (Suc sp) t r"
          by (simp add: t)
      qed
    next
      (* function application *)
      fix d mc ma ra mb rb
      assume Mt: "M \<downharpoonright> t = d\<^bold>[ma, mb\<^bold>]" and d: "dfn_is d 2 mc" and
             osa: "os A sp ma ra" and osb: "os A sp mb rb" and
             osd: "os (asn2 (Suc ra) (Suc rb)) sp mc r"
      then have "\<exists>a b. t = d\<^bold>[a, b\<^bold>] \<and> ma = M \<downharpoonright> a \<and> mb = M \<downharpoonright> b"
        using nb nb opr subm_opr_nb0 trmApp2_def by auto
      then show "os (subm_asn M A) (Suc sp) t r"
      proof (elim exE conjE)
        fix a b
        assume t: "t = d\<^bold>[a, b\<^bold>]" and ma: "ma = M \<downharpoonright> a" and mb: "mb = M \<downharpoonright> b"
        then show "os (subm_asn M A) (Suc sp) t r"
          using d ih os_app2I osa osb osd by blast
      qed
    qed
  qed
qed

(* convert assignment substitutions to equivalent term substitutions *)
lemma subm_asn_trm: "os (subm_asn M A) s t r \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> t) r"
proof (induction s arbitrary: A M t r, simp)
  fix sp A M t r
  assume ih: "\<And>A M t r. os (subm_asn M A) sp t r \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> t) r"
  show "os (subm_asn M A) (Suc sp) t r \<Longrightarrow> (\<exists>s. os A s (M \<downharpoonright> t) r)"
  proof (cases rule: os.cases, auto)
    (* variable *)
    fix i
    show "subm_asn M A i = Suc r \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> (\<^bold>vi)) r"
      by (metis bga.val_var option.exhaust subm_asn_eqI1 subm_asn_eqI2 subm_trm_var_None subm_trm_var_Some val_eq_nzE)
  next
    (* zero *)
    show "\<exists>s. os A s \<^bold>0 0" using os_0I by blast
  next
    (* successor *)
    fix a raa
    show "r = Suc raa \<Longrightarrow> os (subm_asn M A) sp a raa \<Longrightarrow> t = \<^bold>S a 
          \<Longrightarrow> \<exists>s. os A s (\<^bold>S (M \<downharpoonright> a)) (Suc raa)"
      using ih os_sucI by blast
  next
    (* predecessor *)
    fix a
    show "os (subm_asn M A) sp a (Suc r) \<Longrightarrow> t = \<^bold>P a \<Longrightarrow> \<exists>s. os A s (\<^bold>P (M \<downharpoonright> a)) r"
      using ih os_predI by blast
  next
    (* clamping predecessor *)
(*
    fix a
    show "os (subm_asn M A) sp a 0 \<Longrightarrow> \<exists>s. os A s (\<^bold>P (M \<downharpoonright> a)) 0"
      by (metis ih os.intros(5))
*)
  next
    (* equality *)
    fix a na b nb
    show "r = \<lbrace>na = nb\<rbrace> \<Longrightarrow> os (subm_asn M A) sp a na \<Longrightarrow> os (subm_asn M A) sp b nb \<Longrightarrow> t = a \<^bold>= b 
          \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> a \<^bold>= M \<downharpoonright> b) \<lbrace>na = nb\<rbrace>"
      by (meson ih val_eq val_eq_nzE val_eq_nzI)
  next
    (* inequality *)
    fix a na b nb
    show "r = \<lbrace>na \<noteq> nb\<rbrace> \<Longrightarrow> os (subm_asn M A) sp a na \<Longrightarrow> os (subm_asn M A) sp b nb \<Longrightarrow> t = a \<^bold>\<noteq> b 
          \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> a \<^bold>\<noteq> M \<downharpoonright> b) \<lbrace>na \<noteq> nb\<rbrace>"
      by (meson ih val_ne val_eq_nzE val_eq_nzI)
  next
(*
    (* negation *)
    fix a raa
    show "r = \<lbrace>\<not> raa\<rbrace> \<Longrightarrow> os (subm_asn M A) sp a \<lbrace>raa\<rbrace> \<Longrightarrow> t = \<^bold>\<not>a \<Longrightarrow> \<exists>s. os A s (\<^bold>\<not>M \<downharpoonright> a) \<lbrace>\<not> raa\<rbrace>"
      using ih os_negI by blast
  next
    (* disjunction: left-hand true case *)
    fix a b
    show "r = \<lbrace>True\<rbrace> \<Longrightarrow> os (subm_asn M A) sp a \<lbrace>True\<rbrace> \<Longrightarrow> t = a \<^bold>\<or> b \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> a \<^bold>\<or> M \<downharpoonright> b) \<lbrace>True\<rbrace>"
      using ih os.intros(8) by blast
  next
    (* disjunction: right-hand true case *)
    fix a b
    show "r = \<lbrace>True\<rbrace> \<Longrightarrow> os (subm_asn M A) sp b \<lbrace>True\<rbrace> \<Longrightarrow> t = a \<^bold>\<or> b \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> a \<^bold>\<or> M \<downharpoonright> b) \<lbrace>True\<rbrace>"
      using ih os.intros(9) by blast
  next
    (* disjunction: false case *)
    fix a b
    show "r = \<lbrace>False\<rbrace> \<Longrightarrow>
           os (subm_asn M A) sp a \<lbrace>False\<rbrace> \<Longrightarrow>
           os (subm_asn M A) sp b \<lbrace>False\<rbrace> \<Longrightarrow> t = a \<^bold>\<or> b \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> a \<^bold>\<or> M \<downharpoonright> b) \<lbrace>False\<rbrace>"
      using bga.tsat_neg_os ih tsat_neg_or by presburger
*)
  next
    (* if-zero: zero case *)
    fix c a b
    show "os (subm_asn M A) sp c 0 \<Longrightarrow>
       os (subm_asn M A) sp a r \<Longrightarrow> t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> c \<^bold>\<zero>\<^bold>? M \<downharpoonright> a \<^bold>: M \<downharpoonright> b) r"
      by (meson ih val_eq_nzE val_eq_nzI val_ifz_0)
  next
    (* if-zero: successor case *)
    fix c a b n
    show "os (subm_asn M A) sp c (Suc n) \<Longrightarrow>
       os (subm_asn M A) sp b r \<Longrightarrow> t = c \<^bold>\<zero>\<^bold>? a \<^bold>: b \<Longrightarrow> \<exists>s. os A s (M \<downharpoonright> c \<^bold>\<zero>\<^bold>? M \<downharpoonright> a \<^bold>: M \<downharpoonright> b) r"
      by (meson ih val_eq_nzE val_eq_nzI val_ifz_suc)
  next
    (* function application *)
    fix d c a ra b rb
    assume osr: "os (subm_asn M A) (Suc sp) (d\<^bold>[a, b\<^bold>]) r" and d: "dfn_is d 2 c" and
           osa: "os (subm_asn M A) sp a ra" and osb: "os (subm_asn M A) sp b rb" and
           osc: "os (asn2 (Suc ra) (Suc rb)) sp c r" and t: "t = d\<^bold>[a, b\<^bold>]"
    obtain sa where sa: "os A sa (M \<downharpoonright> a) ra" using ih osa by blast
    obtain sb where sb: "os A sb (M \<downharpoonright> b) rb" using ih osb by blast
    define s' where "s' \<equiv> max sp (max sa sb)"
    have osa': "os A s' (M \<downharpoonright> a) ra" by (metis sa max.cobounded2 max_def os_mono s'_def)
    have osb': "os A s' (M \<downharpoonright> b) rb" by (metis sb max.cobounded2 os_mono s'_def)
    have osc': "os (asn2 (Suc ra) (Suc rb)) s' c r" by (metis max.cobounded1 os_mono osc s'_def)
    have "os A (Suc s') (d\<^bold>[M \<downharpoonright> a, M \<downharpoonright> b\<^bold>]) r" using os_app2I d osa' osb' osc' by blast
    then show "\<exists>s. os A s (d\<^bold>[M \<downharpoonright> a, M \<downharpoonright> b\<^bold>]) r" by blast
  next
    (* function application: k-ary *)
(*
    fix d T A'
    assume v: "app_valid d T" and osd: "os A' sp (dfns ! d) r" and
           a: "\<forall>i<length T. \<exists>r. A' i = Suc r \<and> os (subm_asn M A) sp (T ! i) r"
    have vm: "app_valid d (map ((\<downharpoonright>) M) T)"
      using app_valid_def v by auto

    (* show that there is some step count in which each argument corresponds appropriately *)
    from a have a': "\<exists>s. \<forall>i<length T. \<exists>r. A' i = Suc r \<and> os A s ((map ((\<downharpoonright>) M) T) ! i) r"
    proof (induction T rule: rev_induct, auto)
      fix x xs
      assume ihT: "\<forall>i<length xs. \<exists>r. A' i = Suc r \<and> os (subm_asn M A) sp (xs ! i) r \<Longrightarrow>
                   \<exists>s. \<forall>i<length xs. \<exists>r. A' i = Suc r \<and> os A s (M \<downharpoonright> (xs ! i)) r" and
             asuc: "\<forall>i<Suc (length xs). \<exists>r. A' i = Suc r \<and> os (subm_asn M A) sp ((xs @ [x]) ! i) r" and
             aT: "\<forall>i<length T. \<exists>r. A' i = Suc r \<and> os (subm_asn M A) sp (T ! i) r"
      have "\<forall>i<length xs. \<exists>r. A' i = Suc r \<and> os (subm_asn M A) sp (xs ! i) r"
        by (metis asuc less_Suc_eq nth_append)
      with ihT have ihT': "\<exists>s. \<forall>i<length xs. \<exists>r. A' i = Suc r \<and> os A s (M \<downharpoonright> (xs ! i)) r"
        by blast
      then show "\<exists>s. \<forall>i<Suc (length xs). \<exists>r. A' i = Suc r \<and> os A s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
      proof (elim exE)
        fix s
        assume hp: "\<forall>i<length xs. \<exists>r. A' i = Suc r \<and> os A s (M \<downharpoonright> (xs ! i)) r"
        let ?i = "length xs"
        from asuc have "\<exists>r. A' ?i = Suc r \<and> os (subm_asn M A) sp ((xs @ [x]) ! ?i) r" by auto
        then show "\<exists>s. \<forall>i<Suc (length xs). \<exists>r. A' i = Suc r \<and> os A s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
        proof (elim exE conjE)
          fix r
          assume r: "A' ?i = Suc r" and "os (subm_asn M A) sp ((xs @ [x]) ! ?i) r"
          then have "os (subm_asn M A) sp x r" by simp
          then have "\<exists>s. os A s (M \<downharpoonright> x) r" by (rule ih)
          then show "\<exists>s. \<forall>i<Suc (length xs). \<exists>r. A' i = Suc r \<and> os A s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
          proof (elim exE)
            fix s'
            let ?s = "max s s'"
            assume os: "os A s' (M \<downharpoonright> x) r"

            have "(map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! ?i = M \<downharpoonright> x"
              by (metis length_map nth_append_length)
            with os have "os A s' ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! ?i) r" by simp
            then have "os A ?s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! ?i) r"
              using bga.os_mono max.cobounded2 by blast
            with r have "A' ?i = Suc r \<and> os A ?s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! ?i) r" by simp
            then have hi: "\<exists>r. A' ?i = Suc r \<and> os A ?s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! ?i) r" by auto
            have "\<forall>i<Suc (length xs). \<exists>r. A' i = Suc r \<and> os A ?s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
            proof (intro allI impI)
              fix i
              assume lt: "i < Suc (length xs)"
              show "\<exists>r. A' i = Suc r \<and> os A ?s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
              proof (cases "i < length xs")
                assume "i < length xs"
                with hp show "\<exists>r. A' i = Suc r \<and> os A ?s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
                  by (metis bga.os_mono length_map max.cobounded1 nth_append nth_map)
              next
                assume "\<not> i < length xs"
                with lt have i: "i = length xs" by (simp)
                with hi show "\<exists>r. A' i = Suc r \<and> os A ?s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
                  by simp
              qed
            qed
            then show "\<exists>s. \<forall>i<Suc (length xs). \<exists>r. A' i = Suc r \<and> os A s ((map ((\<downharpoonright>) M) xs @ [M \<downharpoonright> x]) ! i) r"
              by (intro exI)
          qed
        qed
      qed
    qed
    then show "\<exists>s. os A s (M \<downharpoonright> trmApp d T) r"
    proof (elim exE)
      fix s
      assume osa: "\<forall>i<length T. \<exists>r. A' i = Suc r \<and> os A s (map ((\<downharpoonright>) M) T ! i) r"

      let ?s = "max sp s"
      from osd have osd': "os A' ?s (dfns ! d) r"
        by (meson max.cobounded1 os_mono)
      from osa have osa': "\<forall>i<length T. \<exists>r. A' i = Suc r \<and> os A ?s (map ((\<downharpoonright>) M) T ! i) r"
        by (meson bga.os_mono max.cobounded2)
      have "os A (Suc ?s) (trmApp d (map ((\<downharpoonright>) M) T)) r"
        using os.intros(10) osa' osd' vm by force
      then show "\<exists>s. os A s (M \<downharpoonright> trmApp d T) r"
        using os_opr_subm trmApp_def by auto
    qed
*)
  qed
qed

lemma subm_asn_iff_trm: "(\<exists>s. os (subm_asn M A) s t r) \<longleftrightarrow> (\<exists>s. os A s (M \<downharpoonright> t) r)"
  using bga.subm_asn_trm subm_trm_asn by blast

lemma subm_val_eq: "val (subm_asn M A) t = val A (M\<downharpoonright>t)"
  by (meson subm_asn_trm subm_trm_asn val_eqI)

sublocale model_subm val vtrue
  by (unfold_locales, rule subm_val_eq)

(* We have to do this after model_subm *)
(*
print_locale model_if
interpretation model_if val vtrue vfalse trmIf
proof (unfold_locales)
  fix A c x a p b
  assume tb: "tbool A c"
  then show "(if tsat A c then tsat A ([x \<mapsto> a] \<downharpoonright> p) else tsat A ([x \<mapsto> b] \<downharpoonright> p)) = tsat A ([x \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
  proof (cases "tsat A c")
    case True
    then have "val A a = val A (c \<^bold>? a \<^bold>: b)"
      by (smt (verit, ccfv_SIG) os.intros(7) os_ifE tb tsat_neg tsat_osE val_eqI val_eq_nzI val_if_true)
    then have "val A ([x \<mapsto> a] \<downharpoonright> p) = val A ([x \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
      by (metis bga.subm_val_eq subm_same_val)
    then show ?thesis using True by auto
  next
    case False
    then have "val A b = val A (c \<^bold>? a \<^bold>: b)"
      by (smt (verit, best) os_ifE tb tfalse_os tsat_neg val_eqI val_eq_nzI val_if_false val_neg vbool_def)
    then have "val A ([x \<mapsto> b] \<downharpoonright> p) = val A ([x \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
      by (metis bga.subm_val_eq subm_same_val)
    then show ?thesis using False by auto
  qed
qed
*)

(* this theorem is probably stronger and more heavyweight to prove than we actually need *)
lemma os_subm_asn_iff_asn2: "fresh 2 t \<Longrightarrow> os (subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A) s t r \<longleftrightarrow> os (asn2 (val A x) (val A y)) s t r"
proof (intro iffI)
  show "fresh 2 t \<Longrightarrow> os (subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A) s t r \<Longrightarrow> os (asn2 (val A x) (val A y)) s t r"
    by (smt (verit, ccfv_SIG) One_nat_def asn2_0_eq asn2_1_eq fresh_trm_fresh fun_upd_same
        fun_upd_twist less_2_cases_iff os_equiv_asn subm_asn_eqI1 trm_fresh_def)
  show "fresh 2 t \<Longrightarrow> os (asn2 (val A x) (val A y)) s t r \<Longrightarrow> os (subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A) s t r"
    by (smt (verit, best) One_nat_def asn2_0_eq asn2_1_eq fresh_trm_fresh fun_upd_same fun_upd_twist
        less_2_cases_iff os_equiv_asn subm_asn_eqI1 trm_fresh_def)
qed

(*
lemma "(\<And>x. A x > 0 \<Longrightarrow> a \<notin> trm_free_vars (dfns!op)) \<Longrightarrow> val (subm_asn M A) (trmApp op T) = val A (trmApp op (map (trm_subm M) T))"
proof (cases "val (subm_asn M A) (trmApp op T)")
  case 0
  then show ?thesis using bga.subm_val_eq bga.trm_defs(8) subm_trm_def by auto
next
  case (Suc r)
  then obtain s where "os (subm_asn M A) s (trmApp op T) r" using val_eq_nzE by blast
  then show ?thesis
  proof (elim os_appE)
    fix sp A'
    assume "s = Suc sp" and "app_valid op T" and "os A' sp (dfns!op) r" and "\<forall>i<length T. \<exists>r. A' i = Suc r \<and> os (subm_asn M A) sp (T ! i) r"
    then have "\<forall>i<length T. A' i = Suc r \<Longrightarrow> os A sp (M\<downharpoonright>(T!i)) r"
      oops
*)


subsection "Equality"

sublocale model_cmp val vcmp by (unfold_locales)

lemma tcmp_os: "tcmp A t = (\<exists>s r. os A s t r)"
  using val_def vcmp_def by auto
lemma tcmp_osE: "tcmp A t \<Longrightarrow> (\<And>s r. os A s t r \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto simp: tcmp_os)

sublocale model_eq val vtrue vfalse vcmp trmEq
proof (unfold_locales, auto)
  fix A ta tb
  show "tbool A (ta \<^bold>= tb) \<Longrightarrow> tcmp A ta"
    by (meson bga.tbool_os bga.val_eq_zE os_eqE vcmp_def)
next
  fix A ta tb
  show "tbool A (ta \<^bold>= tb) \<Longrightarrow> tcmp A tb"
    by (meson bga.val_eq_zE os_eqE tbool_os vcmp_def)
next
  fix A ta tb
  show "tcmp A ta \<Longrightarrow> tcmp A tb \<Longrightarrow> tbool A (ta \<^bold>= tb)"
  proof (elim tcmp_osE)
    fix sa ra sb rb
    assume sa: "os A sa ta ra" and sb: "os A sb tb rb"
    from sa have sa': "os A (max sa sb) ta ra" by (elim os_mono, simp)
    from sb have sb': "os A (max sa sb) tb rb" by (elim os_mono, simp)
    show "tbool A (ta \<^bold>= tb)" using bga.os_eqI sa' sb' tbool_os by blast
  qed
next
  fix A ta tb
  show "tbool A (ta \<^bold>= tb) \<Longrightarrow> tsat A (ta \<^bold>= tb) \<Longrightarrow> val A ta = val A tb"
    by (smt (verit) bga.val_eq_nzI os_eqE tbool_os tfalse_os vtrue_vfalseE)
next
  fix A ta tb
  show "tbool A (ta \<^bold>= tb) \<Longrightarrow> val A ta = val A tb \<Longrightarrow> tsat A (ta \<^bold>= tb)"
    by (smt (verit) Suc_inject os_eqE tbool_os tsat_os val_eq_nzI)
qed

sublocale model_ne val vtrue vfalse vcmp trmEq trmNe
proof (unfold_locales)
  fix A ta tb
  show "tbool A (trmNe ta tb) = tbool A (ta \<^bold>= tb)"
    by (metis bga.os_neE bga.tbool_os bga.tcmp_os bga.val_ne tbool_eq val_eq_nzE val_eq_nzI)
next
  fix A ta tb
  show "tbool A (trmNe ta tb) \<Longrightarrow> tsat A (trmNe ta tb) = (\<not> tsat A (ta \<^bold>= tb))"
    by (smt (verit, best) os_eqI os_neE tbool_os tfalse_os tsat_os vtrue_vfalseE)
qed

(*
sublocale model_if_eq val vtrue vfalse trmNeg vcmp trmEq trmIf
proof (unfold_locales)
  fix A c a b
  show vcmp_if: "tcmp A (c\<^bold>? a \<^bold>: b) = (tbool A c \<and> (if tsat A c then tcmp A a else tcmp A b))"
  proof (cases "tsat A c")
    case True
    then have "tbool A c" by (simp add: tbool_or)
    then have "val A (c\<^bold>? a \<^bold>: b) = val A a"
      by (smt (verit, ccfv_SIG) os.intros(7) os_ifE True tsat_neg tsat_osE val_eqI val_eq_nzI val_if_true)
    then show ?thesis by (simp add: True \<open>tbool A c\<close>)
  next
    case False
    then show ?thesis
      by (smt (verit, best) bga.tsat_os os_ifE tbool_or tcmp_osE tfalse_os val_eq_nzI val_if_false)
  qed
  show "tcmp A (c\<^bold>? a \<^bold>: b) \<Longrightarrow> (if tsat A c then val A a else val A b) = val A (c\<^bold>? a \<^bold>: b)"
  proof -
    assume cmp: "tcmp A (c\<^bold>? a \<^bold>: b)"
    show "(if tsat A c then val A a else val A b) = val A (c\<^bold>? a \<^bold>: b)"
    proof (cases "tsat A c")
      case True
      then show ?thesis
        by (metis cmp bga.val_eq_nzI tcmp_os tsat_osE val_if_true vcmp_if)
    next
      case False
      have "tbool A c" using cmp vcmp_if by blast
      then have "tsat A (\<^bold>\<not>c)" using False tboolE1 by blast
      then show ?thesis
        by (metis False cmp bga.tcmp_osE bga.tsat_neg_osE bga.val_if_false val_eq_nzI vcmp_if)
    qed
  qed
qed
*)

sublocale prf_gd_model_struct val vtrue
  by (unfold_locales)

(*
sublocale prf_gd_model_neg val vtrue vfalse trmNeg
  by (unfold_locales)

sublocale prf_bga_model_prop val vtrue vfalse trmNeg trmIf
  by (unfold_locales)
*)

sublocale prf_gd_model_eq val vtrue vfalse vcmp trmEq
  by (unfold_locales)
sublocale prf_gd_model_ne val vtrue vfalse vcmp trmEq trmNe
  by (unfold_locales)

(*
sublocale prf_gd_model_if_eq val vtrue vfalse trmNeg vcmp trmEq trmIf
  by (unfold_locales)
*)


subsection "Truth preservation of all the BGA inference rules"

abbreviation natv :: "nat \<Rightarrow> nat" where "natv \<equiv> Suc"

sublocale model_nat val natv
  by (unfold_locales, simp)

lemma vnat_iff_ne0 [simp]: "vnat v \<longleftrightarrow> v \<noteq> 0" using gr0_conv_Suc vnat_def by auto

sublocale model_nat_zero val natv trm0
proof (unfold_locales)
  fix A
  show "val A \<^bold>0 = Suc 0" by (simp add: val_0)
qed

sublocale model_nat_suc val natv trmSuc
proof (unfold_locales)
  fix A t
  show "tnat A (\<^bold>S t) = tnat A t"
    by (metis os.intros(3) os_sucE val_eq_zE val_eq_zI vnat_iff_ne0)
next
  fix A t n
  show "val A t = Suc n \<Longrightarrow> val A (\<^bold>S t) = Suc (Suc n)"
    by (simp add: val_suc)
qed

sublocale model_nat_cons val natv trm0 trmSuc
  by (unfold_locales, simp)

sublocale model_type_nat val vtrue natv trmNat
proof (unfold_locales)
  fix A t
  show "tsat A (trmNat t) = tnat A t"
    by (metis tbool_eq trmNat_def tsat_eqI vboolI1 vcmp_def vnat_iff_ne0)
qed

sublocale model_eq_nat_only val natv vtrue vfalse vcmp trmEq trmNe
proof (unfold_locales)
  fix v
  show "vnat v \<Longrightarrow> vcmp v" by (simp add: vcmp_def)
next
  fix v
  show "vcmp v \<Longrightarrow> vnat v" by (simp add: vcmp_def)
qed

sublocale prf_ga_model_ifzI val natv vtrue vfalse vcmp trmEq trmNe trm0 trmIfz
proof (unfold_locales)
  fix A c v a p b
  assume nat: "tnat A c"
  then obtain n where n: "val A c = Suc n" by (metis natv_vnatn)
  show "(if tnat0 A c then tsat A ([v \<mapsto> a] \<downharpoonright> p) else tsat A ([v \<mapsto> b] \<downharpoonright> p)) =
        tsat A ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
  proof (cases "n = 0")
    assume n0: "n = 0"
    then have eq0: "tnat0 A c" by (simp add: n tnat0_def)
    have "(if tnat0 A c then tsat A ([v \<mapsto> a] \<downharpoonright> p) else tsat A ([v \<mapsto> b] \<downharpoonright> p)) =
          tsat A ([v \<mapsto> a] \<downharpoonright> p)"
      by (simp add: eq0)
    also have "... = tsat A ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
      by (smt (verit) n0 n nat.inject os_ifzE sub1_asn_def sub1_asn_eq_subm_asn val_def val_eq_nzI
          val_ifz_0 val_subm_asn_trm)
    finally show "(if tnat0 A c then tsat A ([v \<mapsto> a] \<downharpoonright> p) else tsat A ([v \<mapsto> b] \<downharpoonright> p)) =
                  tsat A ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)" .
  next
    assume nn0: "n \<noteq> 0"
    then have ne0: "\<not>tnat0 A c" by (simp add: n tnat0_def)
    have "(if tnat0 A c then tsat A ([v \<mapsto> a] \<downharpoonright> p) else tsat A ([v \<mapsto> b] \<downharpoonright> p)) =
          tsat A ([v \<mapsto> b] \<downharpoonright> p)" by (simp add: ne0)
    also have "... = tsat A ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
      by (smt (verit) nat ne0 os_ifzE sub1_asn_def sub1_asn_eq_subm_asn tnat0_def val_def val_eq_nzI
          val_ifz_suc val_subm_asn_trm vnat_iff_ne0 zero_induct)
    finally show "(if tnat0 A c then tsat A ([v \<mapsto> a] \<downharpoonright> p) else tsat A ([v \<mapsto> b] \<downharpoonright> p)) =
               tsat A ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)" .
  qed
qed

sublocale prf_gd_model_ifz_eq val natv vtrue vfalse vcmp trmEq trmNe trm0 trmNat trmIfz
proof (unfold_locales)
  fix A c a b
  show "tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) = (tnat A c \<and> (if tnat0 A c then tcmp A a else tcmp A b))"
  proof (intro iffI)
    assume cmp: "tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
    have nc: "tnat A c" by (metis cmp os_ifzE tcmp_os vcmp_vnat)
    have "if tnat0 A c then tcmp A a else tcmp A b"
    proof (cases "tnat0 A c")
      case True
      then show ?thesis
        by (smt (verit, best) Zero_not_Suc cmp nat.inject os_ifzE tnat0_def val_eq_nzI val_eq_zI
            vcmp_def)
    next
      case False
      then show ?thesis
        by (meson bga.tcmp_os cmp os_ifzE tnat0_def val_eq_nzI)
    qed
    then show "tnat A c \<and> (if tnat0 A c then tcmp A a else tcmp A b)" using nc by simp
  next
    show "tnat A c \<and> (if tnat0 A c then tcmp A a else tcmp A b) \<Longrightarrow> tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
      by (smt (z3) bga.val_ifz_suc old.nat.exhaust tnat0_def val_ifz_0 vcmp_def vnat_vcmp)
  qed
next
  fix A c a b
  show "tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<Longrightarrow> (if tnat0 A c then val A a else val A b) = val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
    by (smt (verit, ccfv_SIG) Zero_not_Suc model_nat.vnatn_natv model_nat_axioms os_ifzE tnat0_def
        val_eq_nzI val_eq_zI vcmp_def)
qed

sublocale model_app2_nat val vtrue vcmp natv trmNat trmApp2 dfns
proof (unfold_locales)
  fix d b A x y
  assume db: "dfn_is d 2 b" and Nx: "tnat A x" and Ny: "tnat A y"
  show "val A (d\<^bold>[x, y\<^bold>]) = val (asn2 (val A x) (val A y)) b"
  proof (intro val_eqI, auto)
    fix r s
    assume os: "os A s (d\<^bold>[x, y\<^bold>]) r"
    obtain rx where rx: "val A x = Suc rx" by (metis Nx natv_vnatn)
    obtain ry where ry: "val A y = Suc ry" by (metis Ny natv_vnatn)
    obtain sb where sb: "os (asn2 (Suc rx) (Suc ry)) sb b r"
      by (metis bga.val_eq_nzI db os os_app2E rx ry trm_dfns.dfn_is_def)
    then show "\<exists>s. os (asn2 (val A x) (val A y)) s b r" using rx ry by fastforce
  next
    fix r sb
    assume os: "os (asn2 (val A x) (val A y)) sb b r"
    obtain rx where rx: "val A x = Suc rx" by (metis Nx natv_vnatn)
    obtain ry where ry: "val A y = Suc ry" by (metis Ny natv_vnatn)
    obtain sx where sx: "os A sx x rx" using rx val_eq_nzE by blast
    obtain sy where sy: "os A sy y ry" using ry val_eq_nzE by blast
    have sb: "os (asn2 (Suc rx) (Suc ry)) sb b r" using os rx ry by auto
    define s where "s \<equiv> max sb (max sx sy)"
    have osx: "os A s x rx" by (metis bga.os_mono max.cobounded2 max_def s_def sx)
    have osy: "os A s y ry" by (metis bga.os_mono max.cobounded2 s_def sy)
    have osr: "os (asn2 (Suc rx) (Suc ry)) s b r"
      using bga.os_mono max.cobounded1 s_def sb by blast
    then have "os A (Suc s) (d\<^bold>[x, y\<^bold>]) r" using bga.os_app2I db osx osy by blast
    then show "\<exists>s. os A s (d\<^bold>[x, y\<^bold>]) r" by blast
  qed
qed

sublocale prf_ga_model_nat_cons val natv vtrue vfalse vcmp trmEq trmNe trm0 trmSuc trmNat
  by (unfold_locales)

sublocale prf_ga_model_nat_pred val natv vtrue vfalse vcmp trmEq trmNe trm0 trmSuc trmNat trmPred
proof (unfold_locales)
  fix A t
  show "tnat A (\<^bold>P t) \<Longrightarrow> tnat A t"
    by (meson os_predE tcmp_os vcmp_vnat vnat_vcmp)
next
  fix A t n
  show "val A t = Suc (Suc n) \<Longrightarrow> val A (\<^bold>P t) = Suc n"
    by (simp add: val_pred)
qed

(*
sublocale prf_ga_model_nat_pred_clamp val natv vtrue vfalse vcmp trmEq trmNe trm0 trmSuc trmNat trmPred
proof (unfold_locales)
  fix A t
  show "val A t = Suc 0 \<Longrightarrow> val A (\<^bold>P t) = Suc 0"
    by (metis bga.val_eq_nzE bga.val_eq_nzI os.intros(5))
qed
*)

(* BGA's proof derivation rules preserve truth, so BGA is semantically consistent *)
sublocale pt: model_preserves_truth val vtrue derives
proof (unfold_locales)
  fix P H c
  assume pt: "pt P"
  show "pt P \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jt H c"
    by (cases rule: derives.cases, auto)
qed

(* BGA is also syntactically consistent *)
sublocale model_eq_preserves_truth val vtrue vfalse vcmp trmEq trmNe derives
  by (unfold_locales)

lemma subm_asn_asn_subm: "subm_asn (asn_subm A) A\<^sub>0 = A"
proof -
  have "\<And>i. subm_asn (asn_subm A) A\<^sub>0 i = A i"
    by (simp add: asn0_def asn_subm_def val_num natv_vnatn subm_asn_def)
  then show ?thesis by auto
qed

sublocale model_nat_subm entails val vtrue natv trm0 trmSuc
proof (unfold_locales)
  fix A p
  assume "\<emptyset> \<turnstile> asn_subm A \<downharpoonright> p"
  then have "tsat A\<^sub>0 (asn_subm A \<downharpoonright> p)" using pt.entails_consistent by blast
  then have "tsat (subm_asn (asn_subm A) A\<^sub>0) p" by (simp add: val_subm_asn_trm)
  then show "tsat A p" by (simp add: bga.subm_asn_asn_subm)
qed

(* consistency as: the empty set of hypotheses never both entail and refute a formula *)
sublocale consistent_ref_logic entails refutes
proof (unfold_locales)
  show "consistent_ref \<emptyset>"
    using bga.refutes.simps consistent_eq_def consistent_eq_empty consistent_ref_def by force
qed

(* the bottom term can never be shown equal or unequal to anything *)
lemma not_entails_bott_eq: "\<not> \<emptyset> \<turnstile> \<^bold>\<bottom>\<^sub>t \<^bold>= a"
  by (metis bga.tsat_os entails_tsat_asn0 ir_eq_any_nat1 not_os_trmBotf trmBotf_def)
lemma not_entails_bott_ne: "\<not> \<emptyset> \<turnstile> \<^bold>\<bottom>\<^sub>t \<^bold>\<noteq> a"
  by (metis bga.val_bott pt.entails_consistent tbool_neE vboolI1 vcmp_def)

(* the bottom formula can never be unconditionally proven or refuted *)
lemma not_entails_botf: "\<not>entails \<emptyset> \<^bold>\<bottom>\<^sub>f"
  by (meson entails_tsat_asn0 not_os_trmBotf tsat_osE)
lemma not_refutes_botf: "\<not>refutes \<emptyset> \<^bold>\<bottom>\<^sub>f"
  by (metis bga.not_entails_bott_ne refutes_eq_entails_ne trmBotf_def
      trm_type_nat_def.trmNat_def)


subsection "Step count modeling for nontermination proofs"

lemma tcmpinI: "os A s t r \<Longrightarrow> tcmpin A t s" using bga.tcmpin_def by auto
lemma tcmpinE: "tcmpin A t s \<Longrightarrow> (\<And>r. os A s t r \<Longrightarrow> P) \<Longrightarrow> P" using tcmpin_def by blast

sublocale model_cmpin val vcmp tcmpin
proof (unfold_locales)
  fix A t
  show "\<not> tcmpin A t 0"
    by (simp add: tcmpin_def)
next
  fix A t i j
  show "tcmpin A t i \<Longrightarrow> i \<le> j \<Longrightarrow> tcmpin A t j"
    by (meson bga.tcmpin_def os_mono)
next
  fix A t
  show "tcmp A t = (\<exists>i. tcmpin A t i)"
    by (simp add: tcmp_os tcmpin_def)
qed

sublocale model_cmpin_ifz trm0 trmSuc trmIfz val natv vcmp tcmpin
proof (unfold_locales)
  fix A c a b i
  assume ti: "tcmpin A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) (Suc i)"
  then obtain r where r: "os A (Suc i) (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) r" using tcmpinE by blast
  have ci: "tcmpin A c i"
    using os_ifzE tcmpin_def ti by fastforce
  have "if val A c = Suc 0 then tcmpin A a i else tcmpin A b i"
  proof (cases "val A c = Suc 0")
    assume z: "val A c = Suc 0"
    then have "os A i c 0" by (metis ci tcmpinE val_eq_nzI vnatn_natv)
    then have "os A i a r" by (metis Zero_not_Suc bga.os_ifzE r val_eq_nzI vnatn_natv)
    then have "tcmpin A a i" by (simp add: tcmpinI)
    then show "if val A c = Suc 0 then tcmpin A a i else tcmpin A b i"
      using z by auto
  next
    assume nz: "val A c \<noteq> Suc 0"
    then obtain cp where "os A i c (Suc cp)" by (metis ci tcmpinE val_eq_nzI zero_induct)
    then have "os A i b r" by (metis nz os_ifzE r val_eq_nzI vnatn_natv)
    then have "tcmpin A b i" by (simp add: tcmpinI)
    then show "if val A c = Suc 0 then tcmpin A a i else tcmpin A b i"
      using nz by auto
  qed
  then show "tcmpin A c i \<and> (if val A c = Suc 0 then tcmpin A a i else tcmpin A b i)"
    using ci by blast
qed

sublocale model_cmpin_app2 dfns val vcmp tcmpin trmApp2
proof (unfold_locales)
  fix d b A x y i
  assume d: "dfn_is d 2 b" and suc: "tcmpin A (d\<^bold>[x, y\<^bold>]) (Suc i)"
  then obtain r where r: "os A (Suc i) (d\<^bold>[x, y\<^bold>]) r" using tcmpinE by blast
  have x: "tcmpin A x i" using bga.os_app2E suc tcmpin_def by fastforce
  have y: "tcmpin A y i" using bga.os_app2E suc tcmpin_def by fastforce
  have "os (asn2 (val A x) (val A y)) i b r"
    by (metis bga.os_app2E d r trm_dfns.dfn_isE val_eq_nzI vnatn_natv)
  then show "tcmpin A x i \<and> tcmpin A y i \<and> tcmpin (asn2 (val A x) (val A y)) b i"
    using tcmpinI x y by blast
qed



subsection "Strong bidirectional representation of recursive functions"

sublocale ga_receval_consistent entails trm0 trmSuc trmPred trmNat trmIfz trmApp2 trmEq trmNe
                                dfns istm isfm val natv vtrue vfalse vcmp tcmpin
  by (unfold_locales)

end


subsection "Gödel's first incompleteness theorem in BGA using the Liar paradox"

(* XXX could work but it's awkward in BGA because functions operate only on natural numbers;
   let's wait to do this in GA once we have recursive predicate definitions...
locale bga_liar = bga +
  fixes dfnLiar :: dfn
  assumes "dfn_is dfnLiar (\<^bold>\<not> dfnLiar\<^bold>[\<^bold>0,\<^bold>0\<^bold>])"
begin

abbreviation trmLiar :: trm where "trmLiar \<equiv> dfnLiar\<^bold>[\<^bold>0,\<^bold>0\<^bold>]"

lemma "\<emptyset> \<turnstile> trmLiar \<Longrightarrow> \<emptyset> \<turnstile> \<^bold>\<not> trmLiar"
proof -
  assume "\<emptyset> \<turnstile> trmLiar"
  then have "\<And>A. tsat A trmLiar" by (meson entails.cases semantic_consistent)
qed

lemma "\<not>(\<emptyset> \<turnstile> trmLiar \<or> \<emptyset> \<turnstile> \<^bold>\<not> trmLiar)"
proof (auto)
qed

end
*)


subsection "BGA terms as recursive computations"

context bga
begin

(* BGA term t represents HOL function f if assigning all variables to natural number i
   results in the term terminating with the correct natural-number value of f(i). *)
definition trm_rep_fun :: "trm \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "trm_rep_fun t f \<equiv> \<forall>i. val (\<lambda>v. Suc i) t = Suc (f i)"

(* BGA term t represents HOL predicate p if assigning all variables to natural number i
   results in the term terminating with an encoding of the correct boolean result of p(i). *)
definition trm_rep_pred :: "trm \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "trm_rep_pred t p \<equiv> \<forall>i. val (\<lambda>v. Suc i) t = Suc (\<lbrace>p i\<rbrace>)"

lemma trm_rep_fun_unique: "trm_rep_fun t f \<Longrightarrow> trm_rep_fun t f' \<Longrightarrow> f = f'"
  by (simp add: bga.trm_rep_fun_def ext)

lemma trm_rep_pred_unique: "trm_rep_pred t p \<Longrightarrow> trm_rep_pred t p' \<Longrightarrow> p = p'"
  by (simp add: bga.trm_rep_pred_def encode_eq ext)

(* if BGA proves that a term containing only one variable always yields a natural number
   when that variable is assigned to a natural number, then t represents a unique function. *)
lemma trm_rep_fun_ex1: "\<^bold>v0 \<^bold>N \<triangleright> \<emptyset> \<turnstile> t \<^bold>N \<Longrightarrow> \<exists>!f. trm_rep_fun t f"
proof -
  assume tot: "\<^bold>v0 \<^bold>N \<triangleright> \<emptyset> \<turnstile> t \<^bold>N"
  define f where "f \<equiv> \<lambda>i. val (\<lambda>v. Suc i) t - 1"
  have "\<And>i. val (\<lambda>v. Suc i) t = Suc (f i)"
  proof -
    fix i
    define A where "A \<equiv> \<lambda>v::var. Suc i"
    have "val A (\<^bold>v0 \<^bold>N) = Suc \<lbrace>True\<rbrace>"
      using A_def trmNat_def val_eq val_var by presburger
    then have "hsat A (\<^bold>v0 \<^bold>N \<triangleright> \<emptyset>)"
      by (metis bga.tbool_os emptyset_fset_def fsingleton_iff hsatI trmNat_def tsat_eqI
          val_eq_nzE)
    then have "tsat A (t \<^bold>N)"
      by (metis jtE jt_eq_sym prf_derives.entails_containsE pt.valid_preserves_truth tot
          trmNat_def)
    then have "val A t \<noteq> 0"
      by (simp add: tsat_type_nat)
    then show "val (\<lambda>v. Suc i) t = Suc (f i)"
      by (simp add: A_def f_def)
  qed
  then have "trm_rep_fun t f"
    using trm_rep_fun_def by auto
  then show "\<exists>!f. trm_rep_fun t f"
    using bga.trm_rep_fun_unique by auto
qed

(* XXX temporarily broken due to the loss of primitive disjunction in BGA;
   we just need to construct non-primitive disjunction before this... 
lemma trm_rep_pred_ex1: "\<^bold>v0 \<^bold>N \<triangleright> \<emptyset> \<turnstile> t \<^bold>B \<Longrightarrow> \<exists>!p. trm_rep_pred t p"
proof -
  assume tot: "\<^bold>v0 \<^bold>N \<triangleright> \<emptyset> \<turnstile> t \<^bold>B"
  define p where "p \<equiv> \<lambda>i. val (\<lambda>v. Suc i) t = Suc \<lbrace>True\<rbrace>"
  have "\<And>i. val (\<lambda>v. Suc i) t = Suc \<lbrace>p i\<rbrace>"
  proof -
    fix i
    define A where "A \<equiv> \<lambda>v::var. Suc i"
    have "val A (\<^bold>v0 \<^bold>N) = Suc \<lbrace>True\<rbrace>"
      by (simp add: bga.val_var val_eq A_def)
    then have "hsat A (\<^bold>v0 \<^bold>N \<triangleright> \<emptyset>)"
      by (metis bga.tsat_os fsingleton_iff hsatI val_eq_nzE)
    then have "tsat A (t \<^bold>B)"
      by (metis model_true.pjtE prf_derives.entails_containsE tot valid_preserves_truth)
    then obtain b where "val A t = Suc \<lbrace>b::bool\<rbrace>"
      by (metis os_negE os_or_trueE trmTypeBool_def tsat_osE val_eq_nzI)
    then show "val (\<lambda>v. Suc i) t = Suc \<lbrace>p i\<rbrace>"
      using A_def p_def by auto
  qed
  then have "trm_rep_pred t p"
    using trm_rep_pred_def by auto
  then show "\<exists>!p. trm_rep_pred t p"
    using bga.trm_rep_pred_unique by auto
qed
*)

(* prove: the (HOL) total function corresponding to a term as described above
   is a general-recursive function satisfying n2gr or recf. 
   We probably need to induct over the structure of t,
   proving along the way that all the possible operational semantic reductions of t
   are computable via some general-recursive function we can construct based on t.
   Handling recursive definitions will be the slightly tricky part here... *)

lemma trm_rep_fun_recf: "trm_rep_fun t f \<Longrightarrow> recf f"
  oops

lemma trm_rep_pred_recp: "trm_rep_pred t p \<Longrightarrow> recp p"
  oops


subsection "Computable quantifiers for constructing the full GA atop BGA"

(* lemmas needed for `comp_ex` locale semantics proofs *)
lemma num_nat: "\<emptyset> \<turnstile> \<^bold>ni \<^bold>N"
proof (induction i)
  case 0
  then show ?case
    using pr_0 entails_derivesI prf_derives.valid.simps(1) by fastforce
next
  case (Suc i)
  assume ih: "\<emptyset> \<turnstile> \<^bold>ni \<^bold>N"
  then obtain P where P_prop: "P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>ni \<^bold>N\<rbrakk>"
    by (meson entails.cases)
  have "((\<emptyset>, \<^bold>ni \<^bold>N) # P) \<D>\<lbrakk>\<emptyset> \<turnstile> \<^bold>n(Suc i) \<^bold>N\<rbrakk>"
    by (simp add: local.pr_suc_eqI trmNat_def)
  then show ?case
    using ir_numTI by blast
qed

(* XXX these theorems are hopefully-only-temporarily broken
   by the elimination of primitive logical disjunction from BGA. 
lemma ex_semantics: "\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> \<^bold>\<not> t \<Longrightarrow> \<emptyset> \<turnstile> \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)"
proof -
  assume "\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> \<^bold>\<not> t"
  then obtain P where P_prop: "P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> \<^bold>\<not> t\<rbrakk>" by (meson entails.cases)
  obtain Q where Q_prop: "Q \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>nj \<^bold>N\<rbrakk>" using num_nat by (meson entails.cases)

  let ?j1 = "(\<emptyset>, (\<^bold>nj \<^bold>N) \<^bold>\<or> (\<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)))"
  let ?j2 = "({|\<^bold>nj \<^bold>N|}, \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t))"
  let ?j3 = "({|\<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)|}, \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t))"

  define R where "R = P @ Q"
  define S where "S = ?j3 # ?j2 # ?j1 # R"
  have "valid R" using R_def P_prop Q_prop
    by (simp add: proves_valid valid_appendI)
  moreover have "R \<D>\<lbrakk>\<emptyset> \<turnstile> (\<^bold>nj \<^bold>N) \<^bold>\<or> (\<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t))\<rbrakk>" oops (*
    using Q_prop R_def bga.pr_disjI1 prf_derives.contains_append2 prf_derives.proves_containsE
    by blast
  moreover have "R \<D>\<lbrakk>{|\<^bold>nj \<^bold>N|} \<turnstile> \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)\<rbrakk>"
  proof -
    have "R \<C>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> \<^bold>\<not> t\<rbrakk>"
      using R_def P_prop by (simp add: proves_contains)
    then show ?thesis using pr_subs[of "{|\<^bold>vx \<^bold>N|}" "\<^bold>\<not> t" "R" "[x \<mapsto> \<^bold>nj]"]
      by (simp add: subm_fset_def)
  qed
  moreover have "R \<D>\<lbrakk>{|\<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)|} \<turnstile> \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)\<rbrakk>"
    using pr_hyp by simp
  ultimately have "valid S"
    by (smt (verit, best) S_def derives_mono valid.simps(2) set_subset_Cons)
  moreover have "S \<D>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)\<rbrakk>"
    using S_def pr_disjE1 by (meson bga.pr_disjE1 list.set_intros(1,2))
  ultimately have "(\<emptyset>, \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)) # S \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)\<rbrakk>"
    by (simp add: prf_derives.provesI)
  then show ?thesis using entails_provesI by auto
qed
*)

lemma all_semantics: "\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> t \<Longrightarrow> \<emptyset> \<turnstile> ([x \<mapsto> \<^bold>nj] \<downharpoonright> t)"
proof -
  assume "\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> t"
  then obtain P where P_prop: "P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> t\<rbrakk>" by (meson entails.cases)
  obtain Q where Q_prop: "Q \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>nj \<^bold>N\<rbrakk>" using num_nat by (meson entails.cases)

  let ?j1 = "(\<emptyset>, (\<^bold>nj \<^bold>N) \<^bold>\<or> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t))"
  let ?j2 = "({|\<^bold>nj \<^bold>N|}, [x\<mapsto>\<^bold>nj] \<downharpoonright> t)"
  let ?j3 = "({|[x\<mapsto>\<^bold>nj] \<downharpoonright> t|}, [x\<mapsto>\<^bold>nj] \<downharpoonright> t)"

  define R where "R = P @ Q"
  define S where "S = ?j3 # ?j2 # ?j1 # R"
  have "valid R" using R_def P_prop Q_prop
    by (simp add: proves_valid valid_appendI)
  moreover have "R \<D>\<lbrakk>\<emptyset> \<turnstile> (\<^bold>nj \<^bold>N) \<^bold>\<or> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)\<rbrakk>"
    using Q_prop R_def bga.pr_disjI1 prf_derives.contains_append2 prf_derives.proves_containsE
    by blast
  moreover have "R \<D>\<lbrakk>{|\<^bold>nj \<^bold>N|} \<turnstile> [x\<mapsto>\<^bold>nj] \<downharpoonright> t\<rbrakk>"
  proof -
    have "R \<C>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> \<emptyset> \<turnstile> t\<rbrakk>"
      using R_def P_prop by (simp add: proves_contains)
    then show ?thesis using pr_subs[of "{|\<^bold>vx \<^bold>N|}" "t" "R" "[x \<mapsto> \<^bold>nj]"]
      by (simp add: subm_fset_def)
  qed
  moreover have "R \<D>\<lbrakk>{|[x\<mapsto>\<^bold>nj] \<downharpoonright> t|} \<turnstile> [x\<mapsto>\<^bold>nj] \<downharpoonright> t\<rbrakk>"
    using pr_hyp by simp
  ultimately have "valid S"
    by (smt (verit, best) S_def derives_mono valid.simps(2) set_subset_Cons)
  moreover have "S \<D>\<lbrakk>\<emptyset> \<turnstile> ([x\<mapsto>\<^bold>nj] \<downharpoonright> t)\<rbrakk>"
    using S_def pr_disjE1
    by (meson bga.pr_disjE1 list.set_intros(1,2))
  ultimately have "(\<emptyset>, [x\<mapsto>\<^bold>nj] \<downharpoonright> t) # S \<P>\<lbrakk>\<emptyset> \<turnstile> [x\<mapsto>\<^bold>nj] \<downharpoonright> t\<rbrakk>"
    by (simp add: prf_derives.provesI)
  then show ?thesis using entails_provesI by auto
qed
*)


subsection "Reduction to PRA"

(* TODO: prove that any GA proof reduces to a PRA proof about primitive-recursive step functions
   with free step-count variables that are explicit free variables in PRA but hidden in GA.
   See https://github.com/dedis/ga-work/issues/19 *)


subsection "Subsumption of PRA"

(* TODO: 
    - map any particular finite set of PR functions to a list of equivalent GA definitions
    - generate a GA termination proof for any GA definition representing a PR function
    - translate any PRA proof using function set F into a GA proof using corresponding definitions
  see https://github.com/dedis/ga-work/issues/18
*)


subsection "Turing completeness of GA"

(* TODO:
    - use the reasoning above and the PRness of the metacircular evaluator (Metacircular.thy)
      to show that any GA system whose definitions include that of the metacircular evaluator
      can express and evaluate *all* primitive-recursive functions
    - similarly show that any PRA proof using any function set translates into a GA proof
      in any GA system that includes at least the definitions for the metacircular evaluator
    - use GA's unbounded search capability (strictly-positive existential quantifier)
      to show that GA can evaluate any general-recursive (Turing-complete) function
      expressed as a primitive-recursive step function.
*)

(* interpretation trm_pr2_eq *)

(* interpretation trm_gr2_eq *)


subsection "Conversion of BGA terms to semantic equivalents having only natural-number type"

(* broken by BGA simplifications, need to be repaired...

(* Natify a term by transforming it into an equivalent term that only yields natural numbers:
   terms that would yield booleans instead yield 1 for true and 0 for false. *)
fun natify :: "trm \<Rightarrow> trm" where
    "natify (\<^bold>vi) = \<^bold>vi"
  | "natify (trmOpr op nb T) = (
      case T of
        [a]       \<Rightarrow> (if op = oprNeg \<and> nb = 0 then (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>S\<^bold>0 \<^bold>: \<^bold>0)
                      else if op = oprP \<and> nb = 0 then (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>0 \<^bold>: \<^bold>P (natify a))
                      else (trmOpr op nb (map natify T)))
      | [a, b]    \<Rightarrow> (if op = oprEq \<and> nb = 0 then (natify a \<^bold>= natify b \<^bold>? \<^bold>S\<^bold>0 \<^bold>: \<^bold>0)
                      else if op = oprOr \<and> nb = 0 then (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S\<^bold>0 \<^bold>: \<^bold>0)
                      else trmOpr op nb (map natify T))
      | [c, a, b] \<Rightarrow> (if op = oprIf \<and> nb = 0 then (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b)
                      else trmOpr op nb (map natify T))
      | _ \<Rightarrow> trmOpr op nb (map natify T)
    )"

(* correctness of the 'natify' definition *)
lemma natify_0: "natify (\<^bold>0) = \<^bold>0"
  by (simp add: trm0_def)

lemma natify_var: "natify (\<^bold>vi) = \<^bold>vi"
  by simp

lemma natify_suc: "natify (\<^bold>S a) = \<^bold>S (natify a)"
  by (simp add: trmSuc_def encode_eq)

lemma natify_pred: "natify (\<^bold>P a) = (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>0 \<^bold>: \<^bold>P (natify a))"
  by (simp add: trmPred_def)

lemma natify_eq: "natify (a \<^bold>= b) = (natify a \<^bold>= natify b \<^bold>? \<^bold>S\<^bold>0 \<^bold>: \<^bold>0)"
  by (simp add: trmEq_def)

lemma natify_neg: "natify (\<^bold>\<not> a) = (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>S\<^bold>0 \<^bold>: \<^bold>0)"
  by (simp add: trmNeg_def)

lemma natify_or: "natify (a \<^bold>\<or> b) = (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0)"
  by (simp add: trmOr_def encode_eq)

lemma natify_if: "natify (c \<^bold>? a \<^bold>: b) = (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b)"
  by (simp add: trmIf_def)

lemma natify_app: "natify (trmApp d T) = (trmApp d (map natify T))"
proof -
  consider "length T = 0" | "length T = 1" | "length T = 2" | "length T = 3" | "length T \<ge> 4"
    by linarith
  then show ?thesis
  proof cases
    assume "length T = 0"
    then show ?thesis by (simp add: trmApp_def)
  next
    assume "length T = 1"
    then obtain a where "T = [a]"
      by (metis One_nat_def length_0_conv length_Suc_conv)
    then show ?thesis by (simp add: trmApp_def encode_eq)
  next
    assume "length T = 2"
    then obtain a b where "T = [a, b]"
      by (metis (no_types, lifting) One_nat_def Suc_1 length_0_conv length_Suc_conv)
    then show ?thesis by (simp add: trmApp_def)
  next
    assume "length T = 3"
    then obtain c a b where "T = [c, a, b]"
      by (metis (no_types, lifting) ext length_0_conv length_Suc_conv numeral_3_eq_3)
    then show ?thesis by (simp add: trmApp_def encode_eq)
  next
    assume len_T: "length T \<ge> 4"
    then obtain a Ta where Ta_prop: "T = a # Ta"
      by (metis list.size(3) min_list.cases not_numeral_le_zero)
    then have len_Ta: "length Ta \<ge> 3"
      using len_T by simp
    then obtain b Tb where Tb_prop: "Ta = b # Tb"
      by (metis list.size(3) min_list.cases not_numeral_le_zero)
    then have "length Tb \<ge> 2" using len_Ta by simp
    then obtain c d l where "Tb = c # d # l"
      by (metis length_Cons less_2_cases_iff linorder_not_less list.size(3) min_list.cases)
    then have "T = a # b # c # d # l" by (simp add: Ta_prop Tb_prop)
    then show ?thesis by (simp add: trmApp_def)
  qed
qed

lemma os_eq0: "os A sp t n \<Longrightarrow> os A (Suc (Suc sp)) (t \<^bold>\<noteq> \<^bold>0) \<lbrace>n \<noteq> 0\<rbrace>"
proof -
  assume t_sucn: "os A sp t n"
  then have "os A sp \<^bold>0 0"
    by (metis old.nat.exhaust os.intros(2) os_step0)
  then have "os A (Suc sp) (t \<^bold>= \<^bold>0) \<lbrace>n = 0\<rbrace>"
    using os.intros(6) t_sucn by fastforce
  then show "os A (Suc (Suc sp)) (t \<^bold>\<noteq> \<^bold>0) \<lbrace>n \<noteq> 0\<rbrace>"
    using trmNe_def os.intros(7) by fastforce
qed

(* prove natify preserves semantic equivalence: os A s t r \<longleftrightarrow> os A s (natify t) r *)
(* The opposite direction does not hold:
  e.g., os A sp (natify (\<^bold>n1 \<^bold>\<or> \<^bold>n2)) \<lbrace>True\<rbrace> does not imply os A sp (\<^bold>n1 \<^bold>\<or> \<^bold>n2) \<lbrace>True\<rbrace> *)
lemma "\<exists>sp. os A sp t r \<Longrightarrow> \<exists>sp. os A sp (natify t) r"
proof -
  have "\<And>sp. os A sp t r \<Longrightarrow> (\<exists>sp. os A sp (natify t) r)"
  proof -
    fix s
    show "os A s t r \<Longrightarrow> (\<exists>sp. os A sp (natify t) r)"
    proof (induction s arbitrary: A t r, auto)
      fix s A t r
      assume ih: "\<And> A t r. os A s t r \<Longrightarrow> \<exists>sp. os A sp (natify t) r"
      show "os A (Suc s) t r \<Longrightarrow> \<exists>sp. os A sp (natify t) r"
      proof (cases rule: os.cases, auto)
        (* zero *)
        assume "os A (Suc s) \<^bold>0 0"
        then show "\<exists>sp. os A sp (natify \<^bold>0) 0"
          using natify_0 by auto
      next
        (* successor *)
        fix a ra
        assume "os A s a ra"
        then obtain sp where "os A sp (natify a) ra"
          using ih by blast
        then have "os A (Suc sp) (\<^bold>S (natify a)) (Suc ra)"
          by (simp add: os.intros(3))
        then show "\<exists>sp. os A sp (natify (\<^bold>S a)) (Suc ra)"
          using natify_suc by auto
      next
        (* predecessor *)
        fix a
        assume "os A s a (Suc r)"
        then obtain sp where sp_prop: "os A sp (natify a) (Suc r)"
          using ih by blast
        have "os A (Suc sp) (natify a \<^bold>= \<^bold>0) \<lbrace>False\<rbrace>"
        proof -
          have "os A sp \<^bold>0 0"
            using os.intros(2) sp_prop
            by (meson not_less_eq_eq os_mono os_step0)
          then show ?thesis using sp_prop os.intros(6) by fastforce
        qed
        moreover have "os A (Suc sp) (\<^bold>P (natify a)) r"
          by (simp add: sp_prop os.intros(4))
        ultimately have "os A (Suc (Suc sp)) (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>0 \<^bold>: \<^bold>P (natify a)) r"
          by (simp add: os.intros(9))
        then show "\<exists>sp. os A sp (natify (\<^bold>P a)) r"
          using natify_pred by auto
      next
        (* clamping predecessor *)
        fix a
        assume "os A s a 0"
        then obtain sp where sp_prop: "os A sp (natify a) 0"
          using ih by blast
        then have os_0: "os A sp \<^bold>0 0"
          using os.intros(2)
          by (meson not_less_eq_eq os_mono os_step0)
        moreover then have "os A (Suc sp) (natify a \<^bold>= \<^bold>0) \<lbrace>True\<rbrace>"
          using sp_prop os.intros(6) by fastforce
        ultimately have "os A (Suc (Suc sp)) (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>0 \<^bold>: \<^bold>P (natify a)) 0"
          by (simp add: os.intros(2, 8))
        then show "\<exists>sp. os A sp (natify (\<^bold>P a)) 0"
          using natify_pred by auto
      next
        (* equality *)
        fix a na b nb
        assume "os A s a na" and "os A s b nb"
        then obtain sp where sp_prop: "os A sp (natify a) na \<and> os A sp (natify b) nb"
          using ih by (metis nat_le_linear os_mono)
        then have os_eq: "os A (Suc sp) (natify a \<^bold>= natify b) \<lbrace>na = nb\<rbrace>"
          by (simp add: os.intros(6))
        then have "os A (Suc (Suc sp)) (natify a \<^bold>= natify b \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<lbrace>na = nb\<rbrace>"
        proof -
          have "os A (Suc sp) (\<^bold>S \<^bold>0) 1"
            using os.intros(2, 3) sp_prop
            by (metis One_nat_def os_step0 trm_nat_cons.trm_num.cases)
          moreover have "os A (Suc sp) \<^bold>0 0"
            using os.intros(2) by simp
          ultimately show ?thesis
            using os.intros(8, 9) os_eq encode_bool_false encode_bool_true
            by (metis (full_types))
        qed
        then show "\<exists>sp. os A sp (natify (a \<^bold>= b)) \<lbrace>na = nb\<rbrace>"
          using natify_eq by auto
      next
        (* negation *)
        fix a
        fix ra :: bool
        assume "os A s a \<lbrace>ra\<rbrace>"
        then obtain sp where sp_prop: "os A sp (natify a) \<lbrace>ra\<rbrace>"
          using ih by blast
        then have "os A (Suc (Suc sp)) (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<lbrace>\<not> ra\<rbrace>"
        proof (cases ra)
          case True
          have "os A sp \<^bold>0 0"
            using os.intros(2) sp_prop
            by (metis os_step0 old.nat.exhaust)
          then have "os A (Suc sp) (natify a \<^bold>= \<^bold>0) \<lbrace>False\<rbrace>"
            using True sp_prop os.intros(6) by (smt (verit, best) encode_bool_ne0)
          then show ?thesis
            by (simp add: True encode_bool_false os.intros(2, 9))
        next
          case False
          have "os A sp \<^bold>0 0"
            using os.intros(2) sp_prop
            by (metis os_step0 old.nat.exhaust)
          moreover then have "os A (Suc sp) (natify a \<^bold>= \<^bold>0) \<lbrace>True\<rbrace>"
            using False sp_prop os.intros(6) by (smt (verit, best) encode_bool_ne0)
          ultimately show ?thesis
            by (simp add: False encode_bool_true os.intros(3, 8))
        qed
        then show "\<exists>sp. os A sp (natify (\<^bold>\<not> a)) \<lbrace>\<not> ra\<rbrace>"
          using natify_neg by auto
      next
(*
        (* disjunction: left-hand true case *)
        fix a b
        assume "os A s a \<lbrace>True\<rbrace>"
        then obtain sp where "os A sp (natify a) \<lbrace>True\<rbrace>"
          using ih by blast
        then have "os A (Suc (Suc sp)) (natify a \<^bold>\<noteq> \<^bold>0) \<lbrace>True\<rbrace>"
          using os_eq0 encode_bool_true by fastforce
        then have "os A (Suc (Suc (Suc sp))) (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0) \<lbrace>True\<rbrace>"
          by (simp add: os.intros(8))
        then have "os A (Suc (Suc (Suc (Suc sp)))) (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<lbrace>True\<rbrace>"
          by (simp add: encode_bool_true os.intros(2, 3, 11))
        then show "\<exists>sp. os A sp (natify (a \<^bold>\<or> b)) \<lbrace>True\<rbrace>"
          using natify_or by auto
      next
        (* disjunction: right-hand true case *)
        fix b a
        assume "os A s b \<lbrace>True\<rbrace>"
        then obtain sp where "os A sp (natify b) \<lbrace>True\<rbrace>"
          using ih by blast
        then have "os A (Suc (Suc sp)) (natify b \<^bold>\<noteq> \<^bold>0) \<lbrace>True\<rbrace>"
          using os_eq0 encode_bool_true by fastforce
        then have "os A (Suc (Suc (Suc sp))) (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0) \<lbrace>True\<rbrace>"
          by (simp add: os.intros(9))
        then have "os A (Suc (Suc (Suc (Suc sp)))) (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<lbrace>True\<rbrace>"
          by (simp add: encode_bool_true os.intros(2, 3, 11))
        then show "\<exists>sp. os A sp (natify (a \<^bold>\<or> b)) \<lbrace>True\<rbrace>"
          using natify_or by auto
      next
        (* disjunction: false case *)
        fix a b
        assume "os A s a \<lbrace>False\<rbrace>" and "os A s b \<lbrace>False\<rbrace>"
        then obtain sp where "os A sp (natify a) \<lbrace>False\<rbrace> \<and> os A sp (natify b) \<lbrace>False\<rbrace>"
          using ih os_mono by (meson nat_le_linear)
        then have "os A (Suc (Suc sp)) (natify a \<^bold>\<noteq> \<^bold>0) \<lbrace>False\<rbrace> \<and>
                   os A (Suc (Suc sp)) (natify b \<^bold>\<noteq> \<^bold>0) \<lbrace>False\<rbrace>"
          using os_eq0 encode_bool_false encode_bool_true by fastforce
        then have "os A (Suc (Suc (Suc sp))) (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0) \<lbrace>False\<rbrace>"
          by (simp add: os.intros(10))
        then have "os A (Suc (Suc (Suc (Suc sp)))) (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<lbrace>False\<rbrace>"
          by (simp add: encode_bool_false os.intros(2, 12))
        then show "\<exists>sp. os A sp (natify (a \<^bold>\<or> b)) \<lbrace>False\<rbrace>"
          using natify_or by auto
*)
      next
        (* if: true case *)
        fix c a b
        assume "os A s c \<lbrace>True\<rbrace>" and "os A s a r"
        then obtain sp where "os A sp (natify c) \<lbrace>True\<rbrace> \<and> os A sp (natify a) r"
          using ih os_mono by (meson nat_le_linear)
        moreover then have "os A (Suc (Suc sp)) (natify c \<^bold>\<noteq> \<^bold>0) \<lbrace>True\<rbrace>"
          using os_eq0 encode_bool_true by fastforce
        ultimately have "os A (Suc (Suc (Suc sp))) (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b) r"
          by (simp add: os_mono_Suc os.intros(8))
        then show "\<exists>sp. os A sp (natify (c \<^bold>? a \<^bold>: b)) r"
          using natify_if by auto
      next
        (* if: false case *)
        fix c b a
        assume "os A s c \<lbrace>False\<rbrace>" and "os A s b r"
        then obtain sp where "os A sp (natify c) \<lbrace>False\<rbrace> \<and> os A sp (natify b) r"
          using ih os_mono by (meson nat_le_linear)
        moreover then have "os A (Suc (Suc sp)) (natify c \<^bold>\<noteq> \<^bold>0) \<lbrace>False\<rbrace>"
          using os_eq0 encode_bool_false by fastforce
        ultimately have "os A (Suc (Suc (Suc sp))) (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b) r"
          by (simp add: os_mono_Suc os.intros(9))
        then show "\<exists>sp. os A sp (natify (c \<^bold>? a \<^bold>: b)) r"
          using natify_if by auto
      next
        (* recursive function application *)
        fix d T A'
        assume os_T: "\<forall>i < length T. \<exists>r. A' i = Suc r \<and> os A s (T ! i) r"
          and valid: "app_valid d T"
          and os_dfns: "os A' s (dfns ! d) r"
        then have "\<forall>i < length T. \<exists>sp. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r"
          using ih by auto
        moreover have "\<forall>i < length T. \<exists>sp. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r \<Longrightarrow>
              \<exists>sp. \<forall>i < length T. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r"
        proof (induction "length T" arbitrary: T, simp)
          fix x :: nat
          fix T :: "trm list"
          assume ih: "(\<And>T. x = length T \<Longrightarrow>
                 \<forall>i < length T. \<exists>sp r. A' i = Suc r \<and> os A sp (natify (T ! i)) r \<Longrightarrow>
                 \<exists>sp. \<forall>i < length T. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r)"
            and suc_x: "Suc x = length T"
            and os_T: "\<forall>i < length T. \<exists>sp. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r"
          have "\<exists>sp. \<forall>i < x. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r"
            using suc_x ih[of "butlast T"] os_T
            by (metis diff_Suc_1 length_butlast less_Suc_eq nth_butlast)
          moreover have "\<exists>sp. \<exists>r. A' x = Suc r \<and> os A sp (natify (T ! x)) r"
            using os_T suc_x by simp
          ultimately show "\<exists>sp. \<forall>i < length T. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r"
            using suc_x by (metis less_Suc_eq nat_le_linear os_mono)
        qed
        ultimately have "\<exists>sp. \<forall>i < length T. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r"
          by simp
        then obtain sp where sp_prop: "(\<forall>i < length T. \<exists>r. A' i = Suc r \<and> os A sp (natify (T ! i)) r) \<and>
                              os A' sp (dfns ! d) r"
          using os_dfns os_mono by (meson linorder_le_cases)
        then have "\<forall>i < length (map natify T). \<exists>r. A' i = Suc r \<and> os A sp ((map natify T) ! i) r"
          by simp
        moreover have "app_valid d (map natify T)"
          using valid by (simp add: app_valid_def)
        ultimately have "os A (Suc sp) (trmApp d (map natify T)) r"
          using sp_prop os.intros(10) by auto
        then show "\<exists>sp. os A sp (natify (trmApp d T)) r"
          using natify_app by auto
      qed
    qed
  qed
  then show "\<exists>sp. os A sp t r \<Longrightarrow> \<exists>sp. os A sp (natify t) r"
    by auto
qed


subsection "Semantic completeness of BGA"

(* We want to prove that whenever a BGA term t "is true",
   meaning reduces to the value 1 under an arbitrary assignment (e.g., the null assignment),
   a BGA proof can be constructed proving that t is true.
   But along the way we will need an induction hypothesis strong enough to prove the right things
   not just about boolean-typed terms but about natural-number-typed terms.
   A further technical complication is that the operational semantics is essentially typeless,
   using only natural numbers for everything including terms conventionally of boolean type.
   The operational semantics is thus happy to reduce incorrectly-typed terms, like '1 = true'.
   We work around this issue by proving that for any term t that ever reduces to a value n,
   there is a BGA proof that the natified term t' corresponding to t equals the numeral for n.
   Natifying the term t effectively tosses the original term's implicit type information.
   Prove by induction over os reduction step count:

theorem "os A s t r \<Longrightarrow> \<exists>t' P. natify t t' \<and> P \<P>\<lbrakk>\<emptyset> \<turnstile> t' \<^bold>= \<^bold>nr\<rbrakk>"
*)

lemma nat_sub: "[0\<mapsto>t]\<downharpoonright>(\<^bold>nr) = \<^bold>nr"
proof (induction r)
  case 0
  then show ?case
    by (metis trm_num_0 trm0_def subm_opr0)
next
  case (Suc r)
  then show ?case
    by (simp add: Arithmetic.trm_nat_cons.trm_num_suc trmSuc_def)
qed

lemma pr_one_ex: "(\<And>P \<Gamma>. P \<C>\<lbrakk>\<Gamma> \<turnstile> p\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>) \<Longrightarrow>
    \<exists>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> p\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  by (meson provesI proves_containsE proves_validE)

lemma pr_two_ex: "(\<And>P \<Gamma>. P \<C>\<lbrakk>\<Gamma> \<turnstile> p1\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> p2\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>) \<Longrightarrow>
    \<exists>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> p1\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> p2\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  by (meson entails.simps entails_contains2E provesI)

lemma zero_nat: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>0 \<^bold>= \<^bold>0\<rbrakk>"
  by (metis entails.cases trm_num_0 num_nat)

lemma one_nat: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S \<^bold>0 \<^bold>= \<^bold>S \<^bold>0\<rbrakk>"
  by (metis entails.cases trm_num_0 trm_num_suc num_nat)

lemma suc_not_0: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> c \<^bold>= \<^bold>S (\<^bold>nr)\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk>"
proof -
  assume c_suc: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> c \<^bold>= \<^bold>S (\<^bold>nr)\<rbrakk>"
  have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S (\<^bold>nr) \<^bold>\<noteq> \<^bold>0\<rbrakk>"
    using pr_suc_ne0 num_nat
    by (metis entails_containsE provesI trm_num_suc)
  then obtain P where P_prop: "valid P \<and> P \<C>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S (\<^bold>nr) \<^bold>= c\<rbrakk> \<and> P \<C>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S (\<^bold>nr) \<^bold>\<noteq> \<^bold>0\<rbrakk>"
    using c_suc
    by (metis pr_eq_sym entails_contains2E entails_derivesI prf_derives.entails_provesI)
  then have "valid P \<and> P \<C>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S (\<^bold>nr) \<^bold>= c\<rbrakk> \<and> P \<C>\<lbrakk>\<emptyset> \<turnstile> [0\<mapsto>\<^bold>S (\<^bold>nr)]\<downharpoonright>(\<^bold>v0 \<^bold>\<noteq> \<^bold>0)\<rbrakk>"
    by (simp add: trm0_def)
  then show ?thesis
    using c_suc entails.simps ir_eq_suc_ne0 by auto
qed

lemma true_not_0: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> c \<^bold>= \<^bold>n\<lbrace>True\<rbrace>\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk>"
proof -
  assume cn_true: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> c \<^bold>= \<^bold>n\<lbrace>True\<rbrace>\<rbrakk>"
  have "\<^bold>n\<lbrace>True\<rbrace> = \<^bold>S (\<^bold>n0)"
    by (simp add: encode_bool_true)
  then show ?thesis using suc_not_0 cn_true by metis
qed

lemma "os A sp t r \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify t) \<^bold>= \<^bold>nr\<rbrakk>"
proof (induction sp arbitrary: A t r, simp)
  fix sp A t r
  assume ih: "\<And>A t r. os A sp t r \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify t) \<^bold>= \<^bold>nr\<rbrakk>"
  show "os A (Suc sp) t r \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify t) \<^bold>= \<^bold>nr\<rbrakk>"
  proof (cases rule: os.cases, auto)
    (* variable case -- we likely need an additional condition such as that t doesn't have any free variables *)
    fix i
    show "os A (Suc sp) (\<^bold>vi) r \<Longrightarrow> A i = Suc r \<Longrightarrow> t = \<^bold>vi \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>vi \<^bold>= \<^bold>nr\<rbrakk>"
      sorry
  next
    (* zero *)
    show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify \<^bold>0 \<^bold>= \<^bold>0\<rbrakk>"
      by (simp add: natify_0 zero_nat)
  next
    (* successor *)
    fix a ra
    assume os_a: "os A sp a ra"
    obtain P where "P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>nra\<rbrakk>"
      using os_a ih by blast
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S (natify a) \<^bold>= \<^bold>S (\<^bold>nra)\<rbrakk>"
      using pr_suc_eqI proves_contains
      by (meson provesI prf_derives.proves_valid)
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (\<^bold>S a) \<^bold>= \<^bold>S (\<^bold>nra)\<rbrakk>"
      by (simp add: natify_suc)
  next
    (* predecessor case *)
    fix a
    assume os_a: "os A sp a (Suc r)"
    obtain P where "P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>n(Suc r)\<rbrakk>"
      using os_a ih by blast
    then have a_suc: "P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>S (\<^bold>nr)\<rbrakk>"
      by simp
    then obtain P' where P'_prop: "P' \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S (\<^bold>nr) \<^bold>= natify a\<rbrakk>"
      using pr_eq_sym
      by (meson provesI proves_contains proves_valid)
    moreover obtain Q where Q'_prop: "Q \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>P (\<^bold>S (\<^bold>nr)) \<^bold>= \<^bold>nr\<rbrakk>"
      using pr_pred_eq num_nat
      by (meson entails_containsE provesI)
    ultimately have p'q: "P' @ Q \<C>\<lbrakk>\<emptyset> \<turnstile> \<^bold>S (\<^bold>nr) \<^bold>= natify a\<rbrakk> \<and> P' @ Q \<C>\<lbrakk>\<emptyset> \<turnstile> \<^bold>P (\<^bold>S (\<^bold>nr)) \<^bold>= \<^bold>nr\<rbrakk>"
      by (simp add: proves_contains)
    have p_nr: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>P (natify a) \<^bold>= \<^bold>nr\<rbrakk>"
    proof -
      have "[0\<mapsto>\<^bold>S (\<^bold>nr)]\<downharpoonright>(\<^bold>P (\<^bold>v0) \<^bold>= \<^bold>nr) = \<^bold>P (\<^bold>S (\<^bold>nr)) \<^bold>= \<^bold>nr"
        by (simp add: trmPred_def nat_sub)
      moreover have "[0\<mapsto>natify a]\<downharpoonright>(\<^bold>P (\<^bold>v0) \<^bold>= \<^bold>nr) = \<^bold>P (natify a) \<^bold>= \<^bold>nr"
        by (simp add: trmPred_def nat_sub)
      ultimately have "P' @ Q \<D>\<lbrakk>\<emptyset> \<turnstile> \<^bold>P (natify a) \<^bold>= \<^bold>nr\<rbrakk>"
        using p'q pr_eq_subs[of "\<emptyset>"" \<^bold>S (\<^bold>nr)" "natify a" "P' @ Q" "0" "\<^bold>P (\<^bold>v0) \<^bold>= \<^bold>nr"]
        by simp
      then show ?thesis
        by (meson P'_prop Q'_prop provesI prf_derives.proves_valid valid_appendI)
    qed
    have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> (natify a \<^bold>= \<^bold>0)\<rbrakk>"
      using suc_not_0 a_suc trmNe_def by auto
    moreover have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>P (natify a) \<^bold>= \<^bold>P (natify a)\<rbrakk>"
    proof -
      have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>nr \<^bold>= \<^bold>P (natify a)\<rbrakk>"
        using pr_eq_sym pr_one_ex p_nr by blast
      then show ?thesis
        using p_nr pr_eq_trans pr_two_ex by blast
    qed
    ultimately have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>0 \<^bold>: \<^bold>P (natify a)) \<^bold>= \<^bold>P (natify a)\<rbrakk>"
      using pr_if_eqI2 pr_two_ex by blast
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>0 \<^bold>: \<^bold>P (natify a)) \<^bold>= \<^bold>nr\<rbrakk>"
      using p_nr pr_eq_trans pr_two_ex by blast
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (\<^bold>P a) \<^bold>= \<^bold>nr\<rbrakk>"
      by (simp add: natify_pred)
  next
    (* clamping predecessor *)
    fix a
    assume "os A sp a 0"
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>0\<rbrakk>"
      using ih by fastforce
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>0 \<^bold>: \<^bold>P (natify a)) \<^bold>= \<^bold>0\<rbrakk>"
      using zero_nat pr_if_eqI1 pr_two_ex by blast
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (\<^bold>P a) \<^bold>= \<^bold>0\<rbrakk>"
      by (simp add: natify_pred)
  next
    (* equality *)
    fix a na b nb
    assume "os A sp a na"
      and "os A sp b nb"
    then have ab_proofs: "(\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>nna\<rbrakk>) \<and> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify b \<^bold>= \<^bold>nnb\<rbrakk>)"
      using ih by simp
    have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= natify b \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>n\<lbrace>na = nb\<rbrace>\<rbrakk>"
    proof (cases "na = nb")
      case True
      have "(\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>nna\<rbrakk>) \<and> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>nnb \<^bold>= natify b\<rbrakk>)"
        using ab_proofs pr_eq_sym pr_one_ex by blast
      then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= natify b\<rbrakk>"
        using True pr_eq_trans pr_two_ex by blast
      then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= natify b \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>S \<^bold>0\<rbrakk>"
        using pr_if_eqI1 one_nat pr_two_ex by blast
      then show ?thesis by (simp add: True encode_bool_true)
    next
      (* we might need an additional inference rule for symmetry of \<^bold>\<noteq> *)
      case False
      then show ?thesis
        sorry
    qed
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (a \<^bold>= b) \<^bold>= \<^bold>n\<lbrace>na = nb\<rbrace>\<rbrakk>"
      by (simp add: natify_eq)
  next
    (* negation *)
    fix a
    fix ra :: bool
    assume "os A sp a \<lbrace>ra\<rbrace>"
    then have a_pr: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>n\<lbrace>ra\<rbrace>\<rbrakk>"
      using ih by simp
    have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>n\<lbrace>\<not> ra\<rbrace>\<rbrakk>"
    proof (cases ra)
      case True
      then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> (natify a \<^bold>= \<^bold>0)\<rbrakk>"
        using true_not_0 a_pr trmNe_def by simp
      then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>0\<rbrakk>"
        using pr_if_eqI2 zero_nat pr_two_ex by blast
      then show ?thesis
        by (simp add: True encode_bool_false)
    next
      case False
      then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>0\<rbrakk>"
        using a_pr encode_bool_false by simp
      then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>= \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>S \<^bold>0\<rbrakk>"
        using pr_if_eqI1 one_nat pr_two_ex by blast
      then show ?thesis
        by (simp add: False encode_bool_true)
    qed
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (\<^bold>\<not>a) \<^bold>= \<^bold>n\<lbrace>\<not> ra\<rbrace>\<rbrakk>"
      by (simp add: natify_neg)
  next
(*
    (* disjunction: left-hand true case *)
    fix a b
    assume "os A sp a \<lbrace>True\<rbrace>"
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>n\<lbrace>True\<rbrace>\<rbrakk>"
      using ih by simp
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>\<noteq> \<^bold>0\<rbrakk>"
      by (simp add: true_not_0)
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0\<rbrakk>"
      using bga.pr_disjI1 pr_one_ex by blast
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>S \<^bold>0\<rbrakk>"
      using one_nat pr_if_eqI1 pr_two_ex by blast
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (a \<^bold>\<or> b) \<^bold>= \<^bold>n\<lbrace>True\<rbrace>\<rbrakk>"
      by (simp add: natify_or encode_bool_true)
  next
    (* disjunction: right-hand true case *)
    fix b a
    assume "os A sp b \<lbrace>True\<rbrace>"
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify b \<^bold>= \<^bold>n\<lbrace>True\<rbrace>\<rbrakk>"
      using ih by simp
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify b \<^bold>\<noteq> \<^bold>0\<rbrakk>"
      by (simp add: true_not_0)
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0\<rbrakk>"
      using pr_disjI2 pr_one_ex by (metis trmOr_def)
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>S \<^bold>0\<rbrakk>"
      using one_nat pr_if_eqI1 pr_two_ex by blast
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (a \<^bold>\<or> b) \<^bold>= \<^bold>n\<lbrace>True\<rbrace>\<rbrakk>"
      by (simp add: natify_or encode_bool_true)
  next
    (* disjunction: false case *)
    fix a b
    assume "os A sp a \<lbrace>False\<rbrace>"
      and "os A sp b \<lbrace>False\<rbrace>"
    then have "(\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>n\<lbrace>False\<rbrace>\<rbrakk>) \<and> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify b \<^bold>= \<^bold>n\<lbrace>False\<rbrace>\<rbrakk>)"
      using ih by simp
    then have "(\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>0\<rbrakk>) \<and> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify b \<^bold>= \<^bold>0\<rbrakk>)"
      by (simp add: encode_bool_false)
    then have "(\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> (natify a \<^bold>\<noteq> \<^bold>0)\<rbrakk>) \<and> (\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> (natify b \<^bold>\<noteq> \<^bold>0)\<rbrakk>)"
      by (metis bga.pr_dnegI list.set_intros(1) prf_derives.proves_valid provesE provesI
          trmNe_def)
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0)\<rbrakk>"
      using bga.pr_disjI3 pr_two_ex by blast
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify a \<^bold>\<noteq> \<^bold>0 \<^bold>\<or> natify b \<^bold>\<noteq> \<^bold>0 \<^bold>? \<^bold>S \<^bold>0 \<^bold>: \<^bold>0) \<^bold>= \<^bold>0\<rbrakk>"
      using zero_nat pr_if_eqI2 pr_two_ex by blast
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (a \<^bold>\<or> b) \<^bold>= \<^bold>n\<lbrace>False\<rbrace>\<rbrakk>"
      by (simp add: natify_or encode_bool_false)
*)
  next
    (* if: true case *)
    fix c a b
    assume os_c: "os A sp c \<lbrace>True\<rbrace>"
      and os_a: "os A sp a r"
    have c_not_0: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify c \<^bold>\<noteq> \<^bold>0\<rbrakk>"
      using os_c true_not_0 by (simp add: ih)
    have a_nr: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= \<^bold>nr\<rbrakk>"
      using os_a ih by simp
    have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify a \<^bold>= natify a\<rbrakk>"
    proof -
      have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>nr \<^bold>= natify a\<rbrakk>"
        using a_nr pr_eq_sym pr_one_ex by blast
      then show ?thesis
        using a_nr pr_eq_trans pr_two_ex by blast
    qed
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b) \<^bold>= natify a\<rbrakk>"
      using c_not_0 pr_if_eqI1 pr_two_ex by blast
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b) \<^bold>= \<^bold>nr\<rbrakk>"
      using a_nr pr_eq_trans pr_two_ex by blast
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (c \<^bold>? a \<^bold>: b) \<^bold>= \<^bold>nr\<rbrakk>"
      by (simp add: natify_if)
  next
    (* if: false case *)
    fix c b a
    assume os_c: "os A sp c \<lbrace>False\<rbrace>"
      and os_b: "os A sp b r"
    have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify c \<^bold>= \<^bold>0\<rbrakk>"
      using os_c encode_bool_false ih by fastforce
    then have c_0: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>\<not> (natify c \<^bold>\<noteq> \<^bold>0)\<rbrakk>"
      by (metis bga.pr_dnegI provesI proves_containsE proves_valid trmNe_def)
    have b_nr: "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify b \<^bold>= \<^bold>nr\<rbrakk>"
      using os_b ih by simp
    have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify b \<^bold>= natify b\<rbrakk>"
    proof -
      have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> \<^bold>nr \<^bold>= natify b\<rbrakk>"
        using b_nr pr_eq_sym pr_one_ex by blast
      then show ?thesis
        using b_nr pr_eq_trans pr_two_ex by blast
    qed
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b) \<^bold>= natify b\<rbrakk>"
      using c_0 pr_if_eqI2 pr_two_ex by blast
    then have "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> (natify c \<^bold>\<noteq> \<^bold>0 \<^bold>? natify a \<^bold>: natify b) \<^bold>= \<^bold>nr\<rbrakk>"
      using b_nr pr_eq_trans pr_two_ex by blast
    then show "\<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (c \<^bold>? a \<^bold>: b) \<^bold>= \<^bold>nr\<rbrakk>"
      by (simp add: natify_if)
  next
    (* recursive function application *)
    (* I believe we need an additional inference rule for this *)
    fix d T A'
    show "os A (Suc sp) (trmApp d T) r \<Longrightarrow>
      app_valid d T \<Longrightarrow>
      os A' sp (dfns ! d) r \<Longrightarrow>
      \<forall>i<length T. \<exists>r. A' i = Suc r \<and> os A sp (T ! i) r \<Longrightarrow> t = trmApp d T \<Longrightarrow>
      \<exists>P. P \<P>\<lbrakk>\<emptyset> \<turnstile> natify (trmApp d T) \<^bold>= \<^bold>nr\<rbrakk>"
      sorry
  qed
qed
*)

end


subsection "Primitive recursiveness of BGA's operational semantic step function"

(* this locale should be temporary; the new symbol and assumption
   should get replaced by an ordinary definition and primitive recursiveness proof *)
locale bga_os_or = bga +
  fixes ossf :: "n2f"   (* operational semantic step function *)
  assumes "os (fasn_asn A) s t r \<longleftrightarrow> sfr ossf \<lbrace>(A,t)\<rbrace> s r"
begin
end


subsection "Bot (\<bottom>): an always-nonterminating computation"

(* a definition expressing an always-nonterminating function,
   which basically just expresses the Truthteller "paradox" *)
locale trm_dfn_bot = trm_dfn
begin
definition dffBot :: dff where
  "dffBot \<equiv> \<^bold>D\<^sup>0B. B"
end

locale trm_dex_bot = trm_dfn_dfns + trm_dfn_bot +
  assumes dex_Bot: "dex Bot"
begin
definition Bot :: trm ("\<^bold>\<bottom>") where "\<^bold>\<bottom> \<equiv> trmDff0 dffBot"
end

(*
locale ga_bot = ga + trm_dex_bot
begin

(* \<^bold>\<bottom> never reduces to anything but \<bottom>; that's the whole point 
lemma "val A \<^bold>\<bottom> = 0"
proof -
qed
*)

end
*)


subsection "Reflection"

(* trying to be more generic here but not sure the following is really needed/useful... *)

(* a term representation of a finite set *)
locale trm_fset =
  fixes trm_fset :: "trm fset \<Rightarrow> trm"

(* a term representation of a proof, typically a numeral representation of its Gödel code *)
locale trm_proof =
  fixes trm_proof :: "prf_proof \<Rightarrow> trm"

(* a target-logic term expressing the provability of a judgment,
   most typically and interestingly in its own formal system (reflection) *)
locale trm_proves =
  fixes trm_proves :: "trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" (*("_ \<^bold>\<P>\<^bold>\<lbrakk>_ \<^bold>\<turnstile> _\<^bold>\<rbrakk>" [150,150,150] 150)*)

(*
locale prf_reflective = prf_derives + trm_proof + trm_proves + trm_fset + 
  assumes prf_refl: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<longleftrightarrow> (\<exists>P'. P' \<P>\<lbrakk>\<emptyset> \<turnstile> trm_proof P \<^bold>\<P>\<^bold>\<lbrakk>trm_fset H \<^bold>\<turnstile> c\<^bold>\<rbrakk>\<rbrakk>)"
begin
end
*)

subsection "Primitive-recursive reflection"

(* Here we combine the two of most powerful formal systems that
   (a) their syntax and proof-checking rules as expressible as primitive-recursive functions, and
   (b) have the power to express and prove termination (if needed) and the relevant equalities
       for all primitive-recursive functions. *)

locale prf_refl_primrec = prf_derives_primrec + trm_pr2 (* XXX prf_pr2? *) + trm_proves + 
  assumes prf_refl: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<longleftrightarrow> (\<exists>P'. P' \<P>\<lbrakk>\<emptyset> \<turnstile> trm_proves (\<^bold>n\<lbrace>P\<rbrace>) (\<^bold>n\<lbrace>H\<rbrace>) (\<^bold>n\<lbrace>c\<rbrace>)\<rbrakk>)"
begin

abbreviation trm_proves_coded :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> trm"  ("_ \<^bold>\<P>\<^bold>\<lbrakk>_ \<^bold>\<turnstile> _\<^bold>\<rbrakk>" [150,150,150] 150) where
  "P \<^bold>\<P>\<^bold>\<lbrakk>H \<^bold>\<turnstile> c\<^bold>\<rbrakk> \<equiv> trm_proves (\<^bold>n\<lbrace>P\<rbrace>) (\<^bold>n\<lbrace>H\<rbrace>) (\<^bold>n\<lbrace>c\<rbrace>)"

end

subsection "Reflective excluded middle (REM)"

(* XXX move to Reflection.thy? or RGA.thy? *)

(* claim: given any term a, it is reflectively provable either that a denotes true,
   or that hypothetically supposing a to be true leads to a contradiction *)
(* XXX fix mixing of entails and derives *)
locale prf_rem = prf_refl_primrec + trm_or + trm_ex + trm_bool_false +
  assumes pr_rem: "P \<D>\<lbrakk>\<emptyset> \<turnstile> trmEx (trm_proves (\<^bold>v0) (\<^bold>n\<lbrace>\<emptyset>::trm fset\<rbrace>) (\<^bold>n\<lbrace>\<upharpoonleft>a::trm\<rbrace>) \<^bold>\<or>
                                     trm_proves (\<^bold>v0) (\<^bold>n\<lbrace>\<upharpoonleft>a \<triangleright> \<emptyset>\<rbrace>) (\<^bold>\<F>))\<rbrakk>"


end