section "The quantifier-free logic of Base Grounded Arithmetic (BGA)"

theory BGA_Proof
  imports BGA_Term GA_RecDef
begin


section "Closed formulations of BGA proof rules"

context bga
begin

definition tm_dfn_sub2p :: "dfn \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> tm \<Rightarrow> bool" where
  "tm_dfn_sub2p d x y t \<equiv> dfn_sub2p d (tm_to_trm x) (tm_to_trm y) (tm_to_trm t)"

(* unconditional provability defined in terms of the closed BGA syntax types *)
inductive pui :: "nat \<Rightarrow> fm \<Rightarrow> bool" where
    pui_0I:      "pui (Suc l) (fmNat tm0)"
  | pui_eq_sym:  "pui (Suc l) (fmEq b a)" if "pui l (fmEq a b)"
  | pui_eq_subs: "pui (Suc l) ([i\<Zpinj>b]p)" if "pui l (fmEq a b)" and "pui l ([i\<Zpinj>a]p)"
  | pui_ne_sym:  "pui (Suc l) (fmNe b a)" if "pui l (fmNe a b)"
  | pui_suc_ne0: "pui (Suc l) (fmNe (tmSuc a) tm0)" if "pui l (fmNat a)"
  | pui_suc_eqI: "pui (Suc l) (fmEq (tmSuc a) (tmSuc b))" if "pui l (fmEq a b)"
  | pui_suc_neI: "pui (Suc l) (fmNe (tmSuc a) (tmSuc b))" if "pui l (fmNe a b)"
  | pui_predI:   "pui (Suc l) (fmEq (tmPred a) b)" if "pui l (fmEq a (tmSuc b))"
  | pui_ifzI1:   "pui (Suc l) (fmEq (tmIfz c a b) a)" if "pui l (fmEq c tm0)" and "pui l (fmNat a)"
  | pui_ifzI2:   "pui (Suc l) (fmEq (tmIfz c a b) b)" if "pui l (fmNe c tm0)" and "pui l (fmNat b)"
  | pui_app2I:   "pui (Suc l) (fmEq (tmApp2 d a b) c)" if "tm_dfn_sub2p d a b t" and
                                                          "pui l (fmNat a)" and "pui l (fmNat b)" and
                                                          "pui l (fmEq t c)"

(* provability in a given number of steps assuming all hypotheses are provable unconditionally *)
(* XXX not sure yet if this intermediate step is useful or worth developing *)
inductive pci :: "nat \<Rightarrow> fm fset \<Rightarrow> fm \<Rightarrow> bool" where
(*  pci_hyp:     "pci (Suc l) (c \<triangleright> H) c"
  | pci_wk1:     "pci (Suc l) (a \<triangleright> H) c" if "pci l H c" *)
    pci_0I:      "pci (Suc l) H (fmNat tm0)"
  | pci_eq_sym:  "pci (Suc l) H (fmEq b a)" if "pci l H (fmEq a b)"
  | pci_eq_subs: "pci (Suc l) H ([i\<Zpinj>b]p)" if "pci l H (fmEq a b)" and "pci l H ([i\<Zpinj>a]p)"
  | pci_ne_sym:  "pci (Suc l) H (fmNe b a)" if "pci l H (fmNe a b)"
  | pci_suc_ne0: "pci (Suc l) H (fmNe (tmSuc a) tm0)" if "pci l H (fmNat a)"
  | pci_suc_eqI: "pci (Suc l) H (fmEq (tmSuc a) (tmSuc b))" if "pci l H (fmEq a b)"
  | pci_suc_neI: "pci (Suc l) H (fmNe (tmSuc a) (tmSuc b))" if "pci l H (fmNe a b)"
  | pci_predI:   "pci (Suc l) H (fmEq (tmPred a) b)" if "pci l H (fmEq a (tmSuc b))"
  | pci_ifzI1:   "pci (Suc l) H (fmEq (tmIfz c a b) a)"
    if "pci l H (fmEq c tm0)" and "pci l H (fmNat a)"
  | pci_ifzI2:   "pci (Suc l) H (fmEq (tmIfz c a b) b)"
    if "pci l H (fmNe c tm0)" and "pci l H (fmNat b)"
  | pci_app2I:   "pci (Suc l) H (fmEq (tmApp2 d a b) c)"
    if "tm_dfn_sub2p d a b t" and "pci l H (fmNat a)" and "pci l H (fmNat b)" and "pci l H (fmEq t c)"

(* define a closed proof derivation rule set for BGA in terms of the generic syntax *)
inductive derives :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<D>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    pr_sub1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> istm s \<Longrightarrow> P \<D>\<lbrakk>[v\<Zpinj>s]\<Gamma> \<turnstile> [v\<Zpinj>s]c\<rbrakk>"
  (* XXX could we avoid sub1 as primitive by deriving it via semantic completeness? *)
(*| pr_hyp: "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> a\<rbrakk>"                          not sure yet which of these BGA needs 
  | pr_wk1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"
  | pr_negE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_dnegI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk>"
  | pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>" *)
(*| pr_ifI1:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>v\<^sub>0 \<mapsto> a] \<downharpoonright> p\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>v\<^sub>0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk>"
  | pr_ifI2:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>v\<^sub>0 \<mapsto> b] \<downharpoonright> p\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>v\<^sub>0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk>"
  | pr_ifE:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>v\<^sub>0 \<mapsto> c\<^bold>? a \<^bold>: b] \<downharpoonright> p\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<or> \<^bold>\<not>c\<rbrakk>
                      \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> [\<^bold>v\<^sub>0 \<mapsto> a] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> [\<^bold>v\<^sub>0 \<mapsto> b] \<downharpoonright> p \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>
                      \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk>"*)
  | pr_ifz_eqI1:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> istm b \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a\<rbrakk>"
  | pr_ifz_eqI2:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk> \<Longrightarrow> istm a \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b\<rbrakk>"
(*| pr_ifz_eqE:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk>
                      \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>
                      \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk>" *)
  | pr_eq_sym:      "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
(*| pr_eq_trans:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>" derived from... *)
  | pr_eq_subs:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> isfm p \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]p\<rbrakk>"
(*| pr_eq_subs0:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [0\<Zpinj>a]p\<rbrakk> \<Longrightarrow> isfm p \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [0\<Zpinj>b]p\<rbrakk>" ? *)
  | pr_ne_sym:      "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>\<noteq> a\<rbrakk>"
  | pr_0:           "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>0 \<^bold>N\<rbrakk>"
  | pr_suc_ne0:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>"
  | pr_suc_eqI:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>" (* need for ir_sucTI *)
  | pr_suc_eqE:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  | pr_suc_neI:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>"
  | pr_suc_neE:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
  | pr_pred_suc_eq: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P (\<^bold>S a) \<^bold>= a\<rbrakk>"
(*| pr_pred_TI:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk>"
  | pr_pred_TE:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>"
  | pr_nat_ind:     "hyp_not_free i \<Gamma> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>\<^bold>0]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma> \<turnstile> [i\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c\<rbrakk>
                                      \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>a]\<downharpoonright>c\<rbrakk>" *)
    (* XXX we can simplify induction and avoid its need for a hyp_not_free precondition
       by constraining the induction variable to be \<^bold>v0 and lifting all instances of \<Gamma> *)
  | pr_app2I:       "dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow> isfm c \<Longrightarrow>
                     P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>"

end


section "Unconditional provability in terms of the BGA syntax datatypes"

context bga
begin

(* nothing gets proven in zero inferences *)
lemma pui_0 [simp]: "pui 0 t \<longleftrightarrow> False"
  using pui.simps by blast

(* monotonicity *)
lemma pui_mono_suc: "pui l t \<Longrightarrow> pui (Suc l) t"
  by (induction rule: pui.induct, auto intro: pui.intros)

lemma pui_mono_d: "pui l t \<Longrightarrow> pui (l+d) t"
  by (induction d, auto simp: pui_mono_suc)

lemma pui_mono: "pui k t \<Longrightarrow> k \<le> l \<Longrightarrow> pui l t"
  using nat_le_iff_add pui_mono_d by force


subsection "Some basic unconditional provability lemmas"

(* symmetric version of substitution of equals for equals *)
lemma pui_eq_subsym:
  assumes eq: "pui l (fmEq a b)" and b: "pui l ([i\<Zpinj>b]p)"
  shows "pui (Suc (Suc l)) ([i\<Zpinj>a]p)"
proof -
  have b': "pui (Suc l) ([i\<Zpinj>b]p)" by (simp add: b pui_mono_suc)
  have "pui (Suc l) (fmEq b a)" by (simp add: eq pui_eq_sym)
  then show "pui (Suc (Suc l)) ([i\<Zpinj>a]p)" using b' bga.pui_eq_subs by auto
qed

(* transitivity of equality comes from substitution of equals for equals *)
lemma pui_eq_trans:
  assumes ab: "pui l (fmEq a b)" and bc: "pui l (fmEq b c)"
  shows "pui (Suc l) (fmEq a c)"
proof -
  obtain i where f: "fresh i a" using fresh_tm_iff fresh_trm_ex by blast
  have "pui l ([i\<Zpinj>b] fmEq a (tmVar i))" by (simp add: ab f sub1_tmVar_eq sub1_tm_fresh_eq)
  then have "pui (Suc l) ([i\<Zpinj>c] fmEq a (tmVar i))" using bc bga.pui_eq_subs by blast
  then show ?thesis by (simp add: f sub1_tmVar_eq sub1_tm_fresh_eq)
qed

(* substitution of equals for equals within an inequality *)
lemma pui_ne_trans:
  assumes ab: "pui l (fmNe a b)" and bc: "pui l (fmEq b c)"
  shows "pui (Suc l) (fmNe a c)"
proof -
  obtain i where f: "fresh i a" using fresh_tm_iff fresh_trm_ex by blast
  have "pui l ([i\<Zpinj>b] fmNe a (tmVar i))" by (simp add: ab f sub1_tmVar_eq sub1_tm_fresh_eq)
  then have "pui (Suc l) ([i\<Zpinj>c] fmNe a (tmVar i))" using bc bga.pui_eq_subs by blast
  then show ?thesis by (simp add: f sub1_tmVar_eq sub1_tm_fresh_eq)
qed

(* if a is equal to anything, then a is a natural number:
   we use symmetry to get a=b and b=a then transitivity to get a=a *)
lemma pui_eq_nat: "pui l (fmEq a b) \<Longrightarrow> pui (Suc (Suc l)) (fmNat a)"
  by (metis fmNat_def le_add2 pui_eq_sym pui_eq_trans plus_1_eq_Suc pui_mono)

(* if a is equal to the successor of anything, then a is not equal to zero *)
lemma pui_eq_suc_ne0: "pui l (fmEq a (tmSuc b)) \<Longrightarrow> \<exists>l. pui l (fmNe a tm0)"
  by (metis (mono_tags, opaque_lifting) bga.pui_ne_trans bga.pui_suc_ne0 fmNat_def pui_eq_sym pui_ne_sym
      pui_predI pui_eq_nat)


(* free variables are never unconditionally provable equal to anything *)
lemma pui_fmEq_var: "pui l (fmEq x y) \<Longrightarrow> \<not>(x = tmVar i \<or> y = tmVar i)"
  oops (* the proof works except for the problematic predI rule;
          might be reparable by strengthening the induction hypothesis
          to exxclude x = tmSuc (tmVar i) and similarly for y.
proof (induction l arbitrary: x y i, simp)
  fix l x y i
  assume ih: "\<And>a b i. pui l (fmEq a b) \<Longrightarrow> \<not> (a = tmVar i \<or> b = tmVar i)"
  show "pui (Suc l) (fmEq x y) \<Longrightarrow> \<not> (x = tmVar i \<or> y = tmVar i)"
  proof (cases rule: pui.cases, auto)
    show "fmEq (tmVar i) y = fmNat tm0 \<Longrightarrow> False"
      by (simp add: fmNat_def)
  next
    show "fmEq x (tmVar i) = fmNat tm0 \<Longrightarrow> False"
      using fmNat_def by auto
  next
    show "pui l (fmEq y (tmVar i)) \<Longrightarrow> False"
      using ih by blast
  next
    show "pui l (fmEq (tmVar i) x) \<Longrightarrow> False"
      by (meson ih)
  next
    fix b
    show "pui l (fmEq (tmVar i) b) \<Longrightarrow> False"
      using ih by blast
  next
    fix b
    show "pui l (fmEq b (tmVar i)) \<Longrightarrow> False"
      using ih by auto
  next
    show "pui l (fmNat (tmVar i)) \<Longrightarrow> False"
      using fmNat_def ih by auto
  next
    fix c b
    show "pui l (fmNat (tmVar i)) \<Longrightarrow> False"
      using fmNat_def ih by auto
  next
    (* pui_predI: the problematic case *)
    fix a
    show "pui (Suc l) (fmEq (tmPred a) (tmVar i)) \<Longrightarrow>
         pui l (fmEq a (tmSuc (tmVar i))) \<Longrightarrow> x = tmPred a \<Longrightarrow> y = tmVar i \<Longrightarrow> False"
  next
    (* pui_pred_sucE *)
    fix c a
    show "pui l (fmNat (tmVar i)) \<Longrightarrow> False"
      using fmNat_def ih by auto
  next
    fix d a b t
    show "pui l (fmEq t (tmVar i)) \<Longrightarrow> False"
      using ih by blast
  qed
qed

lemma pui_fmEq_var1 [simp]: "pui l (fmEq (tmVar i) y) \<longleftrightarrow> False" using pui_fmEq_var by blast
lemma pui_fmEq_var2 [simp]: "pui l (fmEq x (tmVar i)) \<longleftrightarrow> False" using pui_fmEq_var by blast
*)



(* various attempts at predecessor elimination rules
lemma pui_predE: "pui l f \<Longrightarrow> f = fmEq (tmPred a) b \<Longrightarrow>
                 (\<And>lp. l = Suc lp \<Longrightarrow> pui lp (fmEq a (tmSuc b)) \<Longrightarrow> P) \<Longrightarrow> P"
proof (induction arbitrary: a b rule: pui.induct, auto)
  fix l b c aa
  show "pui l (fmEq (tmPred aa) b) \<Longrightarrow>
       ((\<And>lp. l = Suc lp \<Longrightarrow> pui lp (fmEq aa (tmSuc b)) \<Longrightarrow> P) \<Longrightarrow> P) \<Longrightarrow>
       pui l (fmEq b c) \<Longrightarrow>
       (\<And>a. b = tmPred a \<Longrightarrow> (\<And>lp. l = Suc lp \<Longrightarrow> pui lp (fmEq a (tmSuc c)) \<Longrightarrow> P) \<Longrightarrow> P) \<Longrightarrow>
       (pui l (fmEq aa (tmSuc c)) \<Longrightarrow> P) \<Longrightarrow> P" sledgehamme
qed

lemma pui_predE: "pui l (fmEq (tmPred a) b) \<Longrightarrow>
                 (\<And>lp. l = Suc lp \<Longrightarrow> pui lp (fmEq a (tmSuc b)) \<Longrightarrow> P) \<Longrightarrow> P"
proof (induction l arbitrary: a b, auto)
  fix l a b
  show "(\<And>a b. pui l (fmEq (tmPred a) b) \<Longrightarrow>
               (\<And>lp. l = Suc lp \<Longrightarrow> pui lp (fmEq a (tmSuc b)) \<Longrightarrow> P) \<Longrightarrow> P) \<Longrightarrow>
       pui (Suc l) (fmEq (tmPred a) b) \<Longrightarrow> (pui l (fmEq a (tmSuc b)) \<Longrightarrow> P) \<Longrightarrow> P"
qed

lemma pui_predE: "pui l (fmEq (tmPred a) b) \<Longrightarrow>
                 (\<And>lp. l = Suc lp \<Longrightarrow> pui lp (fmEq a (tmSuc b)) \<Longrightarrow> P) \<Longrightarrow> P"
proof (cases rule: pui.cases, auto)
qed

lemma pui_predE: "pui l (fmEq (tmPred a) b) \<Longrightarrow>
                 (\<And>lp. l = Suc lp \<Longrightarrow> pui lp (fmEq a (tmSuc b)) \<Longrightarrow> P) \<Longrightarrow> P"
proof -
  assume "pui l (fmEq (tmPred a) b)"
  then obtain lp where l: "l = Suc lp" by (metis pui_0 trm_nat_cons.trm_num.cases)
  have "pui (Suc lp) (fmEq (tmPred a) b) \<Longrightarrow> pui lp (fmEq a (tmSuc b))"
  proof (cases rule: pui.cases, auto)
    fix ba
    show "pui (Suc lp) (fmEq (tmPred a) b) \<Longrightarrow>
          pui lp (fmEq (tmPred a) ba) \<Longrightarrow> pui lp (fmEq ba b) \<Longrightarrow> pui lp (fmEq a (tmSuc b))"
  qed
qed
*)


(* if tmSuc a is equal to a numeral, then a is already equal to the predecessor numeral *)
lemma pui_eq_num: "pui l t \<Longrightarrow> t = fmEq (tmSuc a) (tmNum i)
                    \<Longrightarrow> \<exists>ip. i = Suc ip \<and> pui l (fmEq a (tmNum ip))"
proof (induction arbitrary: a i rule: pui.induct, auto)
  fix l a i
  show "fmNat tm0 = fmEq (tmSuc a) (tmNum i) \<Longrightarrow> \<exists>ip. i = Suc ip \<and> pui (Suc l) (fmEq a (tmNum ip))"
    by (simp add: fmNat_def)
next
  fix l aa i
  show "pui l (fmEq (tmNum i) (tmSuc aa)) \<Longrightarrow>
       (\<And>a ia.
           tmNum i = tmSuc a \<and> tmSuc aa = tmNum ia \<Longrightarrow>
           \<exists>ip. ia = Suc ip \<and> pui l (fmEq a (tmNum ip))) \<Longrightarrow>
       \<exists>ip. i = Suc ip \<and> pui (Suc l) (fmEq aa (tmNum ip))"
    oops



(* if a is provably a natural number, then it is equal to some concrete numeral 
lemma "pui l f \<Longrightarrow> f = fmNat a \<Longrightarrow> \<exists>l i. pui l (fmEq a (tmNum i))"
proof (induction arbitrary: a rule: pui.induct, auto)
  fix l a b c aa
  assume ihab: "\<And>aa. fmEq a b = fmNat aa \<Longrightarrow> \<exists>l i. pui l (fmEq aa (tmNum i))" and
         ihbc: "\<And>a. fmEq b c = fmNat a \<Longrightarrow> \<exists>l i. pui l (fmEq a (tmNum i))" and
         "fmEq a c = fmNat aa"
  then have "c = a" by (simp add: fmNat_def)
  show "pui l (fmEq a b) \<Longrightarrow>
       (\<And>aa. fmEq a b = fmNat aa \<Longrightarrow> \<exists>l i. pui l (fmEq aa (tmNum i))) \<Longrightarrow>
       pui l (fmEq b c) \<Longrightarrow>
       (\<And>a. fmEq b c = fmNat a \<Longrightarrow> \<exists>l i. pui l (fmEq a (tmNum i))) \<Longrightarrow>
       fmEq a c = fmNat aa \<Longrightarrow> \<exists>l i. pui l (fmEq aa (tmNum i))"
qed

lemma "pui l (fmNat a) \<Longrightarrow> \<exists>l i. pui l (fmEq a (tmNum i))"
proof (induction l arbitrary: a, simp)
  fix l a
  assume ih: "\<And>a. pui l (fmNat a) \<Longrightarrow> \<exists>l i. pui l (fmEq a (tmNum i))"
  show "pui (Suc l) (fmNat a) \<Longrightarrow> \<exists>l i. pui l (fmEq a (tmNum i))"
  proof (cases rule: pui.cases)
    fix l' a b c
  qed
    show "pui (Suc l) (fmNat a) \<Longrightarrow>
       Suc l = Suc l' \<Longrightarrow>
       fmNat a = fmEq a c \<Longrightarrow>
       pui l' (fmEq a b) \<Longrightarrow> pui l' (fmEq b c) \<Longrightarrow> \<exists>l i. pui l (fmEq a (tmNum i))"
  qed
qed
*)

(* if a is provably a natural number, then it is already equal to some concrete numeral *)
lemma "pui l f \<Longrightarrow> f = fmNat a \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i))"
proof (induction arbitrary: a rule: pui.induct)
  fix l a
  show "fmNat tm0 = fmNat a \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
    by (metis fm.inject(1) tmNum.simps(1) fmNat_def pui_0I)
next
  fix l a b aa
  show "(\<And>aa. fmEq a b = fmNat aa \<Longrightarrow> \<exists>i. pui l (fmEq aa (tmNum i))) \<Longrightarrow>
       fmEq b a = fmNat aa \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq aa (tmNum i))"
    using fmNat_def pui_mono_suc by auto
next
  fix l a b c aa
    oops


lemma "pui l (fmNat a) \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i))"
proof (induction l arbitrary: a, simp)
  fix l a
  assume ih: "\<And>a. pui l (fmNat a) \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i))"
  show "pui (Suc l) (fmNat a) \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
  proof (cases rule: pui.cases)
    show "fmNat a = fmNat tm0 \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
      by (metis fm.inject(1) bga.pui_0I tmNum.simps(1) fmNat_def)
    oops


(* nothing is provably equal to anything without already being equal to a concrete numeral *)
lemma "pui l t \<Longrightarrow> t = fmEq a b \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i))"
proof (induction arbitrary: a b rule: pui.induct, auto)
  fix l a b
  show "fmNat tm0 = fmEq a b \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
    by (metis fm.inject(1) bga.pui_0I tmNum.simps(1) fmNat_def)
next
  fix l a aa i
  show "pui l (fmEq a aa) \<Longrightarrow> pui l (fmEq a (tmNum i)) \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq aa (tmNum i))"
    oops

lemma "pui l (fmEq a b) \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i))"
proof (induction l arbitrary: a b, simp)
  fix l a b
  assume ih: "\<And>a b. pui l (fmEq a b) \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i))"
  show "pui (Suc l) (fmEq a b) \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
  proof (cases rule: pui.cases, auto)
    show "pui (Suc l) (fmNat tm0) \<Longrightarrow> fmEq a b = fmNat tm0 \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
      by (metis fm.inject(1) tmNum.simps(1) fmNat_def)
  next
    assume "pui l (fmEq b a)"
    then obtain i where "pui l (fmEq b (tmNum i))" using ih by auto
    show "pui (Suc l) (fmEq a b) \<Longrightarrow> pui l (fmEq b a) \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
      oops

(* if a and b are provably equal, then either a or b is already equal to a concrete numeral *)
lemma pui_eq_num: "pui l t \<Longrightarrow> t = fmEq a b \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i)) \<or> pui l (fmEq b (tmNum i))"
  oops (* this works except for the problem case of the pr_predI rule
proof (induction arbitrary: a b rule: pui.induct)
  fix l a b
  show "fmNat tm0 = fmEq a b \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq a (tmNum i)) \<or> pui (Suc l) (fmEq b (tmNum i))"
    by (metis bga.fm.inject(1) tmNum.simps(1) fmNat_def pui_0I)
next
  fix l a b aa ba
  show "(\<And>aa ba.
           fmEq a b = fmEq aa ba \<Longrightarrow> \<exists>i. pui l (fmEq aa (tmNum i)) \<or> pui l (fmEq ba (tmNum i))) \<Longrightarrow>
       fmEq b a = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    using pui_mono_suc by auto
next
  fix l a b c aa ba
  show "pui l (fmEq a b) \<Longrightarrow>
       (\<And>a ba.
           fmEq b c = fmEq a ba \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i)) \<or> pui l (fmEq ba (tmNum i))) \<Longrightarrow>
       fmEq a c = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    by (metis bga.fm.inject(1) pui_eq_trans pui_mono_suc)
next
  fix l a b aa ba
  show "fmNe b a = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    by simp
next
  fix l a b c aa ba
  show "fmNe a c = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    by blast
next
  fix l a aa b
  show "fmNe (tmSuc a) tm0 = fmEq aa b \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq b (tmNum i))"
    by blast
next
  fix l a b aa ba
  show "(\<And>aa ba.
           fmEq a b = fmEq aa ba \<Longrightarrow> \<exists>i. pui l (fmEq aa (tmNum i)) \<or> pui l (fmEq ba (tmNum i))) \<Longrightarrow>
       fmEq (tmSuc a) (tmSuc b) = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    by (metis bga.fm.inject(1) bga.pui_suc_eqI tmNum.simps(2))
next
  fix l a b aa ba
  show "fmNe (tmSuc a) (tmSuc b) = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    by simp
next
  (* pui_pred_sucE: predecessor of successor *)
  fix l a aa b
  show "(\<And>aa b.
           fmNat a = fmEq aa b \<Longrightarrow> \<exists>i. pui l (fmEq aa (tmNum i)) \<or> pui l (fmEq b (tmNum i))) \<Longrightarrow>
       fmEq (tmPred (tmSuc a)) a = fmEq aa b \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq b (tmNum i))"
    using bga.pui_mono_suc fmNat_def by auto
next
(*
  (* pui_predI: predecessor equality - the problem case *)
  fix l a b aa ba
  show "pui l (fmEq a b) \<Longrightarrow>
       (\<And>aa ba.
           fmEq a b = fmEq aa ba \<Longrightarrow> \<exists>i. pui l (fmEq aa (tmNum i)) \<or> pui l (fmEq ba (tmNum i))) \<Longrightarrow>
       fmEq (tmPred a) (tmPred b) = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
*)
next
  fix l c a b aa ba
  show "(\<And>aa b.
           fmNat a = fmEq aa b \<Longrightarrow> \<exists>i. pui l (fmEq aa (tmNum i)) \<or> pui l (fmEq b (tmNum i))) \<Longrightarrow>
       fmEq (tmIfz c a b) a = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    using fmNat_def pui_mono_suc by auto
next
  fix l c b a aa ba
  show "(\<And>a ba.
           fmNat b = fmEq a ba \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i)) \<or> pui l (fmEq ba (tmNum i))) \<Longrightarrow>
       fmEq (tmIfz c a b) b = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    using fmNat_def pui_mono_suc by auto
next
  fix d a b t l c aa ba
  show "tm_dfn_sub2p d a b t \<Longrightarrow>
       pui l (fmNat a) \<Longrightarrow>
       pui l (fmNat b) \<Longrightarrow>
       (\<And>a b. fmEq t c = fmEq a b \<Longrightarrow> \<exists>i. pui l (fmEq a (tmNum i)) \<or> pui l (fmEq b (tmNum i))) \<Longrightarrow>
       fmEq (tmApp2 d a b) c = fmEq aa ba \<Longrightarrow>
       \<exists>i. pui (Suc l) (fmEq aa (tmNum i)) \<or> pui (Suc l) (fmEq ba (tmNum i))"
    by (metis bga.fm.inject(1) pui_app2I pui_mono_suc)
qed


(* by the next step, the first argument is equal to a numeral *)
lemma pui_eq_suc_num1: assumes eq: "pui l (fmEq a b)" shows "\<exists>i. pui (Suc l) (fmEq a (tmNum i))"
proof -
  obtain i where "pui l (fmEq a (tmNum i)) \<or> pui l (fmEq b (tmNum i))"
    using eq pui_eq_num by blast
  then show ?thesis
  proof (elim disjE)
    show "pui l (fmEq a (tmNum i)) \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
      using bga.pui_mono_suc by blast
  next
    show "pui l (fmEq b (tmNum i)) \<Longrightarrow> \<exists>i. pui (Suc l) (fmEq a (tmNum i))"
      using eq pui_eq_trans by blast
  qed
qed

(* by one more step, the second argument is also equal to a numeral *)
lemma pui_eq_suc_num2: "pui l (fmEq a b) \<Longrightarrow> \<exists>i. pui (Suc (Suc l)) (fmEq b (tmNum i))"
  using pui_eq_sym pui_eq_suc_num1 by blast
*)


(* now get substitution of equals for equals working? *)
lemma assumes eq: "pui l (fmEq a b)" and c: "pui l ([i\<Zpinj>a]c)" shows "\<exists>l. pui l ([i\<Zpinj>b]c)"
proof -
  oops

lemma "pui l (fmEq s (tmNum n)) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>s]t) ([i\<Zpinj>tmNum n]t))"
proof (induction l arbitrary: i s n t, simp)
  fix l i s n t
  show "(\<And>i s n t. pui l (fmEq s (tmNum n)) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>s]t) ([i\<Zpinj>tmNum n]t))) \<Longrightarrow>
       pui (Suc l) (fmEq s (tmNum n)) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>s]t) ([i\<Zpinj>tmNum n]t))"
    oops

lemma "pui l (fmEq a (tmNum n)) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>a]c) ([i\<Zpinj>tmNum n]c))"
proof (induction c arbitrary: a n)
  fix x a n
  assume eq: "pui l (fmEq a (tmNum n))"
  show "\<exists>l. pui l (fmEq ([i\<Zpinj>a]tmVar x) ([i\<Zpinj>tmNum n]tmVar x))"
  proof (cases "i = x")
    show "i = x \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>a]tmVar x) ([i\<Zpinj>tmNum n]tmVar x))"
      using eq sub1_tmVar_eq by auto
  next
    assume i: "i \<noteq> x"
    then have "[i\<Zpinj>a]tmVar x = tmVar x" by (simp add: sub1_tmVar_ne)
    show "\<exists>l. pui l (fmEq ([i\<Zpinj>a]tmVar x) ([i\<Zpinj>tmNum n]tmVar x))"
      oops


lemma "pui l f \<Longrightarrow> f = fmEq a (tmNum n) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>a]c) ([i\<Zpinj>tmNum n]c))"
proof (induction arbitrary: a i n c rule: pui.induct)
  fix l a i n c
  show "fmNat tm0 = fmEq a (tmNum n) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>a]c) ([i\<Zpinj>tmNum n]c))"
    oops


lemma assumes eq: "pui l (fmEq a b)" and c: "pui l ([i\<Zpinj>a]c)" shows "\<exists>l. pui l ([i\<Zpinj>b]c)"
proof (induction c)
  oops


(* attempts at proving an equivalent of the problematic pr_predI rule

lemma "pui l (fmEq a b) \<Longrightarrow> pui l (fmEq ([i\<Zpinj>(a::tm)]t) c) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>b]t) c)"
proof (induction t arbitrary: a b c)
  fix x a b c
  show "pui l (fmEq a b) \<Longrightarrow> pui l (fmEq ([i\<Zpinj>a]tmVar x) c) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>b]tmVar x) c)"
    by (metis pui_eq_sym pui_eq_trans pui_mono_suc sub1_tmVar_eq sub1_tmVar_ne)
next
  fix a b c
  show "pui l (fmEq a b) \<Longrightarrow> pui l (fmEq ([i\<Zpinj>a]tm0) c) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>b]tm0) c)"
    by auto
next
  fix t a b c
  assume ih: "\<And>a b c. pui l (fmEq a b) \<Longrightarrow> pui l (fmEq ([i\<Zpinj>a]t) c) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>b]t) c)" and
         eq: "pui l (fmEq a b)" and a: "pui l (fmEq ([i\<Zpinj>a]tmSuc t) c)"
  obtain i li where "pui l (fmEq ([i\<Zpinj>a]tmSuc t) c)"
  obtain l where "pui l (fmEq ([i\<Zpinj>a]t) c)" sledgehamme
  show "(\<And>a b c.
           pui l (fmEq a b) \<Longrightarrow> pui l (fmEq ([i\<Zpinj>a]t) c) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>b]t) c)) \<Longrightarrow>
       pui l (fmEq a b) \<Longrightarrow> pui l (fmEq ([i\<Zpinj>a]tmSuc t) c) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>b]tmSuc t) c)"
qed
  assume ih: "\<And>a b c. pui l (fmEq a b) \<Longrightarrow> pui l (fmEq ([i\<Zpinj>a]t) c) \<Longrightarrow> \<exists>l. pui l (fmEq ([i\<Zpinj>b]t) c)" and
         eq: "pui l (fmEq a b)" and a: "pui l (fmEq ([i\<Zpinj>a]tmSuc t) c)"
  have "pui l (fmEq ([i\<Zpinj>a]t) c)"
  obtain l where "pui l (fmEq ([i\<Zpinj>b]t) c)" sledgehamme
qed

lemma "pui l (fmEq a b) \<Longrightarrow> pui l ([i\<Zpinj>a]c) \<Longrightarrow> \<exists>l. pui l ([i\<Zpinj>b]c)"
proof (cases c)
qed


lemma pui_predI: "pui l (fmEq a (tmSuc b)) \<Longrightarrow> \<exists>l. pui l (fmEq (tmPred a) b)"
proof -
  assume "pui l (fmEq a (tmSuc b))"
  then obtain i li where "pui li (fmEq a (tmNum i))" using pui_eq_suc_num1 by blast

lemma pui_predI: "pui l (fmEq a (tmSuc b)) \<Longrightarrow> \<exists>l. pui l (fmEq (tmPred a) b)"
proof -
  assume "pui l (fmEq a (tmSuc b))"
  then obtain i where "pui l (fmEq a (tmNum i)) \<or> pui l (fmEq (tmSuc b) (tmNum i))"
    using pui_eq_num by blast
  then show "\<exists>l. pui l (fmEq (tmPred a) b)"
  proof (elim disjE)
    assume pl: "pui l (fmEq a (tmNum i))"
    then obtain ln where pn: "pui ln (fmNat a)"
      using pui_eq_sym pui_eq_nat by blast
    then have "pui (Suc ln) (fmEq (tmPred (tmSuc a)) a)"
      by (simp add: bga.pui_pred_sucE pn)
  qed

    define l' where "l' \<equiv> max l ln"
    have pl: "pui l' (fmEq a (tmNum i))"
      using bga.pui_mono max.cobounded1 pl l'_def by blast
    have pn: "pui l' (fmNat a)"
      using bga.pui_mono max.cobounded2 pn l'_def by blast
    have "pui (Suc l') (fmEq (tmPred (tmSuc a)) a)"
      by (simp add: bga.pui_pred_sucE pn)

    then have "pui (Suc l) (fmEq (tmSuc a) (tmSuc (tmNum i)))" by (simp add: pui_suc_eqI)
    show "pui l (fmEq a (tmNum i)) \<Longrightarrow> \<exists>l. pui l (fmEq (tmPred a) b)" sledgehamme
  qed
qed

*)


(* every numeral is provably a natural number *)
lemma pui_nat_num: "pui (Suc i) (fmNat (tmNum i))"
proof (induction i)
  show "pui (Suc 0) (fmNat (tmNum 0))" by (simp add: pui_0I)
next
  fix i
  show "pui (Suc i) (fmNat (tmNum i)) \<Longrightarrow> pui (Suc (Suc i)) (fmNat (tmNum (Suc i)))"
    by (simp add: bga.pui_suc_eqI fmNat_def)
qed

(* ... which is the same as the numeral being reflexively equal to itself *)
lemma pui_eq_refl_num: "pui (Suc i) (fmEq (tmNum i) (tmNum i))"
  using fmNat_def pui_nat_num by auto

(* we can prove the inequality of any two unequal numerals *)
lemma pui_ne_num: assumes ne: "i \<noteq> j" shows "\<exists>l. pui l (fmNe (tmNum i) (tmNum j))"
proof -
  have ex: "\<And>i j d. i = j + Suc d \<Longrightarrow> \<exists>l. pui l (fmNe (tmNum i) (tmNum j))"
  proof -
    fix i j d
    show "i = j + Suc d \<Longrightarrow> \<exists>l. pui l (fmNe (tmNum i) (tmNum j))"
    proof (induction j arbitrary: i d)
      fix i d
      assume i: "i = 0 + Suc d"
      then show "\<exists>l. pui l (fmNe (tmNum i) (tmNum 0))"
        using pui_suc_ne0 pui_nat_num by auto
    next
      fix jp i d
      assume ih: "\<And>i d. i = jp + Suc d \<Longrightarrow> \<exists>l. pui l (fmNe (tmNum i) (tmNum jp))" and
             i: "i = Suc jp + Suc d"
      obtain ip where ip: "i = Suc ip" by (simp add: i)
      obtain l where "pui l (fmNe (tmNum ip) (tmNum jp))" using i ih ip by auto
      then have "pui (Suc l) (fmNe (tmSuc (tmNum ip)) (tmSuc (tmNum jp)))"
        by (simp add: pui_suc_neI)
      then show "\<exists>l. pui l (fmNe (tmNum i) (tmNum (Suc jp)))"
        using ip by auto
    qed
  qed
  show "\<exists>l. pui l (fmNe (tmNum i) (tmNum j))"
  proof (cases "i < j")
    case True
    then show ?thesis
      by (metis tmNum.elims ex less_imp_add_positive less_zeroE pui_ne_sym)
  next
    case False
    then have "j < i" using ne by auto
    then obtain l where "pui l (fmNe (tmNum j) (tmNum i))"
      by (metis bga.pui_ne_sym tmNum.elims ex less_imp_add_positive not_less_zero)
    then show ?thesis
      using bga.pui_ne_sym by blast
  qed
qed

end


section "Conditional provability in terms of the BGA syntax datatypes"

context bga
begin

lemma "pui l f \<Longrightarrow> pci l {||} f"
proof (induction rule: pui.induct)
  oops

lemma "pci l H f \<Longrightarrow> \<forall>h |\<in>| H. pui l h \<Longrightarrow> \<exists>l. pui l f"
proof (induction rule: pci.induct)
  oops

end


section "Proof derivation rules for BGA in the generic syntax"

context bga
begin

(* prove that proof derivation is monotonic (judgments may be added to proofs), as required *)
sublocale prf_derives_mono derives
proof (unfold_locales)
  fix P P' H c
  show "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> set P \<subseteq> set P' \<Longrightarrow> P' \<D>\<lbrakk>H \<turnstile> c\<rbrakk>"
    by (cases rule: derives.cases, auto intro: derives.intros)
qed

(* recover lost syntax *)
notation proves ("_ \<P>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50)
notation entails (infix "\<turnstile>" 50)
(*notation prvin ("\<box>_\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) need?*)
notation prvinu ("\<box>_:_" [51,50] 50)

sublocale prf_derives_wfsub1 istm derives
  by (unfold_locales, simp add: pr_sub1)

lemma isfm_derives: assumes P: "\<And>\<Gamma> c. P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> isfm c" shows "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> isfm c"
proof (cases rule: derives.cases, auto)
  fix \<Gamma> ca s v
  show "P \<D>\<lbrakk>[v\<Zpinj>s]\<Gamma> \<turnstile> [v\<Zpinj>s]ca\<rbrakk> \<Longrightarrow>
       c = [v\<Zpinj>s]ca \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> ca\<rbrakk> \<Longrightarrow> istm s \<Longrightarrow> H = [v\<Zpinj>s]\<Gamma> \<Longrightarrow> isfm ([v\<Zpinj>s]ca)"
    by (simp add: assms isfm_sub1)
next
  fix ca a b
  show "P \<C>\<lbrakk>H \<turnstile> ca \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> istm b \<Longrightarrow> isfm ((ca \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a)"
    using assms isfm_eq istm_ifz trmNat_def by auto
next
  fix ca a b
  show "P \<C>\<lbrakk>H \<turnstile> ca \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> b \<^bold>N\<rbrakk> \<Longrightarrow> istm a \<Longrightarrow> isfm ((ca \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b)"
    by (metis assms isfm_eq isfm_ne istm_ifz trmNat_def)
next
  fix a b
  show "P \<C>\<lbrakk>H \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> isfm (b \<^bold>= a)"
    using assms isfm_eq by blast
next
  fix a b i p
  show "P \<C>\<lbrakk>H \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> isfm p \<Longrightarrow> isfm ([i\<Zpinj>b]p)"
    by (metis assms isfm_eq isfm_sub1 trm_to_trm_def)
next
  fix a b
  show "P \<C>\<lbrakk>H \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> isfm (b \<^bold>\<noteq> a)"
    using assms isfm_ne by blast
next
  show "isfm (\<^bold>0 \<^bold>N)"
    using isfm_eq istm_0 trmNat_def by presburger
next
  fix a
  show "P \<C>\<lbrakk>H \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> isfm (\<^bold>S a \<^bold>\<noteq> \<^bold>0)"
    using assms isfm_eq isfm_ne istm_0 istm_suc trm_type_nat_def.trmNat_def by auto
next
  fix a b
  show "P \<C>\<lbrakk>H \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> isfm (\<^bold>S a \<^bold>= \<^bold>S b)"
    using assms isfm_eq istm_suc by blast
next
  fix a b
  show "P \<C>\<lbrakk>H \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> isfm (a \<^bold>= b)"
    using assms isfm_eq istm_suc by blast
next
  fix a b
  show "P \<C>\<lbrakk>H \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> isfm (\<^bold>S a \<^bold>\<noteq> \<^bold>S b)"
    using assms isfm_ne istm_suc by blast
next
  fix a b
  show "P \<C>\<lbrakk>H \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk> \<Longrightarrow> isfm (a \<^bold>\<noteq> b)"
    using assms isfm_ne istm_suc by blast
next
  fix a
  show "P \<C>\<lbrakk>H \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> isfm (\<^bold>P (\<^bold>S a) \<^bold>= a)"
    using assms isfm_eq istm_pred istm_suc trm_type_nat_def.trmNat_def by auto
next
  fix d x y t i ca
  show "dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow> isfm ca \<Longrightarrow> isfm ([i\<Zpinj>d\<^bold>[x, y\<^bold>]]ca)"
    by (metis assms isfm_eq isfm_sub1 istm_app2 trmNat_def trm_to_trm_def)
qed

sublocale pd: prf_derives_wff isfm derives
proof (unfold_locales)
  fix P H c
  show "(\<And>\<Gamma> c. P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> isfm c) \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> isfm c"
    using isfm_derives by blast
qed

(* grounded arithmetic primitive rules *)
sublocale prf_ga_nat_cons derives trm0 trmSuc trmNat trmEq trmNe
  by (unfold_locales, auto intro: derives.intros)

sublocale prf_ga_pred_suc_eq derives trmSuc trmPred trmNat trmEq
  by (unfold_locales, rule pr_pred_suc_eq)

sublocale prf_ga_ifz_eqI istm derives trm0 trmNat trmEq trmNe trmIfz
  by (unfold_locales, auto intro: derives.intros)

sublocale prf_ga_app2I isfm derives dfns trmApp2 trmNat
  by (unfold_locales, rule pr_app2I)

(* natural-number rules derived from definitions *)
sublocale ga_nat_eq_refl entails trmEq trmNat
  by (unfold_locales, unfold trmNat_def)

sublocale ga_eq_refl_nat entails trmEq trmNat
  by (unfold_locales, unfold trmNat_def)

sublocale gd_nat_sucTI entails trmSuc trmNat
  by (unfold_locales, unfold trmNat_def, rule ir_suc_eqI)

(* grounded logic primitive rules *)
sublocale prf_gd_eq_subs isfm derives trmEq
  by (unfold_locales, rule pr_eq_subs)

sublocale prf_gd_eq_sym derives trmEq
  by (unfold_locales, rule pr_eq_sym)

sublocale prf_gd_ne_sym derives trmNe
  by (unfold_locales, rule pr_ne_sym)


lemma "istm (\<^bold>S a) \<Longrightarrow> istm a"
  by (simp add: istm_suc)

(* BGA can represent recursive functions depending on the definitions available *)
sublocale rec_fun_rep_of entails trm0 trmSuc trmEq trmApp2 dfns
  by (unfold_locales)
sublocale ga_receval entails trm0 trmSuc trmPred trmNat trmIfz trmApp2 trmEq trmNe dfns istm isfm
  by (unfold_locales, auto simp: istm_var istm_0 istm_suc istm_pred istm_app2 isfm_eq isfm_ne)

(* define refutation based on entailment independently of and before logical negation *)
inductive refutes :: "trm fset \<Rightarrow> trm \<Rightarrow> bool" where
    "refutes \<Gamma> (a \<^bold>= b)" if "\<Gamma> \<turnstile> a \<^bold>\<noteq> b"
  | "refutes \<Gamma> (a \<^bold>\<noteq> b)" if "\<Gamma> \<turnstile> a \<^bold>= b"

lemma entails_eq_refutes_ne: "entails \<Gamma> (a \<^bold>= b) \<longleftrightarrow> refutes \<Gamma> (a \<^bold>\<noteq> b)"
  using bga.refutes.simps trm_defs(4,5) by auto
lemma refutes_eq_entails_ne: "refutes \<Gamma> (a \<^bold>= b) \<longleftrightarrow> entails \<Gamma> (a \<^bold>\<noteq> b)"
  using bga.refutes.simps trm_defs(4,5) by auto

sublocale refutes_eq entails refutes trmEq trmNe
  by (unfold_locales, auto simp: entails_eq_refutes_ne refutes_eq_entails_ne)

sublocale refutes_wff isfm entails refutes
proof (unfold_locales)
  fix \<Gamma> c
  show "refutes \<Gamma> c \<Longrightarrow> isfm c" using refutes.simps pd.entails_wff by fastforce
qed

lemma entails_complement: "isfm c \<Longrightarrow> entails \<Gamma> (complement c) \<longleftrightarrow> refutes \<Gamma> c"
proof (elim isfmE)
  fix f
  show "c = fm_to_trm f \<Longrightarrow> (\<Gamma> \<turnstile> complement c) = refutes \<Gamma> c"
  proof (cases f)
    fix x y
    show "c = fm_to_trm f \<Longrightarrow> f = fmEq x y \<Longrightarrow> (\<Gamma> \<turnstile> complement c) = refutes \<Gamma> c"
      by (metis bga.fm_to_trm.simps(1,2) bga.refutes_eq_entails_ne bga_syntax.fm_complement.simps(1)
          complement_def fm_of_to_trm isfmI trmEq_def trmNe_def)
  next
    fix x y
    show "c = fm_to_trm f \<Longrightarrow> f = fmNe x y \<Longrightarrow> (\<Gamma> \<turnstile> complement c) = refutes \<Gamma> c"
      by (metis bga.entails_eq_refutes_ne bga.fm_to_trm.simps(1,2) bga_syntax.fm_complement.simps(2)
          complement_def fm_of_to_trm isfmI trm_eq_prim.trmEq_def trm_ne_prim.trmNe_def)
  qed
qed

lemma refutes_complement: "isfm c \<Longrightarrow> refutes \<Gamma> (complement c) \<longleftrightarrow> entails \<Gamma> c"
proof (elim isfmE)
  fix f
  show "c = fm_to_trm f \<Longrightarrow> refutes \<Gamma> (complement c) = (\<Gamma> \<turnstile> c)"
  proof (cases f)
    fix x y
    show "c = fm_to_trm f \<Longrightarrow> f = fmEq x y \<Longrightarrow> refutes \<Gamma> (complement c) = (\<Gamma> \<turnstile> c)"
      by (metis bga_syntax.fm_complement.simps(1,2) complement_def entails_complement fm_of_to_trm
          isfmI)
  next
    fix x y
    show "c = fm_to_trm f \<Longrightarrow> f = fmNe x y \<Longrightarrow> refutes \<Gamma> (complement c) = (\<Gamma> \<turnstile> c)"
      by (metis bga_syntax.fm_complement.simps(1,2) complement_def entails_complement fm_of_to_trm isfmI
          isfmI)
  qed
qed

sublocale refutes_complement isfm entails refutes complement
  by (unfold_locales, auto simp: entails_complement refutes_complement)

(*
sublocale provabool_entails isfm provabool entails
proof (unfold_locales)
  fix \<Gamma> c
  assume wf: "isfm c"
  show "provabool \<Gamma> c True \<longleftrightarrow> entails \<Gamma> c"
  proof (intro iffI)
    show "provabool \<Gamma> c True \<Longrightarrow> \<Gamma> \<turnstile> c" using provabool.simps by force
  next
    assume c: "\<Gamma> \<turnstile> c"
    from wf show "provabool \<Gamma> c True"
    proof (elim isfmE)
      fix f
      assume f: "c = fm_to_trm f"
      show "provabool \<Gamma> c True"
      proof (cases f)
        fix x y
        show "f = fmEq x y \<Longrightarrow> provabool \<Gamma> c True"
          using provabool.intros(1) c f trmEq_def by auto
      next
        fix x y
        show "f = fmNe x y \<Longrightarrow> provabool \<Gamma> c True"
          using provabool.intros(2) c f trmNe_def by auto
      qed
    qed
  qed
qed
*)

(*
(* any provable formula is either an equality or an inequality *)
lemma "P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<exists>a b. c = a \<^bold>= b \<or> c = a \<^bold>\<noteq> b"
proof (elim provesE)
  fix P
  show "P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> valid P \<Longrightarrow> \<exists>a b. c = a \<^bold>= b \<or> c = a \<^bold>\<noteq> b"
  proof (cases rule: derives.cases, auto simp: trmNat_def)
  qed
qed

(* any provable formula is either an equality or an inequality *)
lemma "P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<exists>a b. c = a \<^bold>= b \<or> c = a \<^bold>\<noteq> b"
proof (induction P arbitrary: c, simp)
  fix a P c
  assume ih: "\<And>c. P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<exists>a b. c = a \<^bold>= b \<or> c = a \<^bold>\<noteq> b"
  show "a # P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<exists>a b. c = a \<^bold>= b \<or> c = a \<^bold>\<noteq> b"
  proof (elim provesE)
    fix Pp
    assume cons: "a # P = (\<Gamma>, c) # Pp" and v: "valid Pp" and Pp: "Pp \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
    have P: "P = Pp" using cons by auto
    then have ih': "\<And>c. Pp \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<exists>a b. c = a \<^bold>= b \<or> c = a \<^bold>\<noteq> b" using ih by simp
    have a: "a = (\<Gamma>, c)" using cons by auto
    from Pp show "\<exists>a b. c = a \<^bold>= b \<or> c = a \<^bold>\<noteq> b"
    proof (cases rule: derives.cases, auto simp: trmNat_def)
      fix a b i p
      assume "c = [i\<Zpinj>b]p" and "Pp \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and p: "Pp \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk>" and "Pp \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]p\<rbrakk>"
      have "Pp \<P>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk>" sledgehamme
      obtain a b where "[i\<Zpinj>a]p = a \<^bold>= b \<or> [i\<Zpinj>a]p = a \<^bold>\<noteq> b" sledgehamme
      show "c = [i\<Zpinj>b]p \<Longrightarrow>
       Pp \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow>
       Pp \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> Pp \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]p\<rbrakk> \<Longrightarrow> \<exists>a ba. [i\<Zpinj>b]p = a \<^bold>= ba \<or> [i\<Zpinj>b]p = a \<^bold>\<noteq> ba"
    qed
  qed
qed
*)

end (* locale bga *)


subsection "Correspondence to the BGA inference rules in generic syntax"

context bga
begin

lemma pui_entails: "pui l f \<Longrightarrow> {||} \<turnstile> fm_to_trm f"
proof (induction rule: pui.induct)
  fix l
  show "{||} \<turnstile> fm_to_trm (fmNat tm0)"
    using fmNat_def ir_0_refl trm0_def trm_eq_prim.trmEq_def by auto
next
  fix l a b
  show "{||} \<turnstile> fm_to_trm (fmEq a b) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmEq b a)"
    by (metis bga.fm_to_trm.simps(1) ir_eq_sym trmEq_def)
next
  (* pui_eq_subs: substitution of equals for equals *)
  fix l a b i p
  assume eq: "{||} \<turnstile> fm_to_trm (fmEq a b)" and p: "{||} \<turnstile> fm_to_trm ([i\<Zpinj>a]p)"
  have eq': "{||} \<turnstile> tm_to_trm a \<^bold>= tm_to_trm b" using eq trm_eq_prim.trmEq_def by auto
  have "{||} \<turnstile> [i\<Zpinj>a] fm_to_trm p" by (simp add: istmI p sub1_fm_to_trm)
  then have "{||} \<turnstile> [i\<Zpinj>tm_to_trm a] fm_to_trm p" by (simp add: sub1_def)
  then have "{||} \<turnstile> [i\<Zpinj>tm_to_trm b] fm_to_trm p" using eq' ir_eq_subs isfmI by blast
  then have "{||} \<turnstile> [i\<Zpinj>b] fm_to_trm p" by (simp add: sub1_def)
  then show "{||} \<turnstile> fm_to_trm ([i\<Zpinj>b]p)" by (simp add: istmI sub1_fm_to_trm)
next
(* pui_eq_trans
  fix l a b c
  show "{||} \<turnstile> fm_to_trm (fmEq a b) \<Longrightarrow>
       pui l (fmEq b c) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmEq b c) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmEq a c)"
    by (metis bga.fm_to_trm.simps(1) ir_eq_trans trmEq_def)
*)
next
  fix l a b
  show "{||} \<turnstile> fm_to_trm (fmNe a b) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmNe b a)"
    by (metis bga.fm_to_trm.simps(2) ir_ne_sym trmNe_def)
next
(* pui_ne_trans
  fix l a b c
  show "{||} \<turnstile> fm_to_trm (fmEq a b) \<Longrightarrow>
        {||} \<turnstile> fm_to_trm (fmNe b c) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmNe a c)"
    using ir_ne_trans trmEq_def trmNe_def by auto
*)
next
  fix l a
  show "{||} \<turnstile> fm_to_trm (fmNat a) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmNe (tmSuc a) tm0)"
    using fmNat_def ir_eq_any_nat2 ir_suc_ne0 trm0_def trmEq_def trmNe_def trmSuc_def by auto
next
  fix l a b
  show "{||} \<turnstile> fm_to_trm (fmEq a b) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmEq (tmSuc a) (tmSuc b))"
    using ir_suc_eqI trm_defs(2,4) by force
next
  fix l a b
  show "{||} \<turnstile> fm_to_trm (fmNe a b) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmNe (tmSuc a) (tmSuc b))"
    using ir_suc_neI trmNe_def trmSuc_def by force
next
  (* pui_predI *)
  fix l a b
  show "pui l (fmEq a (tmSuc b)) \<Longrightarrow>
       {||} \<turnstile> fm_to_trm (fmEq a (tmSuc b)) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmEq (tmPred a) b)"
    using eq_suc_pred_eq trmEq_def trmPred_def trmSuc_def by auto
next
(*
  (* pui_pred_sucE *)
  fix l a
  show "pui l (fmNat a) \<Longrightarrow>
           {||} \<turnstile> fm_to_trm (fmNat a) \<Longrightarrow> {||} \<turnstile> fm_to_trm (fmEq (tmPred (tmSuc a)) a)"
    using fmNat_def ir_eq_any_nat2 ir_pred_suc_eq trm_defs(2,3,4) by auto
*)
next
  fix l c a b
  assume c: "{||} \<turnstile> fm_to_trm (fmEq c tm0)" and a: "{||} \<turnstile> fm_to_trm (fmNat a)"
  have c': "{||} \<turnstile> tm_to_trm c \<^bold>= \<^bold>0" using c trm0_def trmEq_def by auto
  have a': "{||} \<turnstile> tm_to_trm a \<^bold>N" using a fmNat_def trmEq_def trmNat_def by auto
  have "{||} \<turnstile> (tm_to_trm c \<^bold>\<zero>\<^bold>? tm_to_trm a \<^bold>: tm_to_trm b) \<^bold>= tm_to_trm a"
    using a' c' ir_nat_ifz_eqI1 istmI by blast
  then show "{||} \<turnstile> fm_to_trm (fmEq (tmIfz c a b) a)" by (simp add: trmEq_def trmIfz_def)
next
  fix l c a b
  assume c: "{||} \<turnstile> fm_to_trm (fmNe c tm0)" and b: "{||} \<turnstile> fm_to_trm (fmNat b)"
  have c': "{||} \<turnstile> tm_to_trm c \<^bold>\<noteq> \<^bold>0" using c trm0_def trmNe_def by auto
  have b': "{||} \<turnstile> tm_to_trm b \<^bold>N" using b fmNat_def trmEq_def trmNat_def by auto
  have "{||} \<turnstile> (tm_to_trm c \<^bold>\<zero>\<^bold>? tm_to_trm a \<^bold>: tm_to_trm b) \<^bold>= tm_to_trm b"
    using b' c' ir_nat_ifz_eqI2 istmI by blast
  then show "{||} \<turnstile> fm_to_trm (fmEq (tmIfz c a b) b)" by (simp add: trmEq_def trmIfz_def)
next
  fix d a b t l c
  assume t: "tm_dfn_sub2p d a b t" and
         a: "{||} \<turnstile> fm_to_trm (fmNat a)" and b: "{||} \<turnstile> fm_to_trm (fmNat b)" and 
         c: "{||} \<turnstile> fm_to_trm (fmEq t c)"
  have t': "dfn_sub2p d (tm_to_trm a) (tm_to_trm b) (tm_to_trm t)" using t tm_dfn_sub2p_def by blast
  have a': "{||} \<turnstile> tm_to_trm a \<^bold>N" using a fmNat_def trmEq_def trmNat_def by auto
  have b': "{||} \<turnstile> tm_to_trm b \<^bold>N" using b fmNat_def trmEq_def trmNat_def by auto
  have c': "{||} \<turnstile> tm_to_trm t \<^bold>= tm_to_trm c" using c trmEq_def by auto
  then have "{||} \<turnstile> d\<^bold>[tm_to_trm a,tm_to_trm b\<^bold>] \<^bold>= tm_to_trm c" using a' b' ir_app2_eqI t' by blast
  then show "{||} \<turnstile> fm_to_trm (fmEq (tmApp2 d a b) c)" by (simp add: trmApp2_def trmEq_def)
qed


end


(* discharge of individual hypotheses - may be tricky and not sure it's needed...

context bga
begin

fun prf_dishyp :: "trm \<Rightarrow> prf_proof \<Rightarrow> prf_proof \<Rightarrow> prf_proof" where
    "prf_dishyp h Ph [] = Ph"
  | "prf_dishyp h Ph ((H,c)#P) = (H |-| {|h|},c) # prf_dishyp h Ph P"

lemma derives_dishyp:
  assumes Ph: "Ph \<P>\<lbrakk>{||} \<turnstile> h\<rbrakk>" shows "Pc \<P>\<lbrakk>h \<triangleright> H \<turnstile> c\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk>"
proof (induction Pc arbitrary: H c, simp)
  fix j Pc H c
  assume ih: "\<And>H c. Pc \<P>\<lbrakk>h \<triangleright> H \<turnstile> c\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk>" and
         j: "j # Pc \<P>\<lbrakk>h \<triangleright> H \<turnstile> c\<rbrakk>"
  from j have "j = (h \<triangleright> H, c)" and "valid Pc" and d: "Pc \<D>\<lbrakk>h \<triangleright> H \<turnstile> c\<rbrakk>" by (auto elim: provesE)
  from d show "\<exists>P. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk>"
  proof (cases rule: derives.cases)
  qed
qed

print_locale prf_derives_dishyp
sublocale prf_derives_dishyp derives
proof (unfold_locales)
qed

end

*)

end (* theory *)