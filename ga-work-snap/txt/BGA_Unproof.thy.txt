section "Unprovability rules for Base Grounded Arithmetic (BGA)"

theory BGA_Unproof
  imports BGA_Semantics
begin

context bga
begin

subsection "Descent rules for unprovability reasoning"

(* no longer immediately applicable now that BGA no longer has negation...
   but we hope to derive a rule like this for computational negation...

lemma pvin_dneg_ex: "pvin l t \<Longrightarrow> t = fmNeg (fmNeg p) \<Longrightarrow> \<exists>k<l. pvin l p"
proof (induction rule: pvin.induct, auto)
  fix l
  show "fmNat tm0 = fmNeg (fmNeg p) \<Longrightarrow> pvin (Suc l) p"
    by (simp add: fmNat_def)
next
  fix l a
  show "pvin l (fmNat a) \<Longrightarrow>
           (fmNat a = fmNeg (fmNeg p) \<Longrightarrow> (\<exists>k. k < l) \<and> pvin l p) \<Longrightarrow>
           fmNe (tmSuc a) tm0 = fmNeg (fmNeg p) \<Longrightarrow> pvin (Suc l) p"
    by (simp add: fmNe_def)
next
  fix l a b
  show "pvin l (fmNe a b) \<Longrightarrow>
       (fmNe a b = fmNeg (fmNeg p) \<Longrightarrow> (\<exists>k. k < l) \<and> pvin l p) \<Longrightarrow>
       fmNe (tmSuc a) (tmSuc b) = fmNeg (fmNeg p) \<Longrightarrow> pvin (Suc l) p"
    by (simp add: fmNe_def)
next
  fix l
  show "pvin l p \<Longrightarrow> pvin (Suc l) p"
    by (simp add: pvin_mono_suc)
qed

lemma pvin_dnegE: "pvin l (fmNeg (fmNeg p)) \<Longrightarrow> (\<And>k. k < l \<Longrightarrow> pvin l p \<Longrightarrow> P) \<Longrightarrow> P"
  using pvin_dneg_ex by blast
*)


(*
inductive derives :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<D>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
(*  pr_sub1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>[v\<Zpinj>s]\<Gamma> \<turnstile> [v\<Zpinj>s]c\<rbrakk>"  not sure yet which of these BGA needs 
  | pr_hyp: "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> a\<rbrakk>"
  | pr_wk1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"
  | pr_negE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_dnegI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk>"
  | pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>" *)
    pr_ifz_eqI1:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a\<rbrakk>"
  | pr_ifz_eqI2:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b\<rbrakk>"
  | pr_eq_sym:      "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
  | pr_eq_subs:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]p\<rbrakk>"
  | pr_ne_sym:      "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>\<noteq> a\<rbrakk>"
  | pr_0:           "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>0 \<^bold>N\<rbrakk>"
  | pr_suc_ne0:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>"
  | pr_suc_eqI:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>" (* need for ir_sucTI *)
  | pr_suc_eqE:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  | pr_suc_neI:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>"
  | pr_suc_neE:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
  | pr_pred_suc_eq: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P (\<^bold>S a) \<^bold>= a\<rbrakk>"
*)


(*
(* unconditional provability in a given number of introduction-rule inferences *)
(* XXX this might get more beautiful if we make sub1 support class trm in substitution arg *)
inductive pvin :: "nat \<Rightarrow> tm \<Rightarrow> bool" (*("\<box>_\<lbrakk>_\<rbrakk>" [50,50] 50)*) where
    pi_app2I: "pvin (Suc l) ([i\<Zpinj>tm_to_trm (tmApp2 x y)]c)" if "pvin l ([i\<Zpinj>t]c)" and "dfn_sub2p d x y t" and
                                               "pvin l (tmNat x)" and "pvin l (tmNat y)"
*)


(*
inductive proves :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<P>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    "((H,c)#P) \<P>\<lbrakk>H \<turnstile> c\<rbrakk>" if "valid ((H,c)#P)"

  | pr_app2I:     "dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow>
                   P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>"
*)

(* XXX maybe it would be easiest to do these proofs in the closed BGA datatype syntax? 
inductive prvin :: "nat \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("\<box>_\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    pi_app2I:   "\<box>Suc l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" if "\<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" and "dfn_sub2p d x y t" and
                                              "\<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk>" and "\<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>"

(* nothing is provable with a proof of length zero *)
lemma prvin_0 [simp]: "\<box>0\<lbrakk>\<Gamma> \<turnstile>c\<rbrakk> = False" using prvin.cases by blast


lemma ur_app2: "\<box>k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk> \<Longrightarrow> \<exists>l<k. \<exists>t. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<and> dfn_sub2p d x y t \<and>
                                                   \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>"
proof (induction k arbitrary: i d x y c, simp)
  fix k i d x y c
  assume ih: "\<And>i d x y c.
           \<box>k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c\<rbrakk> \<Longrightarrow>
           \<exists>l<k. \<exists>t. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<and> dfn_sub2p d x y t \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>"
  show "\<box>Suc k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c\<rbrakk> \<Longrightarrow>
       \<exists>l<Suc k. \<exists>t. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<and> dfn_sub2p d x y t \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>"
  proof (cases rule: prvin.cases)
    fix l i t c d x y
  qed
    show "\<box>Suc k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c\<rbrakk> \<Longrightarrow>
       Suc k = Suc l \<Longrightarrow>
       [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c = [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c \<Longrightarrow>
       \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow>
       dfn_sub2p d x y t \<Longrightarrow>
       \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow>
       \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow>
       \<exists>l<Suc k. \<exists>t. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<and> dfn_sub2p d x y t \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>"
  qed
qed
  assume ih: "\<box>k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c\<rbrakk> \<Longrightarrow>
          \<exists>l<k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<and> dfn_sub2p d x y t \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>"
  show "\<box>Suc k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c\<rbrakk> \<Longrightarrow>
         \<exists>l<Suc k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<and> dfn_sub2p d x y t \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<and> \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>"
  proof (cases rule: prvin.cases)
    fix l ia ta ca da xa ya
    have "\<box>Suc k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c\<rbrakk> \<Longrightarrow>
       Suc k = Suc l \<Longrightarrow>
       [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c = [ia\<Zpinj>da\<^bold>[xa, ya\<^bold>]]ca \<Longrightarrow>
       \<box>l\<lbrakk>\<Gamma> \<turnstile> [ia\<Zpinj>ta]ca\<rbrakk> \<Longrightarrow>
       dfn_sub2p da xa ya ta \<Longrightarrow>
       \<box>l\<lbrakk>\<Gamma> \<turnstile> xa \<^bold>N\<rbrakk> \<Longrightarrow>
       \<box>l\<lbrakk>\<Gamma> \<turnstile> ya \<^bold>N\<rbrakk> \<Longrightarrow> \<box>k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<and> dfn_sub2p d x y t \<and> \<box>k\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<and> \<box>k\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>" sledgehamme
  qed
qed


(*
lemma pi_app2E: "\<box>k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk> \<Longrightarrow>
                 (\<And>l. k = Suc l \<Longrightarrow> \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> dfn_sub2p d x y t \<Longrightarrow> 
                      \<box>l\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> \<box>l\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> p"
proof (induction k, auto)
qed
*)


(*
lemma ur_app2: "\<box>k\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk> \<Longrightarrow> \<exists>l<k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>"
proof (elim prvinE provesE)
  fix P P'
  have "\<And>q. P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> valid P \<Longrightarrow> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c = q \<Longrightarrow> Suc (length P) = k
             \<Longrightarrow> \<exists>l<k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>"
  proof -
    fix q
    show "P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> valid P \<Longrightarrow> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c = q \<Longrightarrow> Suc (length P) = k
          \<Longrightarrow> \<exists>l<k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>"
    proof (induction rule: derives.induct)
    qed
    proof (induction k, simp)
      fix k
      assume ih: "P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> valid P \<Longrightarrow> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c = q \<Longrightarrow> Suc (length P) = k
                  \<Longrightarrow> \<exists>l<k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" and
             "P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk>" and "valid P" and "[i\<Zpinj>d\<^bold>[x, y\<^bold>]]c = q" and "Suc (length P) = Suc k"
      show "\<exists>l<Suc k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>"
    qed
  qed
  show "P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c\<rbrakk> \<Longrightarrow> valid P \<Longrightarrow> length P' = k \<Longrightarrow> P' = (\<Gamma>, [i\<Zpinj>d\<^bold>[x, y\<^bold>]]c) # P
       \<Longrightarrow> \<exists>l<k. \<box>l\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>"
qed
*)
*)

end

end