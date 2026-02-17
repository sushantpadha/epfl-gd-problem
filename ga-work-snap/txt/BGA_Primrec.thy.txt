theory BGA_Primrec
  imports GA_Primrec BGA_Proof
begin

locale bga_primrec = primrec_eq + primrec_nat + primrec_ifz + primrec_sub + primrec_app
begin

inductive tmp_derives :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ t\<D>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    pr_ifz_eqI1:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> wft b \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a\<rbrakk>"
  | pr_ifz_eqI2:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk> \<Longrightarrow> wft a \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b\<rbrakk>"
  | pr_eq_sym:      "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
  | pr_eq_subs:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> wff p \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]p\<rbrakk>"
  | pr_ne_sym:      "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>\<noteq> a\<rbrakk>"
  | pr_0:           "P t\<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>0 \<^bold>N\<rbrakk>"
  | pr_suc_ne0:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>"
  | pr_suc_eqI:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>" (* need for ir_sucTI *)
  | pr_suc_eqE:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  | pr_suc_neI:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>"
  | pr_suc_neE:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
  | pr_pred_suc_eq: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P (\<^bold>S a) \<^bold>= a\<rbrakk>"
    (* XXX we can simplify induction and avoid its need for a hyp_not_free precondition
       by constraining the induction variable to be \<^bold>v0 and lifting all instances of \<Gamma> *)
  | pr_app2I:       "dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow> wff c \<Longrightarrow>
                     P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>"

definition primrec_derives :: n2f where
  "primrec_derives x y \<equiv> \<lbrace>try_rule primrec_eq_sym x y \<or> try_rule primrec_0 x y \<or> try_rule primrec_suc_ne0 x y
                          \<or> try_rule primrec_suc_eqI x y \<or> try_rule primrec_suc_eqE x y \<or> try_rule primrec_suc_neI x y
                          \<or> try_rule primrec_suc_neE x y \<or> try_rule primrec_pred_eq x y \<or> try_rule primrec_ifz_eqI1 x y
                          \<or> try_rule primrec_ifz_eqI2 x y \<or> try_rule primrec_ne_sym x y \<or> try_rule primrec_eq_subs x y
                          \<or> try_rule primrec_app2I x y\<rbrace>"

lemma n2pr_primrec_derives: "n2pr primrec_derives"
  unfolding primrec_derives_def
  using n2pr_or n2pr_primrec_eq_sym n2pr_primrec_0 n2pr_primrec_suc_ne0 n2pr_primrec_suc_eqI n2pr_primrec_suc_eqE
    n2pr_primrec_suc_neI n2pr_primrec_suc_neE n2pr_primrec_pred_eq n2pr_primrec_ifz_eqI1 n2pr_primrec_ifz_eqI2
    n2pr_primrec_ne_sym n2pr_primrec_eq_subs n2pr_primrec_app2I
    by auto

lemma primrec_derives_tmp_correct: "(primrec_derives x y = 1) \<longleftrightarrow> try_rule tmp_derives x y"
proof
  assume "primrec_derives x y = 1"
  then have "try_rule primrec_eq_sym x y \<or> try_rule primrec_0 x y \<or> try_rule primrec_suc_ne0 x y
                          \<or> try_rule primrec_suc_eqI x y \<or> try_rule primrec_suc_eqE x y \<or> try_rule primrec_suc_neI x y
                          \<or> try_rule primrec_suc_neE x y \<or> try_rule primrec_pred_eq x y \<or> try_rule primrec_ifz_eqI1 x y
                          \<or> try_rule primrec_ifz_eqI2 x y \<or> try_rule primrec_ne_sym x y \<or> try_rule primrec_eq_subs x y
                          \<or> try_rule primrec_app2I x y"
    using primrec_derives_def by auto
  then show "try_rule tmp_derives x y"
  proof (elim disjE)
    assume "try_rule primrec_eq_sym x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_eq_sym primrec_eq_symE by metis
  next
    assume "try_rule primrec_0 x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_0 primrec_0E by auto
  next
    assume "try_rule primrec_suc_ne0 x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_suc_ne0 primrec_suc_ne0E by metis
  next
    assume "try_rule primrec_suc_eqI x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_suc_eqI primrec_suc_eqIE by metis
  next
    assume "try_rule primrec_suc_eqE x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_suc_eqE primrec_suc_eqEE by metis
  next
    assume "try_rule primrec_suc_neI x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_suc_neI primrec_suc_neIE by metis
  next
    assume "try_rule primrec_suc_neE x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_suc_neE primrec_suc_neEE by metis
  next
    assume "try_rule primrec_pred_eq x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_pred_suc_eq primrec_pred_eqE by metis
  next
    assume "try_rule primrec_ifz_eqI1 x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_ifz_eqI1 primrec_ifz_eqI1E
      by (metis trmEq_def trmNat_def)
  next
    assume "try_rule primrec_ifz_eqI2 x y"
    then show "try_rule tmp_derives x y" using tmp_derives.pr_ifz_eqI2 primrec_ifz_eqI2E
      by (metis trmEq_def trmNat_def)
  next
    assume "try_rule primrec_ne_sym x y"
    then show "try_rule tmp_derives x y" using primrec_ne_symE tmp_derives.simps by presburger
  next
    assume "try_rule primrec_eq_subs x y"
    then show "try_rule tmp_derives x y" using primrec_eq_subsE tmp_derives.pr_eq_subs by metis
  next
    assume "try_rule primrec_app2I x y"
    then show "try_rule tmp_derives x y" using primrec_app2IE tmp_derives.pr_app2I by metis
  qed
next
  assume "try_rule tmp_derives x y"
  then show "primrec_derives x y = 1"
  proof (cases)
    case (pr_ifz_eqI1 c a b)
    then have "try_rule primrec_ifz_eqI1 x y"
      by (metis primrec_ifz_eqI1I trm_eq_prim.trmEq_def trm_type_nat_prim.trmNat_def)
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_ifz_eqI2 c b a)
    then have "try_rule primrec_ifz_eqI2 x y"
      using trm_eq_prim.trmEq_def trm_type_nat_prim.trmNat_def by fastforce
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_eq_sym a b)
    then have "try_rule primrec_eq_sym x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_ne_sym a b)
    then have "try_rule primrec_ne_sym x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case pr_0
    then have "try_rule primrec_0 x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_suc_ne0 a)
    then have "try_rule primrec_suc_ne0 x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_suc_eqI a b)
    then have "try_rule primrec_suc_eqI x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_suc_eqE a b)
    then have "try_rule primrec_suc_eqE x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_suc_neI a b)
    then have "try_rule primrec_suc_neI x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_suc_neE a b)
    then have "try_rule primrec_suc_neE x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_pred_suc_eq a)
    then have "try_rule primrec_pred_eq x y" by auto
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_eq_subs a b i p)
    then have "try_rule primrec_eq_subs x y" by blast
    then show ?thesis using primrec_derives_def by auto
  next
    case (pr_app2I d a b t c i)
    then have "try_rule primrec_app2I x y"
      by (smt (verit, ccfv_threshold) dfn_isE dfn_sub2p_def dfn_subpE primrec_app2II)
    then show ?thesis using primrec_derives_def by auto
  qed
qed

lemma n2pr_tmp_derives: "n2pr (\<lambda>x y. \<lbrace>try_rule tmp_derives x y\<rbrace>)"
proof -
  have "n2pr (\<lambda>x y. \<lbrace>primrec_derives x y = 1\<rbrace>)"
    using n2pr_primrec_derives by auto
  then show ?thesis using primrec_derives_tmp_correct by simp
qed

end

context bga
begin

interpretation prf_derives_primrec derives
  sorry (* XXX *)

end

end
