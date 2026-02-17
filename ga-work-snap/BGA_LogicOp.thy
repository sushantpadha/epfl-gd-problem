section "Recursive non-primitive logical operators in base grounded arithmetic (BGA)"

theory BGA_LogicOp
  imports BGA_Complete BGA_RecDef GA_LogicOp
begin

context bga
begin

definition sfPf1 :: n2f where
  "sfPf1 x y \<equiv> if decode y \<P>\<lbrakk>decode (cpx x) \<turnstile> decode (cpy x)\<rbrakk> then Suc 1 else 0"
definition sfPf0 :: n2f where
  "sfPf0 x y \<equiv> if decode y \<P>\<lbrakk>decode (cpx x) \<turnstile> complement (decode (cpy x))\<rbrakk> then Suc 0 else 0"
definition sfPf :: n2f where
  "sfPf \<equiv> sfepar sfPf1 sfPf0"
definition sfiPf :: pridx where
  "sfiPf \<equiv> priof sfPf"

lemma sfes_sfPf1_subset: "sfes sfPf1 p \<subseteq> {1}"
  using sfPf1_def sfe_def sfes_def by auto
lemma sfes_sfPf0_subset: "sfes sfPf0 p \<subseteq> {0}"
  using sfPf0_def sfe_def sfes_def by auto
lemma sfes_sfPf_subset: "sfes sfPf p \<subseteq> {1,0}"
  using sfPf_def sfes_sfPf0_subset sfes_sfPf1_subset sfes_sfepar_memb_or by fastforce

lemma sfPf1_suc1: "sfPf1 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<lbrace>P\<rbrace> = Suc 1 \<longleftrightarrow> P \<P>\<lbrakk>H \<turnstile> c\<rbrakk>"
  by (simp add: sfPf1_def decode_encode)
lemma sfnt_sfPf1: "sfnt sfPf1 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<longleftrightarrow> \<not> H \<turnstile> c"
proof (intro iffI)
  show "sfnt sfPf1 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<Longrightarrow> \<not> H \<turnstile> c" by (metis entails.cases nat.discI sfPf1_suc1 sfnt_def)
  show "\<not> H \<turnstile> c \<Longrightarrow> sfnt sfPf1 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle>" by (simp add: decode_encode entails.simps sfPf1_def sfnt_def)
qed
lemma sfde_sfPf1: "sfde sfPf1 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<longleftrightarrow> H \<turnstile> c"
  by (meson bga.sfes_sfPf1_subset bga.sfnt_sfPf1 sfes_empty_sfnt sfes_sng_sfde sfnt_nex_sfde
      subset_singleton_iff)
lemma sfes_sfPf1_eq1: "sfes sfPf1 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = {1} \<longleftrightarrow> H \<turnstile> c"
  by (meson bga.sfde_sfPf1 bga.sfes_sfPf1_subset sfde_subset_sfes sfes_sng_sfde
      subset_antisym)

lemma sfes_sfPf0_eq0I: "sfPf0 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<lbrace>P\<rbrace> = Suc 0 \<longleftrightarrow> P \<P>\<lbrakk>H \<turnstile> complement c\<rbrakk>"
  by (simp add: sfPf0_def decode_encode)
lemma sfnt_sfPf0: "sfnt sfPf0 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<longleftrightarrow> \<not> H \<turnstile> complement c"
proof (intro iffI)
  show "sfnt sfPf0 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<Longrightarrow> \<not> H \<turnstile> complement c"
    by (metis One_nat_def bga.sfes_sfPf0_eq0I entails.cases sfnt_def zero_neq_one)
  show "\<not> H \<turnstile> complement c \<Longrightarrow> sfnt sfPf0 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle>"
    by (simp add: bga.sfPf0_def decode_encode entails.simps sfnt_def)
qed
lemma sfde_sfPf0: "sfde sfPf0 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<longleftrightarrow> H \<turnstile> complement c"
  by (meson sfes_empty_sfnt sfes_sfPf0_subset sfes_sng_sfde sfnt_nex_sfde sfnt_sfPf0
      subset_singleton_iff)
lemma sfes_sfPf0_eq0: "sfes sfPf0 \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = {0} \<longleftrightarrow> H \<turnstile> complement c"
  by (metis bga.sfde_sfPf0 bga.sfes_sfPf0_subset sfde_subset_sfes sfes_sng_sfde
      subset_antisym)

lemma sfe_sfPf_1: "sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<longleftrightarrow> H \<turnstile> c"
proof (intro iffI)
  show "sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<Longrightarrow> H \<turnstile> c"
    by (metis bga.sfPf_def bga.sfes_sfPf0_subset bga.sfnt_sfPf1 sfepar_sfnt_sfdI1 sfes_subset_sng
        zero_neq_one)
  show "H \<turnstile> c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1"
    by (metis entails.cases sfPf1_suc1 sfPf_def sfeI sfe_sfeparI1)
qed
lemma sfe_sfPf_0: "sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<longleftrightarrow> H \<turnstile> complement c"
proof (intro iffI)
  show "sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<Longrightarrow> H \<turnstile> complement c"
    by (metis sfPf_def sfepar_sfnt_sfdI2 sfes_empty_sfe sfes_empty_sfnt sfes_memb sfes_sfPf1_eq1
        sfnt_sfPf0 sfnt_sfPf1 singleton_iff zero_neq_one)
  show "H \<turnstile> complement c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0"
    by (metis entails.cases sfPf_def sfeI sfe_sfeparI2 sfes_sfPf0_eq0I)
qed

lemma sfe_sfPf_binary: "sfe sfPf p r \<Longrightarrow> r \<le> 1"
  using sfes_sfPf_subset sfes_subset_binary by fastforce

lemma sfe_sfPf_consistent: "istm c \<Longrightarrow> consistent_ref H
                            \<Longrightarrow> sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<Longrightarrow> sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<Longrightarrow> P"
  using bga.sfe_sfPf_1 istm_isfm_distinct pd.entails_wff by blast

lemma sfes_sfPf_memb_1: "1 \<in> sfes sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<longleftrightarrow> H \<turnstile> c"
  using bga.sfe_sfPf_1 sfes_memb by force
lemma sfes_sfPf_memb_0: "0 \<in> sfes sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<longleftrightarrow> H \<turnstile> complement c"
  by (simp add: bga.sfe_sfPf_0 sfes_memb)

lemma sfnt_sfPf: "sfnt sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<longleftrightarrow> \<not> H \<turnstile> c \<and> \<not> H \<turnstile> complement c"
proof (intro iffI)
  show "sfnt sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<Longrightarrow> \<not> H \<turnstile> c \<and> \<not> H \<turnstile> complement c"
    by (metis bga.sfes_sfPf_memb_0 bga.sfes_sfPf_memb_1 emptyE sfes_empty_sfnt)
  show "\<not> H \<turnstile> c \<and> \<not> H \<turnstile> complement c \<Longrightarrow> sfnt sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle>"
    using sfes_empty_sfnt sfes_sfPf_memb_0 sfes_sfPf_memb_1 sfes_sfPf_subset by blast
qed

lemma sfde_sfPf_binary: "sfde sfPf p r \<Longrightarrow> r \<le> 1"
  by (meson sfe_sfPf_binary sfdeE sfeI)

lemma sfde_sfPf_consistent: "isfm c \<Longrightarrow> consistent_ref H
                            \<Longrightarrow> sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<Longrightarrow> sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<Longrightarrow> P"
  by (metis bga.refutes_complement bga.sfes_sfPf_memb_0 bga.sfes_sfPf_memb_1 insert_subset
      refutes.consistent_ref_def sfde_subset_sfes)

lemma sfde_sfPf_1_consistent:
  assumes "isfm c" and "consistent_ref H"
  shows "sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<longleftrightarrow> H \<turnstile> c"
proof (intro iffI)
  show "sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<Longrightarrow> H \<turnstile> c"
    by (meson insert_subset sfde_subset_sfes sfes_sfPf_memb_1)
  show "H \<turnstile> c \<Longrightarrow> sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1"
  proof (cases "sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0")
    show "H \<turnstile> c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<Longrightarrow> sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1"
      using assms(1,2) bga.refutes_complement bga.sfe_sfPf_0 consistent_ref_def by blast
    show "H \<turnstile> c \<Longrightarrow> \<not> sfe sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<Longrightarrow> sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1"
      by (metis One_nat_def bga.sfes_sfPf_subset insert_commute sfe_sfPf_1 sfes_empty_sfe sfes_memb
          sfes_sng_sfde subset_insert subset_singleton_iff)
  qed
qed

lemma sfde_sfPf_0_consistent:
  assumes "isfm c" and "consistent_ref H"
  shows "sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<longleftrightarrow> refutes H c"
proof (intro iffI)
  show "sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<Longrightarrow> refutes H c"
    using assms(1,2) bga.sfde_sfPf_1_consistent bga.sfde_sfPf_consistent bga.sfnt_sfPf
      entails_complement sfnt_nex_sfde by blast
  show "refutes H c \<Longrightarrow> sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0"
    by (meson assms(1,2) bga.entails_complement consistent_ref_def sfes_empty_sfnt sfes_sfPf_memb_1
        sfes_sfPf_subset sfes_sng_sfde sfnt_sfPf subset_insert subset_singleton_iff)
qed

sublocale sfPf sfPf .


lemma n2pr_sfPf: "n2pr sfPf"
  sorry (* XXX later *)

lemma pr2fi_sfiPf: "pr2fi sfiPf = sfPf"
  by (simp add: n2pr_sfPf pr2fi_priof sfiPf_def)

sublocale sfPf_pr2 sfPf
  by (unfold_locales, simp add: n2pr_sfPf)


lemma sfe_sfPu_1: "sfe sfPu \<lbrace>c\<rbrace> 1 \<longleftrightarrow> \<emptyset> \<turnstile> c"
  using bga.sfes_sfPf_memb_1 sfPf.sfPu_def sfe_def sfes_memb by force
lemma sfe_sfPu_0: "sfe sfPu \<lbrace>c\<rbrace> 0 \<longleftrightarrow> \<emptyset> \<turnstile> complement c"
  using sfPf.sfPu_def sfe_def sfes_memb sfes_sfPf_memb_0 by auto

lemma sfes_sfPu_memb_1: "1 \<in> sfes sfPu \<lbrace>c\<rbrace> \<longleftrightarrow> \<emptyset> \<turnstile> c"
  using bga.sfe_sfPu_1 sfes_memb by auto
lemma sfes_sfPu_memb_0: "0 \<in> sfes sfPu \<lbrace>c\<rbrace> \<longleftrightarrow> \<emptyset> \<turnstile> complement c"
  by (simp add: bga.sfe_sfPu_0 sfes_memb)

lemma sfnt_sfPu: "sfnt sfPu \<lbrace>c\<rbrace> \<longleftrightarrow> \<not> \<emptyset> \<turnstile> c \<and> \<not> \<emptyset> \<turnstile> complement c"
proof (intro iffI)
  show "sfnt sfPu \<lbrace>c\<rbrace> \<Longrightarrow> \<not> \<emptyset> \<turnstile> c \<and> \<not> \<emptyset> \<turnstile> complement c"
    using bga.sfe_sfPu_0 bga.sfe_sfPu_1 sfes_empty_sfe sfes_empty_sfnt by blast
  show "\<not> \<emptyset> \<turnstile> c \<and> \<not> \<emptyset> \<turnstile> complement c \<Longrightarrow> sfnt sfPu \<lbrace>c\<rbrace>"
    using bga.sfnt_sfPf sfPf.sfPu_def sfnt_def by force
qed

lemma sfe_sfPu_consistent: "isfm c \<Longrightarrow> sfe sfPu \<lbrace>c\<rbrace> 1 \<Longrightarrow> sfe sfPu \<lbrace>c\<rbrace> 0 \<Longrightarrow> P"
  using bga.entails_complement bga.refutes.simps bga.sfe_sfPu_0 bga.sfe_sfPu_1 consistent_eq_def
    consistent_eq_empty by force

lemma sfde_sfPu_consistent: "isfm c \<Longrightarrow> sfde sfPu \<lbrace>c\<rbrace> 1 \<Longrightarrow> sfde sfPu \<lbrace>c\<rbrace> 0 \<Longrightarrow> P"
  by (meson sfdeE sfe_def sfe_sfPu_consistent)


sublocale sfPf_sfde_consistent isfm entails refutes sfPf trmEq trmNe
proof (unfold_locales)
  fix c \<Gamma>
  show "isfm c \<Longrightarrow> consistent_ref \<Gamma> \<Longrightarrow> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 = (\<Gamma> \<turnstile> c)"
    using bga.sfde_sfPf_1_consistent by auto
next
  fix c \<Gamma>
  show "isfm c \<Longrightarrow> consistent_ref \<Gamma> \<Longrightarrow> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 = refutes \<Gamma> c"
    by (simp add: sfde_sfPf_0_consistent)
next
  fix x r
  show "sfde sfPf x r \<Longrightarrow> r \<le> 1"
    using sfde_sfPf_binary by blast
qed

sublocale sfPf_sfe_consistent isfm entails refutes sfPf trmEq trmNe
proof (unfold_locales)
  fix c \<Gamma>
  show "sfe sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 = (\<Gamma> \<turnstile> c)"
    using sfes_memb sfes_sfPf_memb_1 by auto
next
  fix c \<Gamma>
  show "isfm c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 = refutes \<Gamma> c"
    using bga.entails_complement sfes_memb sfes_sfPf_memb_0 by auto
next
  fix x
  show "sfes sfPf x \<subseteq> {0, 1}"
    using sfes_sfPf_subset by auto
qed

end (* locale bga *)


context bga_universal
begin

definition tc1Pf :: tc1 where "tc1Pf \<equiv> tcRecf sfiPf"

sublocale sfPf_sfde_rep istm isfm entails refutes trm0 trmSuc trmEq sfPf tc1Pf tcCpair
proof (unfold_locales)
  show "rep_sfde sfPf tc1Pf"
    by (metis istc_tcRecf pr2fi_sfiPf rep_sfde_def tc1Pf_def tcApp2_iff_sfde tcRecf_def)
  show "wft1 tc1Pf"
    by (simp add: tc1Pf_def wft1_def)
qed

sublocale sfPf_sfde_consistent_rep istm isfm entails refutes trm0 trmSuc trmEq trmNe
                               sfPf tc1Pf tcCpair
  by (unfold_locales)


subsection "Logical negation"

definition tcPneg :: tc1 where "tcPneg \<equiv> tcRecf (priof sfPneg)"

sublocale sfPf_sfde_neg_rep istm isfm dfns entails refutes
                            trm0 trmSuc trmPred trmNat trmEq trmNe trmApp2 trmIfz
                            sfPf tc1Pf tcCpair val natv vtrue vfalse vcmp tcPneg
proof (unfold_locales)
  fix a
  show "isfm (a \<^bold>N) = istm a" by (simp add: trmNat_def)
next
  have "pr2fi (priof sfPneg) = sfPneg"
    by (simp add: n2pr_sfPneg pr2fi_priof)
  then show "rep_sfde sfPneg tcPneg"
    by (metis istc_tcRecf rep_sfdeI tcApp2_iff_sfde tcPneg_def tcRecf_def)
next
  show "wft1 tcPneg"
    by (simp add: tcPneg_def wft1_def)
qed


subsection "Logical disjunction"

definition tcPor :: tc1 where "tcPor \<equiv> tcRecf (priof sfPor)"

lemma "pr2fi (priof sfPor) = sfPor" by (simp add: n2pr_sfPor pr2fi_priof)

sublocale sfPf_sfde_or_rep istm isfm dfns entails refutes
                           trm0 trmSuc trmPred trmNat trmEq trmNe trmApp2 trmIfz
                           sfPf tc1Pf tcCpair val natv vtrue vfalse vcmp tcPor
proof (unfold_locales)
  have "pr2fi (priof sfPor) = sfPor"
    by (simp add: n2pr_sfPor pr2fi_priof)
  then show "rep_sfde sfPor tcPor"
    by (metis istc_tcRecf rep_sfdeI tcApp2_iff_sfde tcPor_def tcRecf_def)
next
  show "wft1 tcPor"
    by (simp add: tcPor_def wft1_def)
qed


subsection "Logical quantification"

sublocale sfquant sfPf istm isfm entails refutes dfns
          trm0 trmSuc trmPred trmNat trmEq trmNe trmApp2 trmIfz
          tc1Pf tcCpair val natv vtrue vfalse vcmp tcPneg
proof (unfold_locales)
  fix t p i
  show "istm t \<Longrightarrow> isfm p \<Longrightarrow> isfm ([i\<Zpinj>t]p)"
    by (simp add: isfm_sub1)
qed

definition tcPall :: tc1 where "tcPall \<equiv> tcRecf (priof sfPall)"

lemma n2pr_sfPall: "n2pr sfPall"
  sorry (* XXX prove *)

lemma "pr2fi (priof sfPall) = sfPall" by (simp add: n2pr_sfPall pr2fi_priof)

print_locale sfPall_rep
sublocale sfPall_rep sfPf istm isfm entails refutes dfns
          trm0 trmSuc trmPred trmNat trmEq trmNe trmApp2 trmIfz
          tc1Pf tcCpair val natv vtrue vfalse vcmp tcPneg tcPall
proof (unfold_locales)
  show "rep_sfde sfPall tcPall"
    by (metis istc_tcRecf n2pr_sfPall pr2fi_priof rep_sfde_def tcApp2_iff_sfde tcPall_def
        tcRecf_def)
  show "wft1 tcPall"
    by (simp add: tcPall_def wft1_def)
qed

end

end