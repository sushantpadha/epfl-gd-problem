section "Representation of logical operators in grounded arithmetic"

theory GA_LogicOp
  imports GA_RecDef Step_Enumerable
begin


section "Bottom: an always-nonterminating function"

(* XXX belongs in RecDef.thy? *)

locale ga_comp_bot = trm_dfns + trm_nat_zero + trm_app2
begin

definition trmBot :: "trm" where "trmBot \<equiv> dfn_bot\<^bold>[\<^bold>0,\<^bold>0\<^bold>]"

end


section "Representation of provability in terms of entailment and refutation"

(* XXX maybe this belongs in a GA_Proof.thy? or Step_Logic.thy? *)

(* XXX maybe the use of provabool and complement isn't really helping
   and could be dropped *)

(* assume step functions that enumerate provable entailments and refutations *)
locale sfPf =
  fixes sfPf :: n2f
begin

(* special case: search for unconditional proof or refutation of x=\<lbrace>c\<rbrace> with no hypotheses *)
definition sfPu :: n2f where "sfPu x y \<equiv> sfPf \<langle>\<lbrace>\<emptyset>::trm fset\<rbrace>,x\<rangle> y"

(* strengthen sfPu_def slightly so that it works for any type of empty fset *)
lemma sfPu_eq: "sfPu x y \<equiv> sfPf \<langle>\<lbrace>{||}\<rbrace>,x\<rangle> y"
  by (simp add: encode_fset_empty sfPu_def emptyset_fset_def)

(* alternatively, just use the knowledge that the code for any empty fset is zero *)
lemma sfPu_eq0: "sfPu x y \<equiv> sfPf \<langle>0,x\<rangle> y"
  by (simp add: encode_fset_empty sfPf.sfPu_def emptyset_fset_def)

end

(* assume that the sfPf step function is primitive recursive,
   so that its decisions or enumerations are computable *)
locale sfPf_pr2 = sfPf + assumes n2pr_sfPf: "n2pr sfPf"
begin

lemma n2pr_sfPu: "n2pr sfPu"
proof -
  have "n2pr (\<lambda>x y. sfPf \<langle>0,x\<rangle> y)" by (auto simp: n2pr_sfPf)
  then show "n2pr sfPu" using sfPu_eq0 by presburger
qed

lemma n2pr_sfPuI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. sfPu (f x y) (g x y))"
  by (simp add: n2pr_comp_subI n2pr_sfPu)

end

(* weaker assumptions: when the conclusion is well-formed and the hypotheses are consistent,
   step function sfPf eventually decides according to entailment or refutation *)
locale sfPf_sfde = well_formed_formula + refutes + sfPf_pr2 +
  assumes sfPf_sfde1: "wff c \<Longrightarrow> consistent_ref \<Gamma> \<Longrightarrow> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<longleftrightarrow> entails \<Gamma> c"
    and   sfPf_sfde0: "wff c \<Longrightarrow> consistent_ref \<Gamma> \<Longrightarrow> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<longleftrightarrow> refutes \<Gamma> c"
    and   sfde_sfPf_binary: "sfde sfPf x r \<Longrightarrow> r \<le> 1"

(* stronger assumptions: provided only that the conclusion is well-formed,
   then function sfPf enumerates all results corresponding to entailment or refutation:
   even if the hypotheses are inconsistent, in which case sfPf enumerates both 0 and 1.
   sfPf enumerates a True result if the hypotheses entail the conclusion,
   sfPf enumerates a False result if the hypotheses refute the conclusion,
   sfPf enumerates both True and False if the hypotheses are inconsistent;
   sfPf yields neither result if the hypotheses neither entail nor refute the conclusion *)
locale sfPf_sfe = well_formed_formula + refutes + sfPf_pr2 +
  assumes sfPf_sfe1: "wff c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<longleftrightarrow> entails \<Gamma> c"
    and   sfPf_sfe0: "wff c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<longleftrightarrow> refutes \<Gamma> c"
    and   sfes_sfPf_binary: "sfes sfPf x \<subseteq> {0,1}"

(* XXX this formulation wasn't as useful as I had hoped at one point, probably obsolete *)
locale sf_provabool = provabool +
  fixes sfPf :: n2f
  assumes sfPf_sfe: "sfe sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<lbrace>b\<rbrace> \<longleftrightarrow> provabool \<Gamma> c b"
    and   sfes_sfPf_binary: "sfes sfPf x \<subseteq> {0,1}"


locale sfPf_sfe_complement = sf_provabool + provabool_complement
begin

lemma sfPf_sfe1c: "wff c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<longleftrightarrow> refutes \<Gamma> (complement c)"
  by (metis encode_boolE provabool_True_complement sfPf_sfe)
lemma sfPf_sfe0c: "wff c \<Longrightarrow> sfe sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<longleftrightarrow> entails \<Gamma> (complement c)"
  by (metis encode_bool_false provabool_False_complement sfPf_sfe)

end

(* assume that the logic is consistent *)
locale sfPf_sfde_consistent = sfPf_sfde + consistent_ref_logic + consistent_eq_logic + entails_wff
locale sfPf_sfe_consistent = sfPf_sfe + consistent_ref_logic + consistent_eq_logic + entails_wff

(* assume that provability decision is represented by a term constructor *)
locale sfPf_sfde_rep_tc1Pf =
  fixes tc1Pf :: tc1
locale sfPf_sfde_rep = well_formed_predicate + refutes + rec_fun_rep +
                       sfPf_sfde + sfPf_sfde_rep_tc1Pf + rep_cpair_subs + trm_nat_cons_istc + 
  assumes rep_sfde_sfPf: "rep_sfde sfPf tc1Pf"
    and   wft_tc1Pf: "wft1 tc1Pf"
begin

(* derive a term constructor representing unconditional provability *)
definition tc1Pu :: tc1 where "tc1Pu p \<equiv> tc1Pf (tcCpair (\<^bold>n\<lbrace>\<emptyset>::trm fset\<rbrace>) p)"

(* Tarskian disquotation truth and falsity predicates *)
definition tc1True :: "nat \<Rightarrow> trm" where "tc1True p \<equiv> tc1Pu (\<^bold>np) \<^bold>= \<^bold>1"
definition tc1False :: "nat \<Rightarrow> trm" where "tc1False p \<equiv> tc1Pu (\<^bold>np) \<^bold>= \<^bold>0"

end

locale sfPf_sfde_consistent_rep = well_formed_predicate + refutes + rec_fun_rep +
                                  trm_nat_cons + trm_eq + trm_ne +
                                  sfPf_sfde_rep + sfPf_sfde_consistent

(* assume that provability enumeration is represented by a term constructor *)
locale sfPf_sfe_rep_tc2Pf =
  fixes tc2Pf :: tc2
locale sfPf_sfe_rep = entails_wfp + sfPf_sfe + rec_fun_rep + rep_cpair_subs +
                         trm_nat_cons_istc + sfPf_sfe_rep_tc2Pf +
  assumes rep_sfe_sfPf: "rep_sfe sfPf tc2Pf"
    and   wff_tc2Pf: "wff (tc2Pf p (\<^bold>nr)) \<longleftrightarrow> wft p"
begin

(* derive a term constructor representing unconditional provability *)
definition tcPu :: tc2 where "tcPu p r \<equiv> tc2Pf (tcCpair (\<^bold>n\<lbrace>\<emptyset>::trm fset\<rbrace>) p) r"

(* Tarskian disquotation truth and falsity predicates *)
definition tcTrue :: "nat \<Rightarrow> trm" where "tcTrue p \<equiv> tcPu (\<^bold>np) \<^bold>1"
definition tcFalse :: "nat \<Rightarrow> trm" where "tcFalse p \<equiv> tcPu (\<^bold>np) \<^bold>0"

end

locale sfPf_sfe_model = sfPf_sfe_rep + model_true


context sfPf_sfde
begin

lemma sfde_sfPf_or: "wff c \<Longrightarrow> consistent_ref \<Gamma>
                     \<Longrightarrow> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<or> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 \<or> sfnt sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle>"
  by (metis le_antisym less_imp_le_nat less_one linorder_neqE_nat sfde_sfPf_binary sfde_or_sfnt)

lemma sfde_sfPu_r: "wff c \<Longrightarrow> sfde sfPu \<lbrace>c\<rbrace> r \<Longrightarrow> r \<le> 1"
  by (metis sfPu_eq sfdeE sfdeI sfde_sfPf_binary)

lemma sfde_sfPu_ex: "wff c \<Longrightarrow> sfde sfPu \<lbrace>c\<rbrace> r \<Longrightarrow> \<exists>b::bool. r = \<lbrace>b\<rbrace>"
  by (metis encode_boolI less_one linorder_not_le order_class.order_eq_iff sfde_sfPu_r)

lemma sfde_sfPf_consistent:
  assumes w: "wff c" and c: "consistent_ref H" and
          e1: "sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1" and e0: "sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0"
  shows "P"
  using c consistent_ref_def e0 e1 sfPf_sfde0 sfPf_sfde1 w by blast

end

(* the logic must be consistent in order for us to expect useful information
   from the step function about unconditional entailment and refutation *)
context sfPf_sfde_consistent
begin

lemma sfde_sfPu_1: "wff c \<Longrightarrow> sfde sfPu \<lbrace>c\<rbrace> 1 \<longleftrightarrow> entails \<emptyset> c"
  using consistent_ref_empty sfPf.sfPu_def sfPf_sfde1 sfd_def sfde_def by auto

lemma sfde_sfPu_0: "wff c \<Longrightarrow> sfde sfPu \<lbrace>c\<rbrace> 0 \<longleftrightarrow> refutes \<emptyset> c"
  using consistent_ref_empty sfPf.sfPu_def sfPf_sfde0 sfd_def sfde_def by force

end

context sfPf_sfe
begin

lemma sfe_sfPf_or: "sfe sfPf x 1 \<or> sfe sfPf x 0 \<or> sfnt sfPf x"
  using sfes_sfPf_binary sfes_empty_sfe sfes_empty_sfnt sfes_subset_upair by auto

lemma sfes_sfPf_subset: "wff c \<Longrightarrow> consistent_ref \<Gamma>
                     \<Longrightarrow> sfes sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<subseteq> {1} \<or> sfes sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<subseteq> {0}"
  using refutes.consistent_ref_def sfes_sfPf_binary sfPf_sfe0 sfPf_sfe1 sfes_def by fastforce

lemma sfes_sfPf_or: "wff c \<Longrightarrow> consistent_ref \<Gamma>
                     \<Longrightarrow> sfes sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = {1} \<or> sfes sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = {0} \<or> sfnt sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle>"
  by (meson sfes_empty_sfnt sfes_sfPf_subset subset_singleton_iff)

sublocale sfPf_sfde wff entails refutes sfPf
proof (unfold_locales)
  fix c \<Gamma>
  show "wff c \<Longrightarrow> consistent_ref \<Gamma> \<Longrightarrow> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 = (\<Gamma> \<turnstile> c)"
    using sfPf_sfe1 sfde_subset_sfes sfes_def sfes_empty_sfnt sfes_sfPf_or sfes_sng_sfde
    by fastforce
next
  fix c \<Gamma>
  show "wff c \<Longrightarrow> consistent_ref \<Gamma> \<Longrightarrow> sfde sfPf \<langle>\<lbrace>\<Gamma>\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 0 = refutes \<Gamma> c"
  proof -
    assume a1: "wff c"
    assume a2: "consistent_ref \<Gamma>"
    have f3: "\<forall>f n na nb. sfe f n na \<or> Suc nb \<noteq> Suc na \<or> \<not> sfde f n nb"
      by (metis sfdeE sfe_def)
    then have "\<forall>n. sfe sfPf n 1 \<or> sfde sfPf n 0 \<or> sfnt sfPf n"
      using sfde_or_sfnt sfes_sfPf_binary sfes_subset_upair by moura
    then show ?thesis
      using f3 a2 a1 by (metis (no_types) ex_in_conv mem_Collect_eq refutes.consistent_ref_def sfPf_sfe.sfPf_sfe0 sfPf_sfe1 sfPf_sfe_axioms sfes_def sfes_empty_sfnt)
  qed
next
  fix x r
  show "sfde sfPf x r \<Longrightarrow> r \<le> 1"
    by (meson sfes_sfPf_binary sfdeE sfeI sfes_subset_binary)
qed

lemma sfPf_Suc_lt: "sfPf x y = Suc r \<Longrightarrow> r \<le> 1"
  by (meson sfes_sfPf_binary sfeI sfes_subset_binary)

lemma sfe_sfPf_lt1: "sfe sfPf x r \<Longrightarrow> r \<le> 1"
  using sfes_sfPf_binary sfes_subset_binary by auto

lemma sfPu_sfe1: "wff c \<Longrightarrow> sfe sfPu \<lbrace>c\<rbrace> 1 \<longleftrightarrow> \<emptyset> \<turnstile> c"
  using sfPf_sfe1 sfPu_def sfe_def by auto

lemma sfPu_sfe0: "wff c \<Longrightarrow> sfe sfPu \<lbrace>c\<rbrace> 0 \<longleftrightarrow> refutes \<emptyset> c"
  using sfPf_sfe0 sfPu_def sfe_def by auto

lemma sfPu_binary: "sfes sfPu x \<subseteq> {0,1}"
  using sfes_sfPf_binary sfPu_def sfe_def sfes_subset_binary by auto

lemma sfe_sfPu_lt1: "sfe sfPu x r \<Longrightarrow> r \<le> 1"
  using sfPu_binary sfes_subset_binary by auto

lemma sfPu_Suc_lt: "sfPu x y = Suc r \<Longrightarrow> r \<le> 1"
  using sfeI sfe_sfPu_lt1 by blast

end

(* given semantic consistency we get stronger theorems *)
context sfPf_sfe_consistent
begin

(* in a consistent logic, a formula is never unconditionally both true and false *)
(*
lemma sfe_sfPu_01E:
  assumes w: "wff p" and e0: "sfe sfPu \<lbrace>p\<rbrace> 0" and e1: "sfe sfPu \<lbrace>p\<rbrace> 1"
  shows "P"
proof -
  have "entails \<emptyset> "
qed
*)
lemma sfe_sfPu_01E: "wff p \<Longrightarrow> sfe sfPu \<lbrace>p\<rbrace> 0 \<Longrightarrow> sfe sfPu \<lbrace>p\<rbrace> 1 \<Longrightarrow> P"
  using consistent_ref_def consistent_ref_empty sfPu_sfe0 sfPu_sfe1 by blast

(* in a consistent logic, sfPu enumerates a singleton set if it enumerates anything *)
lemma sfes_sfPu_subset_sng: "wff c \<Longrightarrow> sfes sfPu \<lbrace>c\<rbrace> \<subseteq> {0} \<or> sfes sfPu \<lbrace>c\<rbrace> \<subseteq> {1}"
  by (metis sfPu_binary sfe_sfPu_01E sfes_subset_sng sfes_subset_upair)

lemma sfes_sfPu_eq: "wff c \<Longrightarrow> sfes sfPu \<lbrace>c\<rbrace> = {} \<or> sfes sfPu \<lbrace>c\<rbrace> = {0} \<or> sfes sfPu \<lbrace>c\<rbrace> = {1}"
  using sfes_sfPu_subset_sng by blast

lemma sfes_sfPu_entails: "wff p \<Longrightarrow> sfes sfPu \<lbrace>p\<rbrace> = {1} \<longleftrightarrow> entails \<emptyset> p"
  using sfPu_sfe1 sfes_def sfes_sfPu_eq by fastforce

lemma sfes_sfPu_refutes: "wff p \<Longrightarrow> sfes sfPu \<lbrace>p\<rbrace> = {0} \<longleftrightarrow> refutes \<emptyset> p"
  by (metis ex_in_conv sfPu_sfe0 sfes_memb sfes_sfPu_eq singleton_iff)

end

(* adding semantic completeness gives us an important lemma for computing logical operators *)
locale sfPf_sfde_complete = well_formed_predicate + trm_dfns + refutes_wff +
                            ga_minimal + ga_ifz_eqI + (* XXX ifz could be in ga_minimal? *)
                            sfPf_sfde_consistent + sfPf_sfde_rep + refutes_eq + model_eq_num
begin

lemma entails_0_iff_refutes_1:
  assumes rep: "rep_sfde sf tc" and or: "sfde sf pq 1 \<or> sfde sf pq 0 \<or> sfnt sf pq"
  shows "entails \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>0) \<longleftrightarrow> refutes \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>1)"
proof (intro iffI)
  assume r: "refutes \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>1)"
  from or show "\<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
  proof (elim disjE)
    show "sfde sf pq 1 \<Longrightarrow> \<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
      by (metis One_nat_def consistent_ref_def consistent_ref_empty local.trm_num_0 local.trm_num_suc r
          rec_fun_rep.rep_sfdeE rep trm1_def)
  next
    show "sfde sf pq 0 \<Longrightarrow> \<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
      using rec_fun_rep.rep_sfde_def rep by force
  next
    show "sfnt sf pq \<Longrightarrow> \<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
      using entails_wff ne_ex r refutes_eq rep rep_sfde_sfnt by blast
  qed
next
  show "\<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0 \<Longrightarrow> refutes \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>1)"
    by (metis eq_num_ne ir_eq_suc_ne0 local.trm_num_0 local.trm_num_suc refutes_eq trm1_def)
qed

end


section "Representation of the provability step function"

(* representation of provability decision *)
context sfPf_sfde_rep
begin

(* strengthen tcPu's definition into an equality that works for any type of empty fset *)
lemma tc1Pu_eq: "tc1Pu p = tc1Pf (tcCpair (\<^bold>n0) p)"
  by (simp add: encode_fset_empty tc1Pu_def emptyset_fset_def)

lemma istc1_tc1Pf: "istc1 tc1Pf" using rep_sfde_def rep_sfde_sfPf by auto
lemma sub1_dist1_tc2Pf: "sub1_dist1 tc1Pf" by (simp add: istc1_sub1_dist1 istc1_tc1Pf)

lemma sub1_dist1_tcPu: "sub1_dist1 tc1Pu"
  by (simp add: istc1_subm_distE istc1_tc1Pf subm_dist1_def subm_dist1_sub1 tc1Pu_def)

lemma istc_tcPu: "istc1 tc1Pu"
proof (intro istc1I)
  show "inj tc1Pu"
    by (metis injD injI istc1_inj istc1_tc1Pf istc2_injE(2) istc2_tcCpair tc1Pu_def)
next
  show "subm_dist1 tc1Pu"
    by (simp add: istc1_subm_distE istc1_tc1Pf subm_dist1_def tc1Pu_def)
qed

(* under some standard assumptions above, unconditional provability is represented too *)
lemma rep_sfde_sfPu: "rep_sfde sfPu tc1Pu"
proof (unfold rep_sfde_def, auto simp: istc_tcPu)
  fix p r
  assume "sfde sfPu p r"
  then have "sfde sfPf \<langle>0,p\<rangle> r" by (metis sfPu_eq0 sfdeE sfdeI)
  then have eqr: "\<emptyset> \<turnstile> tc1Pf (\<^bold>n\<langle>0,p\<rangle>) \<^bold>= \<^bold>nr" by (metis rep_sfdeE rep_sfde_sfPf)
  then have "\<emptyset> \<turnstile> tc1Pf (tcCpair (\<^bold>n0) (\<^bold>np)) \<^bold>= \<^bold>nr"
  proof (rule ax_tcCpairI)
    show "sub1_dist1 (\<lambda>a. tc1Pf a \<^bold>= \<^bold>nr)"
      by (simp add: istc1_tc1Pf sub1_dist1I trm_nat_suc_istc.intro trm_nat_suc_istc.trmSuc_sub1)
    show "wfp1 (\<lambda>a. tc1Pf a \<^bold>= \<^bold>nr)"
      using eqr entails_wff wff_trmEq wfp1_def wft1_def wft_tc1Pf by blast
  qed
  then show "\<emptyset> \<turnstile> tc1Pu (\<^bold>np) \<^bold>= \<^bold>nr"
    by (simp add: tc1Pu_eq)
next
  fix p r
  assume eqr: "\<emptyset> \<turnstile> tc1Pu (\<^bold>np) \<^bold>= \<^bold>nr"
  then have "\<emptyset> \<turnstile> tc1Pf (tcCpair (\<^bold>n0) (\<^bold>np)) \<^bold>= \<^bold>nr" by (metis tc1Pu_eq)
  then have "\<emptyset> \<turnstile> tc1Pf (\<^bold>n\<langle>0,p\<rangle>) \<^bold>= \<^bold>nr"
  proof (rule ax_tcCpairE)
    show "sub1_dist1 (\<lambda>a. tc1Pf a \<^bold>= \<^bold>nr)"
      by (simp add: istc1_tc1Pf sub1_dist1I trm_nat_suc_istc.intro trm_nat_suc_istc.trmSuc_sub1)
  next
    show "wfp1 (\<lambda>a. tc1Pf a \<^bold>= \<^bold>nr)"
      using eqr entails_wff wff_trmEq wfp1_def wft1_def wft_tc1Pf by blast
  qed
  then have "sfde sfPf \<langle>0,p\<rangle> r"
    using rec_fun_rep.rep_sfde_def rep_sfde_sfPf by auto
  then show "sfde sfPu p r"
    by (simp add: sfPf.sfPu_eq0 sfd_def sfde_def)
qed

end

(* with only decision-based rather than enumeration-based representation assumptions,
   we need consistency to get useful bidirectional correspondences *)
context sfPf_sfde_consistent_rep
begin

lemma entails_tc1PuI: assumes c: "entails \<emptyset> p" shows "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1"
proof -
  have "sfde sfPu \<lbrace>p\<rbrace> 1" using c entails_wff sfde_sfPu_1 by auto
  then have "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>n1" using rec_fun_rep.rep_sfde_def rep_sfde_sfPu by auto
  then show "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1" by (simp add: trm1_def)
qed

lemma entails_tc1PuE: assumes w: "wff p" and p: "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1" shows "entails \<emptyset> p"
proof -
  from p have "\<emptyset> \<turnstile> tc1Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>= \<^bold>1" by (metis tc1Pu_eq)
  then have "\<emptyset> \<turnstile> tc1Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>= \<^bold>1" by (simp add: encode_fset_empty)
  then have "\<emptyset> \<turnstile> tc1Pf (\<^bold>n\<langle>0,\<lbrace>p\<rbrace>\<rangle>) \<^bold>= \<^bold>1"
    by (metis One_nat_def consistent_ref_empty emptyset_fset_def encode_fset_empty local.trm_num_0
        local.trm_num_suc p rec_fun_rep.rep_sfdeE rep_sfde_sfPf rep_sfde_sfPu sfPf_sfde1
        sfPf_sfde_consistent.sfde_sfPu_1 sfPf_sfde_consistent_axioms trm1_def w)
  then have "sfde sfPf \<langle>0,\<lbrace>p\<rbrace>\<rangle> 1" using rep_sfdeE rep_sfde_sfPf trm1_def by fastforce
  then show "entails \<emptyset> p"
    by (metis consistent_ref_empty emptyset_fset_def encode_fset_empty sfPf_sfde1 w)
qed

lemma entails_tc1Pu_iff: "wff p \<Longrightarrow> \<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1 \<longleftrightarrow> entails \<emptyset> p"
  using entails_tc1PuE entails_tc1PuI by blast

lemma refutes_tc1PuI: assumes w: "wff p" and c: "refutes \<emptyset> p" shows "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0"
proof -
  have "sfde sfPu \<lbrace>p\<rbrace> 0"  using c sfde_sfPu_0 w by fastforce
  then have "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>n0" by (metis rec_fun_rep.rep_sfdeE rep_sfde_sfPu)
  then show "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0" by simp
qed

lemma refutes_tc1PuE: assumes w: "wff p" and p: "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0" shows "refutes \<emptyset> p"
proof -
  from p have "\<emptyset> \<turnstile> tc1Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>= \<^bold>0" by (metis tc1Pu_eq)
  then have "\<emptyset> \<turnstile> tc1Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>= \<^bold>0" by (simp add: encode_fset_empty)
  then have "\<emptyset> \<turnstile> tc1Pf (\<^bold>n\<langle>0,\<lbrace>p\<rbrace>\<rangle>) \<^bold>= \<^bold>0"
    by (metis consistent_ref_empty emptyset_fset_def encode_fset_empty local.trm_num_0 p rep_sfdeE
        rep_sfde_sfPf rep_sfde_sfPu sfPf_sfde0 sfPf_sfde_consistent.sfde_sfPu_0
        sfPf_sfde_consistent_axioms w)
  then have "sfe sfPf \<langle>0,\<lbrace>p\<rbrace>\<rangle> 0"
    by (metis Arithmetic.trm_nat_cons.trm_num_0 rec_fun_rep.rep_sfdeE rep_sfde_sfPf sfdeE
        sfe_def)
  then show "refutes \<emptyset> p"
    by (metis local.trm_num_0 p rec_fun_rep.rep_sfdeE rep_sfde_sfPu sfPf_sfde_consistent.sfde_sfPu_0
        sfPf_sfde_consistent_axioms w)
qed

lemma refutes_tc1Pu_iff: "wff p \<Longrightarrow> \<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0 \<longleftrightarrow> refutes \<emptyset> p"
  using refutes_tc1PuE refutes_tc1PuI by blast

(* the key provability equivalences of our Tarskian disquotation truth predicates:
   (a) the formula "'c' is true" is provably true if and only if c is provably true;
   (b) then the formula "'c' is false" is provably true if and only if c is provably false. *)
lemma tc1True_iff: "wff c \<Longrightarrow> \<emptyset> \<turnstile> tc1True \<lbrace>c\<rbrace> \<longleftrightarrow> entails \<emptyset> c"
  using entails_tc1Pu_iff tc1True_def by presburger
lemma tc1False_iff: "wff c \<Longrightarrow> \<emptyset> \<turnstile> tc1False \<lbrace>c\<rbrace> \<longleftrightarrow> refutes \<emptyset> c"
  using refutes_tc1Pu_iff tc1False_def by force

end

(* representation of provability enumeration *)
context sfPf_sfe_rep
begin

(* strengthen tcPu's definition into an equality that works for any type of empty fset *)
lemma tcPu_eq: "tcPu p r = tc2Pf (tcCpair (\<^bold>n0) p) r"
  by (simp add: encode_fset_empty tcPu_def emptyset_fset_def)

lemma istc2_tc2Pf: "istc2 tc2Pf" using rep_sfe_sfPf rep_sfe_def by blast
lemma sub1_dist2_tc2Pf: "sub1_dist2 tc2Pf" using istc2_sub1_dist2 istc2_tc2Pf by force

lemma sub1_dist2_tcPu: "sub1_dist2 tcPu"
  by (simp add: istc2_sub1_distE istc2_tc2Pf sub1_dist2I tcPu_def)

lemma istc_tcPu: "istc2 tcPu"
proof (intro istc2I)
  fix x y x' y'
  show "tcPu x y = tcPu x' y' \<Longrightarrow> x = x' \<and> y = y'"
    by (metis istc2_injE(1,2) istc2_tc2Pf rec_fun_rep.n2f_rep_def rec_fun_rep.pr2_rep_def rep_cpair
        tcPu_def)
next
  fix M x y
  show "M \<downharpoonright> tcPu x y = tcPu (M \<downharpoonright> x) (M \<downharpoonright> y)"
    using istc2_subm_distE istc2_tc2Pf n2f_rep_def pr2_rep_def rep_cpair tcPu_def by auto
qed

(* under some standard assumptions above, unconditional provability is represented too *)
lemma rep_sfe_sfPu: "rep_sfe sfPu tcPu"
proof (unfold rep_sfe_def, auto)
  show "istc2 tcPu" using istc_tcPu by blast
next
  fix p r
  assume "sfe sfPu p r"
  then have "sfe sfPf \<langle>0,p\<rangle> r"  using sfPu_eq0 sfe_def by force
  then have "\<emptyset> \<turnstile> tc2Pf (\<^bold>n\<langle>0,p\<rangle>) (\<^bold>nr)" using rep_sfe_sfPf rep_sfe_def by auto
  then have "\<emptyset> \<turnstile> tc2Pf (tcCpair (\<^bold>n0) (\<^bold>np)) (\<^bold>nr)"
  proof (rule ax_tcCpairI)
    show "sub1_dist1 (\<lambda>a. tc2Pf a (\<^bold>nr))"
      by (simp add: sub1_dist1I sub1_dist2E sub1_dist2_tc2Pf)
    show "wfp1 (\<lambda>a. tc2Pf a (\<^bold>nr))"
      by (simp add: wfp1_def wff_tc2Pf)
  qed
  then show "\<emptyset> \<turnstile> tcPu (\<^bold>np) (\<^bold>nr)" by (simp add: tcPu_eq)
next
  fix p r
  assume "\<emptyset> \<turnstile> tcPu (\<^bold>np) (\<^bold>nr)"
  then have "\<emptyset> \<turnstile> tc2Pf (tcCpair (\<^bold>n0) (\<^bold>np)) (\<^bold>nr)" by (metis tcPu_eq)
  then have "\<emptyset> \<turnstile> tc2Pf (\<^bold>n\<langle>0,p\<rangle>) (\<^bold>nr)"
  proof (rule ax_tcCpairE)
    show "sub1_dist1 (\<lambda>a. tc2Pf a (\<^bold>nr))"
      by (simp add: sub1_dist1I sub1_dist2E sub1_dist2_tc2Pf)
    show "wfp1 (\<lambda>a. tc2Pf a (\<^bold>nr))"
      by (simp add: wfp1_def wff_tc2Pf)
  qed
  then have "sfe sfPf \<langle>0,p\<rangle> r" using rep_sfe_sfPf rep_sfe_def by blast
  then show "sfe sfPu p r" by (simp add: sfPf.sfPu_eq0 sfe_def)
qed

lemma ir_rep_tcPu: "sfe sfPu p r \<Longrightarrow> \<Gamma> \<turnstile> tcPu (\<^bold>np) (\<^bold>nr)"
  oops (* 
  using ir_wkempty rep_sfe_def rep_sfe_sfPu by blast
*)

lemma entails_tcPuI: assumes c: "entails \<emptyset> c" shows "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>c\<rbrace>) \<^bold>1"
proof -
  have "sfe sfPu \<lbrace>c\<rbrace> 1" using c entails_wff sfPu_sfe1 by auto
  then have "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>c\<rbrace>) (\<^bold>n1)" using rep_sfe_def rep_sfe_sfPu by fastforce
  then show "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>c\<rbrace>) \<^bold>1" by (simp add: trm1_def)
qed

lemma entails_tcPuE: assumes w: "wff p" and p: "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>1" shows "entails \<emptyset> p"
proof -
  from p have "\<emptyset> \<turnstile> tc2Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>1" by (metis tcPu_eq)
  then have "\<emptyset> \<turnstile> tc2Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>1" by (simp add: encode_fset_empty)
  then have "\<emptyset> \<turnstile> tc2Pf (\<^bold>n\<langle>0,\<lbrace>p\<rbrace>\<rangle>) \<^bold>1"
    by (metis encode_fset_empty local.trm_num_0 local.trm_num_suc p rep_sfe_sfPf rep_sfe_def rep_sfe_sfPu
        sfPu_eq sfe_def trm1_def)
  then have "sfe sfPf \<langle>0,\<lbrace>p\<rbrace>\<rangle> 1" using rep_sfe_sfPf rep_sfe_def trm1_def by force
  then show "entails \<emptyset> p" by (metis encode_fset_empty sfPf_sfe1 w emptyset_fset_def)
qed


lemma entails_tcPu_iff: "wff p \<Longrightarrow> \<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>1 \<longleftrightarrow> entails \<emptyset> p"
  using entails_tcPuE entails_tcPuI by blast

lemma refutes_tcPuI: assumes w: "wff p" and c: "refutes \<emptyset> p" shows "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>0"
proof -
  have "sfe sfPu \<lbrace>p\<rbrace> 0" by (simp add: c sfPu_sfe0 w)
  then have "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n0)" using rep_sfe_def rep_sfe_sfPu by blast
  then show "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>0" by simp
qed

lemma refutes_tcPuE: assumes w: "wff p" and p: "\<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>0" shows "refutes \<emptyset> p"
proof -
  from p have "\<emptyset> \<turnstile> tc2Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>0" by (metis tcPu_eq)
  then have "\<emptyset> \<turnstile> tc2Pf (tcCpair (\<^bold>n0) (\<^bold>n\<lbrace>p\<rbrace>)) \<^bold>0" by (simp add: encode_fset_empty)
  then have "\<emptyset> \<turnstile> tc2Pf (\<^bold>n\<langle>0,\<lbrace>p\<rbrace>\<rangle>) \<^bold>0"
    by (metis (mono_tags, lifting) emptyset_fset_def encode_fset_empty local.trm_num_0
        rec_fun_rep.rep_sfe_def rep_sfe_sfPf rep_sfe_sfPu sfPf_sfe.sfPu_sfe0 sfPf_sfe0
        sfPf_sfe_rep_axioms sfPf_sfe_rep_def tcPu_eq w)
  then have "sfe sfPf \<langle>0,\<lbrace>p\<rbrace>\<rangle> 0" using rec_fun_rep.rep_sfe_def rep_sfe_sfPf by force
  then show "refutes \<emptyset> p"
    by (metis w encode_fset_empty sfPf_sfe0 emptyset_fset_def)
qed

lemma refutes_tcPu_iff: "wff p \<Longrightarrow> \<emptyset> \<turnstile> tcPu (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>0 \<longleftrightarrow> refutes \<emptyset> p"
  using refutes_tcPuE refutes_tcPuI by blast

(* the key provability equivalences of our Tarskian disquotation truth predicates:
   (a) the formula "'c' is true" is provably true if and only if c is provably true;
   (b) then the formula "'c' is false" is provably true if and only if c is provably false. *)
lemma tcTrue_iff: "wff c \<Longrightarrow> \<emptyset> \<turnstile> tcTrue \<lbrace>c\<rbrace> \<longleftrightarrow> entails \<emptyset> c"
  by (simp add: entails_tcPu_iff tcTrue_def)
lemma tcFalse_iff: "wff c \<Longrightarrow> \<emptyset> \<turnstile> tcFalse \<lbrace>c\<rbrace> \<longleftrightarrow> refutes \<emptyset> c"
  by (simp add: refutes_tcPu_iff tcFalse_def)

end



section "Representation of reflective proof search"

(* XXX this formulation is obsolete because it improperly depends on negation
   when we want to use it to build negation...
locale sf_refutable = sfPf_sfe + entails_neg
begin

(* search for a proof that given hypotheses refute the conclusion *)
definition sfRf :: n2f where "sfRf x y \<equiv> sfPf \<langle>cpx x,\<lbrace>\<^bold>\<not> decode (cpy x)\<rbrace>\<rangle> y"

(* search for an unconditional refutation of a given coded term *)
definition sfRu :: n2f where "sfRu x y \<equiv> sfPu \<lbrace>\<^bold>\<not> decode x\<rbrace> y"


lemma sfRf_sfde_1: "sfde sfRf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1 \<longleftrightarrow> H \<turnstile> \<^bold>\<not>c"
proof (intro iffI)
  assume "sfde sfRf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1"
  then obtain y where "sfd sfRf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> y 1" using sfde_def by blast
  then have "sfd sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>\<^bold>\<not>c\<rbrace>\<rangle> y 1" by (simp add: decode_encode sfRf_def sfd_def)
  then show "H \<turnstile> \<^bold>\<not>c" using sfPf_sfde_1 sfde_def by auto
next
  assume "H \<turnstile> \<^bold>\<not>c"
  then obtain y where "sfd sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>\<^bold>\<not>c\<rbrace>\<rangle> y 1" using sfPf_sfde_1 sfde_def by blast
  then have "sfd sfRf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> y 1" by (simp add: decode_encode sfRf_def sfd_def)
  then show "sfde sfRf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1" using sfde_def by auto
qed

lemma sfRu_sfRf: "sfRu x y = sfRf \<langle>\<lbrace>\<emptyset>::trm fset\<rbrace>,x\<rangle> y"
  by (simp add: sfPu_def sfRf_def sfRu_def)

lemma sfRu_sfde_1: "sfde sfRu \<lbrace>c\<rbrace> 1 \<longleftrightarrow> \<emptyset> \<turnstile> \<^bold>\<not>c"
proof (intro iffI)
  show "sfde sfRu \<lbrace>c\<rbrace> 1 \<Longrightarrow> \<emptyset> \<turnstile> \<^bold>\<not>c"
    by (metis sfRf_sfde_1 sfRu_sfRf sfdeE sfdeI)
  show "\<emptyset> \<turnstile> \<^bold>\<not>c \<Longrightarrow> sfde sfRu \<lbrace>c\<rbrace> 1"
    using sfRf_sfde_1 sf_refutable.sfRu_sfRf sf_refutable_axioms sfd_def sfde_def by force
qed

(* a consistent set of hypotheses cannot both prove and refute a conclusion *)
lemma not_Pv_Rf: "consistent H \<Longrightarrow> sfde sfPf \<langle>\<lbrace>H::trm fset\<rbrace>,\<lbrace>c::trm\<rbrace>\<rangle> 1 \<Longrightarrow> sfde sfRf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> 1
                  \<Longrightarrow> P"
  using prv_a_nprv_na sfPf_sfde_1 sfRf_sfde_1 by force

end

locale sf_refutable_consistent = sf_refutable + consistent_logic
begin

(* a conclusion cannot be unconditionally both proven and refuted *)
lemma not_Pu_Ru: "sfde sfPu \<lbrace>c::trm\<rbrace> 1 \<Longrightarrow> sfde sfRu \<lbrace>c\<rbrace> 1 \<Longrightarrow> P"
  using consistent_empty entails_neg.consistent_def sfPu_sfde_1 sfRu_sfde_1 by force

end

(* assume further that the provability step function is primitive recursive *)
locale sfPf_sfe_pr2 = sfPf_sfe +
  assumes n2pr_sfPf: "n2pr sfPf"
begin
lemma n2pr_sfPu: "n2pr sfPu" by (unfold sfPu_def, auto intro: n2pr_sfPf)
end

(* rep_provable assumes a represented step function that determines logical entailment *)
locale rep_provable = trm_entails + rec_fun_rep +
  fixes tcPv :: tc2
    and sfPf :: n2f
  assumes sfde_sfPf: "sfde sfPf \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> \<lbrace>True\<rbrace> \<longleftrightarrow> H \<turnstile> c"
    and   rep_sfe_sfPf: "n2f_rep sfPf tcPv"


(* XXX implement rep_provable *)
(* XXX probably obsolete *)
locale prf_fun_rep = prf_derives + trm_nat_cons + trm_eq
begin

sublocale rec_fun_rep entails trm0 trmSuc trmEq .

(* a step function testing whether a proof of x=\<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> has been found within y steps,
   returning 0 if so and otherwise never terminating *)
definition sfPf :: n2f where
  "sfPf x y \<equiv> \<lbrace>\<exists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y\<rbrace>"

(* special case: search for an unconditional proof of x=\<lbrace>c\<rbrace> with no hypotheses *)
definition sfPu :: n2f where
  "sfPu x y \<equiv> sfPf \<langle>\<lbrace>\<emptyset>::trm fset\<rbrace>,x\<rangle> y"


lemma sfPf_1_exI: "\<exists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y \<Longrightarrow> sfPf x y = 1"
  using encode_bool_true sfPf_def by presburger
lemma sfPf_1_exE: "sfPf x y = 1 \<Longrightarrow> \<exists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y"
  using sfPf_def by auto
lemma sfPf_1_iff_ex: "sfPf x y = 1 \<longleftrightarrow> (\<exists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y)"
  using sfPf_1_exE sfPf_1_exI by blast

lemma sfPf_0_nexI: "\<nexists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y \<Longrightarrow> sfPf x y = 0"
  using sfPf_def by auto
lemma sfPf_0_nexE: "sfPf x y = 0 \<Longrightarrow> \<nexists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y"
  by (metis prf_fun_rep.sfPf_1_exI zero_neq_one)
lemma sfPf_0_iff_nex: "sfPf x y = 0 \<longleftrightarrow> (\<nexists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y)"
  using prf_fun_rep.sfPf_0_nexE sfPf_0_nexI by blast

lemma sfPf_SucE: "sfPf x y = Suc r \<Longrightarrow> (\<And>P H c. r = 0 \<Longrightarrow> P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<Longrightarrow> \<lbrace>P\<rbrace> \<le> y \<Longrightarrow> p) \<Longrightarrow> p"
  using sfPf_def by auto

lemma sfPf_mono: assumes r: "sfPf x y = Suc r" and z: "y \<le> z" shows "sfPf x z = Suc r"
proof -
  have eq1: "sfPf x y = 1" using r sfPf_SucE by auto
  then have "\<exists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> y" using sfPf_1_iff_ex by blast
  then have "\<exists>P H c. P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<and> \<langle>\<lbrace>H\<rbrace>,\<lbrace>c\<rbrace>\<rangle> = x \<and> \<lbrace>P\<rbrace> \<le> z" using order_trans z by blast
  then show ?thesis using eq1 prf_fun_rep.sfPf_1_iff_ex r by presburger
qed

lemma sflocked_sfPf: "sflocked sfPf" using sfPf_mono sflocked_def by blast

end

(* a locale that assumes some term constructor tcPv represents proof search function sfPf *)
locale ga_sfPf_rep = prf_fun_rep +
  fixes tcPv :: "tc2"
  assumes sfPf_sfde_rep: "pr2_rep sfPf tcPv"

(* same for the unconditional proof search function *)
locale ga_sfPu_rep = prf_fun_rep +
  fixes tcPu :: "tc2"
  assumes sfPu_rep: "pr2_rep sfPu tcPu"
*)


section "If-then-else conditional evaluation built on tcPu and if-zero-else"

(* use sfPf to construct a non-primitive if-then-else construct taking a formula condition *)
(*locale sfIf_rep = sfPf_sfde_complete + trm_ifz + ga_ifz_eqI + refutes_wff *)
context sfPf_sfde_complete
begin

(* define if-then-else based on its step function *)
definition trmIf :: tc3 ("_ \<^bold>? _ \<^bold>: _" [101,100,100] 100) where
  "c \<^bold>? a \<^bold>: b \<equiv> tc1Pu (\<^bold>n\<lbrace>c\<rbrace>) \<^bold>\<zero>\<^bold>? b \<^bold>: a" 

lemma
  assumes c: "entails \<emptyset> c" and a: "\<emptyset> \<turnstile> a \<^bold>N" and b: "wft b"
  shows "\<emptyset> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= a"
proof -
  have "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>c\<rbrace>) \<^bold>= \<^bold>1"
    by (metis c sfPf_sfde_consistent_axioms sfPf_sfde_consistent_rep.entails_tc1PuI
        sfPf_sfde_consistent_rep_def sfPf_sfde_rep_axioms)
  then have "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>c\<rbrace>) \<^bold>\<noteq> \<^bold>0" by (simp add: ir_eq_suc_ne0 trm1_def)
  then show "\<emptyset> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= a" by (simp add: a b ir_nat_ifz_eqI2 trmIf_def)
qed

lemma
  assumes c: "refutes \<emptyset> c" and a: "wft a" and b: "\<emptyset> \<turnstile> b \<^bold>N"
  shows "\<emptyset> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= b"
proof -
  have "wff c" using c refutes_wff by auto
  then have "\<emptyset> \<turnstile> tc1Pu (\<^bold>n\<lbrace>c\<rbrace>) \<^bold>= \<^bold>0"
    by (metis c sfPf_sfde_consistent_axioms sfPf_sfde_consistent_rep.intro
        sfPf_sfde_consistent_rep.refutes_tc1PuI sfPf_sfde_rep_axioms)
  then show "\<emptyset> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= b" by (simp add: a b ir_nat_ifz_eqI1 trmIf_def)
qed

end


section "Logical negation"

context sfPf_sfde
begin

(* sfPneg is a step function taking a coded terms x=\<lbrace>p\<rbrace> and a step count y,
   and computing the coded result of the negation of p *)
definition sfPneg :: n2f where
  "sfPneg x y \<equiv> case sfPu x y of 0 \<Rightarrow> 0 | Suc r \<Rightarrow> Suc (1-r)"

lemma n2pr_sfPneg: "n2pr sfPneg"
proof -
  define f' where "f' \<equiv> \<lambda>x y. if sfPu x y = 0 then 0 else Suc (1-(sfPu x y-1))"
  have "\<And>x y. sfPneg x y = f' x y" by (simp add: f'_def Nitpick.case_nat_unfold sfPneg_def)
  then have eq: "sfPneg = f'" by auto
  have "n2pr f'" by (auto simp: f'_def n2pr_sfPu)
  then show "n2pr sfPneg" by (simp add: eq)
qed

lemma sfPneg_le: "sfPneg x y \<le> Suc 1"
  by (simp add: nat.case_eq_if sfPneg_def)

(* case-analysis elimination rule for how sfPneg can produce results from sfPu.
   note that the binary decision rule for sfPf doesn't exclude the underlying function
   from ever yielding a nonbinary result; it only requires that the *decisive*
   (i.e., first nonzero) result is binary. *)
lemma sfPnegE:
  assumes r: "sfPneg x y = r" and
          h0: "r = 0 \<Longrightarrow> sfPu x y = 0 \<Longrightarrow> P" and
          hb1: "r = Suc 1 \<Longrightarrow> sfPu x y = Suc 0 \<Longrightarrow> P" and
          hb0: "\<And>b. r = Suc 0 \<Longrightarrow> sfPu x y > Suc 0 \<Longrightarrow> P"
  shows "P"
proof (cases "sfPu x y = 0")
  show "sfPu x y = 0 \<Longrightarrow> P" using h0 r sfPneg_def by auto
  assume ne0: "sfPu x y \<noteq> 0"
  show "P"
  proof (cases "sfPu x y = Suc 0")
    show "sfPu x y = Suc 0 \<Longrightarrow> P" using hb1 r sfPneg_def by auto
  next
    assume "sfPu x y \<noteq> Suc 0"
    then have gt: "sfPu x y > Suc 0" using ne0 by auto
    then have "r = Suc 0"
      by (metis (lifting) One_nat_def Suc_le_D diff_is_0_eq' less_Suc_eq_le nat.case_eq_if nat.sel(2) ne0
          not_less_eq r sfPneg_def)
    then show "P" by (simp add: gt hb0)
  qed
qed

lemma sfPneg_0: "sfPneg x y = 0 \<longleftrightarrow> sfPu x y = 0" by (simp add: nat.case_eq_if sfPneg_def)
lemma sfPneg_Suc0: "sfPneg x y = Suc 0 \<longleftrightarrow> sfPu x y > Suc 0"
  by (metis One_nat_def Suc_n_not_n less_irrefl_nat not_less0 sfPnegE)
lemma sfPneg_Suc1: "sfPneg x y = Suc 1 \<longleftrightarrow> sfPu x y = Suc 0"
  by (metis One_nat_def less_Suc_eq less_one linorder_neqE_nat nat_less_le sfPneg_0 sfPneg_Suc0
      sfPneg_le)

lemma sfde_sfPneg_le: "sfde sfPneg Hc r \<Longrightarrow> r \<le> 1"
  using sfPneg_le sfde_le by auto

lemma "sfde sfPneg Hc 1 \<or> sfde sfPneg Hc 0 \<or> sfnt sfPneg Hc"
  using le_eq_less_or_eq sfde_sfPneg_le sfnt_nex_sfde by auto

end

(* we need consistency to get much meaningful in the decision formulation *)
context sfPf_sfde_consistent
begin

lemma sfde_sfPneg_consistent: "wff c \<Longrightarrow> sfde sfPneg \<lbrace>c\<rbrace> 1 \<Longrightarrow> sfde sfPneg \<lbrace>c\<rbrace> 0 \<Longrightarrow> P"
  by (metis One_nat_def Suc_neq_Zero sfnt_nex_sfde sfonly_sfdeI sfonly_sfde_ne_sfntI)

lemma sfde_sfPneg_1: shows "sfde sfPneg \<lbrace>c\<rbrace> 1 \<longleftrightarrow> sfde sfPu \<lbrace>c\<rbrace> 0"
proof (intro iffI)
  assume "sfde sfPu \<lbrace>c\<rbrace> 0"
  then obtain y where y: "sfd sfPu \<lbrace>c\<rbrace> y 0" using sfde_def by blast
  then have "sfd sfPneg \<lbrace>c\<rbrace> y 1" using sfPneg_0 sfPneg_Suc1 sfd_def by force
  then show "sfde sfPneg \<lbrace>c\<rbrace> 1" using sfde_def by auto
next
  assume "sfde sfPneg \<lbrace>c\<rbrace> 1"
  then obtain y where y: "sfd sfPneg \<lbrace>c\<rbrace> y 1" using sfde_def by auto
  have "sfPneg \<lbrace>c\<rbrace> y = Suc 1" using sfd_def y by auto
  then have eqy: "sfPu \<lbrace>c\<rbrace> y = Suc 0" using sfPneg_Suc1 by auto
  have "\<forall>z<y. sfPneg \<lbrace>c\<rbrace> z = 0" using sfd_def y by blast
  then have lty: "\<forall>z<y. sfPu \<lbrace>c\<rbrace> z = 0" by (simp add: sfPneg_0)
  then have "sfd sfPu \<lbrace>c\<rbrace> y 0" using eqy sfd_def by blast
  then show "sfde sfPu \<lbrace>c\<rbrace> 0" using sfde_def by auto
qed

lemma sfde_sfPneg_0: assumes w: "wff c" shows "sfde sfPneg \<lbrace>c\<rbrace> 0 \<longleftrightarrow> sfde sfPu \<lbrace>c\<rbrace> 1"
proof (intro iffI)
  assume "sfde sfPu \<lbrace>c\<rbrace> 1"
  then obtain y where y: "sfd sfPu \<lbrace>c\<rbrace> y 1" using sfde_def by blast
  then have "sfd sfPneg \<lbrace>c\<rbrace> y 0" by (simp add: sfPneg_0 sfPneg_Suc0 sfd_def)
  then show "sfde sfPneg \<lbrace>c\<rbrace> 0" using sfde_def by auto
next
  assume "sfde sfPneg \<lbrace>c\<rbrace> 0"
  then obtain y where y: "sfd sfPneg \<lbrace>c\<rbrace> y 0" using sfde_def by auto
  have "\<forall>z<y. sfPneg \<lbrace>c\<rbrace> z = 0" using sfd_def y by blast
  then have lty: "\<forall>z<y. sfPu \<lbrace>c\<rbrace> z = 0" by (simp add: sfPneg_0)
  have "sfPneg \<lbrace>c\<rbrace> y = Suc 0" using sfd_def y by auto
  then have eqy: "sfPu \<lbrace>c\<rbrace> y > Suc 0" by (simp add: sfPneg_Suc0)
  show "sfde sfPu \<lbrace>c\<rbrace> 1"
  proof (cases "sfPu \<lbrace>c\<rbrace> y = Suc 1")
    assume "sfPu \<lbrace>c\<rbrace> y = Suc 1"
    then have "sfd sfPu \<lbrace>c\<rbrace> y 1" by (simp add: lty sfd_def)
    then show "sfde sfPu \<lbrace>c\<rbrace> 1" using sfde_def by auto
  next
    assume "sfPu \<lbrace>c\<rbrace> y \<noteq> Suc 1"
    then have "sfPu \<lbrace>c\<rbrace> y > Suc 1" using eqy by linarith
    then obtain r where "sfPu \<lbrace>c\<rbrace> y = Suc r" and r: "r > 1" using Suc_less_eq2 by auto
    then have "sfd sfPu \<lbrace>c\<rbrace> y r" using lty sfd_def by auto
    then have "sfde sfPu \<lbrace>c\<rbrace> r" using sfde_def by auto
    then show "sfde sfPu \<lbrace>c\<rbrace> 1" by (meson linorder_not_le r sfde_sfPu_r w) (* contradiction *)
  qed
qed

lemma sfde_sfPneg_b: assumes w: "wff c" shows "sfde sfPneg \<lbrace>c\<rbrace> \<lbrace>b\<rbrace> \<longleftrightarrow> sfde sfPu \<lbrace>c\<rbrace> \<lbrace>\<not>b\<rbrace>"
  by (metis encode_boolE sfde_sfPneg_0 sfde_sfPneg_1 w)

lemma sfde_sfPneg_0_entails: "wff p \<Longrightarrow> sfde sfPneg \<lbrace>p\<rbrace> 0 \<longleftrightarrow> entails \<emptyset> p"
  using sfde_sfPneg_0 sfde_sfPu_1 by auto

lemma sfde_sfPneg_1_refutes: "wff p \<Longrightarrow> sfde sfPneg \<lbrace>p\<rbrace> 1 \<longleftrightarrow> refutes \<emptyset> p"
  using sfde_sfPneg_1 sfde_sfPu_0 by auto

end


context sfPf_sfe
begin

lemma sfPneg_0I: "sfPu x y = 0 \<Longrightarrow> sfPneg x y = 0" by (simp add: sfPneg_def)
lemma sfPneg_Suc0I: "sfPu x y = Suc 1 \<Longrightarrow> sfPneg x y = Suc 0" by (simp add: sfPneg_def)
lemma sfPneg_Suc1I: "sfPu x y = Suc 0 \<Longrightarrow> sfPneg x y = Suc 1" by (simp add: sfPneg_def)
lemma sfPneg_SucIb: "sfPu x y = Suc \<lbrace>b\<rbrace> \<Longrightarrow> sfPneg x y = Suc \<lbrace>\<not>b\<rbrace>"
  by (metis encode_boolE sfPneg_Suc0I sfPneg_Suc1I)

lemma sfPneg_nz: "sfPneg x y \<noteq> 0 \<Longrightarrow> (sfPneg x y = Suc 1 \<and> sfPu x y = Suc 0) \<or>
                                      (sfPneg x y = Suc 0 \<and> sfPu x y = Suc 1)"
  by (metis One_nat_def Suc_le_D Zero_neq_Suc le_Suc_eq not0_implies_Suc sfPneg_0 sfPneg_Suc0I
      sfPneg_Suc1I sfPu_Suc_lt)
lemma sfPneg_Suc0: "sfPneg x y = Suc 0 \<longleftrightarrow> sfPu x y = Suc 1"
  by (metis old.nat.distinct(2) sfPneg_Suc0I sfPneg_nz)
lemma sfPneg_Suc1: "sfPneg x y = Suc 1 \<longleftrightarrow> sfPu x y = Suc 0"
  by (metis Zero_not_Suc sfPneg_Suc1I sfPneg_nz)

lemma sfPneg_0E: "sfPneg x y = 0 \<Longrightarrow> (sfPu x y = 0 \<Longrightarrow> P) \<Longrightarrow> (sfPu x y > Suc 1 \<Longrightarrow> P) \<Longrightarrow> P"
  by (meson sfPneg_0)
lemma sfPneg_nzE: "sfPneg x y \<noteq> 0 \<Longrightarrow>
                   (sfPneg x y = Suc 1 \<Longrightarrow> sfPu x y = Suc 0 \<Longrightarrow> P) \<Longrightarrow>
                   (sfPneg x y = Suc 0 \<Longrightarrow> sfPu x y = Suc 1 \<Longrightarrow> P) \<Longrightarrow> P"
  using sfPneg_nz by blast

lemma sfe_sfPneg_1: "sfe sfPneg x 1 \<longleftrightarrow> sfe sfPu x 0"
  by (metis Zero_neq_Suc sfPneg_Suc1I sfPneg_nz sfe_def)
lemma sfe_sfPneg_0: "sfe sfPneg x 0 \<longleftrightarrow> sfe sfPu x 1"
  by (metis One_nat_def sfPneg_Suc0I sfPneg_nzE sfe_def zero_neq_one)
lemma sfe_sfPneg: "sfe sfPneg x \<lbrace>b\<rbrace> \<longleftrightarrow> sfe sfPu x \<lbrace>\<not>b\<rbrace>"
  by (metis encode_boolE sfe_sfPneg_0 sfe_sfPneg_1)
lemma sfe_sfPneg_le: "sfe sfPneg x r \<Longrightarrow> r \<le> 1"
proof (elim sfeE)
  fix y
  show "sfPneg x y = Suc r \<Longrightarrow> r \<le> 1"
  proof (cases "sfPneg x y = 0", simp)
    show "sfPneg x y = Suc r \<Longrightarrow> sfPneg x y \<noteq> 0 \<Longrightarrow> r \<le> 1"
      by (metis One_nat_def Suc_diff_1 Zero_not_Suc less_eq_Suc_le linorder_linear old.nat.inject
          sfPneg_nz)
  qed
qed

lemma sfes_sfPneg_subset_binary: "sfes sfPneg x \<subseteq> {0,1}"
  using sfe_sfPneg_le sfes_subset_binary by presburger

lemma sfes_sfPneg_subset_0: "sfes sfPneg x \<subseteq> {0} \<longleftrightarrow> sfes sfPu x \<subseteq> {1}"
proof (intro iffI)
  show "sfes sfPneg x \<subseteq> {0} \<Longrightarrow> sfes sfPu x \<subseteq> {1}"
    using sfPu_binary sfe_sfPneg_1 sfes_subset_sng sfes_subset_upair by auto
  show "sfes sfPu x \<subseteq> {1} \<Longrightarrow> sfes sfPneg x \<subseteq> {0}"
    using sfe_sfPneg_1 sfes_sfPneg_subset_binary sfes_subset_sng sfes_subset_upair by auto
qed
lemma sfes_sfPneg_subset_1: "sfes sfPneg x \<subseteq> {1} \<longleftrightarrow> sfes sfPu x \<subseteq> {0}"
proof (intro iffI)
  show "sfes sfPneg x \<subseteq> {1} \<Longrightarrow> sfes sfPu x \<subseteq> {0}"
    using sfPu_binary sfe_sfPneg_0 sfes_subset_sng sfes_subset_upair by auto
  show "sfes sfPu x \<subseteq> {0} \<Longrightarrow> sfes sfPneg x \<subseteq> {1}"
    using sfe_sfPneg_0 sfes_sfPneg_subset_binary sfes_subset_sng sfes_subset_upair by auto
qed

lemma sfes_sfPneg_eq_empty: "sfes sfPneg x = {} \<longleftrightarrow> sfes sfPu x = {}"
proof (intro iffI)
  show "sfes sfPneg x = {} \<Longrightarrow> sfes sfPu x = {}"
    by (metis all_not_in_conv mem_Collect_eq sfe_sfPneg_0 sfes_def sfes_sfPneg_subset_0 singleton_iff
        subset_singleton_iff)
  show "sfes sfPu x = {} \<Longrightarrow> sfes sfPneg x = {}"
    by (metis sfe_sfPneg_1 sfes_empty_sfe sfes_sfPneg_subset_1 sfes_subset_sng)
qed

lemma sfes_sfPneg_eq_0: "sfes sfPneg x = {0} \<longleftrightarrow> sfes sfPu x = {1}"
proof (intro iffI)
  show "sfes sfPneg x = {0} \<Longrightarrow> sfes sfPu x = {1}"
    by (metis insert_not_empty sfe_sfPneg_0 sfes_empty_sfe sfes_sfPneg_subset_0 sfes_subset_upair
        subset_insertI subset_singleton_iff)
  show "sfes sfPu x = {1} \<Longrightarrow> sfes sfPneg x = {0}"
    by (metis insertI1 insert_absorb mem_Collect_eq sfe_sfPneg_0 sfes_def sfes_sfPneg_subset_0
        subset_singleton_iff)
qed
lemma sfes_sfPneg_eq_1: "sfes sfPneg x = {1} \<longleftrightarrow> sfes sfPu x = {0}"
proof (intro iffI)
  show "sfes sfPneg x = {1} \<Longrightarrow> sfes sfPu x = {0}"
    by (metis sfes_sfPneg_eq_0 sfes_sfPneg_subset_0 sfes_sfPneg_subset_1 subset_singleton_iff)
  show "sfes sfPu x = {0} \<Longrightarrow> sfes sfPneg x = {1}"
    by (metis sfes_sfPneg_eq_0 sfes_sfPneg_subset_0 sfes_sfPneg_subset_1 subset_singleton_iff)
qed

end

context sfPf_sfe_consistent
begin

(* in a consistent logic, logical negation preserves consistency *)
lemma sfes_sfPneg_or: "wff c \<Longrightarrow> sfes sfPneg \<lbrace>c\<rbrace> = {} \<or> sfes sfPneg \<lbrace>c\<rbrace> = {0} \<or> sfes sfPneg \<lbrace>c\<rbrace> = {1}"
  by (meson sfes_sfPneg_eq_0 sfes_sfPneg_eq_1 sfes_sfPneg_eq_empty sfes_sfPu_eq)

lemma sfes_sfPneg_subset_sng: "wff c \<Longrightarrow> sfes sfPneg \<lbrace>c\<rbrace> \<subseteq> {0} \<or> sfes sfPneg \<lbrace>c::trm\<rbrace> \<subseteq> {1}"
  using sfes_sfPneg_or by auto

lemma sfes_sfPneg_entails: "wff p \<Longrightarrow> sfes sfPneg \<lbrace>p\<rbrace> = {0} \<longleftrightarrow> entails \<emptyset> p"
  by (metis insert_not_empty sfPu_sfe1 sfe_sfPneg_0 sfes_empty_sfe sfes_memb sfes_sfPneg_or
      singletonD)

lemma sfes_sfPneg_refutes: "wff p \<Longrightarrow> sfes sfPneg \<lbrace>p\<rbrace> = {1} \<longleftrightarrow> refutes \<emptyset> p"
  by (metis empty_iff equals0I insert_not_empty sfPu_sfe0 sfe_sfPneg_1 sfes_memb sfes_sfPneg_or
      singletonD)

lemma sfde_sfPneg_or: "wff p \<Longrightarrow> sfde sfPneg \<lbrace>p\<rbrace> \<lbrace>True\<rbrace> \<or> sfde sfPneg \<lbrace>p\<rbrace> \<lbrace>False\<rbrace> \<or> sfnt sfPneg \<lbrace>p\<rbrace>"
  by (metis encode_boolE sfes_empty_sfnt sfes_sfPneg_or sfes_sng_sfde)

end

locale sfPf_sfde_neg_rep = sfPf_sfde_complete + 
  fixes tcPneg :: tc1
  assumes rep_sfde_Pneg: "rep_sfde sfPneg tcPneg"
    and   wft1_tcPneg: "wft1 tcPneg"
begin

(* logical negation is just general-recursive evaluation of the step function *)
definition trmNeg :: tc1 ("\<^bold>\<not>_" [140] 140) where "\<^bold>\<not>p \<equiv> tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1"

lemma istc_tcPneg: "istc1 tcPneg" using rep_sfde_def rep_sfde_Pneg by blast
lemma rep_tcPneg: "sfde sfPneg x r \<longleftrightarrow> \<emptyset> \<turnstile> tcPneg (\<^bold>nx) \<^bold>= \<^bold>nr" by (meson rep_sfdeE rep_sfde_Pneg)

sublocale trm_neg_istc
proof (unfold_locales)
  show "istc1 trmNeg"
    oops

lemma tcpNeg_wff [simp]: "wft (tcPneg a) \<longleftrightarrow> wft a" using wft1_def wft1_tcPneg by force
lemma trmNeg_wff [simp]: "wff (\<^bold>\<not>p)" by (unfold trmNeg_def, simp)

lemma tcPneg_entails_0_iff_refutes_1:
  shows "entails \<emptyset> (tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0) \<longleftrightarrow> refutes \<emptyset> (tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1)"
proof -
  have "sfde sfPneg \<lbrace>p\<rbrace> 1 \<or> sfde sfPneg \<lbrace>p\<rbrace> 0 \<or> sfnt sfPneg \<lbrace>p\<rbrace>"
    using le_eq_less_or_eq sfde_sfPneg_le sfnt_nex_sfde by auto
  then show ?thesis
    using entails_0_iff_refutes_1 rep_sfde_Pneg by blast
qed

(* works fine in the sf_provabool formulation but probably not needed 
lemma shows "provabool \<emptyset> (\<^bold>\<not>p) b \<longleftrightarrow> \<emptyset> \<turnstile> tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>n\<lbrace>b\<rbrace>"
proof (cases b)
  assume b: "b"
  then have "provabool \<emptyset> (\<^bold>\<not>p) b \<longleftrightarrow> \<emptyset> \<turnstile> \<^bold>\<not>p" by (simp add: provabool_True)
  also have "... \<longleftrightarrow> \<emptyset> \<turnstile> tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1" by (simp add: trmNeg_def)
  finally show "provabool \<emptyset> (\<^bold>\<not>p) b \<longleftrightarrow> \<emptyset> \<turnstile> tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>n\<lbrace>b\<rbrace>"
    by (simp add: b encode_bool_true trm1_def)
next
  assume nb: "\<not>b"
  then have "provabool \<emptyset> (\<^bold>\<not>p) b \<longleftrightarrow> refutes \<emptyset> (tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1)"
    by (simp add: provabool_False trmNeg_def)
  also have "... \<longleftrightarrow> entails \<emptyset> (tcPneg (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0)"
    using tcPneg_entails_0_iff_refutes_1 by force
  finally show ?thesis
    by (simp add: encode_bool_false nb)
qed
*)

lemma assumes w: "wff p" shows "entails \<emptyset> (\<^bold>\<not>p) \<longleftrightarrow> refutes \<emptyset> p"
proof (intro iffI)
  assume "entails \<emptyset> (\<^bold>\<not>p)"
  then have "sfde sfPneg \<lbrace>p\<rbrace> 1" by (simp add: rep_tcPneg trmNeg_def trm_nat_cons.trm1_def)
  then show "refutes \<emptyset> p"  using sfde_sfPneg_1_refutes w by auto
next
  assume "refutes \<emptyset> p"
  then have "sfde sfPneg \<lbrace>p\<rbrace> 1" using sfde_sfPneg_1_refutes w by auto
  then show "\<emptyset> \<turnstile> \<^bold>\<not>p" by (simp add: rep_tcPneg trmNeg_def trm_nat_cons.trm1_def)
qed

lemma assumes w: "wff p" shows "refutes \<emptyset> (\<^bold>\<not>p) \<longleftrightarrow> entails \<emptyset> p"
proof (intro iffI)
  assume "refutes \<emptyset> (\<^bold>\<not>p)"
  then have "sfde sfPneg \<lbrace>p\<rbrace> 0"
    by (simp add: tcPneg_entails_0_iff_refutes_1 rep_tcPneg trmNeg_def w)
  then show "entails \<emptyset> p" by (simp add: sfde_sfPneg_0_entails w)
next
  assume "entails \<emptyset> p"
  then have "sfde sfPneg \<lbrace>p\<rbrace> 0" by (simp add: sfde_sfPneg_0_entails w)
  then show "refutes \<emptyset> (\<^bold>\<not>p)" by (simp add: tcPneg_entails_0_iff_refutes_1 rep_tcPneg trmNeg_def w)
qed

(* the logic is consistent in the traditional sense with respect to logical negation *)
sublocale consistent_logic entails trmNeg
proof (unfold_locales)
  show "entails_neg.consistent (\<turnstile>) trmNeg \<emptyset>"
    by (metis consistent_eq_def consistent_eq_empty entails_neg.consistent_def entails_wff
        local.trm_num_0 refutes_eq rep_tcPneg sfde_sfPneg_0_entails tcPneg_entails_0_iff_refutes_1
        trmNeg_def)
qed

sublocale model_neg val vtrue vfalse trmNeg
proof (unfold_locales)
  fix A a
  show "tbool A (\<^bold>\<not>a) \<longleftrightarrow> tbool A a"
  proof (intro iffI)
    show "tbool A (\<^bold>\<not>a) \<Longrightarrow> tbool A a"
      oops

end


section "Logical disjunction"

context sfPf_sfde_consistent
begin

(* sfPor is a step function taking a pair of coded terms x=\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> and a step count y,
   and deciding the coded result of their grounded logical disjunction, if any. *)
definition sfPor1 :: n2f where  (* the true-producing side of disjunction *)
  "sfPor1 \<equiv> sfpar (sfonly (\<lambda>x. sfPu (cpx x)) 1) (sfonly (\<lambda>x. sfPu (cpy x)) 1)"
definition sfPor0 :: n2f where  (* the false-producing side of disjunction *)
  "sfPor0 \<equiv> sfonly2 (\<lambda>x. sfPu (cpx x)) (\<lambda>x. sfPu (cpy x)) 0"
definition sfPor :: n2f where
  "sfPor \<equiv> sfpar sfPor1 sfPor0"

lemma n2pr_sfPor: "n2pr sfPor"
  by (unfold sfPor_def sfPor1_def sfPor0_def, auto)

lemma sfpd_sfPor1: "sfpd sfPor1 pq 1" by (simp add: sfPor1_def sfonly_sfpd sfpar_sfpdI)
lemma sfpd_sfPor0: "sfpd sfPor0 pq 0" by (simp add: sfPor0_def sfonly2_sfpd)

lemma sfde_sfPor1: "sfde sfPor1 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1 \<longleftrightarrow> sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1"
proof (intro iffI)
  show "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1 \<Longrightarrow> sfde sfPor1 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
  proof (elim disjE)
    assume "sfde sfPu \<lbrace>p\<rbrace> 1"
    then have p1: "sfde (\<lambda>x. sfPu (cpx x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1" by (simp add: sfd_def sfde_def)
    show "sfde sfPor1 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
      using p1 sfPor1_def sfonly_sfdeI sfonly_sfpd sfpar_sfde_sfpdI1 by auto
  next
    assume "sfde sfPu \<lbrace>q\<rbrace> 1"
    then have q1: "sfde (\<lambda>x. sfPu (cpy x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1" by (simp add: sfd_def sfde_def)
    show "sfde sfPor1 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
      using q1 sfPor1_def sfonly_sfdeI sfonly_sfpd sfpar_sfde_sfpdI2 by auto
  qed
next
  assume or1: "sfde sfPor1 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
  then have "sfde (sfonly (\<lambda>x. sfPu (cpx x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1 \<or>
             sfde (sfonly (\<lambda>x. sfPu (cpy x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
    using sfPor1_def sfpar_sfde_or by auto
  then show "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1"
  proof (elim disjE)
    assume "sfde (sfonly (\<lambda>x. sfPu (cpx x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
    then have "sfde (\<lambda>x. sfPu (cpx x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1" using sfonly_sfdeE by blast
    then have "sfde sfPu \<lbrace>p\<rbrace> 1" by (simp add: sfd_def sfde_def)
    then show "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1" by simp
  next
    assume "sfde (sfonly (\<lambda>x. sfPu (cpy x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
    then have "sfde (\<lambda>x. sfPu (cpy x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1" using sfonly_sfdeE by blast
    then have "sfde sfPu \<lbrace>q\<rbrace> 1" by (simp add: sfd_def sfde_def)
    then show "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1" by simp
  qed
qed

lemma sfde_sfPor0: "sfde sfPor0 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0 \<longleftrightarrow> sfde sfPu \<lbrace>p\<rbrace> 0 \<and> sfde sfPu \<lbrace>q\<rbrace> 0"
proof (intro iffI)
  assume pq0: "sfde sfPu \<lbrace>p\<rbrace> 0 \<and> sfde sfPu \<lbrace>q\<rbrace> 0"
  have p0: "sfde (\<lambda>x. sfPu (cpx x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0" using pq0 sfd_def sfde_def by auto
  have q0: "sfde (\<lambda>x. sfPu (cpy x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0" using pq0 sfd_def sfde_def by auto
  show "sfde sfPor0 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0" by (simp add: p0 q0 sfPor0_def sfonly2_sfdeI)
next
  assume pq0: "sfde sfPor0 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0"
  have "sfde (\<lambda>x. sfPu (cpx x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0" using pq0 sfPor0_def sfonly2_sfde_iff by auto
  then have p0: "sfde sfPu \<lbrace>p\<rbrace> 0" by (simp add: sfd_def sfde_def)
  have "sfde (\<lambda>x. sfPu (cpy x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0" using pq0 sfPor0_def sfonly2_sfde_iff by auto
  then have q0: "sfde sfPu \<lbrace>q\<rbrace> 0" by (simp add: sfd_def sfde_def)
  show "sfde sfPu \<lbrace>p\<rbrace> 0 \<and> sfde sfPu \<lbrace>q\<rbrace> 0" by (simp add: p0 q0)
qed

lemma sfde_sfPor_1: "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1 \<longleftrightarrow> sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1"
proof (intro iffI)
  assume "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
  then have "sfde (sfonly (\<lambda>x. sfPu (cpx x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1 \<or>
             sfde (sfonly (\<lambda>x. sfPu (cpy x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
    by (metis One_nat_def Zero_not_Suc n_not_Suc_n sfPor0_def sfPor1_def sfPor_def sfdeE
        sfonly2_ne0_eqr sfpar_sfde_or)
  then show "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1"
  proof (elim disjE)
    assume "sfde (sfonly (\<lambda>x. sfPu (cpx x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
    then have "sfde sfPu \<lbrace>p\<rbrace> 1" by (smt (z3) cpair_cpx_simp sfdeE sfdeI sfonly_sfdeE)
    then show "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1" by simp
  next
    assume "sfde (sfonly (\<lambda>x. sfPu (cpy x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
    then have "sfde sfPu \<lbrace>q\<rbrace> 1" by (smt (z3) cpair_cpy_simp sfdeE sfdeI sfonly_sfdeE)
    then show "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1" by simp
  qed
next
  assume "sfde sfPu \<lbrace>p\<rbrace> 1 \<or> sfde sfPu \<lbrace>q\<rbrace> 1"
  then show "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
  proof (elim disjE)
    assume p1: "sfde sfPu \<lbrace>p\<rbrace> 1"
    then have "sfde (sfonly (\<lambda>x. sfPu (cpx x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
      using sfd_def sfde_def sfonly_sfdeI by auto
    then have "sfde (\<lambda>x. sfPu (cpx x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1" using sfonly_sfdeE by blast
    then show "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
      using p1 sfPor0_def sfPor_def sfde_sfPor1 sfonly2_sfde_ne_sfntI1 sfpar_sfnt_sfdeI2 by auto
  next
    assume q1: "sfde sfPu \<lbrace>q\<rbrace> 1"
    then have "sfde (sfonly (\<lambda>x. sfPu (cpy x)) 1) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
      using sfd_def sfde_def sfonly_sfdeI by auto
    then have "sfde (\<lambda>x. sfPu (cpy x)) \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1" using sfonly_sfdeE by blast
    then show "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
      using q1 sfPor0_def sfPor_def sfde_sfPor1 sfonly2_sfde_ne_sfntI2 sfpar_sfnt_sfdeI2 by auto
  qed
qed

lemma sfde_sfPor_0: "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0 \<longleftrightarrow> sfde sfPu \<lbrace>p\<rbrace> 0 \<and> sfde sfPu \<lbrace>q\<rbrace> 0"
proof (intro iffI)
  assume "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0"
  then have "sfde sfPor0 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0"
    by (metis sfPor_def sfnt_nex_sfde sfonly2_sfdeI sfonly2_sfde_ne_sfntI1 sfpar_sfde_or sfpd_def
        sfpd_sfPor1 zero_neq_one)
  then show "sfde sfPu \<lbrace>p\<rbrace> 0 \<and> sfde sfPu \<lbrace>q\<rbrace> 0" using sfde_sfPor0 by blast
next
  assume "sfde sfPu \<lbrace>p\<rbrace> 0 \<and> sfde sfPu \<lbrace>q\<rbrace> 0"
  then have "sfde sfPor0 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0" using sfde_sfPor0 by blast
  then show "sfde sfPor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0"
    using sfPf_sfde_consistent.sfPor0_def sfPf_sfde_consistent.sfPor1_def sfPf_sfde_consistent_axioms
      sfPor_def sfonly2_sfde_iff sfonly_sfde_ne_sfntI sfpar_sfde_sfpdI2 sfpar_sfpdI sfpd_def
    by auto
qed

end

locale sfPf_sfde_or_rep = sfPf_sfde_complete +
  fixes tcPor :: tc1
  assumes rep_sfde_Por: "rep_sfde sfPor tcPor"
    and   wft1_tcPor: "wft1 tcPor"
begin

definition trmOr :: tc2 (infixr "\<^bold>\<or>" 130) where "p \<^bold>\<or> q \<equiv> tcPor (tcCpair (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n\<lbrace>q\<rbrace>)) \<^bold>= \<^bold>1"

lemma istc_tcPor: "istc1 tcPor" using rep_sfde_def rep_sfde_Por by blast
lemma rep_tcPor: "sfde sfPor x r \<longleftrightarrow> \<emptyset> \<turnstile> tcPor (\<^bold>nx) \<^bold>= \<^bold>nr" by (meson rep_sfdeE rep_sfde_Por)

lemma tcpOr_wff [simp]: "wft (tcPor a) \<longleftrightarrow> wft a" using wft1_def wft1_tcPor by force
lemma trmOr_wff [simp]: "wff (p \<^bold>\<or> q)"
  by (metis Arithmetic.trm_nat_cons.trm_num_0 Arithmetic.trm_nat_cons.trm_num_suc One_nat_def
      ax_tcCpair_eq entails_wff rep_tcPor sfde_sfPor_1 sfde_sfPu_1 trmOr_def trm_nat_cons.trm1_def
      well_formed_term.wft1_def wff_trmEq wft1_tcPor)

lemma sfde_sfPor_or: "sfde sfPor pq 1 \<or> sfde sfPor pq 0 \<or> sfnt sfPor pq"
  by (metis sfPor_def sfnt_nex_sfde sfonly2_sfde_iff sfonly2_sfde_ne_sfntI1 sfpar_sfde_or sfpd_def
      sfpd_sfPor0 sfpd_sfPor1)

lemma tcPor_entails_0_iff_refutes_1:
  shows "entails \<emptyset> (tcPor (\<^bold>npq) \<^bold>= \<^bold>0) \<longleftrightarrow> refutes \<emptyset> (tcPor (\<^bold>npq) \<^bold>= \<^bold>1)"
proof -
  have "sfde sfPor pq 1 \<or> sfde sfPor pq 0 \<or> sfnt sfPor pq" by (rule sfde_sfPor_or)
  then show ?thesis using entails_0_iff_refutes_1 rep_sfde_Por by blast
qed

lemma tcPor_eq0_iff_ne1:
  shows "\<emptyset> \<turnstile> tcPor (\<^bold>npq) \<^bold>= \<^bold>0 \<longleftrightarrow> \<emptyset> \<turnstile> tcPor (\<^bold>npq) \<^bold>\<noteq> \<^bold>1"
  by (simp add: refutes_eq tcPor_entails_0_iff_refutes_1)

lemma tcPor_tcCpair_eq_iff: "\<emptyset> \<turnstile> tcPor (tcCpair (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n\<lbrace>q\<rbrace>)) \<^bold>= \<^bold>1 \<longleftrightarrow> \<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>1"
proof (intro ax_tcCpair_subs)
  show "sub1_dist1 (\<lambda>a. tcPor a \<^bold>= \<^bold>1)"
    by (simp add: istc1_sub1_distE istc_tcPor sub1_dist1I trm1_def)
  show "wfp1 (\<lambda>a. tcPor a \<^bold>= \<^bold>1)"
    using trmOr_def trmOr_wff wfp1_def by fastforce
qed

lemma tcPor_tcCpair_ne_iff: "\<emptyset> \<turnstile> tcPor (tcCpair (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n\<lbrace>q\<rbrace>)) \<^bold>\<noteq> \<^bold>1 \<longleftrightarrow> \<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>\<noteq> \<^bold>1"
proof (intro ax_tcCpair_subs)
  show "sub1_dist1 (\<lambda>a. tcPor a \<^bold>\<noteq> \<^bold>1)"
    by (simp add: istc1_sub1_distE istc_tcPor sub1_dist1I trm1_def)
  show "wfp1 (\<lambda>a. tcPor a \<^bold>\<noteq> \<^bold>1)"
    using trmOr_def trmOr_wff wfp1_def by fastforce
qed

lemma tcPor_1_iff:
  shows "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>1 \<longleftrightarrow> \<emptyset> \<turnstile> p \<^bold>\<or> q"
proof (intro iffI)
  assume "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>1"
  then have "\<emptyset> \<turnstile> tcPor (tcCpair (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n\<lbrace>q\<rbrace>)) \<^bold>= \<^bold>1" by (simp add: tcPor_tcCpair_eq_iff)
  then show "\<emptyset> \<turnstile> p \<^bold>\<or> q" by (simp add: trmOr_def)
next
  assume "\<emptyset> \<turnstile> p \<^bold>\<or> q"
  then have "\<emptyset> \<turnstile> tcPor (tcCpair (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n\<lbrace>q\<rbrace>)) \<^bold>= \<^bold>1" by (simp add: trmOr_def)
  then show "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>1" by (simp add: tcPor_tcCpair_eq_iff)
qed

lemma tcPor_0_iff:
  shows "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>0 \<longleftrightarrow> refutes \<emptyset> (p \<^bold>\<or> q)"
proof (intro iffI)
  assume "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>0"
  then have "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>\<noteq> \<^bold>1" by (simp add: tcPor_eq0_iff_ne1)
  then have "\<emptyset> \<turnstile> tcPor (tcCpair (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n\<lbrace>q\<rbrace>)) \<^bold>\<noteq> \<^bold>1" by (simp add: tcPor_tcCpair_ne_iff)
  then show "refutes \<emptyset> (p \<^bold>\<or> q)" by (simp add: refutes_eq trmOr_def)
next
  assume "refutes \<emptyset> (p \<^bold>\<or> q)"
  then have "\<emptyset> \<turnstile> tcPor (tcCpair (\<^bold>n\<lbrace>p\<rbrace>) (\<^bold>n\<lbrace>q\<rbrace>)) \<^bold>\<noteq> \<^bold>1" by (simp add: refutes_eq trmOr_def)
  then have "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>\<noteq> \<^bold>1" by (simp add: tcPor_tcCpair_ne_iff)
  then show "\<emptyset> \<turnstile> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>0" by (simp add: tcPor_eq0_iff_ne1)
qed

lemma tcPor_entails_iff:
  assumes wp: "wff p" and wq: "wff q"
  shows "entails \<emptyset> (p \<^bold>\<or> q) \<longleftrightarrow> entails \<emptyset> p \<or> entails \<emptyset> q"
proof (intro iffI)
  show "\<emptyset> \<turnstile> p \<or> \<emptyset> \<turnstile> q \<Longrightarrow> \<emptyset> \<turnstile> p \<^bold>\<or> q"
    by (metis One_nat_def local.trm_num_0 local.trm_num_suc rep_tcPor sfde_sfPor_1 sfde_sfPu_1
        tcPor_1_iff trm1_def wp wq)
  show "\<emptyset> \<turnstile> p \<^bold>\<or> q \<Longrightarrow> \<emptyset> \<turnstile> p \<or> \<emptyset> \<turnstile> q"
    by (metis One_nat_def local.trm_num_0 local.trm_num_suc rep_tcPor sfde_sfPor_1 sfde_sfPu_1
        tcPor_1_iff trm1_def wp wq)
qed

lemma tcPor_refutes_iff:
  assumes wp: "wff p" and wq: "wff q"
  shows "refutes \<emptyset> (p \<^bold>\<or> q) \<longleftrightarrow> refutes \<emptyset> p \<and> refutes \<emptyset> q"
proof (intro iffI)
  show "refutes \<emptyset> p \<and> refutes \<emptyset> q \<Longrightarrow> refutes \<emptyset> (p \<^bold>\<or> q)"
    by (metis local.trm_num_0 rep_tcPor sfde_sfPor_0 sfde_sfPu_0 tcPor_0_iff wp wq)
  show "refutes \<emptyset> (p \<^bold>\<or> q) \<Longrightarrow> refutes \<emptyset> p \<and> refutes \<emptyset> q"
    by (metis local.trm_num_0 rep_tcPor sfde_sfPor_0 sfde_sfPu_0 tcPor_0_iff wp wq)
qed

end

context sfPf_sfe
begin

(* sfePor is a step enumeration taking a pair of coded terms x=\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> and a step count y,
   and enumerating the result of their grounded logical disjunction.
   The enumeration-based formulation is more powerful than the decision-based formulation
   but is incompatible because the underlying sfPu can enumerate additional results
   after the "decision" point (first result), which messes with the invariants we need
   in the decision-based formulation.  So the two formulations need to be separate. *)
definition sfePor1 :: n2f where  (* the true-producing side of disjunction *)
  "sfePor1 \<equiv> sfepar (sfeonly (\<lambda>x. sfPu (cpx x)) 1) (sfeonly (\<lambda>x. sfPu (cpy x)) 1)"
definition sfePor0 :: n2f where  (* the false-producing side of disjunction *)
  "sfePor0 \<equiv> sfeonly2 (\<lambda>x. sfPu (cpx x)) (\<lambda>x. sfPu (cpy x)) 0"
definition sfePor :: n2f where
  "sfePor \<equiv> sfepar sfePor1 sfePor0"


(* sfes enumeration analysis *)
lemma sfes_sfePor1_subset: "sfes sfePor1 pq \<subseteq> {1}"
  using sfePor1_def sfe_sfeonly_eq sfe_sfepar_or sfes_subset_sng by presburger
lemma sfes_sfePor0_subset: "sfes sfePor0 pq \<subseteq> {0}"
  by (simp add: sfePor0_def sfes_sfeonly2_subset)
lemma sfes_sfePor_subset: "sfes sfePor pq \<subseteq> {1,0}"
  using sfePor_def sfes_memb sfes_sfePor0_subset sfes_sfePor1_subset sfes_sfepar_memb_or sfes_subset_sng
  by fastforce

lemma sfes_sfePor1_eq1I: "sfes sfPu a = {1} \<or> sfes sfPu b = {1} \<Longrightarrow> sfes sfePor1 \<langle>a,b\<rangle> = {1}"
proof (elim disjE)
  assume "sfes sfPu a = {1}"
  then have "sfes (sfeonly (\<lambda>x. sfPu (cpx x)) 1) \<langle>a,b\<rangle> = {1}"
    by (metis cpair_cpx_simp sfeE sfeI sfes_memb sfes_sfeonly_sng singletonI)
  then show ?thesis
    using sfePor1_def sfes_sfePor1_subset sfes_sfepar_subset1 by fastforce
next
  assume "sfes sfPu b = {1}"
  then have "sfes (sfeonly (\<lambda>x. sfPu (cpy x)) 1) \<langle>a,b\<rangle> = {1}"
    by (metis cpair_cpy_simp sfeE sfeI sfes_memb sfes_sfeonly_sng singletonI)
  then show ?thesis
    using sfePor1_def sfes_sfePor1_subset sfes_sfepar_subset2 by fastforce
qed

lemma sfes_sfePor1_memb_eq1I: "1 \<in> sfes sfPu a \<or> 1 \<in> sfes sfPu b \<Longrightarrow> sfes sfePor1 \<langle>a,b\<rangle> = {1}"
proof (elim disjE)
  assume "1 \<in> sfes sfPu a"
  then have "1 \<in> sfes (sfeonly (\<lambda>x. sfPu (cpx x)) 1) \<langle>a,b\<rangle>"
    by (metis cpair_cpx_simp mem_Collect_eq sfe_def sfes_def sfes_sfeonly_sng singleton_iff)
  then show ?thesis
    by (metis empty_iff sfePor1_def sfes_sfePor1_subset sfes_sfeonly_empty sfes_sfeonly_sng
        sfes_sfepar_subset1 subset_antisym)
next
  assume "1 \<in> sfes sfPu b"
  then have "1 \<in> sfes (sfeonly (\<lambda>x. sfPu (cpy x)) 1) \<langle>a,b\<rangle>"
    by (metis cpair_cpy_simp mem_Collect_eq sfe_def sfes_def sfes_sfeonly_sng singleton_iff)
  then show ?thesis
    by (metis empty_iff sfePor1_def sfes_sfePor1_subset sfes_sfeonly_empty sfes_sfeonly_sng
        sfes_sfepar_subset2 subset_antisym)
qed

lemma sfes_sfePor1_memb_ntI: "1 \<notin> sfes sfPu a \<Longrightarrow> 1 \<notin> sfes sfPu b \<Longrightarrow> sfes sfePor1 \<langle>a,b\<rangle> = {}"
  by (simp add: sfePor1_def sfe_def sfepar_sfes sfes_memb sfes_sfeonly_empty)

lemma sfes_sfePor0_memb_eq0I: "0 \<in> sfes sfPu a \<Longrightarrow> 0 \<in> sfes sfPu b \<Longrightarrow> sfes sfePor0 \<langle>a,b\<rangle> = {0}"
  using sfePor0_def sfe_def sfes_memb sfes_sfeonly2_sng by force

lemma sfes_sfePor0_memb_ntI: "0 \<notin> sfes sfPu a \<or> 0 \<notin> sfes sfPu b \<Longrightarrow> sfes sfePor0 \<langle>a,b\<rangle> = {}"
  using sfePor0_def sfe_def sfes_def sfes_sfeonly2_empty by force

lemma sfes_sfePor0_eq0I: "sfes sfPu a = {0} \<Longrightarrow> sfes sfPu b = {0} \<Longrightarrow> sfes sfePor0 \<langle>a,b\<rangle> = {0}"
  using sfePor0_def sfe_def sfes_def sfes_sfeonly2_sng by auto

lemma sfes_sfePor_memb_1I: "1 \<in> sfes sfPu a \<or> 1 \<in> sfes sfPu b \<Longrightarrow> 1 \<in> sfes sfePor \<langle>a,b\<rangle>"
  by (simp add: sfePor_def sfes_sfePor1_memb_eq1I sfes_sfepar_membI1)

lemma sfes_sfePor_memb_0I: "0 \<in> sfes sfPu a \<Longrightarrow> 0 \<in> sfes sfPu b \<Longrightarrow> 0 \<in> sfes sfePor \<langle>a,b\<rangle>"
  by (simp add: sfePor_def sfes_sfePor0_memb_eq0I sfes_sfepar_membI2)

lemma sfes_sfePor_memb_ntI: "1 \<notin> sfes sfPu a \<Longrightarrow> 1 \<notin> sfes sfPu b \<Longrightarrow>
                            0 \<notin> sfes sfPu a \<or> 0 \<notin> sfes sfPu b \<Longrightarrow> sfes sfePor \<langle>a,b\<rangle> = {}"
  by (simp add: sfePor_def sfepar_sfes sfes_sfePor0_memb_ntI sfes_sfePor1_memb_ntI)

lemma sfes_sfePor_memb_1E: "1 \<in> sfes sfePor \<langle>a,b\<rangle> \<Longrightarrow>
                      (1 \<in> sfes sfPu a \<Longrightarrow> P) \<Longrightarrow> (1 \<in> sfes sfPu b \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis empty_iff insert_iff sfePor_def sfes_sfePor0_memb_eq0I sfes_sfePor1_memb_ntI
      sfes_sfePor_memb_ntI sfes_sfepar_memb_or)

lemma sfes_sfePor_memb_0E: "0 \<in> sfes sfePor \<langle>a,b\<rangle> \<Longrightarrow>
                      (0 \<in> sfes sfPu a \<Longrightarrow> 0 \<in> sfes sfPu b \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis One_nat_def empty_iff insert_iff n_not_Suc_n sfePor_def sfes_sfePor0_memb_ntI
      sfes_sfePor1_memb_eq1I sfes_sfePor_memb_ntI sfes_sfepar_memb_or)


(* sfde decision analysis - we can't get far without consistency *)
lemma sfde_sfePor_or: "sfde sfePor ab 1 \<or> sfde sfePor ab 0 \<or> sfnt sfePor ab"
  using in_mono sfde_or_sfnt sfde_subset_sfes sfes_sfePor_subset by fastforce

end

context sfPf_sfe_consistent
begin

lemma sfes_sfePor1_ntI: "sfes sfPu \<lbrace>p\<rbrace> \<noteq> {1} \<Longrightarrow> sfes sfPu \<lbrace>q\<rbrace> \<noteq> {1} \<Longrightarrow> wff p \<Longrightarrow> wff q
                        \<Longrightarrow> sfes sfePor1 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {}"
  using sfPf_sfe.sfPu_sfe1 sfes_sfePor1_memb_ntI sfPf_sfe_axioms
    sfPf_sfe_consistent.sfes_sfPu_entails sfPf_sfe_consistent_axioms sfes_memb by auto

lemma sfes_sfePor0_ntI: "sfes sfPu \<lbrace>p\<rbrace> \<noteq> {0} \<or> sfes sfPu \<lbrace>q\<rbrace> \<noteq> {0} \<Longrightarrow> wff p \<Longrightarrow> wff q
                        \<Longrightarrow> sfes sfePor0 \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {}"
  using sfPu_sfe0 sfes_memb sfes_sfePor0_memb_ntI sfes_sfPu_refutes by force

lemma sfes_sfePor_ntI: "sfes sfPu \<lbrace>p\<rbrace> \<noteq> {1} \<Longrightarrow> sfes sfPu \<lbrace>q\<rbrace> \<noteq> {1} \<Longrightarrow>
                       sfes sfPu \<lbrace>p\<rbrace> \<noteq> {0} \<or> sfes sfPu \<lbrace>q\<rbrace> \<noteq> {0} \<Longrightarrow> wff p \<Longrightarrow> wff q
                       \<Longrightarrow> sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {}"
  by (metis equals0D sfes_sfePor_memb_ntI sfes_sfPu_eq singleton_iff)

lemma sfes_sfePor_or: "wff p \<Longrightarrow> wff q
                      \<Longrightarrow> sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {1} \<or> sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {0} \<or> sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {}"
  by (metis (full_types) insert_commute sfe_sfPu_01E sfes_memb sfes_sfePor_memb_0E sfes_sfePor_memb_1E
      sfes_sfePor_subset subset_insert subset_singleton_iff)

end

locale sfPf_sfe_or_rep = sfPf_sfe_consistent + sfPf_sfde_complete +
  fixes tcPor :: tc1
  assumes rep_sfde_Por: "rep_sfde sfePor tcPor"
    and   wft1_tcPor: "wft1 tcPor"
begin

lemma entails_0_iff_refutes_1:
  assumes rep: "rep_sfde sf tc" and or: "sfde sf pq 1 \<or> sfde sf pq 0 \<or> sfnt sf pq"
  shows "entails \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>0) \<longleftrightarrow> refutes \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>1)"
proof (intro iffI)
  assume r: "refutes \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>1)"
  from or show "\<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
  proof (elim disjE)
    show "sfde sf pq 1 \<Longrightarrow> \<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
      by (metis One_nat_def consistent_ref_def consistent_ref_empty local.trm_num_0 local.trm_num_suc r
          rec_fun_rep.rep_sfdeE rep trm1_def)
  next
    show "sfde sf pq 0 \<Longrightarrow> \<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
      using rec_fun_rep.rep_sfde_def rep by force
  next
    show "sfnt sf pq \<Longrightarrow> \<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0"
      using entails_wff ne_ex r refutes_eq rep rep_sfde_sfnt by blast
  qed
next
  show "\<emptyset> \<turnstile> tc (\<^bold>npq) \<^bold>= \<^bold>0 \<Longrightarrow> refutes \<emptyset> (tc (\<^bold>npq) \<^bold>= \<^bold>1)"
    by (metis eq_num_ne ir_eq_suc_ne0 local.trm_num_0 local.trm_num_suc refutes_eq trm1_def)
qed


(* define the logical disjunction operator based on its step function *)
definition trmOr :: tc2 (infixr "\<^bold>\<or>" 130) where "p \<^bold>\<or> q \<equiv> tcPor (\<^bold>n\<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle>) \<^bold>= \<^bold>1"

lemma tcpor_wff [simp]: "wft (tcPor a) \<longleftrightarrow> wft a" using wft1_def wft1_tcPor by force
lemma trmOr_wff [simp]: "wff (p \<^bold>\<or> q)" by (unfold trmOr_def, simp)

lemma istc_tcPor: "istc1 tcPor" using rep_sfde_def rep_sfde_Por by blast
lemma rep_tcPor: "sfde sfePor x r \<longleftrightarrow> \<emptyset> \<turnstile> tcPor (\<^bold>nx) \<^bold>= \<^bold>nr" by (meson rep_sfdeE rep_sfde_Por)

lemma tcPor_entails_0_iff_refutes_1:
  shows "entails \<emptyset> (tcPor (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0) \<longleftrightarrow> refutes \<emptyset> (tcPor (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1)"
proof -
  have "sfde sfePor \<lbrace>p\<rbrace> 1 \<or> sfde sfePor \<lbrace>p\<rbrace> 0 \<or> sfnt sfePor \<lbrace>p\<rbrace>" using sfde_sfePor_or by auto
  then show ?thesis using entails_0_iff_refutes_1 rep_sfde_Por by blast
qed


lemma entails_tcPor:
  assumes wp: "wff p" and wq: "wff q"
  shows "entails \<emptyset> (p \<^bold>\<or> q) \<longleftrightarrow> entails \<emptyset> p \<or> entails \<emptyset> q"
proof (intro iffI)
  show "\<emptyset> \<turnstile> p \<or> \<emptyset> \<turnstile> q \<Longrightarrow> \<emptyset> \<turnstile> p \<^bold>\<or> q"
  proof (elim disjE)
    assume p: "\<emptyset> \<turnstile> p"
    then have eq1: "sfes sfPu \<lbrace>p\<rbrace> = {1}" using sfes_sfPu_entails wp by auto
    then have "sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {1}"
      by (metis empty_iff insertI1 sfes_sfePor0_memb_eq0I sfes_sfePor0_ntI sfes_sfePor_memb_0E
          sfes_sfePor_memb_1I sfes_sfePor_or wp wq)
    then show "entails \<emptyset> (p \<^bold>\<or> q)"
      by (metis One_nat_def local.trm_num_0 local.trm_num_suc rep_tcPor sfes_sng_sfde trm1_def
          trmOr_def)
  next
    assume q: "\<emptyset> \<turnstile> q"
    then have eq1: "sfes sfPu \<lbrace>q\<rbrace> = {1}" using sfes_sfPu_entails wq by auto
    then have "sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {1}"
      by (metis empty_iff insertI1 sfes_sfePor0_memb_eq0I sfes_sfePor0_ntI sfes_sfePor_memb_0E
          sfes_sfePor_memb_1I sfes_sfePor_or wp wq)
    then show "entails \<emptyset> (p \<^bold>\<or> q)"
      by (metis One_nat_def local.trm_num_0 local.trm_num_suc rep_tcPor sfes_sng_sfde trm1_def
          trmOr_def)
  qed
next
  assume "\<emptyset> \<turnstile> p \<^bold>\<or> q"
  then have "sfde sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 1"
    by (simp add: rep_tcPor trmOr_def trm_nat_cons.trm1_def)
  then have "sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {1}"
    by (metis empty_iff insert_iff insert_subset sfde_subset_sfes sfes_sfePor_or wp wq)
  then have "sfes sfPu \<lbrace>p\<rbrace> = {1} \<or> sfes sfPu \<lbrace>q\<rbrace> = {1}"
    by (metis empty_not_insert sfes_sfePor1_memb_eq1I sfes_sfePor1_ntI sfes_sfePor_memb_1E singletonI wp
        wq)
  then show "\<emptyset> \<turnstile> p \<or> \<emptyset> \<turnstile> q"
    using sfes_sfPu_entails wp wq by auto
qed

lemma refutes_tcPor:
  assumes wp: "wff p" and wq: "wff q"
  shows "refutes \<emptyset> (p \<^bold>\<or> q) \<longleftrightarrow> refutes \<emptyset> p \<and> refutes \<emptyset> q"
proof (intro iffI)
  assume "refutes \<emptyset> (p \<^bold>\<or> q)"
  then have "sfde sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0"
    by (metis entails_0_iff_refutes_1 local.trm_num_0 rep_sfde_Por rep_tcPor sfde_sfePor_or
        trmOr_def)
  then have "sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {0}"
    by (metis empty_iff insert_iff insert_subset sfde_subset_sfes sfes_sfePor_or wp wq)
  then have "sfes sfPu \<lbrace>p\<rbrace> = {0} \<and> sfes sfPu \<lbrace>q\<rbrace> = {0}"
    by (metis insertI1 sfPu_sfe0 sfes_memb sfes_sfePor_memb_0E sfes_sfPu_refutes wp wq)
  then show "refutes \<emptyset> p \<and> refutes \<emptyset> q"
    by (simp add: sfes_sfPu_refutes wp wq)
next
  assume "refutes \<emptyset> p \<and> refutes \<emptyset> q"
  then have "sfes sfPu \<lbrace>p\<rbrace> = {0} \<and> sfes sfPu \<lbrace>q\<rbrace> = {0}"
    using sfes_sfPu_refutes wp wq by force
  then have "sfes sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> = {0}"
    by (metis empty_iff insertI1 sfes_sfePor1_memb_eq1I sfes_sfePor1_ntI sfes_sfePor_memb_0I
        sfes_sfePor_memb_1E sfes_sfePor_or wp wq)
  then have "sfde sfePor \<langle>\<lbrace>p\<rbrace>,\<lbrace>q\<rbrace>\<rangle> 0"
    by (simp add: sfes_sng_sfde)
  then show "refutes \<emptyset> (p \<^bold>\<or> q)"
    by (metis Arithmetic.trm_nat_cons.trm_num_0 entails_0_iff_refutes_1 rep_sfde_Por rep_tcPor
        trmOr_def)
qed

end


section "If-then-else conditional evaluation"

context sfPf_sfde_consistent
begin

(* if-then-else statement expecting a coded boolean condition *)
definition sfIf :: n2f where
  "sfIf x y \<equiv> if sflock sfPu (cpx x) y = Suc 1 then sflock sfPu (cpx (cpy x)) y else
               if sflock sfPu (cpx x) y = Suc 0 then sflock sfPu (cpy (cpy x)) y else 0"

lemma sfIf_1_eq: "sflock sfPu c y = Suc 1 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> y = sflock sfPu a y"
  by (simp add: sfIf_def)
lemma sfIf_0_eq: "sflock sfPu c y = Suc 0 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> y = sflock sfPu b y"
  by (simp add: sfIf_def)

lemma sfIf_sucE: "sfIf \<langle>c,a,b\<rangle> y = Suc r \<Longrightarrow>
                  (sflock sfPu c y = Suc 1 \<Longrightarrow> sflock sfPu a y = Suc r \<Longrightarrow> P) \<Longrightarrow>
                  (sflock sfPu c y = Suc 0 \<Longrightarrow> sflock sfPu b y = Suc r \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis Zero_not_Suc cpair_cpx_simp cpair_cpy_simp sfIf_def)

lemma sfIf_1_ne0: "sfde sfPu c 1 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> y \<noteq> 0 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> y = sflock sfPu a y"
  by (metis Zero_not_Suc cpair_cpx_simp sfIf_1_eq sfIf_def sfpd_def sfpd_sflockE)
lemma sfIf_0_ne0: "sfde sfPu c 0 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> y \<noteq> 0 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> y = sflock sfPu b y"
  by (metis Zero_not_Suc cpair_cpx_simp sfIf_0_eq sfIf_def sfpd_def sfpd_sflockE)

lemma sfIf_ne0_c01: "sfIf \<langle>c,a,b\<rangle> y \<noteq> 0 \<Longrightarrow> sfde sfPu c 1 \<or> sfde sfPu c 0"
  by (metis cpair_cpx_simp sfIf_def sfde_sflock sflocked_lock sflocked_sfde)

lemma sflocked_sfIf: "sflocked sfIf"
proof (intro sflockedI)
  fix x s s' r
  assume le: "s \<le> s'" and s: "sfIf x s = Suc r"
  show "sfIf x s' = Suc r"
  proof (cases "sflock sfPu (cpx x) s = Suc 1")
    show "sflock sfPu (cpx x) s = Suc 1 \<Longrightarrow> sfIf x s' = Suc r"
      by (metis le s sfIf_def sflock_mono)
  next
    assume ne1: "sflock sfPu (cpx x) s \<noteq> Suc 1"
    show "sfIf x s' = Suc r"
    proof (cases "sflock sfPu (cpx x) s = Suc 0")
      show "sflock sfPu (cpx x) s = Suc 0 \<Longrightarrow> sfIf x s' = Suc r"
        by (smt (verit, ccfv_SIG) le s sfIf_def sflock_mono)
    next
      show "sflock sfPu (cpx x) s \<noteq> Suc 0 \<Longrightarrow> sfIf x s' = Suc r"
        using ne1 s sfIf_def by auto
    qed
  qed
qed

lemma sfIf_1_sfde_iff: assumes c: "sfde sfPu c 1" shows "sfde sfIf \<langle>c,a,b\<rangle> r \<longleftrightarrow> sfde sfPu a r"
proof (intro iffI)
  assume "sfde sfPu a r"
  then obtain yr where yr: "sfd (sflock sfPu) a yr r" using sfde_def by auto
  obtain yc where yc: "sfd sfPu c yc 1" using sfde_def c by auto
  have only1: "\<And>z. sflock sfPu c z \<noteq> 0 \<Longrightarrow> sflock sfPu c z = Suc 1"
    using c sfpd_def sfpd_sflockE by blast
  then have ltyc: "\<forall>z < yc. sfIf \<langle>c,a,b\<rangle> z = 0"
    by (metis Zero_not_Suc cpair_cpx_simp sfIf_def sfdE sfd_sflock yc)
  have "\<forall>z < yr. sflock sfPu a z = 0" using sfd_def yr by auto
  then have ltyr: "\<forall>z < yr. sfIf \<langle>c,a,b\<rangle> z = 0"
    by (metis cpair_cpx_simp cpair_cpy_simp n_not_Suc_n only1 sfIf_def)
  have lty: "\<forall>z < max yc yr. sfIf \<langle>c,a,b\<rangle> z = 0"
    by (simp add: less_max_iff_disj ltyc ltyr)
  have "sflock sfPu a (max yc yr) = Suc r"
    by (meson max.cobounded2 sfdE sflock_mono yr)
  then have eqy: "sfIf \<langle>c,a,b\<rangle> (max yc yr) = Suc r"
    by (metis max.cobounded2 max.commute only1 sfIf_1_eq sfd_def sfd_sflock sflocked0E
        sflocked_lock yc)
  then show "sfde sfIf \<langle>c,a,b\<rangle> r" using lty sfdeI by blast
next
  have only1: "\<And>z. sflock sfPu c z \<noteq> 0 \<Longrightarrow> sflock sfPu c z = Suc 1"
    using c sfpd_def sfpd_sflockE by blast
  then have onlya: "\<And>z. sfIf \<langle>c,a,b\<rangle> z \<noteq> 0 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> z = sflock sfPu a z"
    by (metis Zero_not_Suc cpair_cpx_simp cpair_cpy_simp sfIf_def)
  assume "sfde sfIf \<langle>c,a,b\<rangle> r"
  then obtain y where y: "sfd sfIf \<langle>c,a,b\<rangle> y r" using sfde_def by blast
  then have "sflock sfPu a y = Suc r" using onlya sfd_def by force
  then show "sfde sfPu a r" using sfde_sflock sflocked_lock sflocked_sfde by blast
qed

lemma sfIf_0_sfde_iff: assumes c: "sfde sfPu c 0" shows "sfde sfIf \<langle>c,a,b\<rangle> r \<longleftrightarrow> sfde sfPu b r"
proof (intro iffI)
  assume "sfde sfPu b r"
  then obtain yr where yr: "sfd (sflock sfPu) b yr r" using sfde_def by auto
  obtain yc where yc: "sfd sfPu c yc 0" using sfde_def c by auto
  have only0: "\<And>z. sflock sfPu c z \<noteq> 0 \<Longrightarrow> sflock sfPu c z = Suc 0"
    using c sfpd_def sfpd_sflockE by blast
  then have ltyc: "\<forall>z < yc. sfIf \<langle>c,a,b\<rangle> z = 0"
    by (metis Zero_not_Suc cpair_cpx_simp sfIf_def sfdE sfd_sflock yc)
  have "\<forall>z < yr. sflock sfPu b z = 0" using sfd_def yr by auto
  then have ltyr: "\<forall>z < yr. sfIf \<langle>c,a,b\<rangle> z = 0" by (metis c sfIf_0_ne0)
  have lty: "\<forall>z < max yc yr. sfIf \<langle>c,a,b\<rangle> z = 0" by (simp add: less_max_iff_disj ltyc ltyr)
  have "sflock sfPu b (max yc yr) = Suc r" by (meson max.cobounded2 sfdE sflock_mono yr)
  then have eqy: "sfIf \<langle>c,a,b\<rangle> (max yc yr) = Suc r"
    by (metis max.cobounded1 only0 sfIf_0_eq sfd_def sflock_mono_ne0 sflock_ne0 yc)
  then show "sfde sfIf \<langle>c,a,b\<rangle> r" using lty sfdeI by blast
next
  have only0: "\<And>z. sflock sfPu c z \<noteq> 0 \<Longrightarrow> sflock sfPu c z = Suc 0"
    using c sfpd_def sfpd_sflockE by blast
  then have onlyb: "\<And>z. sfIf \<langle>c,a,b\<rangle> z \<noteq> 0 \<Longrightarrow> sfIf \<langle>c,a,b\<rangle> z = sflock sfPu b z"
    using c sfIf_0_ne0 by blast
  assume "sfde sfIf \<langle>c,a,b\<rangle> r"
  then obtain y where y: "sfd sfIf \<langle>c,a,b\<rangle> y r" using sfde_def by blast
  then have "sflock sfPu b y = Suc r" using onlyb sfd_def by force
  then show "sfde sfPu b r" using sfde_sflock sflocked_lock sflocked_sfde by blast
qed

lemma sfIf_nt_c: "sfnt sfPu c \<Longrightarrow> sfnt sfIf \<langle>c,a,b\<rangle>"
  by (metis sfIf_ne0_c01 sfnt_def sfnt_nex_sfde)
lemma sfIf_1_nt_a: "sfde sfPu c 1 \<Longrightarrow> sfnt sfIf \<langle>c,a,b\<rangle> \<longleftrightarrow> sfnt sfPu a"
  using sfIf_1_sfde_iff sfnt_nex_sfde by presburger
lemma sfIf_0_nt_b: "sfde sfPu c 0 \<Longrightarrow> sfnt sfIf \<langle>c,a,b\<rangle> \<longleftrightarrow> sfnt sfPu b"
  using sfIf_0_sfde_iff sfnt_nex_sfde by presburger

end


section "Logical quantification over the natural numbers"

locale sfquant = sfPf + well_formed_predicate_sub1 + entails_wfsub1 + entails_dishyps + refutes +
                 trm_dfns + trm_nat_cons + trm_nat_pred + trm_type_nat_istc +
                 sfPf_sfe_consistent + sfPf_sfde_neg_rep
begin

(* XXX better to build this on entails/refutes rather than negation? *)

(* the strictly-positive existential quantifier searches for a positive example *)
definition sfPexi :: n2f where (* use step count y to search for a satisfying example *)
  "sfPexi x y \<equiv> sfPu \<lbrace>[0\<Zpinj>\<^bold>n(cpx y)] decode x :: trm\<rbrace> (cpy y)"
definition sfPex1 :: n2f where  (* true-producing side of the existential quantifier *)
  "sfPex1 \<equiv> sfeonly sfPexi 1"  (* yield 1 if satisfying example found, else bottom *)
(*
definition sfPex1 :: n2f where  (* true-producing side of the existential quantifier *)
  "sfPex1 x y \<equiv> if sflock sfPu \<lbrace>[0\<Zpinj>\<^bold>n(cpx y)] decode x :: trm\<rbrace> (cpy y) = Suc 1
                 then Suc 1 else 0"
(* XXX switching to the sfe enumeration formulation might simplify this slightly *)
*)

lemma "n2pr sfPexi"
proof (unfold sfPexi_def, auto)
  oops  (* need primitive-recursiveness of single-variable substitution *)

(* the strictly-negative universal quantifier searches for a counterexample *)
definition sfPall0 :: n2f where  (* true-producing side of the existential quantifier *)
  "sfPall0 \<equiv> sfeonly sfPexi 0"  (* yield 0 if counterexample found, else bottom *)

(* the strictly-positive universal quantifier *)
definition sfPall1b :: n2f where  (* search for unconditional proof of inductive base case *)
  "sfPall1b x y \<equiv> sfPu \<lbrace>[0\<Zpinj>\<^bold>0] decode x :: trm\<rbrace> y"
definition sfPall1s :: n2f where  (* search for conditional proof of inductive step case *)
  "sfPall1s x y \<equiv> sfPf \<langle>\<lbrace>{| \<^bold>v\<^sub>0 \<^bold>N, decode x :: trm |}\<rbrace>,\<lbrace>[0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0] decode x :: trm\<rbrace>\<rangle> y"
definition sfPall1 :: n2f where   (* true-producing side of the universal quantifier *)
  "sfPall1 \<equiv> sfeonly2 sfPall1b sfPall1s 1" (* find proofs of base case and inductive step *)

(* the two-sided universal quantifier *)
definition sfPall :: n2f where
  "sfPall \<equiv> sfepar sfPall1 sfPall0"

(* the strictly-negative existential quantifier *)
(* XXX it's annoying that this relies on negation, which may not be fully bootstrapped yet *)
definition sfPex0 :: n2f where
  "sfPex0 x y \<equiv> if sfPall1 \<lbrace>\<^bold>\<not> decode x\<rbrace> y = Suc 1 then Suc 0 else 0"

(* the two-sided existential quantifier *)
definition sfPex :: n2f where
  "sfPex \<equiv> sfepar sfPex1 sfPex0"


(* the strictly-positive existential quantifier *)
lemma sfPex1_or: "sfPex1 x y = Suc 1 \<or> sfPex1 x y = 0" using sfPex1_def sfeonly_def by auto
lemma sfPex1_only1: "sfPex1 x y \<noteq> 0 \<Longrightarrow> sfPex1 x y = Suc 1" by (meson sfPex1_or)

lemma sfe_sfPex1_iff: assumes w: "wff p" shows "sfe sfPex1 \<lbrace>p\<rbrace> 1 \<longleftrightarrow> (\<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p)"
proof (intro iffI)
  assume "\<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
  then obtain i where "sfe sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> 1" using entails_wff sfPu_sfe1 by blast
  then obtain y where "sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> y = Suc 1" using sfeE by blast
  then have "sfPexi \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 1" by (simp add: decode_encode sfPexi_def)
  then have "sfPex1 \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 1" by (simp add: sfPex1_def sfeonly_def)
  then show "sfe sfPex1 \<lbrace>p\<rbrace> 1" by (simp add: sfeI)
next
  assume "sfe sfPex1 \<lbrace>p\<rbrace> 1"
  then obtain i y where "sfPex1 \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 1" by (metis cpair_surj sfe_def)
  then have "sfPexi \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 1" by (metis nat.distinct(1) sfPex1_def sfeonly_def)
  then have "sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> y = Suc 1" by (simp add: decode_encode sfPexi_def)
  then have "sfe sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> 1" using sfe_def by auto
  then show "\<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p" using sfPu_sfe1 w wff_sub1 by auto
qed

(* the strictly-negative universal quantifier *)
lemma sfPall0_or: "sfPall0 x y = Suc 0 \<or> sfPall0 x y = 0" using sfPall0_def sfeonly_def by auto
lemma sfPall0_only0: "sfPall0 x y \<noteq> 0 \<Longrightarrow> sfPall0 x y = Suc 0" by (meson sfPall0_or)

lemma sfe_sfPall0_iff: assumes w: "wff p" shows "sfe sfPall0 \<lbrace>p\<rbrace> 0 \<longleftrightarrow> (\<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p))"
proof (intro iffI)
  assume "\<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p)"
  then obtain i where "sfe sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> 0" using sfPu_sfe0 w wff_sub1 wft_num by blast
  then obtain y where "sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> y = Suc 0" using sfe_def by blast
  then have "sfPexi \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 0" by (simp add: decode_encode sfPexi_def)
  then have "sfPall0 \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 0" by (simp add: sfPall0_def sfeonly_def)
  then show "sfe sfPall0 \<lbrace>p\<rbrace> 0" by (simp add: sfeI)
next
  assume "sfe sfPall0 \<lbrace>p\<rbrace> 0"
  then obtain i y where "sfPall0 \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 0" by (metis cpair_surj sfe_def)
  then have "sfPexi \<lbrace>p\<rbrace> \<langle>i,y\<rangle> = Suc 0"
    by (metis One_nat_def sfPall0_def sfeonly_def zero_neq_one)
  then have "sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> y = Suc 0" by (simp add: decode_encode sfPexi_def)
  then have "sfe sfPu \<lbrace>[0\<Zpinj>\<^bold>ni]p\<rbrace> 0" using sfe_def by auto
  then show "\<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p)" using sfPu_sfe0 w wff_sub1 by auto
qed

(* the strictly-positive universal quantifier *)
lemma sfe_sfPall1b_iff: assumes w: "wff p" shows "sfe sfPall1b \<lbrace>p\<rbrace> 1 \<longleftrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p"
proof (intro iffI)
  assume "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p"
  then have "sfe sfPu \<lbrace>[0\<Zpinj>\<^bold>0]p\<rbrace> 1" by (meson entails_wff sfdeE sfde_sfPu_1 sfe_def)
  then show "sfe sfPall1b \<lbrace>p\<rbrace> 1" by (simp add: decode_encode sfPall1b_def sfe_def)
next
  assume "sfe sfPall1b \<lbrace>p\<rbrace> 1"
  then have "sfe sfPu \<lbrace>[0\<Zpinj>\<^bold>0]p\<rbrace> 1" by (simp add: decode_encode sfPall1b_def sfe_def)
  then show "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p" using sfPu_sfe1 w wff_sub1 by auto
qed

lemma sfde_sfPall1b_iff: assumes w: "wff p" shows "sfde sfPall1b \<lbrace>p\<rbrace> 1 \<longleftrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p"
proof (intro iffI)
  assume "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p"
  then obtain y where "sfd sfPu \<lbrace>[0\<Zpinj>\<^bold>0]p\<rbrace> y 1" using entails_wff sfde_def sfde_sfPu_1 by blast
  then have "sfd sfPall1b \<lbrace>p\<rbrace> y 1" by (simp add: decode_encode sfPall1b_def sfd_def)
  then show "sfde sfPall1b \<lbrace>p\<rbrace> 1" by (simp add: sfd_sfde)
next
  assume "sfde sfPall1b \<lbrace>p\<rbrace> 1"
  then obtain y where "sfd sfPall1b \<lbrace>p\<rbrace> y 1" using sfde_def by blast
  then have "sfd sfPu \<lbrace>[0\<Zpinj>\<^bold>0]p\<rbrace> y 1" by (simp add: decode_encode sfPall1b_def sfd_def)
  then show "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p" using sfde_def sfde_sfPu_1 w wff_sub1 wft_trm0 by blast
qed

lemma sfe_sfPall1s_iff:
  assumes w: "wff p"
  shows "sfe sfPall1s \<lbrace>p\<rbrace> 1 \<longleftrightarrow> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
proof (intro iffI)
  assume "{|\<^bold>v\<^sub>0 \<^bold>N, p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
  then have "sfe sfPf \<langle>\<lbrace>{| \<^bold>v\<^sub>0 \<^bold>N, p |}\<rbrace>,\<lbrace>[0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p\<rbrace>\<rangle> 1" using entails_wff sfPf_sfe1 by auto
  then show "sfe sfPall1s \<lbrace>p\<rbrace> 1" by (simp add: decode_encode sfPall1s_def sfe_def)
next
  assume "sfe sfPall1s \<lbrace>p\<rbrace> 1"
  then have "sfe sfPf \<langle>\<lbrace>{| \<^bold>v\<^sub>0 \<^bold>N, p |}\<rbrace>,\<lbrace>[0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p\<rbrace>\<rangle> 1"
    by (simp add: decode_encode sfPall1s_def sfe_def)
  then show "{|\<^bold>v\<^sub>0 \<^bold>N, p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
    using sfPf_sfe1 w wff_sub1 wft_trmSuc wft_var by blast
qed

lemma sfde_sfPall1s_iff:
  assumes w: "wff p" and c: "consistent_ref {| \<^bold>v\<^sub>0 \<^bold>N, p |}"
  shows "sfde sfPall1s \<lbrace>p\<rbrace> 1 \<longleftrightarrow> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
proof (intro iffI)
  assume "{|\<^bold>v\<^sub>0 \<^bold>N, p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
  then obtain y where "sfd sfPf \<langle>\<lbrace>{| \<^bold>v\<^sub>0 \<^bold>N, p |}\<rbrace>,\<lbrace>[0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p\<rbrace>\<rangle> y 1"
    using c entails_wff sfPf_sfde1 sfde_def by blast
  then have "sfd sfPall1s \<lbrace>p\<rbrace> y 1" by (simp add: decode_encode sfPall1s_def sfd_def)
  then show "sfde sfPall1s \<lbrace>p\<rbrace> 1" by (simp add: sfd_sfde)
next
  assume "sfde sfPall1s \<lbrace>p\<rbrace> 1"
  then obtain y where "sfd sfPall1s \<lbrace>p\<rbrace> y 1" using sfde_def by auto
  then have "sfd sfPf \<langle>\<lbrace>{| \<^bold>v\<^sub>0 \<^bold>N, p |}\<rbrace>,\<lbrace>[0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p\<rbrace>\<rangle> y 1"
    by (simp add: decode_encode sfPall1s_def sfd_def)
  then show "{|\<^bold>v\<^sub>0 \<^bold>N, p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
    using c sfPf_sfde1 sfd_sfde w wff_sub1 wft_trmSuc wft_var by blast
qed

lemma sfe_sfPall1_iff:
  assumes w: "wff p"
  shows "sfe sfPall1 \<lbrace>p\<rbrace> 1 \<longleftrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p \<and> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
  using sfPall1_def sfe_sfPall1b_iff sfe_sfPall1s_iff sfe_sfeonly2_iff w by presburger

(* when the inductive pattern exists, what it says about the predicate p is true:
   for each natural number i the predicate p is provable about the numeral for i *)
lemma sfe_sfPall1_num:
  assumes w: "wff p" and all: "sfe sfPall1 \<lbrace>p\<rbrace> 1"
  shows "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
proof (induction i)
  show "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>n0]p" using all sfe_sfPall1_iff w by auto
next
  fix i
  assume ih: "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
  have nat: "\<emptyset> \<turnstile> \<^bold>ni \<^bold>N" by (simp add: ir_numTI)
  have "{| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p" using all sfe_sfPall1_iff w by auto
  then have "[0\<Zpinj>\<^bold>ni]{| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>ni][0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p" by (simp add: entails_sub1)
  then have "{| \<^bold>ni \<^bold>N, [0\<Zpinj>\<^bold>ni]p |} \<turnstile> [0\<Zpinj>\<^bold>ni][0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p" by (simp add: sub1_fset_upair)
  then have "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni][0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p" using entails_dishyps ih nat by blast
  then have "\<emptyset> \<turnstile> [0\<Zpinj>[0\<Zpinj>\<^bold>ni](\<^bold>S \<^bold>v\<^sub>0)]p" using sub1_trm_eq trm_sub1_sub1 by force
  then show "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>nSuc i]p" by simp
qed

(* the strictly-negative existential quantifier *)
lemma sfPex0_or: "sfPex0 x y = Suc 0 \<or> sfPex0 x y = 0" using sfPex0_def by auto
lemma sfPex0_only1: "sfPex0 x y \<noteq> 0 \<Longrightarrow> sfPex0 x y = Suc 0" by (meson sfPex0_or)

lemma sfe_sfPex0_iff:
  shows "sfe sfPex0 \<lbrace>p\<rbrace> 0 \<longleftrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {| \<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
proof (intro iffI)
  assume bs: "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {|\<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
  then have "sfe sfPall1 \<lbrace>\<^bold>\<not>p\<rbrace> 1" using sfe_sfPall1_iff trmNeg_wff by blast
  then show "sfe sfPex0 \<lbrace>p\<rbrace> 0" by (simp add: decode_encode sfPex0_def sfe_def)
next
  assume "sfe sfPex0 \<lbrace>p\<rbrace> 0"
  then have "sfe sfPall1 \<lbrace>\<^bold>\<not>p\<rbrace> 1" by (metis Zero_not_Suc decode_encode sfPex0_def sfe_def)
  then show "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {|\<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
    using sfe_sfPall1_iff trmNeg_wff by blast
qed

lemma sfe_sfPex0_all:
  assumes w: "wff p" and all: "sfe sfPex0 \<lbrace>p\<rbrace> 0"
  shows "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni](\<^bold>\<not>p)"
  using all sfe_sfPall1_num sfe_sfPall1_iff sfe_sfPex0_iff trmNeg_wff by blast

(* the two-sided universal quantifier *)
lemma sfe_sfPall_0_iff: assumes w: "wff p" shows "sfe sfPall \<lbrace>p\<rbrace> 0 \<longleftrightarrow> (\<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p))"
proof (intro iffI)
  assume "\<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p)"
  then have "sfe sfPall0 \<lbrace>p\<rbrace> 0" using sfe_sfPall0_iff w by auto
  then show "sfe sfPall \<lbrace>p\<rbrace> 0" using sfPall_def sfe_sfeparI2 by force
next
  assume "sfe sfPall \<lbrace>p\<rbrace> 0"
  then have "sfe sfPall1 \<lbrace>p\<rbrace> 0 \<or> sfe sfPall0 \<lbrace>p\<rbrace> 0" using sfPall_def sfe_sfepar_or by auto
  then show "\<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p)"
  proof (elim disjE)
    show "sfe sfPall0 \<lbrace>p\<rbrace> 0 \<Longrightarrow> \<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p)" using sfe_sfPall0_iff w by blast
    show "sfe sfPall1 \<lbrace>p\<rbrace> 0 \<Longrightarrow> \<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p)"
      by (metis sfPall1_def sfe_sfeonly2_eq zero_neq_one)
  qed
qed

lemma sfe_sfPall_1_iff:
  assumes w: "wff p"
  shows "sfe sfPall \<lbrace>p\<rbrace> 1 \<longleftrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p \<and> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
proof (intro iffI)
  assume "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p \<and> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
  then have "sfe sfPall1 \<lbrace>p\<rbrace> 1" using sfe_sfPall1_iff w by auto
  then show "sfe sfPall \<lbrace>p\<rbrace> 1" by (simp add: sfPall_def sfe_sfepar_or)
next
  assume "sfe sfPall \<lbrace>p\<rbrace> 1"
  then have "sfe sfPall1 \<lbrace>p\<rbrace> 1 \<or> sfe sfPall0 \<lbrace>p\<rbrace> 1" by (simp add: sfPall_def sfe_sfepar_or)
  then show "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p \<and> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
  proof (elim disjE)
    show "sfe sfPall0 \<lbrace>p\<rbrace> 1 \<Longrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p \<and> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
      using sfPall0_def sfe_sfeonly_eq by auto
    show "sfe sfPall1 \<lbrace>p\<rbrace> 1 \<Longrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p \<and> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
      using sfe_sfPall1_iff w by blast
  qed
qed

lemma sfe_sfPall_1_num:
  assumes w: "wff p" and all: "sfe sfPall \<lbrace>p\<rbrace> 1"
  shows "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
  using all sfe_sfPall1_num sfe_sfPall1_iff sfe_sfPall_1_iff w by blast

(* universal quantifier consistency: the 1 and 0 cases are mutually exclusive *)
lemma assumes w: "wff p" and s1: "sfe sfPall \<lbrace>p\<rbrace> 1" and s0: "sfe sfPall \<lbrace>p\<rbrace> 0" shows "P"
proof -
  obtain i where r: "refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p)" using s0 sfe_sfPall_0_iff w by blast
  have e: "entails \<emptyset> ([0\<Zpinj>\<^bold>ni]p)" using s1 sfe_sfPall_1_num w by blast
  show "P" using consistent_ref_empty e r refutes.consistent_ref_def by auto
qed

lemma sfes_sfPall0_subset: "sfes sfPall0 \<lbrace>p\<rbrace> \<subseteq> {0}"
  by (simp add: sfPall0_def sfes_sfeonly_subset)
lemma sfes_sfPall1_subset: "sfes sfPall1 \<lbrace>p\<rbrace> \<subseteq> {1}"
  by (simp add: sfPall1_def sfes_sfeonly2_subset)
lemma sfes_sfPall_subset: "sfes sfPall \<lbrace>p\<rbrace> \<subseteq> {0,1}"
  using sfPall_def sfepar_sfes sfes_sfPall0_subset sfes_sfPall1_subset by fastforce

lemma sfe_sfPall_or: "sfe sfPall \<lbrace>p\<rbrace> 1 \<or> sfe sfPall \<lbrace>p\<rbrace> 0 \<or> sfnt sfPall \<lbrace>p\<rbrace>"
  by (metis insertCI sfes_empty_sfnt sfes_memb sfes_sfPall_subset subset_insert
      subset_singleton_iff)

lemma sfde_sfPall_or: "sfde sfPall \<lbrace>p\<rbrace> 1 \<or> sfde sfPall \<lbrace>p\<rbrace> 0 \<or> sfnt sfPall \<lbrace>p\<rbrace>"
  using sfde_subset_sfes sfes_memb sfes_sfPall_subset sfes_subset_upair sfnt_nex_sfde
  by fastforce

lemma sfde_sfPall_iff_sfe: assumes w: "wff p" shows "sfde sfPall \<lbrace>p\<rbrace> r \<longleftrightarrow> sfe sfPall \<lbrace>p\<rbrace> r"
proof (intro iffI)
  show "sfde sfPall \<lbrace>p\<rbrace> r \<Longrightarrow> sfe sfPall \<lbrace>p\<rbrace> r"
    using sfde_subset_sfes sfes_memb by auto
next
  assume sfe: "sfe sfPall \<lbrace>p\<rbrace> r"
  then have "r = 1 \<or> r = 0"
    using sfes_sfPall_subset sfes_subset_upair by auto
  then show "sfde sfPall \<lbrace>p\<rbrace> r"
  proof (elim disjE)
    show "r = 1 \<Longrightarrow> sfde sfPall \<lbrace>p\<rbrace> r"
      by (metis consistent_ref_def consistent_ref_empty insert_subset sfde_sfPall_or
          sfde_subset_sfes sfe sfe_sfPall_0_iff sfe_sfPall_1_num sfes_empty_sfe sfes_empty_sfnt
          sfes_memb w)
    show "r = 0 \<Longrightarrow> sfde sfPall \<lbrace>p\<rbrace> r"
      by (metis consistent_ref_def consistent_ref_empty insert_subset sfde_sfPall_or
          sfde_subset_sfes sfe sfe_sfPall_0_iff sfe_sfPall_1_num sfes_empty_sfe sfes_empty_sfnt
          sfes_memb w)
  qed
qed

lemma sfde_sfPall_1_iff_sfe: assumes w: "wff p" shows "sfde sfPall \<lbrace>p\<rbrace> 1 \<longleftrightarrow> sfe sfPall \<lbrace>p\<rbrace> 1"
proof (intro iffI)
  show "sfde sfPall \<lbrace>p\<rbrace> 1 \<Longrightarrow> sfe sfPall \<lbrace>p\<rbrace> 1"
    using sfde_subset_sfes sfes_memb by auto
  show "sfe sfPall \<lbrace>p\<rbrace> 1 \<Longrightarrow> sfde sfPall \<lbrace>p\<rbrace> 1"
    by (metis consistent_ref_def consistent_ref_empty insert_subset sfde_sfPall_or
        sfde_subset_sfes sfe_sfPall_0_iff sfe_sfPall_1_num sfes_empty_sfe sfes_empty_sfnt sfes_memb
        w)
qed


(* the two-sided existential quantifier *)
lemma sfe_sfPex_1_iff: assumes w: "wff p" shows "sfe sfPex \<lbrace>p\<rbrace> 1 \<longleftrightarrow> (\<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p)"
proof (intro iffI)
  assume "\<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
  then have "sfe sfPex1 \<lbrace>p\<rbrace> 1" using sfe_sfPex1_iff w by auto
  then show "sfe sfPex \<lbrace>p\<rbrace> 1" using sfPex_def sfe_sfeparI1 by force
next
  assume "sfe sfPex \<lbrace>p\<rbrace> 1"
  then have "sfe sfPex1 \<lbrace>p\<rbrace> 1 \<or> sfe sfPex0 \<lbrace>p\<rbrace> 1" using sfPex_def sfe_sfepar_or by auto
  then show "\<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
  proof (elim disjE)
    show "sfe sfPex1 \<lbrace>p\<rbrace> 1 \<Longrightarrow> \<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p" using sfe_sfPex1_iff w by blast
    show "sfe sfPex0 \<lbrace>p\<rbrace> 1 \<Longrightarrow> \<exists>i. \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
      by (metis One_nat_def n_not_Suc_n nat.distinct(1) sfPex0_or sfeE)
  qed
qed

lemma sfe_sfPex_0_iff:
  assumes w: "wff p"
  shows "sfe sfPex \<lbrace>p\<rbrace> 0 \<longleftrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {| \<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
proof (intro iffI)
  assume "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {|\<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
  then have "sfe sfPex0 \<lbrace>p\<rbrace> 0" using sfe_sfPex0_iff by blast
  then show "sfe sfPex \<lbrace>p\<rbrace> 0" by (simp add: sfPex_def sfe_sfepar_or)
next
  assume "sfe sfPex \<lbrace>p\<rbrace> 0"
  then have "sfe sfPex1 \<lbrace>p\<rbrace> 0 \<or> sfe sfPex0 \<lbrace>p\<rbrace> 0" by (simp add: sfPex_def sfe_sfepar_or)
  then show "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {|\<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
  proof (elim disjE)
    show "sfe sfPex1 \<lbrace>p\<rbrace> 0 \<Longrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {|\<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
      using sfPex1_def sfe_sfeonly_eq by auto
    show "sfe sfPex0 \<lbrace>p\<rbrace> 0 \<Longrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>\<not>p) \<and> {|\<^bold>v\<^sub>0 \<^bold>N, \<^bold>\<not>p|} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0](\<^bold>\<not>p)"
      using sfe_sfPex0_iff by blast
  qed
qed

lemma sfe_sfPex_0_num:
  assumes w: "wff p" and all: "sfe sfPex \<lbrace>p\<rbrace> 0"
  shows "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni](\<^bold>\<not>p)"
  using all sfe_sfPex0_all sfe_sfPex0_iff sfe_sfPex_0_iff w by blast

end

(* representation of the universal quantifier *)
locale sfPall_rep = sfquant + 
  fixes tcPall :: tc1
  assumes rep_sfde_Pall: "rep_sfde sfPall tcPall"
    and   wft1_tcPall: "wft1 tcPall"
begin

(* define the universal quantifier based on its step function *)
definition trmAll :: tc1 where "trmAll p \<equiv> tcPall (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1"

lemma tcPall_wft [simp]: "wft (tcPall p) \<longleftrightarrow> wft p" using wft1_def wft1_tcPall by auto
lemma trmAll_wff [simp]: "wff (trmAll p)" by (simp add: trmAll_def)

lemma istc_tcPall: "istc1 tcPall" using rep_sfde_def rep_sfde_Pall by blast
lemma rep_tcPall: "sfde sfPall x r \<longleftrightarrow> \<emptyset> \<turnstile> tcPall (\<^bold>nx) \<^bold>= \<^bold>nr"
  using rep_sfde_Pall rep_sfde_def by force

lemma tcPall_entails_0_iff_refutes_1:
  shows "entails \<emptyset> (tcPall (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>0) \<longleftrightarrow> refutes \<emptyset> (tcPall (\<^bold>n\<lbrace>p\<rbrace>) \<^bold>= \<^bold>1)"
proof -
  have "sfde sfPall \<lbrace>p\<rbrace> 1 \<or> sfde sfPall \<lbrace>p\<rbrace> 0 \<or> sfnt sfPall \<lbrace>p\<rbrace>" using sfde_sfPall_or by blast
  then show ?thesis using entails_0_iff_refutes_1 rep_sfde_Pall by blast
qed

lemma entails_trmAll_iff_sfde_sfPall_1: "entails \<emptyset> (trmAll p) \<longleftrightarrow> sfde sfPall \<lbrace>p\<rbrace> 1"
  by (simp add: rep_tcPall trmAll_def trm_nat_cons.trm1_def)

lemma refutes_trmAll_iff_sfde_sfPall_0: "refutes \<emptyset> (trmAll p) \<longleftrightarrow> sfde sfPall \<lbrace>p\<rbrace> 0"
  by (simp add: rep_tcPall tcPall_entails_0_iff_refutes_1 trmAll_def)

lemma entails_trmAll_iff:
  assumes w: "wff p"
  shows "entails \<emptyset> (trmAll p) \<longleftrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>0]p \<and> {| \<^bold>v\<^sub>0 \<^bold>N, p |} \<turnstile> [0\<Zpinj>\<^bold>S \<^bold>v\<^sub>0]p"
  using entails_trmAll_iff_sfde_sfPall_1 sfde_sfPall_1_iff_sfe sfe_sfPall_1_iff w
  by blast

lemma entails_trmAll_num: "wff p \<Longrightarrow> \<emptyset> \<turnstile> trmAll p \<Longrightarrow> \<emptyset> \<turnstile> [0\<Zpinj>\<^bold>ni]p"
  using entails_trmAll_iff_sfde_sfPall_1 sfde_sfPall_iff_sfe sfe_sfPall_1_num by blast

lemma refutes_trmAll_iff:
  assumes w: "wff p"
  shows "refutes \<emptyset> (trmAll p) \<longleftrightarrow> (\<exists>i. refutes \<emptyset> ([0\<Zpinj>\<^bold>ni]p))"
  by (simp add: refutes_trmAll_iff_sfde_sfPall_0 sfde_sfPall_iff_sfe sfe_sfPall_0_iff
      w)

end

end