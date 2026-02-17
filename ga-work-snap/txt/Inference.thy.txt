section "Formulation of logical inference in terms of entailment"

theory Inference
  imports Syntax_Logic FSet_Ext EmptySet
begin

(* Logical entailment based on trm type. This is a meta-logical operator so not boldface. *)
(* XXX maybe trm_ is not the right prefix for this since it's not a term constructor?
   maybe really should just be called 'entails' or 'entailment'? *)
locale entails =
  fixes entails :: "trm fset \<Rightarrow> trm \<Rightarrow> bool" (infix "\<turnstile>" 50)
begin

(* wishlist item: the "not turnstile" symbol for does-not-entail *)

(* the important common case of unconditional entailment, or provability 
abbreviation provable :: "trm \<Rightarrow> bool" ("\<box>_" [50] 50) where "\<box>t \<equiv> \<emptyset> \<turnstile> t"*)
end

(* an entailment relation that only ever yields well-formed conclusions *)
locale entails_wff = well_formed_formula + entails +
  assumes entails_wff: "\<Gamma> \<turnstile> c \<Longrightarrow> wff c"
locale entails_wfp = well_formed_predicate + entails_wff

(* entailment with a notion of well-formed terms that can be substituted for variables *)
locale entails_wft = well_formed_term + entails
begin
definition subf_wft :: "(var \<Rightarrow> trm) \<Rightarrow> bool" where "subf_wft f \<equiv> \<forall>v. wft (f v)"
definition subm_wft :: "(var \<rightharpoonup> trm) \<Rightarrow> bool" where "subm_wft M \<equiv> \<forall>v t. M v = Some t \<longrightarrow> wft t"
end

(* The main purpose of having variables: allowing consistent substitutions for them. *)
locale entails_sub1 = entails +
  assumes entails_sub1: "\<Gamma> \<turnstile> c \<Longrightarrow> [v\<Zpinj>(s::trm)]\<Gamma> \<turnstile> [v\<Zpinj>s]c" (* 1-variable substitution *)
locale entails_subf = entails +
  assumes entails_subf: "\<Gamma> \<turnstile> c \<Longrightarrow> f\<downharpoonleft>\<Gamma> \<turnstile> f\<downharpoonleft>c"             (* substitution by function *)
locale entails_subm = entails +
  assumes entails_subm: "\<Gamma> \<turnstile> c \<Longrightarrow> M\<downharpoonright>\<Gamma> \<turnstile> M\<downharpoonright>c"         (* substitution by map *)

(* rules allowing consistent substitutions only for well-formed terms *)
locale entails_wfsub1 = entails_wft +
  assumes entails_sub1: "\<Gamma> \<turnstile> c \<Longrightarrow> wft s \<Longrightarrow> [v\<Zpinj>s]\<Gamma> \<turnstile> [v\<Zpinj>s]c" (* 1-variable substitution *)
locale entails_wfsubf = entails_wft +
  assumes entails_subf: "\<Gamma> \<turnstile> c \<Longrightarrow> subf_wft f \<Longrightarrow> f\<downharpoonleft>\<Gamma> \<turnstile> f\<downharpoonleft>c"    (* substitution by function *)
locale entails_wfsubm = entails_wft +
  assumes entails_subm: "\<Gamma> \<turnstile> c \<Longrightarrow> subm_wft M \<Longrightarrow> M\<downharpoonright>\<Gamma> \<turnstile> M\<downharpoonright>c"    (* substitution by map *)

(* an entailment relation in which unconditionally-provable hypotheses may be discharged *)
locale entails_dishyps = entails +    (* discharge all hypotheses at once *)
  assumes entails_dishyps: "\<Gamma> \<turnstile> c \<Longrightarrow> \<forall>h |\<in>| \<Gamma>. \<emptyset> \<turnstile> h \<Longrightarrow> \<emptyset> \<turnstile> c"
locale entails_dishyp = entails +     (* discharge individual hypothesis *)
  assumes entails_dishyp: "h \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<emptyset> \<turnstile> h \<Longrightarrow> \<Gamma> \<turnstile> c"
begin
sublocale entails_dishyps
proof (unfold_locales)
  fix \<Gamma> c
  show "\<Gamma> \<turnstile> c \<Longrightarrow> \<forall>h |\<in>| \<Gamma>. \<emptyset> \<turnstile> h \<Longrightarrow> \<emptyset> \<turnstile> c"
  proof (induction \<Gamma>, simp add: emptyset_fset_def)
    fix x \<Gamma>
    show "(\<Gamma> \<turnstile> c \<Longrightarrow> fBall \<Gamma> ((\<turnstile>) \<emptyset>) \<Longrightarrow> \<emptyset> \<turnstile> c) \<Longrightarrow>
          x \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> fBall (x \<triangleright> \<Gamma>) ((\<turnstile>) \<emptyset>) \<Longrightarrow> \<emptyset> \<turnstile> c"
      using entails_dishyp by blast
  qed
qed
end


subsection "Structural inference rules"

(* the standard structural inference rules:
   the precondition on ir_hype ensures that the existing hypotheses \<Gamma> are finite.
   We don't need contraction or reordering because our hypotheses are sets. *)
locale ir_hyp = well_formed_formula + entails +
  assumes ir_hyp: "wff c \<Longrightarrow> c \<triangleright> \<Gamma> \<turnstile> c"   (* prove c by hypothetical assumption *)
locale ir_wk1 = entails +
  assumes ir_wk1: "\<Gamma> \<turnstile> c \<Longrightarrow> a \<triangleright> \<Gamma> \<turnstile> c"   (* weaken by adding one hypothesis *)
locale ir_struct = ir_hyp + ir_wk1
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


subsection "Logical refutation"

(* Refutation as entailment of the opposite, usually meaning entailment of the negation,
   but in this case definable before and independently of logical negation. *)
locale refutes = entails +
  fixes refutes :: "trm fset \<Rightarrow> trm \<Rightarrow> bool"
begin

(* logical consistency defined in terms of entailment and refutation *)
definition consistent_ref :: "trm fset \<Rightarrow> bool" where
  "consistent_ref \<Gamma> \<equiv> \<nexists>p. entails \<Gamma> p \<and> refutes \<Gamma> p"

end

(* a refutation relation that only ever yields well-formed conclusions *)
locale refutes_wff = entails_wff + refutes +
  assumes refutes_wff: "refutes \<Gamma> c \<Longrightarrow> wff c"
locale refutes_wfp = well_formed_predicate + refutes_wff

(* refutation applied to logical negation in the classical fashion *)
locale refutes_neg = refutes + trm_neg +
  assumes refutes_neg: "refutes \<Gamma> (\<^bold>\<not>p) \<longleftrightarrow> entails \<Gamma> p"
    and   entails_neg: "entails \<Gamma> (\<^bold>\<not>p) \<longleftrightarrow> refutes \<Gamma> p"

(* refutation applied to equals and unequals directly without assuming negation *)
locale refutes_eq = refutes + trm_eq + trm_ne +
  assumes refutes_eq: "refutes \<Gamma> (a \<^bold>= b) \<longleftrightarrow> entails \<Gamma> (a \<^bold>\<noteq> b)"
    and   refutes_ne: "refutes \<Gamma> (a \<^bold>\<noteq> b) \<longleftrightarrow> entails \<Gamma> (a \<^bold>= b)"

(* refutation as complementary to entailment *)
locale refutes_complement = well_formed_formula + refutes + complement +
  assumes entails_complement: "wff c \<Longrightarrow> entails \<Gamma> (complement c) \<longleftrightarrow> refutes \<Gamma> c"
    and   refutes_complement: "wff c \<Longrightarrow> refutes \<Gamma> (complement c) \<longleftrightarrow> entails \<Gamma> c"

(* assume that the logic is consistent,
   meaning the empty set is a consistent set of hypotheses *)
locale consistent_ref_logic = refutes +
  assumes consistent_ref_empty: "consistent_ref \<emptyset>"


context entails_sub1
begin

lemma ent_fresh_ex: "\<exists>v. fresh v (H::trm fset,c::trm)" 
  by (meson fresh_fset_ex fresh_prod_ex fresh_trm_ex)


(* form a substitution function that maps n variables starting from v to
   b-lifted terms from f[0..<n], and identity-maps variables numbered n and higher *)
(* XXX this is probably obsolete now, since I found a simpler approach using subf_crop *)
definition subf_uplift :: "var \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (var \<Rightarrow> trm) \<Rightarrow> (var \<Rightarrow> trm)" where
  "subf_uplift v n b f i \<equiv> if i \<ge> v \<and> i < v+n then lift 0 b (f (i-v)) else trmVar i"

lemma subf_uplift_in: "i \<ge> v \<Longrightarrow> i < v+n \<Longrightarrow> subf_uplift v n b f i = lift 0 b (f (i-v))"
  by (simp add: subf_uplift_def)

lemma subf_uplift_lt: "i < v \<Longrightarrow> subf_uplift v n b f i = trmVar i"
  by (simp add: subf_uplift_def)

lemma subf_uplift_ge: "i \<ge> v+n \<Longrightarrow> subf_uplift v n b f i = trmVar i"
  by (simp add: subf_uplift_def)

lemma subf_uplift_0_eq: "subf_uplift v 0 b f = subf_id"
  using subf_id_def subf_uplift_def by fastforce

lemma subf_lift_uplift: "subf_lift 0 nb (subf_uplift v n b f) = subf_uplift (v+nb) n (b+nb) f"
proof -
  have "\<And>i. subf_lift 0 nb (subf_uplift v n b f) i = subf_uplift (v+nb) n (b+nb) f i"
  proof -
    fix i
    show "subf_lift 0 nb (subf_uplift v n b f) i = subf_uplift (v+nb) n (b+nb) f i"
    proof (cases "i < v")
      show "i < v \<Longrightarrow> subf_lift 0 nb (subf_uplift v n b f) i = subf_uplift (v + nb) n (b + nb) f i"
        by (simp add: subf_lift_def subf_uplift_lt)
    next
      assume gev: "\<not> i < v"
      show "subf_lift 0 nb (subf_uplift v n b f) i = subf_uplift (v + nb) n (b + nb) f i"
      proof (cases "i < v+n")
        show "i < v + n \<Longrightarrow> subf_lift 0 nb (subf_uplift v n b f) i = subf_uplift (v + nb) n (b + nb) f i"
          by (smt (verit, ccfv_threshold) ab_semigroup_add_class.add_ac(1) add.commute add_cancel_left_left
              add_diff_inverse_nat add_left_cancel add_less_cancel_left bot_nat_0.extremum_strict
              entails_sub1.subf_uplift_def entails_sub1_axioms lift_trm_eq linorder_not_less subf_lift_def
              trm_lift.simps(1) trm_lift_lift)
      next
        show "\<not> i < v + n \<Longrightarrow> subf_lift 0 nb (subf_uplift v n b f) i = subf_uplift (v + nb) n (b + nb) f i"
          by (smt (verit, ccfv_SIG) ab_semigroup_add_class.add_ac(1) add.commute add_0 add_diff_inverse_nat
              add_left_cancel entails_sub1.subf_uplift_def entails_sub1_axioms lift_trm_eq linorder_not_less
              nat_add_left_cancel_less subf_lift_def trans_less_add1 trm_lift.simps(1) trm_lift_lift)
      qed
    qed
  qed
  then show ?thesis
    by auto
qed

(* key lemma: given a partial subf_uplift equivalence under multi-variable substitution,
   single-variable substitution gets us a subf_uplift covering one additional variable *)
lemma sub1_subf_uplift_trm: "v+n < b \<Longrightarrow> [v+n\<Zpinj>lift 0 b (f n)] subf_uplift v n b f \<downharpoonleft> (t::trm) = 
                                         subf_uplift v (Suc n) b f \<downharpoonleft> t"
proof (induction t arbitrary: v b f)
  fix i v b f
  assume ltb: "v + n < b"
  then have "\<not>trm_free (v+n) (lift 0 b ((f :: var \<Rightarrow> trm) i))"
    by (simp add: lift_trm_eq trm_free_lift)
  then have sub1lift: "[v+n\<Zpinj>lift 0 b (f (v+n))] lift 0 b (f i) = lift 0 b (f i)"
    by (simp add: subm_trm_not_free trm_sub1_eq_subm)
  show "[v+n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> (\<^bold>vi) = subf_uplift v (Suc n) b f \<downharpoonleft> (\<^bold>vi)"
  proof (cases "i < v")
    assume ltv: "i < v"
    then show "[v+n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> (\<^bold>vi) = subf_uplift v (Suc n) b f \<downharpoonleft> (\<^bold>vi)"
      by (simp add: subf_trm_var subf_uplift_lt subm_trm_not_free trm_sub1_eq_subm)
  next
    assume gev: "\<not> i < v"
    show "[v+n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> (\<^bold>vi) = subf_uplift v (Suc n) b f \<downharpoonleft> (\<^bold>vi)"
    proof (cases "i < v+n")
      assume ltvn: "i < v + n"
      show "[v+n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> (\<^bold>vi) = subf_uplift v (Suc n) b f \<downharpoonleft> (\<^bold>vi)"
        using gev lift_trm_eq ltb ltvn subf_trm_var subf_uplift_in subm_trm_not_free trm_free_lift
          trm_sub1_eq_subm by auto
    next
      assume gevn: "\<not> i < v + n"
      show "[v+n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> (\<^bold>vi) = subf_uplift v (Suc n) b f \<downharpoonleft> (\<^bold>vi)"
      proof (cases "i = v+n")
        assume "i = v + n"
        then show "[v+n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> (\<^bold>vi) = subf_uplift v (Suc n) b f \<downharpoonleft> (\<^bold>vi)"
          by (simp add: subf_trm_var subf_uplift_def)
      next
        assume "i \<noteq> v + n"
        then have "i > v+n"
          using gevn linorder_neqE_nat by blast
        then show "[v+n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> (\<^bold>vi) = subf_uplift v (Suc n) b f \<downharpoonleft> (\<^bold>vi)"
          by (simp add: sub1_trm_var_ne subf_trm_var subf_uplift_ge)
      qed
    qed
  qed
next
  fix op nb T v b f
  thm subf_trm_opr
  thm sub1_trm_opr
  assume ih: "\<And>t v b f. (t::trm) \<in> set T \<Longrightarrow> v + n < b
                       \<Longrightarrow> [v + n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> t =
                           subf_uplift v (Suc n) b f \<downharpoonleft> t" and
         ltb: "v + n < b"
  define v' where "v' \<equiv> v+nb"
  define b' where "b' \<equiv> b+nb"
(*  define f' where "f' \<equiv> subf_lift 0 nb f" *)
  have ih': "\<And>t. t \<in> set T \<Longrightarrow> [v'+n\<Zpinj>lift 0 b' (f n)]subf_uplift v' n b' f \<downharpoonleft> t =
                           subf_uplift v' (Suc n) b' f \<downharpoonleft> t"
    by (simp add: v'_def b'_def ih ltb)

  have "[v + n\<Zpinj>lift 0 b (f n)] subf_uplift v n b f \<downharpoonleft> trmOpr op nb T =
        [v + n\<Zpinj>lift 0 b (f n)] trmOpr op nb (map (trm_subf (subf_lift 0 nb (subf_uplift v n b f))) T)"
    by (simp add: subf_trm_opr)
  then have "... = trmOpr op nb (map (trm_sub1 (v+n+nb) (trm_lift 0 nb (lift 0 b (f n))))
                                     (map (trm_subf (subf_lift 0 nb (subf_uplift v n b f))) T))"
    by (simp add: sub1_trm_eq)
  then have "... = trmOpr op nb (map (\<lambda>i. trm_sub1 (v+n+nb) (lift 0 nb (lift 0 b (f n))) 
                                          (trm_subf (subf_lift 0 nb (subf_uplift v n b f)) i)) T)"
    by (simp add: lift_trm_eq)
  then have "... = trmOpr op nb (map (\<lambda>i. trm_sub1 (v'+n) (lift 0 b' (f n)) 
                                          (trm_subf (subf_lift 0 nb (subf_uplift v n b f)) i)) T)"
    by (simp add: add.commute add.left_commute b'_def v'_def)
  then have "... = trmOpr op nb (map (\<lambda>i. trm_sub1 (v'+n) (lift 0 b' (f n)) 
                                          (trm_subf (subf_uplift v' n b' f) i)) T)"
    by (simp add: b'_def subf_lift_uplift v'_def)
  then have "... = trmOpr op nb (map (\<lambda>i. [v'+n \<Zpinj> lift 0 b' (f n)] subf_uplift v' n b' f \<downharpoonleft> i) T)"
    by (simp add: sub1_trm_eq subf_trm_eq)
  then have "... = trmOpr op nb (map (\<lambda>i. subf_uplift v' (Suc n) b' f \<downharpoonleft> i) T)"
    by (simp add: ih')
  then show "[v + n\<Zpinj>lift 0 b (f n)]subf_uplift v n b f \<downharpoonleft> trmOpr op nb T =
       subf_uplift v (Suc n) b f \<downharpoonleft> trmOpr op nb T"
    by (simp add: add.commute add.left_commute b'_def lift_trm_eq sub1_trm_eq subf_lift_uplift
        subf_trm_eq v'_def)
qed

lemma sub1_subf_uplift_trm_fset:
  "v+n < b \<Longrightarrow> [v+n\<Zpinj>lift 0 b (f n)] subf_uplift v n b f \<downharpoonleft> (H::trm fset) =
               subf_uplift v (Suc n) b f \<downharpoonleft> H"
proof -
  assume "v+n < b"
  then have "\<And>t. t |\<in>| H \<Longrightarrow> [v+n\<Zpinj>lift 0 b (f n)] subf_uplift v n b f \<downharpoonleft> t = subf_uplift v (Suc n) b f \<downharpoonleft> t"
    by (simp add: sub1_subf_uplift_trm)
  then show "[v+n\<Zpinj>lift 0 b (f n)] subf_uplift v n b f \<downharpoonleft> H = subf_uplift v (Suc n) b f \<downharpoonleft> H"
    by (smt (verit) fimage_cong fimage_fimage sub1_fset_eq subf_fset_eq)
qed

(* key induction-step lemma for implementing multi-variable substitution
   by repeated use of single-variable substitution *)
lemma subf_crop_sub1_suc: "fresh v (t::trm) \<Longrightarrow> subf_freshlt h v f 
                           \<Longrightarrow> [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]t = subf_crop (Suc h) f \<downharpoonleft> t"
proof (induction t arbitrary: f h v)
  fix i f h v
  assume fvt: "fresh v (\<^bold>vi)" and flt: "subf_freshlt h v f"
  then have iltv: "i < v" by (simp add: free_trm fresh_def)
  show "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]\<^bold>vi = subf_crop (Suc h) f \<downharpoonleft> \<^bold>vi"
  proof (cases "i < h")
    assume ilt: "i < h"
    have "([v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]\<^bold>vi) = [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> \<^bold>vi"
      using ilt subm_trm_not_free trm_sub1_eq_subm by force
    also have "... = [v\<Zpinj>f h]subf_crop h f i"
      by (simp add: subf_trm_var)
    also have "... = [v\<Zpinj>f h]f i"
      using ilt subf_crop_def by presburger
    also have "... = f i"
      by (metis flt free_trm fresh_def ilt order_less_le subf_freshlt_def subm_trm_not_free
          trm_sub1_eq_subm)
    also have "... = subf_crop (Suc h) f i"
      by (simp add: ilt less_Suc_eq subf_crop_def)
    also have eq: "... = subf_crop (Suc h) f \<downharpoonleft> \<^bold>vi"
      using subf_trm_var by force
    finally show ?thesis
      by blast
  next
    assume inlth: "\<not>i < h"
    show "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]\<^bold>vi = subf_crop (Suc h) f \<downharpoonleft> \<^bold>vi"
    proof (cases "i = h")
      assume ieqh: "i = h"
      thm subf_crop_var_ge
      then have "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]\<^bold>vi = [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> \<^bold>vv"
        by auto
      also have "... = [v\<Zpinj>f h]\<^bold>vv"
        using ieqh iltv subf_crop_var_ge by auto
      also have "... = f h"
        by force
      finally show ?thesis
        by (simp add: ieqh subf_crop_def subf_trm_var)
    next
      assume ineh: "\<not>i = h"
      then have hlti: "h < i" using inlth nat_neq_iff by blast
      have "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]\<^bold>vi = [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> \<^bold>vi"
        using ineh subm_trm_not_free trm_free.simps(1) trm_sub1_eq_subm by presburger
      also have "... = [v\<Zpinj>f h]\<^bold>vi"
        using inlth subf_crop_def subf_trm_var by force
      also have "... = \<^bold>vi"
        by (simp add: fvt sub1_trm_fresh_eq)
      also have "... = subf_crop (Suc h) f \<downharpoonleft> \<^bold>vi"
        by (simp add: Suc_leI hlti subf_crop_var_ge)
      finally show ?thesis by auto
    qed
  qed
next
  fix op nb T f h v
  assume ih: "\<And>t f h v. t \<in> set T \<Longrightarrow> fresh v t \<Longrightarrow>
              subf_freshlt h v f \<Longrightarrow> [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]t = subf_crop (Suc h) f \<downharpoonleft> t" and
         fvo: "fresh v (trmOpr op nb T)" and flt: "subf_freshlt h v f"
  define h' where "h' = h+nb"
  define v' where "v' = v+nb"
  define f' where "f' = subf_lift 0 nb f"
  have frt': "\<And>t. t \<in> set T \<Longrightarrow> fresh v' t" using v'_def fvo fresh_trm_oprE by blast
  have flt': "\<And>t. t \<in> set T \<Longrightarrow> subf_freshlt h v' f'"
    using f'_def flt subf_freshlt_def subf_freshlt_lift v'_def by force
  have ih': "\<And>t. t \<in> set T \<Longrightarrow> [v'\<Zpinj>f' h']subf_crop h' f' \<downharpoonleft> [h'\<Zpinj>\<^bold>vv']t = subf_crop (Suc h') f' \<downharpoonleft> t"
    using f'_def flt frt' h'_def ih subf_freshlt_lift v'_def by blast
  have post: "\<And>t::trm. trm_sub1 v' (trm_lift 0 nb (f h)) t = [v'\<Zpinj>f' h']t"
    by (simp add: f'_def h'_def sub1_trm_eq subf_lift_def)
  have "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]trmOpr op nb T = 
        [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> trmOpr op nb (map (\<lambda>t. [h'\<Zpinj>\<^bold>vv']t) T)"
    using h'_def sub1_trm_eq v'_def by auto
  also have "... = [v\<Zpinj>f h]trmOpr op nb (map (trm_subf (subf_lift 0 nb (subf_crop h f)))
                                             (map (\<lambda>t. [h'\<Zpinj>\<^bold>vv']t) T))"
    by (simp add: subf_trm_opr)
  also have "... = [v\<Zpinj>f h]trmOpr op nb (map (\<lambda>t. subf_lift 0 nb (subf_crop h f) \<downharpoonleft> ([h'\<Zpinj>\<^bold>vv']t)) T)"
    by (metis (no_types, lifting) ext list.map_comp o_apply subf_trm_eq)
  also have "... = trmOpr op nb (map (trm_sub1 (v + nb) (trm_lift 0 nb (f h)) \<circ>
                                      (\<lambda>t. subf_lift 0 nb (subf_crop h f) \<downharpoonleft> [h'\<Zpinj>\<^bold>vv']t)) T)"
    by (simp add: sub1_trm_eq)
  also have "... = trmOpr op nb (map (\<lambda>t. trm_sub1 v' (trm_lift 0 nb (f h)) 
                                                   (subf_lift 0 nb (subf_crop h f) \<downharpoonleft> [h'\<Zpinj>\<^bold>vv']t)) T)"
    using v'_def by auto
  also have "... = trmOpr op nb (map (\<lambda>t. [v'\<Zpinj>f' h']subf_lift 0 nb (subf_crop h f) \<downharpoonleft> [h'\<Zpinj>\<^bold>vv']t) T)"
    by (simp add: post)
  also have "... = trmOpr op nb (map (\<lambda>t. [v'\<Zpinj>f' h']subf_crop h' f' \<downharpoonleft> [h'\<Zpinj>\<^bold>vv']t) T)"
    by (simp add: f'_def h'_def subf_lift_crop)
  also have "... = trmOpr op nb (map (\<lambda>t. subf_crop (Suc h') f' \<downharpoonleft> t) T)"
    by (simp add: ih')
  finally show "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]trmOpr op nb T = subf_crop (Suc h) f \<downharpoonleft> trmOpr op nb T"
    by (simp add: f'_def h'_def subf_lift_crop subf_trm_eq)
qed

(* same lemma for sets of hypotheses *)
lemma subf_fset_crop_sub1_suc: "fresh v (S::trm fset) \<Longrightarrow> subf_freshlt h v f 
                                \<Longrightarrow> [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]S = subf_crop (Suc h) f \<downharpoonleft> S"
proof -
  assume fvs: "fresh v (S::trm fset)" and flt: "subf_freshlt h v f"
  have "\<And>t::trm. t |\<in>| S \<Longrightarrow> [v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]t = subf_crop (Suc h) f \<downharpoonleft> t"
  proof -
    fix t
    assume "t |\<in>| S"
    then have "fresh v t"
      using fresh_def fresh_fsetE fvs by blast
    then show "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]t = subf_crop (Suc h) f \<downharpoonleft> t"
      using flt subf_crop_sub1_suc by auto
  qed
  then show ?thesis
    by (smt (z3) fset.map_comp fset.map_cong0 o_apply sub1_fset_eq subf_fset_eq)
qed

sublocale entails_subf "(\<turnstile>)"
proof (unfold_locales)
  fix H c f
  assume Hc: "H \<turnstile> c"
  have crop: "\<And>h. H \<turnstile> c \<Longrightarrow> subf_crop h f \<downharpoonleft> H \<turnstile> subf_crop h f \<downharpoonleft> c"
  proof -
    fix h
    show "H \<turnstile> c \<Longrightarrow> subf_crop h f \<downharpoonleft> H \<turnstile> subf_crop h f \<downharpoonleft> c"
    proof (induction h arbitrary: H c)
      fix H c
      show "H \<turnstile> c \<Longrightarrow> subf_crop 0 f \<downharpoonleft> H \<turnstile> subf_crop 0 f \<downharpoonleft> c"
        by (simp add: subf_crop_0 subf_id_subf_trm subf_id_subf_trm_fset)
    next
      fix h H c
      assume ih: "\<And>H c. H \<turnstile> c \<Longrightarrow> subf_crop h f \<downharpoonleft> H \<turnstile> subf_crop h f \<downharpoonleft> c" and Hc: "H \<turnstile> c"

      (* find a variable that's fresh enough to serve as a temporary without conflicts *)
      obtain v where fhc: "fresh v (H,c)" and flt: "subf_freshlt h v f"
        by (meson ent_fresh_ex fresh_mono nle_le subf_freshlt_ex subf_freshlt_mono)
      have fH: "fresh v H" by (meson fhc free_prodI1 fresh_def)
      have fc: "fresh v c" by (meson fhc free_prodI2 fresh_def)

      have eqh: "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]H = subf_crop (Suc h) f \<downharpoonleft> H"
        using fH flt subf_fset_crop_sub1_suc by auto
      have eqc: "[v\<Zpinj>f h]subf_crop h f \<downharpoonleft> [h\<Zpinj>\<^bold>vv]c = subf_crop (Suc h) f \<downharpoonleft> c"
        using fc flt subf_crop_sub1_suc by auto

      show "subf_crop (Suc h) f \<downharpoonleft> H \<turnstile> subf_crop (Suc h) f \<downharpoonleft> c"
        by (metis Hc ih entails_sub1.entails_sub1 entails_sub1_axioms eqc eqh)
    qed
  qed

  obtain v where v: "fresh v (H,c)" using ent_fresh_ex by blast
  have "fresh v H"  by (meson free_prodI1 fresh_def v)
  then have heq: "subf_crop v f \<downharpoonleft> H = f \<downharpoonleft> H" by (simp add: subf_crop_trm_fset_fresh)
  have "fresh v c" by (meson free_prodI2 freshI fresh_nfreeE linorder_not_le v)
  then have ceq: "subf_crop v f \<downharpoonleft> c = f \<downharpoonleft> c" using subf_crop_trm_fresh by auto
  have "subf_crop v f \<downharpoonleft> H \<turnstile> subf_crop v f \<downharpoonleft> c" by (simp add: Hc crop)
  then show "f \<downharpoonleft> H \<turnstile> f \<downharpoonleft> c" using ceq heq by fastforce
qed

end


subsection "Distributivity of substitution for propositional logic"

(* XXX these locales are probably deprecated by the term-constructor istc locales *)

(* classical propositional operators with distributivity of multi-variable substitution *)
locale trm_neg_subm = trm_neg + assumes trmNeg_subm [simp]: "M\<downharpoonright>(\<^bold>\<not>a) = \<^bold>\<not>M\<downharpoonright>a" begin
end
locale trm_and_subm = trm_and + assumes trmAnd_subm [simp]: "M\<downharpoonright>(a \<^bold>\<and> b) = M\<downharpoonright>a \<^bold>\<and> M\<downharpoonright>b" begin
end
locale trm_or_subm = trm_or + assumes trmOr_subm [simp]: "M\<downharpoonright>(a \<^bold>\<or> b) = M\<downharpoonright>a \<^bold>\<or> M\<downharpoonright>b" begin
end
locale trm_imp_subm = trm_imp + assumes trmImp_subm [simp]: "M\<downharpoonright>(a \<^bold>\<longrightarrow> b) = M\<downharpoonright>a \<^bold>\<longrightarrow> M\<downharpoonright>b" begin
end
locale trm_iff_subm = trm_iff + assumes trmIff_subm [simp]: "M\<downharpoonright>(a \<^bold>\<longleftrightarrow> b) = M\<downharpoonright>a \<^bold>\<longleftrightarrow> M\<downharpoonright>b" begin
end
locale trm_prop_subm = entails_subm +
                       trm_neg_subm + trm_and_subm + trm_or_subm + trm_imp_subm + trm_iff_subm

locale trm_eq_subm = trm_eq + assumes trmEq_subm [simp]: "M\<downharpoonright>(a \<^bold>= b) = M\<downharpoonright>a \<^bold>= M\<downharpoonright>b" begin
end
locale trm_ne_subm = trm_ne + assumes trmNe_subm [simp]: "M\<downharpoonright>(a \<^bold>\<noteq> b) = M\<downharpoonright>a \<^bold>\<noteq> M\<downharpoonright>b" begin
end
locale trm_preq_subm = trm_prop_subm + trm_eq_subm + trm_ne_subm

(* substitution in logical operators defined in terms of others *)
locale trm_and_def_subm = trm_and_def + trm_neg_subm + trm_or_subm begin
sublocale trm_and_subm trmAnd by (simp add: trmAnd_def trm_and_subm_def) end
locale trm_or_def_subm = trm_or_def + trm_neg_subm + trm_and_subm begin
sublocale trm_or_subm trmOr by (simp add: trmOr_def trm_or_subm_def) end
locale trm_imp_def_subm = trm_imp_def + trm_neg_subm + trm_or_subm begin
sublocale trm_imp_subm trmImp by (simp add: trmImp_def trm_imp_subm_def) end
locale trm_iff_def_subm = trm_iff_def + trm_and_subm + trm_imp_subm begin
sublocale trm_iff_subm trmIff by (simp add: trmIff_def trm_iff_subm_def) end
locale trm_ne_def_subm = trm_ne_def + trm_neg_subm + trm_eq_subm begin
sublocale trm_ne_subm trmNe by (simp add: trmNe_def trm_ne_subm_def) end

(* substitution within operators defined as primitives *)
context trm_neg_prim begin
sublocale trm_neg_subm trmNeg by (unfold_locales, simp)
end

context trm_or_prim begin
sublocale trm_or_subm trmOr by (unfold_locales, simp)
end

context trm_and_prim begin
sublocale trm_and_subm trmAnd by (unfold_locales, simp)
end

context trm_imp_prim begin
sublocale trm_imp_subm trmImp by (unfold_locales, simp)
end

context trm_iff_prim begin
sublocale trm_iff_subm trmIff by (unfold_locales, simp)
end

context trm_eq_prim begin
sublocale trm_eq_subm trmEq by (unfold_locales, simp)
end


section "Provable boolean truth, either provably true or provably false (refutation)"

(* this locale enables us to reason about two-sided provability before and
   independently of any particular logical operators like negation or not-equals. *)
locale provabool = well_formed_formula + refutes +
  fixes provabool :: "trm fset \<Rightarrow> trm \<Rightarrow> bool \<Rightarrow> bool"
  assumes provabool_True: "wff p \<Longrightarrow> provabool \<Gamma> p True \<longleftrightarrow> entails \<Gamma> p"
    and   provabool_False: "wff p \<Longrightarrow> provabool \<Gamma> p False \<longleftrightarrow> refutes \<Gamma> p"

locale provabool_complement = provabool + refutes_complement
begin
lemma provabool_True_complement: "wff p \<Longrightarrow> provabool \<Gamma> p True \<longleftrightarrow> refutes \<Gamma> (complement p)"
  by (simp add: provabool_True refutes_complement)
lemma provabool_False_complement: "wff p \<Longrightarrow> provabool \<Gamma> p False \<longleftrightarrow> entails \<Gamma> (complement p)"
  by (simp add: entails_complement provabool_False)
end


section "Syntactic consistency of a formal system"

subsection "Syntactic consistency defined in terms of logical negation"

(* logical entailment with logical negation *)
locale entails_neg = entails + trm_neg
begin

(* a set of terms \<Gamma> is consistent provided that they jointly lead to no contradictions,
   i.e., they do not make any proposition p both provable and refutable. *)
(* XXX rename to consistent_neg for, uh, consistency? *)
(* XXX we could likely generalize this to work on any 'a::trms if that's useful *)
definition consistent :: "trm fset \<Rightarrow> bool" where
  "consistent \<Gamma> \<equiv> \<nexists>p. \<Gamma> \<turnstile> p \<and> \<Gamma> \<turnstile> \<^bold>\<not>p"

lemma prv_na_nprv_a: "consistent \<Gamma> \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>\<not>a \<Longrightarrow> \<not>\<Gamma> \<turnstile> a"
  using consistent_def by blast

lemma prv_a_nprv_na: "consistent \<Gamma> \<Longrightarrow> \<Gamma> \<turnstile> a \<Longrightarrow> \<not>\<Gamma> \<turnstile> \<^bold>\<not>a"
  using prv_na_nprv_a by blast

end

(* a target logic is consistent provided the empty set of terms is consistent *)
locale consistent_logic = entails_neg +
  assumes consistent_empty: "consistent \<emptyset>"


subsection "Syntactic consistency defined in terms of equals and not-equals"

(* logical entailment with equality, meaning both equals and not-equals *)
locale entails_eq = entails + trm_eq + trm_ne
begin

(* a set of terms \<Gamma> is consistent provided that they jointly lead to no contradictions,
   meaning that they do not entail that any two terms a and b are both equal and unequal. *)
definition consistent_eq :: "trm fset \<Rightarrow> bool" where
  "consistent_eq \<Gamma> \<equiv> \<nexists>a b. \<Gamma> \<turnstile> a \<^bold>= b \<and> \<Gamma> \<turnstile> a \<^bold>\<noteq> b"

end

locale consistent_eq_logic = entails_eq +
  assumes consistent_eq_empty: "consistent_eq \<emptyset>"


end
