section "Term constructors"

theory Syntax_TermCons
  imports Syntax_Substitution
begin

text "We want to characterize properties that the constructors for both
      primitive and non-primitive logical operators should generally have.
      Injectivity plus distributivity of substitution appears to be one way,
      certainly not the only way and not necessarily the best way.
      Another way might be generability from a pattern via substitution."


(* experimental: a function is either constant or injective - conjective? *)
(* XXX explore whether this looser condition would be better than inj in istc defs,
   particularly for defining simplifier or introduction rules to prove istc,
   and also in terms of relationship with the "there exists a pattern" alternative. *)
definition cnj :: "('a \<Rightarrow> 'b) \<Rightarrow> bool" where
  "cnj f \<equiv> (\<exists>c. f = (\<lambda>x. c)) \<or> inj f"

lemma cnj_cnsI: "(\<And>x. f x = c) \<Longrightarrow> cnj f" using cnj_def by blast
lemma cnj_injI: "(\<And>x y. f x = f y \<Longrightarrow> x = y) \<Longrightarrow> cnj f" by (simp add: cnj_def inj_def)


(* XXX Distributivity of multi-variable substitution via subf or subm
   could probably be derived from distributivity of single-variable substitution,
   to weaken the starting assumption we make. *)

(* type synonyms for term constructors of particular small arities of interest *)
type_synonym tc1 = "trm \<Rightarrow> trm"
type_synonym tc2 = "trm \<Rightarrow> trm \<Rightarrow> trm"
type_synonym tc3 = "trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm"

(* these definitions are intentionally specific to trm, and not arbitrary 'a::trms,
   in part because key properties we want are derivable only specifically for trm. *)
definition istc0 :: "trm \<Rightarrow> bool" where
  "istc0 c \<equiv> subm_dist0 c"
definition istc1 :: "tc1 \<Rightarrow> bool" where
  "istc1 c \<equiv> inj c \<and> subm_dist1 c"
definition istc2 :: "tc2 \<Rightarrow> bool" where
  "istc2 c \<equiv> inj (case_prod c) \<and> subm_dist1 (case_prod c)"
definition istc3 :: "tc3 \<Rightarrow> bool" where
  "istc3 c \<equiv> inj (case_prod (case_prod c)) \<and> subm_dist1 (case_prod (case_prod c))"


subsection "Constant term constructors"

lemma istc0_subm_distE: "istc0 c \<Longrightarrow> M \<downharpoonright> c = c" by (simp add: istc0_def subm_dist0_def)
lemma istc0_subf_distE: "istc0 c \<Longrightarrow> f \<downharpoonleft> c = c" by (metis istc0_subm_distE subf_to_subm_eqv)
lemma istc0_sub1_distE: "istc0 c \<Longrightarrow> [i\<Zpinj>s]c = c"
  by (metis istc0_subm_distE sub1_trm_free_ex_ne sub1_trm_nfree_eq trm_sub1_eq_subm)
lemma istc0_free_distE: "istc0 c \<Longrightarrow> free v c = False"
  using istc0_sub1_distE sub1_trm_free_ex_ne by blast
lemma istc0_fresh_distE: "istc0 c \<Longrightarrow> fresh v c = True"
  using freshI istc0_free_distE by auto

lemma istc0_trmOpr [simp]: "istc0 (trmOpr op 0 [])" by (simp add: istc0_def subm_dist0_def)


subsection "Single-argument term constructors"

lemma istc1I: "inj c \<Longrightarrow> subm_dist1 c \<Longrightarrow> istc1 c" by (simp add: istc1_def)
lemma istc1E: "istc1 c \<Longrightarrow> (inj c \<Longrightarrow> subm_dist1 c \<Longrightarrow> P) \<Longrightarrow> P" by (simp add: istc1_def)

lemma istc1_inj: "istc1 c \<Longrightarrow> inj c" by (simp add: istc1_def)

lemma istc1_subm_dist1: "istc1 c \<Longrightarrow> subm_dist1 c" by (simp add: istc1_def)
lemma istc1_subf_dist1: "istc1 c \<Longrightarrow> subf_dist1 c" by (simp add: istc1_def subm_dist1_subf)
lemma istc1_sub1_dist1: "istc1 c \<Longrightarrow> sub1_dist1 c" by (simp add: istc1_def subm_dist1_sub1)
lemma istc1_free_dist1: "istc1 c \<Longrightarrow> free_dist1 c"
  by (simp add: istc1_def istc1_sub1_dist1 sub1_dist_free_dist)

lemma istc1_injE: "istc1 c \<Longrightarrow> c x = c y \<Longrightarrow> x = y" by (meson injD istc1_def)
lemma istc1_subm_distE: "istc1 c \<Longrightarrow> M \<downharpoonright> c a = c (M \<downharpoonright> a)"
  using istc1_subm_dist1 subm_dist1_def by auto
lemma istc1_subf_distE: "istc1 c \<Longrightarrow> f \<downharpoonleft> c a = c (f \<downharpoonleft> a)"
  using istc1_subf_dist1 subf_dist1_def by blast

lemma istc1_sub1_distE: "istc1 c \<Longrightarrow> [i\<Zpinj>s]c a = c ([i\<Zpinj>s]a)"
  using istc1_sub1_dist1 sub1_dist1E by blast
lemma istc1_free_distE: "istc1 c \<Longrightarrow> free v (c a) = free v a"
  by (simp add: istc1_def istc1_sub1_dist1 sub1_dist_free_iff)
lemma istc1_fresh_distE: "istc1 c \<Longrightarrow> fresh v (c a) = fresh v a"
  by (simp add: fresh_def istc1_free_distE)

lemma istc1_trmOpr [simp]: "istc1 (\<lambda>a. trmOpr op 0 [a])"
  by (simp add: inj_def istc1_def subm_dist1_def)


subsection "Two-argument term constructors"

lemma istc2I:
  assumes inj: "\<And>x y x' y'. c x y = c x' y' \<Longrightarrow> x = x' \<and> y = y'"
    and   dst: "\<And>M x y. M \<downharpoonright> c x y = c (M \<downharpoonright> x) (M \<downharpoonright> y)"
  shows "istc2 c"
proof (unfold istc2_def, intro conjI)
  have "\<And>x y x' y'. (case_prod c) (x,y) = (case_prod c) (x',y') \<Longrightarrow> x = x' \<and> y = y'" 
    by (metis case_prod_conv inj)
  then show "inj (\<lambda>(x, y). c x y)"
    by (metis injI split_pairs)
next
  have "\<And>M x y. M \<downharpoonright> (case_prod c) (x,y) = (case_prod c) (M \<downharpoonright> x, M \<downharpoonright> y)"
    by (simp add: dst)
  then show "subm_dist1 (\<lambda>(x, y). c x y)"
    by (simp add: subm_def subm_dist1_def trms_map_prod_def)
qed

(*
lemma istc2_injI: 
  assumes inj: "\<And>x y x' y'. c x y = c x' y' \<Longrightarrow> x = x' \<and> y = y'" and
          dist: "\<And>f a b. f \<downharpoonleft> c a b = c (f \<downharpoonleft> a) (f \<downharpoonleft> b)"
  shows "istc2 c"
proof -
  from inj have i: "inj (case_prod c)"
    by (metis (no_types, opaque_lifting) case_prod_beta injI split_pairs)
  from dist have "subf_dist1 (case_prod c)"
    by (simp add: subf_def subf_dist1_def trms_map_prod_def)
  then show ?thesis by (simp add: i istc2_def)
qed
*)

lemma istc2_injE:
  assumes c: "istc2 c" and eq: "c x y = c x' y'"
  shows "x = x'" and "y = y'"
proof -
  from eq have "(case_prod c) (x,y) = (case_prod c) (x',y')" by fastforce
  then have eq': "(x,y) = (x',y')" by (meson c injD istc2_def)
  show "x = x'" using eq' by auto
  show "y = y'" using eq' by auto
qed

lemma istc2_subm_distE: assumes c: "istc2 c" shows "M \<downharpoonright> c a b = c (M \<downharpoonright> a) (M \<downharpoonright> b)"
proof -
  have "M \<downharpoonright> (case_prod c) (a,b) = (case_prod c) (M \<downharpoonright> a,M \<downharpoonright> b)"
    by (metis (no_types, opaque_lifting) c istc2_def split_pairs subm_def subm_dist1_def
        trms_map_prod_def)
  then show ?thesis by simp
qed

lemma istc2_subf_distE: assumes c: "istc2 c" shows "f \<downharpoonleft> c a b = c (f \<downharpoonleft> a) (f \<downharpoonleft> b)"
proof -
  have "f \<downharpoonleft> (case_prod c) (a,b) = (case_prod c) (f \<downharpoonleft> a,f \<downharpoonleft> b)"
    by (metis c istc2_subm_distE old.prod.case subf_to_subm_eqv)
  then show ?thesis by simp
qed

lemma istc2_sub1_distE: assumes c: "istc2 c" shows "[i\<Zpinj>s]c a b = c ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  by (simp add: c istc2_subm_distE sub1_dist2E sub1_dist2I trm_sub1_eq_subm)

lemma istc2_free_distE: assumes c: "istc2 c" shows "free v (c a b) \<longleftrightarrow> free v a \<or> free v b"
proof (intro iffI)
  show "free v (c a b) \<Longrightarrow> free v a \<or> free v b"
    by (metis c istc2_sub1_distE sub1_trm_free_iff_ex_ne)
  show "free v a \<or> free v b \<Longrightarrow> free v (c a b)"
    by (metis c istc2_injE(1,2) istc2_sub1_distE sub1_trm_free_iff_ex_ne)
qed

lemma istc2_fresh_distE: assumes c: "istc2 c" shows "fresh v (c a b) = (fresh v a \<and> fresh v b)"
  using c fresh_def istc2_free_distE by blast

lemma istc2_trmOpr [simp]: "istc2 (\<lambda>a b. trmOpr op 0 [a,b])"
proof (unfold istc2_def, intro conjI)
  show "inj (\<lambda>(a, b). trmOpr op 0 [a, b])" by (simp add: inj_def)
  show "subm_dist1 (\<lambda>(a, b). trmOpr op 0 [a, b])"
    by (metis (no_types, lifting) case_prod_unfold split_pairs subm_def subm_dist1_def subm_opr2
        trms_map_prod_def)
qed

lemma istc2_subm_dist2: "istc2 c \<Longrightarrow> subm_dist2 c" by (simp add: istc2_subm_distE subm_dist2_def)
lemma istc2_subf_dist2: "istc2 c \<Longrightarrow> subf_dist2 c" by (simp add: istc2_subf_distE subf_dist2_def)
lemma istc2_sub1_dist2: "istc2 c \<Longrightarrow> sub1_dist2 c" by (simp add: istc2_subm_dist2 subm_dist2_sub1)
lemma istc2_free_dist2: "istc2 c \<Longrightarrow> free_dist2 c" using free_dist2_def istc2_free_distE by blast


subsection "Three-argument term constructors"

lemma istc3_injE:
  assumes c: "istc3 c" and eq: "c x y z = c x' y' z'"
  shows "x = x'" and "y = y'" and "z = z'"
proof -
  from eq have "(case_prod (case_prod c)) ((x,y),z) = (case_prod (case_prod c)) ((x',y'),z')"
    by fastforce
  then have eq': "((x,y),z) = ((x',y'),z')" by (meson c injD istc3_def)
  show "x = x'" using eq' by auto
  show "y = y'" using eq' by auto
  show "z = z'" using eq' by auto
qed

lemma istc3_subm_distE: assumes c: "istc3 c" shows "M \<downharpoonright> c x y z = c (M \<downharpoonright> x) (M \<downharpoonright> y) (M \<downharpoonright> z)"
proof -
  have "M \<downharpoonright> (case_prod (case_prod c)) ((x,y),z) = (case_prod (case_prod c)) ((M\<downharpoonright>x,M\<downharpoonright>y),M\<downharpoonright>z)"
    by (metis (no_types, lifting) c istc3_def split_pairs subm_def subm_dist1_def
        trms_map_prod_def)
  then show ?thesis by simp
qed

lemma istc3_subf_distE: assumes c: "istc3 c" shows "f \<downharpoonleft> c x y z = c (f \<downharpoonleft> x) (f \<downharpoonleft> y) (f \<downharpoonleft> z)"
proof -
  have "f \<downharpoonleft> (case_prod (case_prod c)) ((x,y),z) = (case_prod (case_prod c)) ((f\<downharpoonleft>x,f\<downharpoonleft>y),f\<downharpoonleft>z)"
    by (metis c istc3_subm_distE old.prod.case subf_to_subm_eqv)
  then show ?thesis by simp
qed

lemma istc3_sub1_distE: assumes c: "istc3 c" shows "[i\<Zpinj>s]c x y z = c ([i\<Zpinj>s]x) ([i\<Zpinj>s]y) ([i\<Zpinj>s]z)"
  by (metis c istc3_subm_distE sub1_def trm_sub1_eq_subm trm_to_trm_def)

lemma istc3_free_distE:
  assumes c: "istc3 c"
  shows "free v (c x y z) \<longleftrightarrow> free v x \<or> free v y \<or> free v z"
proof (intro iffI)
  show "free v (c x y z) \<Longrightarrow> free v x \<or> free v y \<or> free v z"
    by (metis c istc3_sub1_distE sub1_trm_free_iff_ex_ne)
  show "free v x \<or> free v y \<or> free v z \<Longrightarrow> free v (c x y z)"
    by (metis c istc3_injE(1,2,3) istc3_sub1_distE sub1_trm_free_iff_ex_ne)
qed

lemma istc3_fresh_distE:
  assumes c: "istc3 c"
  shows "fresh v (c x y z) = (fresh v x \<and> fresh v y \<and> fresh v z)"
  using c fresh_def istc3_free_distE by blast

lemma istc3_trmOpr [simp]: "istc3 (\<lambda>x y z. trmOpr op 0 [x,y,z])"
proof (unfold istc3_def, intro conjI)
  show "inj (\<lambda>((x,y),z). trmOpr op 0 [x, y, z])" by (simp add: inj_def)
  show "subm_dist1 (\<lambda>((x,y),z). trmOpr op 0 [x, y, z])"
    by (smt (verit, ccfv_SIG) case_prod_unfold split_pairs subm_def subm_dist1_def subm_opr3
        trms_map_prod_def)
qed


subsection "Compositions of term constructors"

lemma istc1_id: "istc1 (\<lambda>x. x)" by (simp add: istc1_def subm_dist1_def)

lemma istc2_swap: assumes c: "istc2 c" shows "istc2 (\<lambda>a b. c b a)"
proof (unfold istc2_def, intro conjI)
  show "inj (\<lambda>(a, b). c b a)"
    by (smt (verit, best) c case_prodE2 case_prod_conv injI iso_tuple_UNIV_I istc2_injE(1,2)
        top_empty_eq2)
next
  show "subm_dist1 (\<lambda>(a, b). c b a)"
    by (smt (verit, ccfv_threshold) c case_prod_unfold istc2_def istc2_injE(1,2) istc2_subm_distE
        subm_dist1_def)
qed

lemma istc1_istc1_comp:
  assumes f: "istc1 f" and g: "istc1 g" shows "istc1 (\<lambda>a. g (f a))"
proof (unfold istc1_def, intro conjI)
  show "inj (\<lambda>a. g (f a))" by (meson f g injI istc1_injE)
  show "subm_dist1 (\<lambda>a. g (f a))" by (simp add: f g istc1_subm_distE subm_dist1_def)
qed

lemma istc2_istc1_comp:
  assumes f: "istc2 f" and g: "istc1 g" shows "istc2 (\<lambda>a b. g (f a b))"
proof (unfold istc2_def, intro conjI)
  show "inj (\<lambda>(a, b). g (f a b))"
    by (smt (verit, best) case_prod_beta f g inj_def istc1_injE istc2_def)
  show "subm_dist1 (\<lambda>(a, b). g (f a b))"
    by (smt (verit, best) case_prod_beta f g istc1_subm_distE istc2_def subm_dist1_def)
qed

lemma istc1_istc2_comp:
  assumes f1: "istc1 f1" and f2: "istc1 f2" and g: "istc2 g" shows "istc2 (\<lambda>a b. g (f1 a) (f2 b))"
proof (unfold istc2_def, intro conjI)
  show "inj (\<lambda>(a, b). g (f1 a) (f2 b))"
    by (smt (verit) case_prod_conv f1 f2 g inj_def istc1_injE istc2_injE(1,2) surj_pair)
  show "subm_dist1 (\<lambda>(a, b). g (f1 a) (f2 b))"
    by (smt (verit, ccfv_threshold) case_prod_unfold f1 f2 g istc1_subm_distE istc2_subm_distE
        split_pairs subm_def subm_dist1_def trms_map_prod_def)
qed

lemma istc2_istc2_comp:
  assumes f1: "istc2 f1" and f2: "istc2 f2" and g: "istc2 g" shows "istc2 (\<lambda>a b. g (f1 a b) (f2 a b))"
proof (unfold istc2_def, intro conjI)
  show "inj (\<lambda>(a, b). g (f1 a b) (f2 a b))"
    by (smt (verit) case_prod_conv f1 f2 g inj_def istc1_injE istc2_injE(1,2) surj_pair)
  show "subm_dist1 (\<lambda>(a, b). g (f1 a b) (f2 a b))"
    by (smt (verit, ccfv_threshold) case_prod_unfold f1 f2 g istc1_subm_distE istc2_subm_distE
        split_pairs subm_def subm_dist1_def trms_map_prod_def)
qed


end