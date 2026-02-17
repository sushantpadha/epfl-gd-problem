section "Abstract formal syntax with variable binding in de Bruijn notation"

theory Syntax_Term
  imports Coding Map_Ext
begin


section "Representation of formal term syntax with de Bruijn indices for variables"

(* define a generic single-sorted term syntax with binding via de Bruijn indices *)

type_synonym var = nat  (* variable encoded as a natural number *)
type_synonym opr = nat  (* operator encoded as a natural number *)

(* a generic abstract syntax for terms with variables, normal operators, and variable binders *)
datatype trm = 
    trmVar var                (* a variable reference *)
  | trmOpr opr nat "trm list" (* a k-ary operator that optionally binds variable(s) *)

(* a type of this class represents a collection of terms in some form that supports
   membership tests and structure-preserving mapping of member terms *)
(* XXX thinking of globally renaming trm to syn ("syntax") or something like that,
   to avoid confusion between "generic syntax term" and "well-formed term"... *)
class trms =
  fixes trms :: "'a \<Rightarrow> trm set"                (* the set of terms in this collection *)
    and trms_map :: "(trm \<Rightarrow> trm) \<Rightarrow> 'a \<Rightarrow> 'a" (* map each term in the collection *)

(* test whether variable v is free in a term t *)
fun trm_free :: "var \<Rightarrow> trm \<Rightarrow> bool" where
    "trm_free v (trmVar vr) = (v = vr)"
  | "trm_free v (trmOpr op nb ([])) = False"
  | "trm_free v (trmOpr op nb (t # ts)) = (trm_free (v+nb) t \<or> trm_free v (trmOpr op nb ts))"

(* set of free variables in a term *)
definition trm_free_vars :: "trm \<Rightarrow> var set" where
  "trm_free_vars t \<equiv> {x. trm_free x t}"

(* test whether variable index v is fresh for t,
   which we define to mean that v is strictly larger than any free variable in t. *)
definition trm_fresh :: "var \<Rightarrow> trm \<Rightarrow> bool" where
    "trm_fresh v t \<equiv> \<forall>v'. trm_free v' t \<longrightarrow> v' < v"

(* term is closed when it has no free variables *)
abbreviation trm_closed :: "trm \<Rightarrow> bool" where
    "trm_closed t \<equiv> trm_fresh 0 t"

definition free :: "var \<Rightarrow> 'a::trms \<Rightarrow> bool" where
  "free v T \<equiv> \<exists>t \<in> trms T. trm_free v t"

definition free_vars :: "'a::trms \<Rightarrow> var set" where
  "free_vars a \<equiv> {v. free v a}"

(* v is fresh for term t if all free variables in t are strictly lower than v *)
definition fresh :: "var \<Rightarrow> 'a::trms \<Rightarrow> bool" where
  "fresh v a \<equiv> \<forall>v'. free v' a \<longrightarrow> v' < v"

abbreviation closed :: "'a::trms \<Rightarrow> bool" where
  "closed a \<equiv> fresh 0 a"

(* distributivity of variable freeness into term constructors *)
definition free_dist :: "nat \<Rightarrow> ('a list \<Rightarrow> 'a::trms) \<Rightarrow> bool" where
  "free_dist k c \<equiv> \<forall>A. length A = k \<longrightarrow> (\<forall>v. \<forall>i<k. free v (c A) \<longleftrightarrow> free v (A!i))"
definition free_dist1 :: "('a \<Rightarrow> 'a::trms) \<Rightarrow> bool" where
  "free_dist1 c \<equiv> \<forall>v a. free v (c a) = free v a"
definition free_dist2 :: "('a \<Rightarrow> 'a \<Rightarrow> 'a::trms) \<Rightarrow> bool" where
  "free_dist2 c \<equiv> \<forall>v a b. free v (c a b) = free v a \<or> free v b"

(* lift all free variables in a term starting with v to insert n new free variable indices *)
fun trm_lift :: "var \<Rightarrow> nat \<Rightarrow> trm \<Rightarrow> trm" where
    "trm_lift v n (trmVar vr) = (if vr < v then trmVar vr else trmVar (vr + n))"
  | "trm_lift v n (trmOpr op nb T) = trmOpr op nb (map (trm_lift (v+nb) n) T)"

(* XXX deprecated in favor of 'lift' for 'trm option' type below *)
fun trm_option_lift :: "var \<Rightarrow> nat \<Rightarrow> trm option \<Rightarrow> trm option" where
    "trm_option_lift v n (Some t) = Some (trm_lift v n t)"
  | "trm_option_lift v n (None) = None"

(* lower all free variables in a term starting with v+n down to start at v *)
(* XXX maybe not useful, perhaps delete *)
fun trm_unlift :: "var \<Rightarrow> nat \<Rightarrow> trm \<Rightarrow> trm" where
    "trm_unlift v n (trmVar vr) = (if vr < v+n then trmVar vr else trmVar (vr - n))"
  | "trm_unlift v n (trmOpr op nb T) = trmOpr op nb (map (trm_unlift (v+nb) n) T)"

(* lift all terms in a collection identically *)
definition lift :: "var \<Rightarrow> nat \<Rightarrow> 'a::trms \<Rightarrow> 'a" where
  "lift v n T \<equiv> trms_map (trm_lift v n) T"

(* shorthand notation for the important common case of 'lift 0 1 a' *)
abbreviation lift_0_1 :: "'a::trms \<Rightarrow> 'a" ("\<upharpoonleft>_" [191] 190) where "\<upharpoonleft>a \<equiv> lift 0 1 a"

(* a term's depth is the maximum number of variables bound anywhere in the term *)
fun trm_depth :: "trm \<Rightarrow> nat" where
    "trm_depth (trmVar i) = 0"
  | "trm_depth (trmOpr op nb T) = nb + foldr (\<lambda>t m. max (trm_depth t) m) T 0"

(* nobind is true of a term or collection if it does not contain any bound variables *)
definition nobind :: "('a::trms) \<Rightarrow> bool" where "nobind C \<equiv> \<forall>t \<in> trms C. trm_depth t = 0"

lemma trm_lift_0_noop: "trm_lift v 0 t = t"
proof (induction t arbitrary: v)
  case (trmVar x)
  then show ?case by simp
next
  case (trmOpr op nb T)
  then show ?case by (simp add: list.map_ident_strong)
qed


subsection "Collections of terms"

(* it feels tempting to try doing this more generically, independent of the trm type,
   but that doesn't readily work because HOL classes can have only one type variable *)

(* a trm is just a singleton collection *)
instantiation trm :: trms begin
definition trms_trm_def: "trms t \<equiv> {t}"
definition trms_map_trm_def: "trms_map f t \<equiv> f t"
instance proof qed
end

lemma trms_trm_memb: "t \<in> trms u \<longleftrightarrow> t = u" by (simp add: trms_trm_def)
lemma trms_trm_membI: "t = u \<Longrightarrow> t \<in> trms u" by (simp add: trms_trm_def)
lemma trms_trm_membE: "t \<in> trms u \<Longrightarrow> t = u" by (simp add: trms_trm_def)


(* a set is a trm collection provided its elements are trm collections *)
instantiation set :: (trms) trms begin
definition trms_set_def: "trms S \<equiv> {t. \<exists>C \<in> S. t \<in> trms C}"
definition trms_map_set_def: "trms_map f S \<equiv> trms_map f ` S"
instance proof qed
end

lemma trms_set_empty [simp]: "trms {} = {}" by (simp add: trms_set_def)

lemma trms_set_memb: "t \<in> trms S \<longleftrightarrow> t \<in> S"
  by (simp add: trms_set_def trms_trm_memb)
lemma trms_set_membI: "t \<in> trms C \<Longrightarrow> C \<in> S \<Longrightarrow> t \<in> trms S"
  using trms_set_def by auto
lemma trms_set_membE: "t \<in> trms S \<Longrightarrow> (\<And>C. t \<in> trms C \<Longrightarrow> C \<in> S \<Longrightarrow> P) \<Longrightarrow> P"
  using trms_set_def by auto


(* a finite set is a trm collection provided its elements are trm collections *)
instantiation fset :: (trms) trms begin
definition trms_fset_def: "trms S \<equiv> {t. \<exists>C. C |\<in>| S \<and> t \<in> trms C}"
definition trms_map_fset_def: "trms_map f S \<equiv> trms_map f |`| S"
instance proof qed
end

lemma trms_fset_empty [simp]: "trms {||} = {}" by (simp add: trms_fset_def)

lemma trms_fset_memb: "t \<in> trms S \<longleftrightarrow> t |\<in>| S"
  by (simp add: trms_fset_def trms_trm_memb)
lemma trms_fset_membI: "t \<in> trms C \<Longrightarrow> C |\<in>| S \<Longrightarrow> t \<in> trms S"
  using trms_fset_def by auto
lemma trms_fset_membE: "t \<in> trms S \<Longrightarrow> (\<And>C. t \<in> trms C \<Longrightarrow> C |\<in>| S \<Longrightarrow> P) \<Longrightarrow> P"
  using trms_fset_def by auto

lemma trms_fset_finsertI1: "t \<in> trms a \<Longrightarrow> t \<in> trms (finsert a A)" using trms_fset_def by auto
lemma trms_fset_finsertI2: "t \<in> trms A \<Longrightarrow> t \<in> trms (finsert a A)"
  by (metis finsert_iff trms_fset_membE trms_fset_membI)


(* a list is a trm collection provided its elements are trm collections *)
instantiation list :: (trms) trms begin
definition trms_list_def: "trms L \<equiv> {t. \<exists>C \<in> set L. t \<in> trms C}"
definition trms_map_list_def: "trms_map f L \<equiv> map (trms_map f) L"
instance proof qed
end

lemma trms_list_empty [simp]: "trms [] = {}" by (simp add: trms_list_def)

lemma trms_list_memb: "t \<in> trms L \<longleftrightarrow> t \<in> set L"
  by (simp add: trms_list_def trms_trm_memb)
lemma trms_list_membI: "t \<in> trms C \<Longrightarrow> C \<in> set L \<Longrightarrow> t \<in> trms L"
  using trms_list_def by auto
lemma trms_list_membE: "t \<in> trms L \<Longrightarrow> (\<And>C. t \<in> trms C \<Longrightarrow> C \<in> set L \<Longrightarrow> P) \<Longrightarrow> P"
  using trms_list_def by auto


(* an option is a nonempty or empty collection *)
instantiation option :: (trms) trms begin
definition trms_option_def: "trms x \<equiv> case x of Some C \<Rightarrow> trms C | None \<Rightarrow> {}"
definition trms_map_option_def:"trms_map f x \<equiv> case x of Some C \<Rightarrow> Some (trms_map f C)
                                                        | None \<Rightarrow> None"
instance proof qed
end

lemma trms_option_Some [simp]: "trms (Some T) = trms T" by (simp add: trms_option_def)
lemma trms_option_None [simp]: "trms (None) = {}" by (simp add: trms_option_def)

lemma trms_option_memb: "t \<in> trms to \<longleftrightarrow> to = Some t"
  by (metis empty_iff not_Some_eq option.simps(4,5) trms_option_def trms_trm_memb)


(* a product is a collection of two collections *)
instantiation prod :: (trms,trms) trms begin
definition trms_prod_def: "trms p \<equiv> trms (fst p) \<union> trms (snd p)"
definition trms_map_prod_def: "trms_map f p \<equiv> (trms_map f (fst p),trms_map f (snd p))"
instance proof qed
end

lemma trms_prod_eq [simp]: "trms (a,b) = trms a \<union> trms b" by (simp add: trms_prod_def)

lemma trms_prod_memb: "t \<in> trms (a,b) \<longleftrightarrow> t \<in> trms a \<or> t \<in> trms b"
  by (simp add: trms_prod_def)
lemma trms_prod_membI1 [intro]: "t \<in> trms a \<Longrightarrow> t \<in> trms (a,b)" by auto
lemma trms_prod_membI2 [intro]: "t \<in> trms b \<Longrightarrow> t \<in> trms (a,b)" by auto
lemma trms_prod_membE [elim]: "t \<in> trms (a,b) \<Longrightarrow> (t \<in> trms a \<Longrightarrow> P) \<Longrightarrow> (t \<in> trms b \<Longrightarrow> P) \<Longrightarrow> P"
  by auto


subsection "Free variables"

(* all free variables in a term are within a particular range *)
(* XXX if useful, probably redefine with lo/hi range *)
definition freein :: "var \<Rightarrow> nat \<Rightarrow> 'a::trms \<Rightarrow> bool" where
  "freein v n a \<equiv> \<forall>i. free i a \<longrightarrow> i \<ge> v \<and> i < v+n"

(* no variables in a particular range {l..<h} are free in a given term *)
definition nfreein :: "var \<Rightarrow> var \<Rightarrow> 'a::trms \<Rightarrow> bool" where
  "nfreein l h a \<equiv> free_vars a \<inter> {l..<h} = {}"

lemma freeI: "t \<in> trms T \<Longrightarrow> trm_free v t \<Longrightarrow> free v T"
  using free_def by blast

lemma freeE: "free v T \<Longrightarrow> (\<And>t. t \<in> trms T \<Longrightarrow> trm_free v t \<Longrightarrow> P) \<Longrightarrow> P"
  using free_def by blast

lemma free_trm: "free v t = trm_free v t" by (simp add: free_def trms_trm_def)

lemma free_set_empty [simp]: "free v {} = False" by (simp add: free_def)

lemma free_fset_empty [simp]: "free v {||} = False" by (simp add: free_def)
lemma free_fset_insert_I1: "free i x \<Longrightarrow> free i (finsert x S)"
  by (metis free_def trms_fset_finsertI1)
lemma free_fset_insert_I2: "free i S \<Longrightarrow> free i (finsert x S)"
  using free_def trms_fset_finsertI2 by blast

lemma free_list_empty [simp]: "free v [] = False" by (simp add: free_def)

lemma free_list_consI1: "free v x \<Longrightarrow> free v (x#xs)"
  by (metis free_def list.set_intros(1) trms_list_membI)
lemma free_list_consI2: "free v xs \<Longrightarrow> free v (x#xs)"
  by (meson free_def list.set_intros(2) trms_list_membE trms_list_membI)
lemma free_list_consE: "free v (x#xs) \<Longrightarrow> (free v x \<Longrightarrow> P) \<Longrightarrow> (free v xs \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis free_def insert_iff list.simps(15) trms_list_membE trms_list_membI)
lemma free_list_cons: "free v (x#xs) = free v x \<or> free v xs"
  by (metis free_list_consE free_list_consI1)

lemma free_list_mapI: "free v (f x) \<Longrightarrow> x \<in> set xs \<Longrightarrow> free v (map f xs)"
proof (induction xs, simp)
  fix a xs
  show "(free v (f x) \<Longrightarrow> x \<in> set xs \<Longrightarrow> free v (map f xs)) \<Longrightarrow>
       free v (f x) \<Longrightarrow> x \<in> set (a # xs) \<Longrightarrow> free v (map f (a # xs))"
    using free_list_consI1 free_list_consI2 by fastforce
qed

lemma free_list_mapE: "free v (map f xs) \<Longrightarrow> (\<And>x. x \<in> set xs \<Longrightarrow> free v (f x) \<Longrightarrow> P) \<Longrightarrow> P"
proof (induction xs, simp)
  fix a xs
  show "(free v (map f xs) \<Longrightarrow> (\<And>x. x \<in> set xs \<Longrightarrow> free v (f x) \<Longrightarrow> P) \<Longrightarrow> P) \<Longrightarrow>
       free v (map f (a # xs)) \<Longrightarrow> (\<And>x. x \<in> set (a # xs) \<Longrightarrow> free v (f x) \<Longrightarrow> P) \<Longrightarrow> P"
    using free_list_cons by auto
qed

lemma free_list_map: "free v (map f xs) \<longleftrightarrow> (\<exists>x \<in> set xs. free v (f x))"
  by (metis free_list_mapE free_list_mapI)

lemma free_option_Some [simp]: "free v (Some t) = free v t" by (simp add: free_def)
lemma free_option_None [simp]: "free v (None) = False" by (simp add: free_def)

lemma free_prod_eq: "free v (a,b) = free v a \<or> free v b" by (meson free_def trms_prod_memb)
lemma free_prodI1: "free v a \<Longrightarrow> free v (a,b)" by (meson free_def trms_prod_membI1)
lemma free_prodI2: "free v b \<Longrightarrow> free v (a,b)" by (meson free_def trms_prod_membI2)
lemma free_prodE: "free v (a,b) \<Longrightarrow> (free v a \<Longrightarrow> P) \<Longrightarrow> (free v b \<Longrightarrow> P) \<Longrightarrow> P"
  using free_prod_eq by blast

lemma free_trm_opr_ex: "free i (trmOpr op nb T) \<Longrightarrow> \<exists>t \<in> set T. free (i+nb) t"
proof (induction T)
  show "free i (trmOpr op nb []) \<Longrightarrow> Bex (set []) (free (i + nb))"
    by (simp add: free_def trms_trm_memb)
next
  fix a T
  show "(free i (trmOpr op nb T) \<Longrightarrow> Bex (set T) (free (i + nb))) \<Longrightarrow>
           free i (trmOpr op nb (a # T)) \<Longrightarrow> Bex (set (a # T)) (free (i + nb))"
    using free_trm by auto
qed

lemma free_trm_oprE: "free i (trmOpr op nb T) \<Longrightarrow> (\<And>t. t \<in> set T \<Longrightarrow> free (i+nb) t \<Longrightarrow> P) \<Longrightarrow> P"
  using free_trm_opr_ex by blast

lemma trm_free_opr: "trm_free v (trmOpr op nb T) \<longleftrightarrow> (\<exists>t. t \<in> set T \<and> trm_free (v+nb) t)"
  by  (induction T, auto)

lemma trm_not_free_opr: "\<not>trm_free v (trmOpr op nb ts) \<Longrightarrow> t \<in> set ts \<Longrightarrow> \<not>trm_free (v+nb) t"
  using trm_free_opr by force

lemma trm_free_lift: "b \<le> i \<Longrightarrow> i < b+n \<Longrightarrow> \<not>trm_free i (trm_lift b n t)"
proof (induction t arbitrary: b i)
  fix x b i
  show "b \<le> i \<Longrightarrow> i < b + n \<Longrightarrow> \<not> trm_free i (trm_lift b n (trmVar x))"
    by simp
next
  fix op nb T b i
  thm trm_lift.simps
  assume ih: "\<And>t b i. t \<in> set T \<Longrightarrow> b \<le> i \<Longrightarrow> i < b + n \<Longrightarrow> \<not> trm_free i (trm_lift b n t)" and
         b: "b \<le> i" and i: "i < b+n"
  then have "\<And>t. t \<in> set T \<Longrightarrow> \<not> trm_free (i+nb) (trm_lift (b+nb) n t)"
    by simp
  then show "\<not> trm_free i (trm_lift b n (trmOpr op nb T))"
    by (simp add: trm_free_opr)
qed

lemma freeinI: "(\<And>i. free i a \<Longrightarrow> i \<ge> v) \<Longrightarrow> (\<And>i. free i a \<Longrightarrow> i < v+n) \<Longrightarrow> freein v n a"
  by (simp add: freein_def)
lemma freeinE: "freein v n a \<Longrightarrow> free i a \<Longrightarrow> (i \<ge> v \<Longrightarrow> i < v+n \<Longrightarrow> P) \<Longrightarrow> P"
  using freein_def by auto

lemma freein_ltE: "freein v n a \<Longrightarrow> i < v \<Longrightarrow> \<not>free i a"
  by (meson freeinE linorder_not_le)

lemma freein_geE: "freein v n a \<Longrightarrow> i \<ge> v+n \<Longrightarrow> \<not>free i a"
  by (meson freeinE linorder_not_le)

lemma freein_fresh: "freein v n a \<Longrightarrow> fresh (v+n) a"
  by (simp add: freein_def fresh_def)

(*
lemma freein_opr: "freein v n (trmOpr op nb T) \<Longrightarrow> t \<in> set T \<Longrightarrow> freein (v+nb) n t"
proof -
  assume f: "freein v n (trmOpr op nb T)" and t: "t \<in> set T"
  have "\<And>i. free i t \<Longrightarrow> v+nb \<le> i \<and> i < v+nb+n"
  proof -
    fix i
    assume "free i t"
    then obtain j where "free j (trmOpr op nb T)" and "i=j+nb" sledgehamme

    then have "free i (trmOpr op nb T)" using free_trm_def t trm_free_opr by auto
    then show "v \<le> i \<and> i < v+n" using f freeinE by blast
  qed
  have "\<And>i. free (i+nb) t \<Longrightarrow> free i (trmOpr op nb T)"
    using free_trm_def t trm_free_opr by auto
qed

proof (induction t)
  fix i
  show "freein v n (trmOpr op nb T) \<Longrightarrow> trmVar i \<in> set T \<Longrightarrow> freein (v + nb) n (trmVar i)"
  proof (cases "i < v+nb")
  qed
qed
*)


subsection "Free variable sets"

lemma "trm_free_vars (trm_lift 2 n (trmOpr op 3 [trmVar 0, trmVar 4, trmVar 5])) = {1, 2+n}"
  by (auto simp add: trm_free_vars_def)
lemma "trm_free_vars (trm_lift 3 n (trmOpr op 2 [trmVar 0, trmVar 4, trmVar 5])) = {2, 3+n}"
  by (auto simp add: trm_free_vars_def)

lemma fv_opr: "trm_free_vars (trmOpr op nb T) = {x. x + nb \<in> \<Union>(set (map trm_free_vars T))}"
proof (induction T, simp add: trm_free_vars_def)
  fix a T
  assume ih: "trm_free_vars (trmOpr op nb T) = {x. x + nb \<in> \<Union>(set (map trm_free_vars T))}"
  have "trm_free_vars (trmOpr op nb (a#T)) = {x. trm_free (x+nb) a \<or> trm_free x (trmOpr op nb T)}"
    using trm_free_vars_def by auto
  also have "... = {x. trm_free (x+nb) a} \<union> (trm_free_vars (trmOpr op nb T))"
    using trm_free_vars_def by auto
  also have "... = {x. trm_free (x+nb) a} \<union> {x. x + nb \<in> \<Union>(set (map trm_free_vars T))}"
    using ih by simp
  also have "... = {x. x+nb \<in> trm_free_vars a \<or> x+nb \<in> \<Union>(set (map trm_free_vars T))}"
    using trm_free_vars_def by blast
  finally show "trm_free_vars (trmOpr op nb (a#T)) = {x. x + nb \<in> \<Union>(set (map trm_free_vars (a#T)))}"
    by auto
qed

lemma fv_opr0: "trm_free_vars (trmOpr op 0 T) = \<Union>(set (map trm_free_vars T))"
  using fv_opr by auto

lemma fin_fv: "finite (trm_free_vars t)"
proof (induction t)
  case (trmVar x)
  have "trm_free_vars (trmVar x) = {x}" by (simp add: trm_free_vars_def)
  then show ?case by simp
next
  case (trmOpr op nb T)
  then have fin: "finite (\<Union>(set (map trm_free_vars T)))" by simp
  have inj: "inj (\<lambda>x. x + nb)" by simp
  have "trm_free_vars (trmOpr op nb T) = {x. x + nb \<in> \<Union>(set (map trm_free_vars T))}" using fv_opr by simp
  then show ?case using fin inj finite_inverse_image by metis
qed

lemma free_vars_memb: "v \<in> free_vars x = free v x" by (simp add: free_vars_def)

lemma free_vars_oprI: "free (v+b) t \<Longrightarrow> t \<in> set T \<Longrightarrow> v \<in> free_vars (trmOpr op b T)"
  using free_trm free_vars_memb trm_not_free_opr by blast
lemma free_vars_oprE: "v \<in> free_vars (trmOpr op b T) \<Longrightarrow> (\<And>t. t \<in> set T \<Longrightarrow> free (v+b) t \<Longrightarrow> P) \<Longrightarrow> P"
  using free_trm_oprE free_vars_memb by blast


subsection "Fresh variables"

lemma freshI: "(\<And>v'. free v' a \<Longrightarrow> v' < v) \<Longrightarrow> fresh v a" by (simp add: fresh_def)
lemma freshE: "fresh v a \<Longrightarrow> free v' a \<Longrightarrow> (v' < v \<Longrightarrow> P) \<Longrightarrow> P" using fresh_def by blast
lemma fresh_nfreeE: "fresh v a \<Longrightarrow> v \<le> v' \<Longrightarrow> (\<not>free v' a \<Longrightarrow> P) \<Longrightarrow> P"
  using fresh_def linorder_not_less by blast

lemma fresh_trm_fresh: "fresh v t \<longleftrightarrow> trm_fresh v t"
  by (simp add: free_trm fresh_def trm_fresh_def)

lemma fresh_freein: "fresh n a \<Longrightarrow> freein 0 n a"
  by (simp add: freeinI fresh_def)

lemma fresh_mono: "fresh i x \<Longrightarrow> i \<le> j \<Longrightarrow> fresh j x"
  by (meson fresh_def order_less_le_trans)

lemma trm_fresh_varI [intro]: "j < i \<Longrightarrow> trm_fresh i (trmVar j)"
  by (simp add: trm_fresh_def)

lemma trm_fresh_ex: "\<exists>x. trm_fresh x t"
proof -
  have "finite (trm_free_vars t)" by (simp add: fin_fv)
  obtain x where "Max (trm_free_vars t) = x" by auto
  have "trm_fresh (Suc x) t"
    unfolding trm_fresh_def
  proof (intro allI impI)
    fix v'
    assume "trm_free v' t"
    then have "v' \<in> trm_free_vars t" by (simp add: trm_free_vars_def)
    then show "v' < Suc x" using Max_ge \<open>Max (trm_free_vars t) = x\<close> \<open>finite (trm_free_vars t)\<close> le_imp_less_Suc by blast
  qed
  then show ?thesis by auto
qed

lemma trm_fresh_ex2: "\<exists>x. trm_fresh x s \<and> trm_fresh x t"
proof -
  obtain i where i: "trm_fresh i s" using trm_fresh_ex by blast
  obtain j where j: "trm_fresh j t" using trm_fresh_ex by blast
  have "trm_fresh (max i j) s \<and> trm_fresh (max i j) t"
    by (meson i j less_max_iff_disj trm_fresh_def)
  then show ?thesis by auto
qed

lemma fresh_trm_ex: "\<exists>x. fresh x (t::trm)"
  by (metis free_def fresh_def trm_fresh_def trm_fresh_ex2 trms_trm_memb)

lemma fresh_trm_ex2: "\<exists>x. fresh x (s::trm) \<and> fresh x (t::trm)"
  by (metis fresh_mono fresh_trm_ex nle_le)

lemma fresh_trm_ex3: "\<exists>x. fresh x (s::trm) \<and> fresh x (t::trm) \<and> fresh x (u::trm)"
  by (metis fresh_mono fresh_trm_ex nle_le)

lemma trm_fresh_opr: "\<And>t. t \<in> set T \<Longrightarrow> trm_fresh x (trmOpr op nb T) \<Longrightarrow> trm_fresh (x+nb) t"
proof (rule ccontr)
  fix t
  assume "t \<in> set T" and fr: "trm_fresh x (trmOpr op nb T)" and "\<not>trm_fresh (x+nb) t"
  then obtain y where "trm_free y t \<and> y \<ge> x+nb" using linorder_not_le trm_fresh_def by auto
  then have "trm_free (y-nb) (trmOpr op nb T)" using \<open>t \<in> set T\<close> trm_free_opr by auto
  then show False by (meson \<open>trm_free y t \<and> x + nb \<le> y\<close> fr add_leE leD less_diff_conv2 trm_fresh_def)
qed

lemma fresh_trm_var: "fresh v (trmVar i) \<longleftrightarrow> i < v"
  by (simp add: free_trm fresh_def)

lemma fresh_trm_oprI: assumes f: "\<And>t. t \<in> set T \<Longrightarrow> fresh (i+b) t" shows "fresh i (trmOpr op b T)"
proof (intro freshI)
  fix j
  assume "free j (trmOpr op b T)"
  then obtain t where "free (j+b) t" and "t \<in> set T" by (meson free_trm_oprE)
  then show "j < i" by (meson add_less_imp_less_right f freshE)
qed

lemma fresh_trm_oprE: "fresh v (trmOpr op nb T) \<Longrightarrow> t \<in> set T \<Longrightarrow> fresh (v+nb) t"
  by (metis empty_iff free_def freshI fresh_nfreeE insert_iff linorder_not_le trm_fresh_def
      trm_fresh_opr trms_trm_def)

lemma fresh_setI: "(\<And>v' a. a \<in> S \<Longrightarrow> free v' a \<Longrightarrow> v' < v) \<Longrightarrow> fresh v S"
  by (meson free_def freshI trms_set_membE)
lemma fresh_setE: "fresh v S \<Longrightarrow> a \<in> S \<Longrightarrow> free v' a \<Longrightarrow> (v' < v \<Longrightarrow> P) \<Longrightarrow> P"
  by (meson free_def fresh_def trms_set_membI)

lemma fresh_fsetI: "(\<And>v' a. a |\<in>| S \<Longrightarrow> free v' a \<Longrightarrow> v' < v) \<Longrightarrow> fresh v S"
  by (meson free_def fresh_def trms_fset_membE)
lemma fresh_fsetE: "fresh v S \<Longrightarrow> a |\<in>| S \<Longrightarrow> free v' a \<Longrightarrow> (v' < v \<Longrightarrow> P) \<Longrightarrow> P"
  by (meson free_def freshE trms_fset_membI)

lemma fresh_fset_finsertI: "fresh v x \<Longrightarrow> fresh v S \<Longrightarrow> fresh v (finsert x S)"
  by (metis finsert_iff fresh_def fresh_fsetE fresh_fsetI)

lemma fresh_fset_ex: "\<exists>i. fresh i (S::trm fset)"
proof (induction S)
  have "fresh 0 {||}" by (simp add: fresh_def)
  then show "\<exists>x. fresh x {||}" by (simp add: fresh_def)
next
  fix x S
  assume x: "x |\<notin>| S" and ih: "\<exists>i. fresh i (S::trm fset)"
  obtain i where i: "fresh i x" using fresh_trm_ex by auto
  obtain j where j: "fresh j S" using ih by auto
  have i': "fresh (max i j) x" using fresh_mono i max.cobounded1 by blast
  have j': "fresh (max i j) S" using fresh_mono j max.cobounded2 by blast
  have "fresh (max i j) (finsert x S)" using fresh_fset_finsertI i' j' by blast
  then show "\<exists>v. fresh v (finsert x S)" by auto
qed

lemma fresh_prodI: "fresh v x \<Longrightarrow> fresh v y \<Longrightarrow> fresh v (x,y)"
  by (meson free_prod_eq fresh_def)

lemma fresh_prod_ex: "\<exists>i. fresh i a \<Longrightarrow> \<exists>i. fresh i b \<Longrightarrow> \<exists>i. fresh i (a,b)"
proof -
  assume a: "\<exists>i. fresh i a" and b: "\<exists>i. fresh i b"
  obtain i where i: "fresh i a" using a fresh_trm_ex by auto
  obtain j where j: "fresh j b" using b fresh_trm_ex by auto
  have "fresh (max i j) (a,b)" by (meson free_prodE fresh_def i j less_max_iff_disj)
  then show "\<exists>i. fresh i (a,b)" by auto
qed

definition least_fresh :: "trm \<Rightarrow> nat" where
  "least_fresh t \<equiv> if trm_free_vars t = {} then 0 else Max (trm_free_vars t)"

lemma Suc_least_fresh: "trm_fresh (Suc (least_fresh t)) t"
  unfolding trm_fresh_def
proof (intro allI impI)
  fix v'
  assume "trm_free v' t"
  then have "v' \<in> trm_free_vars t" by (simp add: trm_free_vars_def)
  then show "v' < Suc (least_fresh t)" using fin_fv least_fresh_def less_Suc_eq_le by force
qed

lemma least_fresh_least: "trm_fresh i t \<Longrightarrow> least_fresh t \<le> i"
  by (metis Max_in fin_fv least_fresh_def linorder_not_le mem_Collect_eq nat_le_linear trm_free_vars_def trm_fresh_def zero_le)

lemma fresh_1_trmVar: "fresh 1 (trmVar i) \<Longrightarrow> i = 0"
  by (simp add: fresh_trm_var)

lemma fresh_2_trmVar: "fresh 2 (trmVar i) \<Longrightarrow> i = 0 \<or> i = 1"
  by (simp add: fresh_trm_var less_2_cases)


subsection "Closed terms"

lemma closed_fset: "\<forall>t |\<in>| S. closed t \<Longrightarrow> closed S" by (meson freshE fresh_fsetI)
lemma closed_list: "\<forall>t \<in> set L. closed t \<Longrightarrow> closed L" by (meson free_def fresh_def trms_list_membE)
lemma closed_prodI: "closed a \<Longrightarrow> closed b \<Longrightarrow> closed (a,b)" by (meson free_prodE fresh_def)

lemma closed_prodE: "closed (a,b) \<Longrightarrow> (closed a \<Longrightarrow> closed b \<Longrightarrow> P) \<Longrightarrow> P"
  by (meson free_prodI1 free_prodI2 fresh_def)

lemma closed_prod_eq: "closed (a,b) \<longleftrightarrow> closed a \<and> closed b"
  using closed_prodE closed_prodI by blast

lemma trm_closed_fv: "trm_closed t \<Longrightarrow> trm_free_vars t = {}"
  by (simp add: trm_free_vars_def trm_fresh_def)

lemma trm_closed_opr0: "list_all trm_closed T \<longleftrightarrow> trm_closed (trmOpr op 0 T)"
proof (intro iffI)
  show "list_all trm_closed T \<Longrightarrow> trm_closed (trmOpr op 0 T)"
    unfolding trm_fresh_def
  proof (intro allI impI)
    fix v'
    assume cl: "list_all (\<lambda>t. \<forall>v'. trm_free v' t \<longrightarrow> v' < 0) T" and "trm_free v' (trmOpr op 0 T)"
    then obtain t where "t \<in> set T \<and> trm_free v' t" using trm_free_opr by fastforce
    then have "\<not>trm_closed t" using trm_fresh_def by auto
    from cl have "Ball (set T) (\<lambda>t. \<forall>v'. trm_free v' t \<longrightarrow> v' < 0)" by (simp add: Ball_set_list_all)
    then have "False" using \<open>\<not> trm_closed t\<close> \<open>t \<in> set T \<and> trm_free v' t\<close> by auto
    then show "v' < 0" by simp
  qed
next
  show "trm_closed (trmOpr op 0 T) \<Longrightarrow> list_all trm_closed T "
    by (metis Ball_set Nat.add_0_right trm_fresh_def trm_not_free_opr)
qed



subsection "Lifting terms and related types"

lemma lift_trm_eq: "lift v n t = trm_lift v n t" by (simp add: lift_def trms_map_trm_def)

lemma lift_trm_var: "lift v n (trmVar vr) = (if vr < v then trmVar vr else trmVar (vr + n))"
  by (simp add: lift_trm_eq)
lemma lift_trm_var_lt: "vr < v \<Longrightarrow> lift v n (trmVar vr) = trmVar vr"
  by (simp add: lift_trm_var)
lemma lift_trm_var_ge: "vr \<ge> v \<Longrightarrow> lift v n (trmVar vr) = trmVar (vr + n)"
  using lift_trm_var by auto
lemma lift_trm_opr: "lift v n (trmOpr op nb T) = trmOpr op nb (map (trm_lift (v+nb) n) T)"
  by (simp add: lift_trm_eq)

lemma lift_set_eq: "lift v n S = (lift v n) ` S"
  by (smt (verit) image_cong lift_def trms_map_set_def)

lemma lift_fset_eq: "lift v n S = (lift v n) |`| S"
  by (metis (no_types, lifting) ext lift_def trms_map_fset_def)

lemma lift_list_eq: "lift v n L = map (lift v n) L"
  by (simp add: lift_def trms_map_list_def)

lemma lift_option_Some [simp]: "lift v n (Some T) = Some (lift v n T)"
  by (simp add: lift_def trms_map_option_def)
lemma lift_option_None [simp]: "lift v n (None) = None"
  by (simp add: lift_def trms_map_option_def)

lemma lift_prod_eq: "lift v n (a,b) = (lift v n a, lift v n b)"
  by (simp add: lift_def trms_map_prod_def)

lemma free_lift_trm: "b \<le> i \<Longrightarrow> i < b+n \<Longrightarrow> \<not>free i (lift b n (t::trm))"
  by (simp add: free_trm lift_trm_eq trm_free_lift)

lemma trm_lift_0 [simp]: "trm_lift v 0 t = t"
proof (induction t arbitrary: v, simp)
  fix op nb T v
  show "(\<And>t v. t \<in> set T \<Longrightarrow> trm_lift v 0 t = t) \<Longrightarrow> trm_lift v 0 (trmOpr op nb T) = trmOpr op nb T"
    by (induction T, auto)
qed

lemma trm_lift_fresh: "trm_fresh v t \<Longrightarrow> trm_lift v n t = t"
proof (induction t arbitrary: v)
  fix i v
  show "trm_fresh v (trmVar i) \<Longrightarrow> trm_lift v n (trmVar i) = trmVar i"
    by (simp add: trm_fresh_def)
next
  fix op b T v
  thm trm_lift.simps
  assume ih: "\<And>t v. t \<in> set T \<Longrightarrow> trm_fresh v t \<Longrightarrow> trm_lift v n t = t"
  then have "\<And>t. t \<in> set T \<Longrightarrow> trm_fresh (v+b) t \<Longrightarrow> trm_lift (v+b) n t = t" .
  then show "trm_fresh v (trmOpr op b T) \<Longrightarrow> trm_lift v n (trmOpr op b T) = trmOpr op b T"
    by (simp add: map_idI trm_fresh_opr)
qed

lemma lift_trm_fresh: "fresh v (t::trm) \<Longrightarrow> lift v n t = t"
  by (simp add: free_trm fresh_def lift_trm_eq trm_fresh_def trm_lift_fresh)

lemma lift_trm_fset_fresh: "fresh v (t::trm fset) \<Longrightarrow> lift v n t = t"
  by (metis fresh_def fresh_fsetE fset.map_ident_strong lift_fset_eq lift_trm_fresh)

lemma trm_lift_closed: "trm_closed t \<Longrightarrow> trm_lift v n t = t"
  by (simp add: trm_fresh_def trm_lift_fresh)

lemma lift_trm_closed: "closed (t::trm) \<Longrightarrow> lift v n t = t"
  by (simp add: fresh_def lift_trm_fresh)

lemma lift_trm_fset_closed: "closed (t::trm fset) \<Longrightarrow> lift v n t = t"
  by (simp add: fresh_def lift_trm_fset_fresh)

lemma trm_lift_lift [simp]: "trm_lift v n1 (trm_lift v n2 t) = trm_lift v (n1+n2) t"
  by (induction t arbitrary: v, auto)

lemma lift_lift_trm [simp]: "lift v n1 (lift v n2 (t::trm)) = lift v (n1+n2) t"
  by (simp add: lift_trm_eq)

lemma lift_lift_trm_option [simp]: "lift v n1 (lift v n2 (t::trm option)) = lift v (n1+n2) t"
  by (metis lift_lift_trm lift_option_None lift_option_Some option.collapse)

lemma trm_lift_0_lift_v_lt: "i < v \<Longrightarrow> trm_lift 0 nb (trm_lift v n (trmVar i)) = trmVar (i+nb)"
  by simp
lemma trm_lift_0_lift_v_ge: "i \<ge> v \<Longrightarrow> trm_lift 0 nb (trm_lift v n (trmVar i)) = trmVar (i+n+nb)"
  by simp

lemma lift_trm_0 [simp]: "lift v 0 (t::trm) = t"
  by (simp add: lift_trm_eq)

lemma lift_trm_set_0 [simp]: "lift v 0 (S::trm set) = S"
  by (simp add: lift_set_eq)

lemma lift_trm_fset_0 [simp]: "lift v 0 (S::trm fset) = S"
  by (simp add: fset.map_ident_strong lift_fset_eq)

lemma lift_trm_list_0 [simp]: "lift v 0 (S::trm list) = S"
  by (simp add: lift_list_eq map_idI)

lemma "trm_unlift v n (trm_lift v n t) = t"
proof (induction t arbitrary: v)
  fix i v
  show "trm_unlift v n (trm_lift v n (trmVar i)) = trmVar i"
    by simp
next
  fix op b T v
  assume "\<And>t v. t \<in> set T \<Longrightarrow> trm_unlift v n (trm_lift v n t) = t"
  then have "map (\<lambda>t. trm_unlift (v+b) n (trm_lift (v+b) n t)) T = T"
    by (simp add: list.map_ident_strong)
  then have "map (trm_unlift (v+b) n) (map (trm_lift (v+b) n) T) = T"
    by (simp add: o_def)
  then show "trm_unlift v n (trm_lift v n (trmOpr op b T)) = trmOpr op b T"
    by simp
qed

(* lifting a free variable is equivalent to lifting its successor *)
lemma lift_trm_suc: "\<not>free v (t::trm) \<Longrightarrow> lift (Suc v) l t = lift v l t"
proof (induction t arbitrary: v)
  fix i v
  show "\<not> free v (trmVar i) \<Longrightarrow> lift (Suc v) l (trmVar i) = lift v l (trmVar i)"
    by (simp add: free_trm lift_trm_var)
next
  fix op nb T v
  assume ih: "(\<And>t v. t \<in> set T \<Longrightarrow> \<not> free v t \<Longrightarrow> lift (Suc v) l t = lift v l t)" and
         nf: "\<not> free v (trmOpr op nb T)"
  then have "\<And>t. t \<in> set T \<Longrightarrow> \<not> free (v+nb) t"
    by (simp add: free_trm trm_not_free_opr)
  then have ih': "\<And>t. t \<in> set T \<Longrightarrow> lift (Suc (v+nb)) l t = lift (v+nb) l t"
    by (simp add: ih)
  then show "lift (Suc v) l (trmOpr op nb T) = lift v l (trmOpr op nb T)"
    by (simp add: lift_trm_eq)
qed

lemma freein_trm_le_lift_eq: "freein v n (t::trm) \<Longrightarrow> b \<le> v \<Longrightarrow> lift b l t = lift v l t"
proof (induction "v-b" arbitrary: v b, simp)
  fix x v b
  assume "\<And>v b. x = v - b \<Longrightarrow> freein v n t \<Longrightarrow> b \<le> v \<Longrightarrow> lift b l t = lift v l t"
  then show "Suc x = v - b \<Longrightarrow> freein v n t \<Longrightarrow> b \<le> v \<Longrightarrow> lift b l t = lift v l t"
    by (metis Suc_diff_Suc Suc_leD Suc_le_eq diff_diff_cancel diff_le_self freein_ltE
        lift_trm_suc)
qed

lemma nfreeinI: "(\<And>i. l \<le> i \<Longrightarrow> i < h \<Longrightarrow> \<not> free i a) \<Longrightarrow> nfreein l h a"
  by (metis atLeastLessThan_iff disjoint_iff free_vars_def mem_Collect_eq nfreein_def)

lemma nfreeinE: "nfreein l h a \<Longrightarrow> l \<le> i \<Longrightarrow> i < h \<Longrightarrow> (\<not>free i a \<Longrightarrow> P) \<Longrightarrow> P"
  using free_vars_def nfreein_def by fastforce

(* there are trivially no free variables in an empty range *)
lemma nfreein_empty: "h \<le> l \<Longrightarrow> nfreein l h a" by (simp add: nfreeinI)

lemma nfreein_upper: "nfreein l h a \<Longrightarrow> l \<le> v \<Longrightarrow> nfreein v h a"
  by (meson nfreeinE nfreeinI order_trans)

lemma nfreein_lower: "nfreein l h a \<Longrightarrow> v \<le> h \<Longrightarrow> nfreein l v a"
  by (meson nfreeinE nfreeinI order.strict_trans2)

lemma nfreein_trm_lift: "nfreein v (v+n) (lift v n (t::trm))"
proof (intro nfreeinI)
  fix i
  assume "v \<le> i" and "i < v + n"
  then show "\<not> free i (lift v n t)" by (rule free_lift_trm)
qed

lemma nfreein_trm_lift_eq: "nfreein v (v+n) (t::trm) \<Longrightarrow> lift (v+n) l t = lift v l t"
proof (induction n, simp)
  fix n
  assume ih: "nfreein v (v+n) t \<Longrightarrow> lift (v + n) l t = lift v l t" and 
         nf: "nfreein v (v + Suc n) t"
  then have "nfreein v (v+n) t" by (metis less_SucI nat_arith.suc1 nfreeinE nfreeinI)
  then have "lift (v + n) l t = lift v l t" by (simp add: ih)
  then show "lift (v + Suc n) l t = lift v l t"
    by (metis add_Suc_right le_add1 lessI lift_trm_suc nf nfreeinE)
qed

lemma nfreein_trm_lift_eq_hi: "nfreein l h (t::trm) \<Longrightarrow> l \<le> v \<Longrightarrow> v \<le> h \<Longrightarrow> lift v n t = lift h n t"
  by (metis le_iff_add nfreein_trm_lift_eq nfreein_upper)

lemma nfreein_trm_lift_eq_lo: "nfreein l h (t::trm) \<Longrightarrow> l \<le> v \<Longrightarrow> v \<le> h \<Longrightarrow> lift v n t = lift l n t"
  using le_Suc_ex nfreein_lower nfreein_trm_lift_eq by fastforce

(*
lemma nfreein_lift_trm: "nfreein v n (t::trm) \<Longrightarrow> v \<le> b \<Longrightarrow> b \<le> v+n \<Longrightarrow> nfreein (v+l) n (lift b l t)"
proof (induction t arbitrary: v b)
  fix i v b
  show "nfreein v n (trmVar i) \<Longrightarrow> v \<le> b \<Longrightarrow> b \<le> v + n \<Longrightarrow> nfreein (v+l) n (lift b l (trmVar i))"
    by (smt (verit, del_insts) ab_semigroup_add_class.add_ac(1) add.commute add_leD2
        add_le_cancel_right free_trm_def le_iff_add lift_trm_var linorder_not_less nfreein_def
        trm_free.simps(1))
next
  fix op nb T v b
  assume ih: "\<And>t v b. t \<in> set T \<Longrightarrow> nfreein v n t \<Longrightarrow> v \<le> b \<Longrightarrow> b \<le> v + n
                       \<Longrightarrow> nfreein (v+l) n (lift b l t)" and
         nf: "nfreein v n (trmOpr op nb T)" and blo: "v \<le> b" and bhi: "b \<le> v + n"
(*
  then have ih': "\<And>t. t \<in> set T \<Longrightarrow> nfreein (v+l+nb) n (lift (b+nb) l t)" sledgehamme *)

  have "\<And>t. t \<in> set T \<Longrightarrow> nfreein (v+l) n (lift b l t)"
  proof (intro nfreeinI)
    fix t i
    assume t: "t \<in> set T" and ilo: "v + l \<le> i" and ihi: "i < v + l + n" and f: "free i (lift b l t)"
    then have "free (i+l) (trmOpr op nb T)" sledgehamme
  qed
  then show "nfreein (v+l) n (lift b l (trmOpr op nb T))"
qed
*)

lemma free_lift_lt: "i < v \<Longrightarrow> free i (lift v n (t::trm)) = free i t"
proof (induction t arbitrary: i v)
  fix x i v
  show "i < v \<Longrightarrow> free i (lift v n (trmVar x)) = free i (trmVar x)"
    by (simp add: free_trm lift_trm_var)
next
  fix op nb T i v
  assume ih: "\<And>t i v. (t::trm) \<in> set T \<Longrightarrow> i < v \<Longrightarrow> free i (lift v n t) = free i t" and
         i: "i < (v::nat)"
  then have ih': "\<And>t. t \<in> set T \<Longrightarrow> free (i+nb) (lift (v+nb) n t) = free (i+nb) t" by simp
  have "free i (trmOpr op nb (map (trm_lift (v+nb) n) T)) = free i (trmOpr op nb T)"
  proof (intro iffI)
    assume "free i (trmOpr op nb (map (trm_lift (v + nb) n) T))"
    then obtain tm where "tm \<in> set (map (trm_lift (v+nb) n) T)" and ftm: "free (i+nb) tm"
      using free_trm_opr_ex by blast
    then obtain t where t: "t \<in> set T" and "tm = trm_lift (v+nb) n t" by auto
    then have "free (i+nb) t" using ftm ih' lift_trm_eq by auto
    then show "free i (trmOpr op nb T)"
      using free_trm t trm_not_free_opr by blast
  next
    assume "free i (trmOpr op nb T)"
    then obtain t where t: "t \<in> set T" and ft: "free (i+nb) t"
      using free_trm_opr_ex by blast
    then have "free (i+nb) (trm_lift (v+nb) n t)"
      using i ih lift_trm_eq by auto
    then show "free i (trmOpr op nb (map (trm_lift (v + nb) n) T))"
      using free_trm t trm_free_opr by auto
  qed
  then show "free i (lift v n (trmOpr op nb T)) = free i (trmOpr op nb T)"
    by (simp add: lift_trm_opr)
qed

lemma free_lift_ge: "i \<ge> v \<Longrightarrow> free (i+n) (lift v n (t::trm)) = free i t"
proof (induction t arbitrary: i v)
  fix x i v
  show "i \<ge> v \<Longrightarrow> free (i+n) (lift v n (trmVar x)) = free i (trmVar x)"
    by (simp add: free_trm lift_trm_var)
next
  fix op nb T i v
  assume ih: "\<And>t i v. (t::trm) \<in> set T \<Longrightarrow> v \<le> i \<Longrightarrow> free (i+n) (lift v n t) = free i t" and
         i: "v \<le> (i::nat)"
  then have ih': "\<And>t. t \<in> set T \<Longrightarrow> free (i+n+nb) (lift (v+nb) n t) = free (i+nb) t"
    by (metis ab_semigroup_add_class.add_ac(1) add.commute add_le_cancel_right)
  have "free (i+n) (trmOpr op nb (map (trm_lift (v+nb) n) T)) = free i (trmOpr op nb T)"
  proof (intro iffI)
    assume "free (i+n) (trmOpr op nb (map (trm_lift (v + nb) n) T))"
    then obtain tm where "tm \<in> set (map (trm_lift (v+nb) n) T)" and ftm: "free (i+n+nb) tm"
      using free_trm_opr_ex by blast
    then obtain t where t: "t \<in> set T" and "tm = trm_lift (v+nb) n t" by auto
    then have "free (i+nb) t" using ftm ih' lift_trm_eq by auto
    then show "free i (trmOpr op nb T)"
      using free_trm t trm_not_free_opr by blast
  next
    assume "free i (trmOpr op nb T)"
    then obtain t where t: "t \<in> set T" and ft: "free (i+nb) t"
      using free_trm_opr_ex by blast
    then have "free (i+n+nb) (trm_lift (v+nb) n t)"
      using ih' lift_trm_eq by auto
    then show "free (i+n) (trmOpr op nb (map (trm_lift (v + nb) n) T))"
      using free_trm t trm_free_opr by auto
  qed
  then show "free (i+n) (lift v n (trmOpr op nb T)) = free i (trmOpr op nb T)"
    by (simp add: lift_trm_opr)
qed

lemma nfreein_lift_le: "h \<le> v \<Longrightarrow> nfreein l h (lift v n (t::trm)) = nfreein l h t"
  by (meson free_lift_lt nfreeinE nfreeinI order.strict_trans2)

lemma nfreein_lift_trm: "nfreein l h (t::trm) \<Longrightarrow> l \<le> v \<Longrightarrow> v \<le> h \<Longrightarrow> nfreein l (h+n) (lift v n t)"
proof -
  assume nf: "nfreein l h t" and vlo: "l \<le> v" and vhi: "v \<le> h"
  have lh: "nfreein l h (lift h n t)" by (simp add: nf nfreein_lift_le)
  then have "nfreein l (h+n) (lift h n t)" by (meson lh free_lift_trm leI nfreeinE nfreeinI)
  then show "nfreein l (h+n) (lift v n t)"
    using nf nfreein_trm_lift_eq_hi vhi vlo by presburger
qed

lemma fresh_trm_lift: "fresh v (t::trm) \<Longrightarrow> fresh (v+l) (lift 0 l t)"
proof (intro freshI)
  fix i
  assume trm_free_vars: "fresh v t" and fl: "free i (lift 0 l t)"
  show "i < v + l"
  proof (cases "i < l")
    show "i < l \<Longrightarrow> i < v + l" by simp
  next
    assume "\<not> i < l"
    then have "free (i-l) t"
      by (metis add.commute add_diff_inverse_nat fl free_lift_ge zero_le)
    then have "i-l < v" using fresh_def trm_free_vars by blast
    then show "i < v + l" by simp
  qed
qed

(*
lemma nfreein_lift_trm: "nfreein v n (t::trm) \<Longrightarrow> v \<le> b \<Longrightarrow> b \<le> v+n \<Longrightarrow> nfreein v (n+l) (lift b l t)"
proof (induction t arbitrary: v b)
  fix i v b
  show "nfreein v n (trmVar i) \<Longrightarrow> v \<le> b \<Longrightarrow> b \<le> v + n \<Longrightarrow> nfreein v (n + l) (lift b l (trmVar i))"
    by (smt (verit, del_insts) ab_semigroup_add_class.add_ac(1) add.commute add_leD2
        add_le_cancel_right free_trm_def le_iff_add lift_trm_var linorder_not_less nfreein_def
        trm_free.simps(1))
next
  fix op nb T v b
  assume ih: "\<And>t v b. t \<in> set T \<Longrightarrow> nfreein v n t \<Longrightarrow> v \<le> b \<Longrightarrow> b \<le> v + n
                       \<Longrightarrow> nfreein v (n + l) (lift b l t)" and
         nf: "nfreein v n (trmOpr op nb T)" and blo: "v \<le> b" and bhi: "b \<le> v + n"

  define v' where "v' \<equiv> v+nb"
  define b' where "b' \<equiv> b+nb"

  have "lift b l (trmOpr op nb T) = trmOpr op nb (map (trm_lift b' l) T)"
    by (simp add: b'_def lift_trm_def)

  thm nfreein_trm_lift_eq
(*
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_lift b' l t = trm_lift v' (n+l) t"
*)

  have "\<And>t. t \<in> set T \<Longrightarrow> nfreein (v+nb) (n + l) (lift (b+nb) l t)"
  proof (intro nfreeinI)
    fix t i
    assume t: "t \<in> set T" and ilo: "v + nb \<le> i" and ihi: "i < v + nb + (n + l)"
    show "\<not> free i (lift (b + nb) l t)"
    proof (cases "free i (lift (b + nb) l t)", simp)
      assume f: "free i (lift (b + nb) l t)"
      have "nb \<le> i" using add_leD2 ilo by blast
      then have "free (i-nb) (trmOpr op nb T)" sledgehamme
    qed
  qed
  then show "nfreein v (n + l) (lift b l (trmOpr op nb T))"
qed

lemma freein_lift_trm: "freein v n (t::trm) \<Longrightarrow> b \<le> v \<Longrightarrow> freein (v+l) n (lift b l t)"
proof (induction t arbitrary: v b)
  fix i v b
  assume f: "freein v n (trmVar i)" and b: "b \<le> v"
  then have eq: "lift b l (trmVar i) = trmVar (i+l)"
    by (simp add: free_trm_def freein_def lift_trm_var)
  have "fresh (v+l+n) (trmVar (i+l))"
    by (metis ab_semigroup_add_class.add_ac(1) add.commute add_less_cancel_left f free_trm_def
        freein_fresh fresh_def trm_free.simps(1))
  then have "freein (v+l) n (trmVar (i+l))"
    by (metis add.commute add_diff_cancel_left' f free_trm_def freein_def fresh_def less_diff_conv
        linorder_not_less trm_free.simps(1))
  then show "freein (v+l) n (lift b l (trmVar i))" by (simp add: eq)
next
  fix op nb T v b
  assume ih: "\<And>t v b. t \<in> set T \<Longrightarrow> freein v n t \<Longrightarrow> b \<le> v \<Longrightarrow> freein (v + l) n (lift b l t)" and
         f: "freein v n (trmOpr op nb T)" and b: "b \<le> v"
  then have "\<And>t. t \<in> set T \<Longrightarrow> freein (v+nb) n t" sledgehamm
  then have "\<And>t. t \<in> set T \<Longrightarrow> freein (v+nb) n t \<Longrightarrow> freein (v+nb+l) n (lift (b+nb) l t)"
  thm trm_lift.simps
  then show "freein (v + l) n (lift b l (trmOpr op nb T))"
qed
*)

lemma trm_lift_2_le: "v' \<le> v \<Longrightarrow> trm_lift v' n' (trm_lift v n t) = trm_lift (v+n') n (trm_lift v' n' t)"
proof (induction t arbitrary: v v')
  fix i v v'
  show "v' \<le> v \<Longrightarrow> trm_lift v' n' (trm_lift v n (trmVar i)) =
                   trm_lift (v + n') n (trm_lift v' n' (trmVar i))"
    by simp
next
  fix op nb T v v'
  assume ih: "\<And>t v v'. t \<in> set T \<Longrightarrow> v' \<le> v
                        \<Longrightarrow> trm_lift v' n' (trm_lift v n t) =
                            trm_lift (v + n') n (trm_lift v' n' t)" and
         v: "(v'::nat) \<le> v"
  show "trm_lift v' n' (trm_lift v n (trmOpr op nb T)) =
       trm_lift (v + n') n (trm_lift v' n' (trmOpr op nb T))"
  proof (auto)
    fix t
    show "t \<in> set T \<Longrightarrow>
         trm_lift (v' + nb) n' (trm_lift (v + nb) n t) =
         trm_lift (v + n' + nb) n (trm_lift (v' + nb) n' t)"
      by (metis add.assoc add.commute add_le_cancel_right ih v)
  qed
qed


subsection "Binding depth of terms and collections"

lemma trm_depth_le_opr: "t \<in> set T \<Longrightarrow> trm_depth t \<le> trm_depth (trmOpr op nb T)"
  by (induction T, auto)

lemma trm_nobind_var [simp]: "nobind (trmVar i) = True"
  by (simp add: nobind_def trms_trm_memb)

lemma trm_nobind_opr: "nobind (trmOpr op nb T) \<Longrightarrow> t \<in> set T \<Longrightarrow> nobind t"
  by (metis le_zero_eq nobind_def trm_depth_le_opr trms_trm_memb)

lemma trm_option_lift_0 [simp]: "trm_option_lift v 0 t = t"
  by (cases t, auto)

lemma trm_option_lift_eq: "trm_option_lift v b t = lift v b t"
  by (metis lift_option_None lift_option_Some lift_trm_eq trm_option_lift.elims)


subsection "Term encoding"

(* encode an abstract syntax term as a natural number, using Cantor pairings and list encoding *)
fun trm_encode :: "trm \<Rightarrow> nat" where
    "trm_encode (trmVar vr) = \<langle>0, vr\<rangle>"
  | "trm_encode (trmOpr op nb T) = \<langle>1, op, nb, \<lbrace>map trm_encode T\<rbrace>\<rangle>"

lemma trm_encode_inj: "inj trm_encode"
proof (intro injI)
  fix x y
  show "trm_encode x = trm_encode y \<Longrightarrow> x = y"
  proof (induction x arbitrary: y, auto)
    fix x y
    show "\<langle>0,x\<rangle> = trm_encode y \<Longrightarrow> trmVar x = y"
      by (cases y, auto)
  next
    fix xop xnb xT y
    assume ih: "\<And>x y. x \<in> set xT \<Longrightarrow> trm_encode x = trm_encode y \<Longrightarrow> x = y"
    show "\<langle>Suc 0,xop,xnb,\<lbrace>map trm_encode xT\<rbrace>\<rangle> = trm_encode y \<Longrightarrow> trmOpr xop xnb xT = y"
    proof (cases y, auto)
      fix yop ynb yT
      assume "\<langle>Suc 0,xop,xnb,\<lbrace>map trm_encode xT\<rbrace>\<rangle> = \<langle>Suc 0,yop,ynb,\<lbrace>map trm_encode yT\<rbrace>\<rangle>"
      then have eq: "map trm_encode xT = map trm_encode yT" by (auto)
      from ih and eq show "xT = yT"
      proof (induction xT arbitrary: yT, simp)
        fix xa xs yT
        assume ih1: "\<And>yT. (\<And>x y. x \<in> set xs \<Longrightarrow> trm_encode x = trm_encode y \<Longrightarrow> x = y) \<Longrightarrow>
                           map trm_encode xs = map trm_encode yT \<Longrightarrow> xs = yT" and
               ih2: "\<And>x y. x \<in> set (xa # xs) \<Longrightarrow> trm_encode x = trm_encode y \<Longrightarrow> x = y"
        show "map trm_encode (xa # xs) = map trm_encode yT \<Longrightarrow> xa # xs = yT"
        proof (cases yT, simp)
          fix ya ys
          assume "map trm_encode (xa # xs) = map trm_encode yT" and yT: "yT = ya # ys"
          then have "map trm_encode (xa # xs) = map trm_encode (ya # ys)" by (simp)
          then have "trm_encode xa # map trm_encode xs = trm_encode ya # map trm_encode ys" by (simp)
          then have eqa: "trm_encode xa = trm_encode ya" and 
                    eqs: "map trm_encode xs = map trm_encode ys" by (auto)

          from ih2 and eqa have eqa': "xa = ya" by (auto)

          from ih2 have ih2': "\<And>x y. x \<in> set xs \<Longrightarrow> trm_encode x = trm_encode y \<Longrightarrow> x = y" by (auto)
          then have ih1': "\<And>yT. map trm_encode xs = map trm_encode yT \<Longrightarrow> xs = yT" by (rule ih1)
          from ih1' and eqs have eqs': "xs = ys" by (auto)

          show "xa # xs = yT" by (simp add: eqa' eqs' yT)
        qed
      qed
    qed
  qed
qed


(* generic term syntax is codable *)
instantiation trm :: coding
begin

definition
  encode_trm_def: "\<lbrace>n\<rbrace> \<equiv> trm_encode n"

lemma encode_trm_inj: "inj (encode::trm \<Rightarrow> nat)"
  unfolding encode_trm_def
  by (rule trm_encode_inj)

instance proof qed (rule encode_trm_inj)
end

lemma arg_lt_op: "t \<in> set T \<Longrightarrow> \<lbrace>t\<rbrace> < \<lbrace>trmOpr op nb T\<rbrace>"
proof -
  assume "t \<in> set T"
  then have "\<lbrace>t\<rbrace> \<in> set (map trm_encode T)" by (simp add: encode_trm_def)
  then have "\<lbrace>t\<rbrace> < \<lbrace>map trm_encode T\<rbrace>" by (metis encode_list_lt encode_nat_def)
  then have "\<lbrace>t\<rbrace> < \<langle>1, op, nb, \<lbrace>map trm_encode T\<rbrace>\<rangle>"
    by (meson cpair_yle dual_order.strict_trans1)
  then show ?thesis by (simp add: encode_trm_def)
qed

lemma opr_gt0: "\<lbrace>trmOpr op nb T\<rbrace> > 0"
proof -
  have "\<lbrace>trmOpr op nb T\<rbrace> = \<langle>1, op, nb, \<lbrace>map trm_encode T\<rbrace>\<rangle>" by (simp add: encode_trm_def)
  then show "\<lbrace>trmOpr op nb T\<rbrace> > 0"
    by (metis bot_nat_0.not_eq_extremum cpair_xle not_one_le_zero)
qed

lemma op_le_code: "op \<le> \<lbrace>trmOpr op nb T\<rbrace>"
  by (metis cpair_xle cpair_yle encode_trm_def le_trans trm_encode.simps(2))

lemma nb_le_code: "nb \<le> \<lbrace>trmOpr op nb T\<rbrace>"
  by (metis cpair_xle cpair_yle encode_trm_def le_trans trm_encode.simps(2))

lemma opr_le: "\<lbrace>T\<rbrace> \<le> \<lbrace>T'\<rbrace> \<Longrightarrow> \<lbrace>trmOpr op nb T\<rbrace> \<le> \<lbrace>trmOpr op nb T'\<rbrace>"
proof -
  assume "\<lbrace>T\<rbrace> \<le> \<lbrace>T'\<rbrace>"
  then have "\<langle>nb, \<lbrace>T\<rbrace>\<rangle> \<le> \<langle>nb, \<lbrace>T'\<rbrace>\<rangle>" using cpair_y_le by auto
  then have "\<langle>op, nb, \<lbrace>T\<rbrace>\<rangle> \<le> \<langle>op, nb, \<lbrace>T'\<rbrace>\<rangle>" using cpair_y_le by auto
  then have "\<langle>1, op, nb, \<lbrace>T\<rbrace>\<rangle> \<le> \<langle>1, op, nb, \<lbrace>T'\<rbrace>\<rangle>" using cpair_y_le by auto
  then show "\<lbrace>trmOpr op nb T\<rbrace> \<le> \<lbrace>trmOpr op nb T'\<rbrace>"
    by (metis encode_list_nat encode_trm_def map_eq_conv trm_encode.simps(2))
qed

lemma arg_num_le_code: "length T \<le> \<lbrace>trmOpr op nb T\<rbrace>"
proof -
  have "length (map trm_encode T) \<le> \<lbrace>map trm_encode T\<rbrace>" using encode_list_len by blast
  then have "length (map trm_encode T) \<le> \<lbrace>trmOpr op nb T\<rbrace>"
    by (metis cpair_yle dual_order.trans encode_trm_def trm_encode.simps(2))
  then show "length T \<le> \<lbrace>trmOpr op nb T\<rbrace>" by simp
qed

lemma enc_v0: "\<lbrace>trmVar 0\<rbrace> = 0" by (simp add: cpair_def encode_trm_def)

lemma enc_fv: "trm_free n t \<Longrightarrow> n \<le> \<lbrace>t\<rbrace>"
proof (induction t arbitrary: n)
  case (trmVar x)
  then show ?case by (simp add: encode_trm_def)
next
  case (trmOpr op nb T)
  then show ?case by (meson add_leD1 arg_lt_op dual_order.strict_iff_not order.trans trm_free_opr)
qed

lemma Suc_enc_fresh: "trm_fresh (Suc \<lbrace>t\<rbrace>) t"
  by (simp add: less_Suc_eq_le trm_fresh_def enc_fv)

lemma trm_enc_le_lift: "\<lbrace>t\<rbrace> \<le> \<lbrace>trm_lift v nb t\<rbrace>"
proof (induction t arbitrary: v nb)
  case (trmVar x)
  then show ?case by (simp add: cpair_y_le encode_trm_def)
next
  case (trmOpr op nb' T)
  then have "\<And>t. t \<in> set T \<Longrightarrow> \<lbrace>t\<rbrace> \<le> \<lbrace>trm_lift (v+nb') nb t\<rbrace>"
    by blast
  then have "\<lbrace>T\<rbrace> \<le> \<lbrace>map (trm_lift (v+nb') nb) T\<rbrace>"
    using encode_list_map_le by blast
  then have "\<lbrace>map trm_encode T\<rbrace> \<le> \<lbrace>map trm_encode (map (trm_lift (v+nb') nb) T)\<rbrace>"
    by (metis encode_list_nat encode_trm_def list.map_cong0)
  then show ?case unfolding encode_trm_def using trm_encode.simps by (simp add: cpair_y_le)
qed

lemma least_fresh_le: "\<not>closed t \<Longrightarrow> least_fresh t \<le> \<lbrace>t\<rbrace>"
proof -
  assume "\<not>closed t"
  then have "trm_free_vars t \<noteq> {}"
    by (simp add: fresh_trm_fresh trm_free_vars_def trm_fresh_def)
  then have "least_fresh t = Max (trm_free_vars t)" by (simp add: least_fresh_def)
  then have "least_fresh t \<in> trm_free_vars t" by (simp add: \<open>trm_free_vars t \<noteq> {}\<close> fin_fv)
  then have "trm_free (least_fresh t) t" by (simp add: trm_free_vars_def)
  then show "least_fresh t \<le> \<lbrace>t\<rbrace>"
    using enc_fv by blast
qed

instantiation trm :: linorder
begin

definition less_eq_trm: "(t::trm) \<le> t' \<equiv> \<lbrace>t\<rbrace> \<le> \<lbrace>t'\<rbrace>"
definition lt_trm: "(t::trm) < t' \<equiv> \<lbrace>t\<rbrace> < \<lbrace>t'\<rbrace>"

instance proof
  fix x y z :: trm
  show "(x < y) = (x \<le> y \<and> \<not> y \<le> x)"
    by (simp add: less_eq_trm lt_trm order.strict_iff_not)
  show "x \<le> y \<Longrightarrow> y \<le> z \<Longrightarrow> x \<le> z" by (simp add: less_eq_trm)
  show "x \<le> x" by (simp add: less_eq_trm)
  show "x \<le> y \<Longrightarrow> y \<le> x \<Longrightarrow> x = y" using less_eq_trm by auto
  show "x \<le> y \<or> y \<le> x" using less_eq_trm by force
qed

end


subsection "HOL types that are injectible into the generic trm syntax"

(* a type of this class may be injected into exactly one syntactic trm *)
(*
class trm = trms +
  assumes trms_singleton: "\<exists>t'. trms t = {t'}"
    and   trms_map_def: "trms_map f t = the_inv trms (f ` trms t)"
begin

definition to_trm :: "'a \<Rightarrow> trm" where "to_trm t \<equiv> SOME t'. trms t = {t'}"
definition of_trm :: "trm \<Rightarrow> 'a" where "of_trm \<equiv> the_inv to_trm"

lemma "inj to_trm" sledgehamme

lemma trms_eq: "trms t = {to_trm t}"
  by (metis (mono_tags, lifting) local.trms_singleton someI_ex to_trm_def)

lemma "to_trm (of_trm t) = t" sledgehamme
lemma "of_trm (to_trm t) = t" sledgehamme

lemma trms_map_eq: "range f \<subseteq> range to_trm \<Longrightarrow> trms_map f (to_trm t) = to_trm (trms_map f t)"
proof (unfold trms_map_def)
  assume sub: "range f \<subseteq> range to_trm"
  obtain ts where ts: "trms t = {ts}" using trms_eq by auto
  then have "f ` trms t = {f ts}" by simp
  then have "the_inv trms (f ` trms t) = of_trm 
qed

end
*)

(* a type of this class may be injected into exactly one syntactic trm *)
class trm = trms +
  fixes to_trm :: "'a::trms \<Rightarrow> trm"             (* convert an arbitrary term type to a trm *)
    and of_trm :: "trm \<Rightarrow> 'a::trms"             (* convert in the other direction *)
  assumes inj_to_trm: "inj to_trm"              (* to_trm injects 'a into the generic syntax *)
    and   of_trm_inv: "of_trm (to_trm a) = a"
    and   trms_def: "trms a = {to_trm a}"
    and   trms_map_def: "f (to_trm a) \<in> range to_trm \<Longrightarrow> trms_map f (to_trm a) = f (to_trm a)"
    and   lift_to_trm: "lift n b (to_trm a) = to_trm (lift n b a)"
begin

(*
lemma trms_map_eq: "range f \<subseteq> range to_trm \<Longrightarrow> trms_map f (to_trm t) = to_trm (trms_map f t)"
  by (simp add: f_the_inv_into_f image_subset_iff local.inj_to_trm local.trms_map_def
      trms_map_trm_def)
*)


(* convert between 'a lists and trm lists *)

(* construct a list of 't from a list of generic term representations *)
fun to_trm_list :: "'a list \<Rightarrow> trm list" where
    "to_trm_list ([]) = []"
  | "to_trm_list (a # A) = to_trm a # to_trm_list A"

(* construct a list of 't from a list of generic term representations *)
fun of_trm_list :: "trm list \<Rightarrow> 'a list" where
    "of_trm_list ([]) = []"
  | "of_trm_list (t # T) = of_trm t # of_trm_list T"


(* Constructors for variables and operators.
   These predicates test specific constructors, in part for use defining subclasses and locales,
   and in part because constructor-existence predicates would fail to depend on the type 'a,
   and as a result would be invalid definitions within a HOL type-class. *)
(* XXX these are fine but maybe not useful
(* test whether cons is a constructor for variables from some codable variable type *)
definition var_cons :: "('v::coding \<Rightarrow> 'a) \<Rightarrow> bool" where
  "var_cons cons \<equiv> \<forall>v. cons v = of_trm (trmVar \<lbrace>v\<rbrace>)"

(* test whether cons is a constructor that can produce a countably-infinite set of variables *)
definition var_cons_infinite :: "('v::coding \<Rightarrow> 'a) \<Rightarrow> bool" where
  "var_cons_infinite cons \<equiv> var_cons cons \<and> \<not>finite (UNIV::'v set)"

(* test whether operator op has a na-ary, nb-binding constructor cons *)
definition opr_cons :: "'o::coding \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('a list \<Rightarrow> 'a) \<Rightarrow> bool" where
  "opr_cons op na nb cons \<equiv> \<forall>A. length A = na \<longrightarrow> cons A = of_trm (trmOpr \<lbrace>op\<rbrace> nb (to_trm_list A))"

(* Abbreviations for common arities of ordinary non-binding operators.
   These predicates don't preclude operator overloading:
   e.g., an operator could be both binary and unary and a constant. *)

(* test whether operator op has a constant constructor yielding constant value c *)
abbreviation opr_cons_constant :: "'o::coding \<Rightarrow> 'a \<Rightarrow> bool" where
  "opr_cons_constant op c \<equiv> opr_cons op 0 0 (\<lambda>A. c)"

(* test whether op is a unary operator with 1-argument constructor cons *)
abbreviation opr_cons_unary :: "'o::coding \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> bool" where
  "opr_cons_unary op cons \<equiv> opr_cons op 1 0 (\<lambda>A. cons (A!0))"

(* test whether op is a binary operator with 2-argument constructor cons *)
abbreviation opr_cons_binary :: "'o::coding \<Rightarrow> ('a \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> bool" where
  "opr_cons_binary op cons \<equiv> opr_cons op 2 0 (\<lambda>A. cons (A!0) (A!1))"
*)

lemma to_trm_inj: "to_trm x = to_trm y \<Longrightarrow> x = y"
  by (rule injD, rule inj_to_trm)

(*
lemma to_trm_eqE: "to_trm x = to_trm y \<Longrightarrow> (x = y \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto dest: to_trm_eq)
*)

end

(* Type trm is trivially of class trm *)
instantiation trm :: trm begin

definition trm_to_trm_def [simp]: "to_trm t \<equiv> t"
definition trm_of_trm_def [simp]: "of_trm t \<equiv> t"

lemma trms_map: "trms_map f t = f t"
  by (simp add: trms_map_trm_def)

(* probably don't need
lemma trms_map_the_inv: "trms_map f t = the_inv (\<lambda>t. t) (f t)"
  by (metis inj_on_id2 the_inv_f_f trms_map_trm_def)
*)

instance proof qed (unfold trm_to_trm_def, auto simp: trms_trm_def trms_map)

end


subsection "A locale for HOL types that are injectible into the generic trm syntax"

(* XXX might be replaced by the class above; took me a while to figure out how to formulate it *)

(* The syntax_trm_inj locale represents any HOL term type injectible into
   the generic 'trm' syntax type above using de Bruijn indices for variables.
   This locale has three parameters: a function injecting concrete term-type 't into trm,
   a constructor for variable-reference terms,
   and a HOL map that yields constructors for all valid (o,k,b) tuples
   where o is a codable operator, k is a finite arity, and b is the number of fresh variables bound.
   This formulation thus allows operators with fixed or variable arity, fixed or variable binding. *)
(* XXX could be a type class; would that be better? *)
(* XXX this formulation is really designed only for a single-sorted syntax, not multi-sorted.
   How hard to extend to multi-sorted syntax? 
   As long as we don't (yet) require the constructors to cover to_trm's range completely,
   then multiple interpretations of syntax_trm_inj can inhabit a single to_trm... *)
(* XXX probably obsolete
locale syntax_trm_inj =
  fixes to_trm :: "'t \<Rightarrow> trm"                      (* to_trm injects 't into the generic syntax *)
  assumes to_trm_inj: "inj to_trm"
begin

definition trm_valid :: "trm \<Rightarrow> bool" where
  "trm_valid t \<equiv> t \<in> range to_trm"

fun trm_list_valid :: "trm list \<Rightarrow> bool" where
    "trm_list_valid ([]) = True"
  | "trm_list_valid (t # T) = (trm_valid t \<and> trm_list_valid T)"

(* this more concise formulation probably works fine but is less clear and obvious...
definition trm_list_valid :: "trm list \<Rightarrow> bool" where
  "trm_list_valid T \<equiv> (fold (\<lambda>t b. trm_valid t \<and> b) T) True"
*)

(* of_trm is just the inverse of the injective to_trm function, defined within to_trm's range *)
definition of_trm :: "trm \<Rightarrow> 't" where
  "of_trm \<equiv> the_inv to_trm"


(* convert between 't lists and trm lists *)

(* construct a list of 't from a list of generic term representations *)
fun to_trm_list :: "'t list \<Rightarrow> trm list" where
    "to_trm_list ([]) = []"
  | "to_trm_list (t # T) = to_trm t # to_trm_list T"

(* construct a list of 't from a list of generic term representations *)
fun of_trm_list :: "trm list \<Rightarrow> 't list" where
    "of_trm_list ([]) = []"
  | "of_trm_list (t # T) = of_trm t # of_trm_list T"


(* the valid variables are those whose coded representations are constructible with to_trm *)
definition var_valid :: "'v::coding \<Rightarrow> bool" where
  "var_valid v \<equiv> trmVar \<lbrace>v\<rbrace> \<in> range to_trm"

(* construct a variable-reference term, assuming v is a valid variable *)
definition cons_var :: "'v::coding \<Rightarrow> 't" where
  "cons_var v \<equiv> of_trm (trmVar \<lbrace>v\<rbrace>)"


(* determine if a given arity and binding number is valid for a given operator *)
definition opr_valid :: "'o::coding \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "opr_valid op na nb \<equiv> \<forall>T. length T = na \<and> trm_list_valid T \<longrightarrow> trmOpr \<lbrace>op\<rbrace> nb T \<in> range to_trm"

(* construct an operator term, assuming the combination of arity and binding level are valid *)
definition cons_opr :: "'o::coding \<Rightarrow> nat \<Rightarrow> 't list \<Rightarrow> 't" where
  "cons_opr op nb T \<equiv> of_trm (trmOpr \<lbrace>op\<rbrace> nb (to_trm_list T))"

(* the constructors for valid operator,arity,binding combinations are injective into 't
lemma cons_bij: "opr_valid op na nb \<Longrightarrow> inj_on (cons_opr op nb) {T. length T = na}"
proof -
qed
*)

(* constructors for distinct operators yield distinct elements of 't 
lemma opr_distinct: "o1 \<noteq> o2 \<Longrightarrow> 
                     opr_valid o1 na1 nb1 \<Longrightarrow> opr_valid o2 na2 nb2 \<Longrightarrow> 
                     length T1 = na1 \<Longrightarrow> length T2 = na2
                     \<Longrightarrow> cons_opr o1 nb1 T1 \<noteq> cons_opr o2 nb2 T2"
proof -
qed
*)


(* Abbreviations for common arities of ordinary non-binding operators.
   These predicates don't preclude operator overloading:
   e.g., an operator could be both binary and unary and a constant. *)

(* a "constant" is just an operator that is valid for arity with no variable binding *)
abbreviation opr_constant :: "'o::coding \<Rightarrow> bool" where
  "opr_constant op \<equiv> opr_valid op 0 0"

(* a unary operator is one valid for arity 1 with no variable binding *)
abbreviation opr_unary :: "'o::coding \<Rightarrow> bool" where
  "opr_unary op \<equiv> opr_valid op 1 0"

(* a binary operator is one valid for arity 1 with no variable binding *)
abbreviation opr_binary :: "'o::coding \<Rightarrow> bool" where
  "opr_binary op \<equiv> opr_valid op 2 0"



lemma to_trm_eq: "to_trm x = to_trm y \<Longrightarrow> x = y"
  by (rule injD, rule to_trm_inj)

lemma to_trm_eqE: "to_trm x = to_trm y \<Longrightarrow> (x = y \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto dest: to_trm_eq)

end


(* this locale represents any syntax with an infinite supply of variables *)
locale syntax_infinite_vars = syntax_trm_inj +
  assumes "\<not>finite {v. trmVar v \<in> range to_trm}"
begin

(* In general, a variable v is fresh for term t if v is not free or bound in t.
   But since we're working with de Bruijn indices,
   bound variables have no names outside the term in which they're bound,
   so there is no meaningful test for a variable index being bound in a term. *)
abbreviation trm_fresh :: "var \<Rightarrow> trm \<Rightarrow> bool" where
  "trm_fresh v t \<equiv> \<not>trm_free v t"

(* Given any term t, there is always a variable that is fresh for t. 
lemma trm_fresh_ex: "\<exists>v. trm_fresh v t"
proof -
qed
*)

end


class syntax_trm =
  fixes to_trm :: "'a \<Rightarrow> trm"                      (* to_trm injects 't into the generic syntax *)
  assumes to_trm_inj: "inj to_trm"
begin

interpretation inj: syntax_trm_inj "to_trm" by (unfold_locales, rule to_trm_inj)

(* of_trm is just the inverse of the injective to_trm function, defined within to_trm's range *)
definition of_trm :: "trm \<Rightarrow> 'a" where
  "of_trm \<equiv> the_inv to_trm"


(* convert between 'a lists and trm lists *)

(* construct a list of 't from a list of generic term representations *)
fun to_trm_list :: "'a list \<Rightarrow> trm list" where
    "to_trm_list ([]) = []"
  | "to_trm_list (t # T) = to_trm t # to_trm_list T"

(* construct a list of 't from a list of generic term representations *)
fun of_trm_list :: "trm list \<Rightarrow> 'a list" where
    "of_trm_list ([]) = []"
  | "of_trm_list (t # T) = of_trm t # of_trm_list T"

end

*)

end (* theory *)
