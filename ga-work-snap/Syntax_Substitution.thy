section "Substitution of variables within terms"

theory Syntax_Substitution
  imports Syntax_Term
begin


subsection "Substitution of a single variable"

fun trm_sub1 :: "var \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where
    "trm_sub1 v s (trmVar vr) = (if v = vr then s else trmVar vr)"
  | "trm_sub1 v s (trmOpr op b T) = trmOpr op b (map (trm_sub1 (v+b) (trm_lift 0 b s)) T)"

(* XXX generalize so trm argument is any type of class trm? *)
(*
definition sub1 :: "var \<Rightarrow> trm \<Rightarrow> 'b::trms \<Rightarrow> 'b" ("[_\<Zpinj>_]_" [50,100,190] 190) where
  "sub1 v s a \<equiv> trms_map (trm_sub1 v s) a"
*)
definition sub1 :: "var \<Rightarrow> 'a::trm \<Rightarrow> 'b::trms \<Rightarrow> 'b" ("[_\<Zpinj>_]_" [50,100,190] 190) where
  "sub1 v s a \<equiv> trms_map (trm_sub1 v (to_trm s)) a"

(* distributivity of single-valued substitution over term constructors *)
definition sub1_dist :: "nat \<Rightarrow> ('a list \<Rightarrow> 'a::trms) \<Rightarrow> bool" where
  "sub1_dist k c \<equiv> \<forall>A. length A = k \<longrightarrow> (\<forall>i s::trm. [i\<Zpinj>s](c A) = c ([i\<Zpinj>s]A))"
definition sub1_dist1 :: "('a::trms \<Rightarrow> 'b::trms) \<Rightarrow> bool" where
  "sub1_dist1 c \<equiv> \<forall>i (s::trm) a. [i\<Zpinj>s](c a) = c ([i\<Zpinj>s]a)"
definition sub1_dist2 :: "('a::trms \<Rightarrow> 'b::trms \<Rightarrow> 'c::trms) \<Rightarrow> bool" where
  "sub1_dist2 c \<equiv> \<forall>i (s::trm) a b. [i\<Zpinj>s](c a b) = c ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"


lemma sub1_trm_eq: "[v\<Zpinj>s]t = trm_sub1 v s t" by (simp add: sub1_def trms_map_trm_def)
lemma sub1_trm_var_eq [simp]: "[i\<Zpinj>s]trmVar i = s" by (simp add: sub1_trm_eq)
lemma sub1_trm_var_ne: "i \<noteq> v \<Longrightarrow> [i\<Zpinj>s]trmVar v = trmVar v"
  by (simp add: sub1_def trms_map_trm_def)

lemma sub1_trm_opr: "[i\<Zpinj>s]trmOpr op b T = trmOpr op b (map (sub1 (i+b) (lift 0 b s)) T)"
  by (metis (no_types, lifting) ext lift_to_trm lift_trm_eq sub1_def trm_sub1.simps(2)
      trms_map_trm_def)

(* common special cases for non-binding small-arity operators *)
lemma sub1_opr_nb0: "[i\<Zpinj>s]trmOpr op 0 T = trmOpr op 0 (map (sub1 i s) T)"
  by (metis add_cancel_right_right lift_to_trm lift_trm_0 sub1_trm_opr to_trm_inj)
lemma sub1_opr0 [simp]: "[i\<Zpinj>s]trmOpr op 0 [] = trmOpr op 0 []"
  by (simp add: sub1_trm_opr)
lemma sub1_opr1 [simp]: "[i\<Zpinj>s]trmOpr op 0 [a] = trmOpr op 0 [[i\<Zpinj>s]a]"
  by (simp add: sub1_opr_nb0)
lemma sub1_opr2 [simp]: "[i\<Zpinj>s]trmOpr op 0 [a,b] = trmOpr op 0 [[i\<Zpinj>s]a,[i\<Zpinj>s]b]"
  by (simp add: sub1_opr_nb0)
lemma sub1_opr3 [simp]: "[i\<Zpinj>s]trmOpr op 0 [a,b,c] = trmOpr op 0 [[i\<Zpinj>s]a,[i\<Zpinj>s]b,[i\<Zpinj>s]c]"
  by (simp add: sub1_opr_nb0)

lemma sub1_trm_trm_nfree_eq: "\<not>free i (t::trm) \<Longrightarrow> [i\<Zpinj>(s::trm)]t = t"
proof (induction t arbitrary: i s)
  fix j i s
  show "\<not> free i (trmVar j) \<Longrightarrow> [i\<Zpinj>(s::trm)]trmVar j = trmVar j"
    by (simp add: free_trm sub1_trm_var_ne)
next
  fix op b T i s
  show "(\<And>t i (s::trm). t \<in> set T \<Longrightarrow> \<not> free i t \<Longrightarrow> [i\<Zpinj>s]t = t) \<Longrightarrow>
       \<not> free i (trmOpr op b T) \<Longrightarrow> [i\<Zpinj>(s::trm)]trmOpr op b T = trmOpr op b T"
    by (simp add: free_trm list.map_ident_strong sub1_trm_opr trm_not_free_opr)
qed

lemma sub1_trm_nfree_eq: "\<not>free i (t::trm) \<Longrightarrow> [i\<Zpinj>s]t = t"
  by (metis sub1_def sub1_trm_eq sub1_trm_trm_nfree_eq trms_map_trm_def)

lemma sub1_trm_free_ex_ne: "free i (t::trm) \<Longrightarrow> \<exists>s::trm. [i\<Zpinj>s]t \<noteq> t"
proof -
  assume f: "free i (t::trm)"
  then have "[i\<Zpinj>trmVar (Suc i)]t \<noteq> t"
  proof (induction t arbitrary: i)
    fix i j
    show "free i (trmVar j) \<Longrightarrow> [i\<Zpinj>trmVar (Suc i)]trmVar j \<noteq> trmVar j" by (simp add: free_trm)
  next
    fix op b T i
    assume ih: "\<And>t i. (t::trm) \<in> set T \<Longrightarrow> free i t \<Longrightarrow> [i\<Zpinj>trmVar (Suc i)]t \<noteq> t" and
           f: "free i (trmOpr op b T)"
    show "[i\<Zpinj>trmVar (Suc i)]trmOpr op b T \<noteq> trmOpr op b T"
    proof (cases "[i\<Zpinj>trmVar (Suc i)]trmOpr op b T = trmOpr op b T", simp)
      assume "[i\<Zpinj>trmVar (Suc i)]trmOpr op b T = trmOpr op b T"
      then have "map (sub1 (i + b) (lift 0 b (trmVar (Suc i)))) T = T"
        by (simp add: sub1_trm_opr)
      then have eq: "\<And>t. t \<in> set T \<Longrightarrow> [i+b\<Zpinj>trmVar (i+b+1)]t = t"
      proof -
        fix ta :: trm
        assume a1: "ta \<in> set T"
        have f2: "\<forall>ts n t na nb nc nd tsa. map (sub1 (nb + n) (trm_lift 0 n t)) ts = tsa \<or> [nb\<Zpinj>t]trmOpr na n ts \<noteq> trmOpr nc nd tsa"
          using sub1_trm_eq by force
        have f3: "\<forall>n. [i\<Zpinj>trmVar (i + 1)]trmOpr n b T = trmOpr n b T"
          by (metis Suc_eq_plus1 \<open>map (sub1 (i + b) (lift 0 b (trmVar (Suc i)))) T = T\<close> sub1_trm_opr)
        have f4: "\<forall>n na. trm_lift 0 na (trmVar n) = trmVar (n + na)"
          by simp
        have "\<forall>n na. (n::nat) + (1 + na) = n + (na + 1)"
          by force
        then have "\<forall>n na nb ts. map (sub1 (i + b) (trmVar (i + (b + 1)))) T = ts \<or> trmOpr n b T \<noteq> trmOpr nb na ts"
          using f4 f3 f2 by (smt (z3) ab_semigroup_add_class.add_ac(1))
        then show "[i + b\<Zpinj>trmVar (i + b + 1)]ta = ta"
          using a1 by (metis (full_types) ab_semigroup_add_class.add_ac(1) list.map_ident_strong map_eq_conv trm_lift_0)
      qed
      obtain t where t: "t \<in> set T" and f': "free (i+b) t" using f free_trm_oprE by blast
      then have "[i+b\<Zpinj>trmVar (i+b+1)]t \<noteq> t" by (simp add: ih)
      then show "False" using eq t by auto
    qed
  qed
  then show ?thesis by auto
qed

lemma sub1_trm_free_iff_ex_ne: "free i (t::trm) \<longleftrightarrow> (\<exists>s::trm. [i\<Zpinj>s]t \<noteq> t)"
  using sub1_trm_free_ex_ne sub1_trm_nfree_eq by blast

(* XXX this probably needs a more specific property of the term collection a *)
lemma sub1_free_ex_ne: "free i a \<Longrightarrow> \<exists>s::trm. [i\<Zpinj>s]a \<noteq> a"
proof (elim freeE)
  fix t
  assume t: "t \<in> trms a" and f: "trm_free i t"
  then obtain s where s: "[i\<Zpinj>(s::trm)]t \<noteq> t" using free_trm sub1_trm_free_ex_ne by blast
  then have "[i\<Zpinj>s]a \<noteq> a" oops

lemma sub1_trm_fresh_eq: "fresh i (t::trm) \<Longrightarrow> [i\<Zpinj>b]t = t"
  using fresh_def sub1_trm_nfree_eq by blast

lemma sub1_same_eq: "\<And>i. [i\<Zpinj>trmVar i](z::trm) = z"
proof (induction z)
  case (trmVar x)
  then show ?case by (metis sub1_trm_var_eq sub1_trm_var_ne)
next
  case (trmOpr op nb T)
  have "[i\<Zpinj>trmVar i]trmOpr op nb T = trmOpr op nb (map (trm_sub1 (i+nb) (trmVar (i+nb))) T)"
    by (simp add: sub1_trm_eq)
  then show ?case by (metis map_idI sub1_def trmOpr trm_to_trm_def trms_map)
qed

lemma sub1_fset_eq: "[v\<Zpinj>s]S \<equiv> (\<lambda>t. [v\<Zpinj>s]t) |`| S"
  by (smt (verit, best) fset.map_cong0 sub1_def trms_map_fset_def)

lemma sub1_fset_empty [simp]: "[v\<Zpinj>s]{||} = {||}" unfolding sub1_fset_eq by (simp)
lemma sub1_trm_fset_eqI: "\<forall>t |\<in>| S. [i\<Zpinj>r]t = [j\<Zpinj>s]t \<Longrightarrow> [i\<Zpinj>r]S = [j\<Zpinj>s]S"
  by (metis fimage_cong sub1_fset_eq)

lemma sub1_fset_insert: "[v\<Zpinj>s] finsert a B = finsert ([v\<Zpinj>s]a) ([v\<Zpinj>s]B)"
  by (simp add: sub1_fset_eq)

lemma sub1_fset_sng: "[v\<Zpinj>s]{|a|} = {|[v\<Zpinj>s]a|}" by (simp add: sub1_fset_insert)
lemma sub1_fset_upair: "[v\<Zpinj>s]{|a,b|} = {|[v\<Zpinj>s]a,[v\<Zpinj>s]b|}" by (simp add: sub1_fset_insert)

lemma sub1_list_eq: "[v\<Zpinj>s]L \<equiv> map (sub1 v s) L"
  by (smt (verit, best) map_ext sub1_def trms_map_list_def)

lemma trm_lift_sub1_le: "v \<le> i \<Longrightarrow> trm_lift v n (trm_sub1 i s t) =
                                    trm_sub1 (i+n) (trm_lift v n s) (trm_lift v n t)"
proof (induction t arbitrary: v i s)
  fix x v i s
  show "v \<le> i \<Longrightarrow>
       trm_lift v n (trm_sub1 i s (trmVar x)) =
       trm_sub1 (i + n) (trm_lift v n s) (trm_lift v n (trmVar x))"
    by simp
next
  fix op nb T v i s
  assume ih: "\<And>t v i s. t \<in> set T \<Longrightarrow> v \<le> i
                         \<Longrightarrow> trm_lift v n (trm_sub1 i s t) =
                             trm_sub1 (i + n) (trm_lift v n s) (trm_lift v n t)" and
         v: "(v::nat) \<le> i"
  show "trm_lift v n (trm_sub1 i s (trmOpr op nb T)) =
        trm_sub1 (i + n) (trm_lift v n s) (trm_lift v n (trmOpr op nb T))"
  proof (auto)
    fix t
    assume t: "t \<in> set T"
    have eq: "trm_lift 0 nb (trm_lift v n s) = trm_lift (v+nb) n (trm_lift 0 nb s)"
      by (simp add: trm_lift_2_le)
    have "trm_lift (v+nb) n (trm_sub1 (i+nb) (trm_lift 0 nb s) t) =
          trm_sub1 ((i+nb)+n) (trm_lift (v+nb) n (trm_lift 0 nb s)) (trm_lift (v+nb) n t)"
      by (simp add: ih t v)
    also have "... = trm_sub1 (i + n + nb) (trm_lift 0 nb (trm_lift v n s)) (trm_lift (v + nb) n t)"
      by (simp add: add.commute add.left_commute eq)
    finally show "trm_lift (v + nb) n (trm_sub1 (i + nb) (trm_lift 0 nb s) t) =
                  trm_sub1 (i + n + nb) (trm_lift 0 nb (trm_lift v n s)) (trm_lift (v + nb) n t)"
      by auto
  qed
qed

lemma trm_sub1_sub1: "trm_sub1 i a (trm_sub1 i b t) = trm_sub1 i (trm_sub1 i a b) t"
proof (induction t arbitrary: i a b)
  fix x i a b
  show "trm_sub1 i a (trm_sub1 i b (trmVar x)) = trm_sub1 i (trm_sub1 i a b) (trmVar x)"
    by simp
next
  fix op nb T i a b
  assume ih: "\<And>t i a b. t \<in> set T \<Longrightarrow> trm_sub1 i a (trm_sub1 i b t) =
                                       trm_sub1 i (trm_sub1 i a b) t"
  then have "\<And>t. t \<in> set T \<Longrightarrow> trm_sub1 (i+nb) (trm_lift 0 nb a) (trm_sub1 (i+nb) (trm_lift 0 nb b) t) =
                                trm_sub1 (i+nb) (trm_sub1 (i+nb) (trm_lift 0 nb a) (trm_lift 0 nb b)) t"
    by auto
  show "trm_sub1 i a (trm_sub1 i b (trmOpr op nb T)) =
        trm_sub1 i (trm_sub1 i a b) (trmOpr op nb T)"
  proof (auto)
    fix t
    assume "t \<in> set T"
    then show "trm_sub1 (i + nb) (trm_lift 0 nb a) (trm_sub1 (i + nb) (trm_lift 0 nb b) t) =
               trm_sub1 (i + nb) (trm_lift 0 nb (trm_sub1 i a b)) t"
      by (simp add: ih trm_lift_sub1_le)
  qed
qed

lemma "[i\<Zpinj>(a::trm)][i\<Zpinj>(b::trm)](t::trm) = [i\<Zpinj>[i\<Zpinj>a]b]t"
  by (simp add: sub1_trm_eq trm_sub1_sub1)

lemma split_sub: "\<And>i j t'. \<not>free j (t :: trm) \<Longrightarrow> [j \<Zpinj> (t' :: trm)]([i \<Zpinj> trmVar j] t) = [i \<Zpinj> t'] t"
proof (induction t)
  case (trmVar x)
  show ?case
  proof (cases "i = x", simp)
    assume "i \<noteq> x"
    then have "[j \<Zpinj> t']([i \<Zpinj> trmVar j] trmVar x) = [j \<Zpinj> t'] trmVar x"
      by (simp add: sub1_trm_var_ne)
    also have "... = trmVar x" using sub1_trm_free_iff_ex_ne trmVar by presburger
    finally show "[j \<Zpinj> t']([i \<Zpinj> trmVar j] trmVar x) = [i \<Zpinj> t'] trmVar x"
      by (simp add: \<open>i \<noteq> x\<close> sub1_trm_var_ne)
  qed
next
  case (trmOpr op nb T)
  have ih: "\<And>t. t \<in> set T \<Longrightarrow> [j+nb \<Zpinj> trm_lift 0 nb t']([i+nb \<Zpinj> trmVar (j+nb)]t) = [i+nb \<Zpinj> trm_lift 0 nb t']t"
  proof -
    fix t
    assume mem: "t \<in> set T"
    then have "\<not>free (j+nb) t" using free_trm trmOpr.prems trm_not_free_opr by auto
    then show "[j+nb \<Zpinj> trm_lift 0 nb t']([i+nb \<Zpinj> trmVar (j+nb)]t) = [i+nb \<Zpinj> trm_lift 0 nb t']t"
      by (simp add: mem trmOpr.IH)
  qed
  have "[j \<Zpinj> t'][i \<Zpinj> trmVar j] trmOpr op nb T =
    trmOpr op nb (map ((sub1 (j+nb) (trm_lift 0 nb t')) \<circ> (sub1 (i+nb) (trmVar (j+nb)))) T)"
    by (simp add: lift_trm_eq sub1_trm_opr)
  also have "... = trmOpr op nb (map (sub1 (i+nb) (trm_lift 0 nb t')) T)"
    using ih by auto
  finally show ?case by (simp add: lift_def sub1_trm_opr trms_map)
qed

lemma nfree_sub: "\<And>i j t'. i \<noteq> j \<Longrightarrow> \<not>free i ([j \<Zpinj> (t' :: trm)] (t :: trm)) \<Longrightarrow> \<not>free i t"
proof (induction t)
  case (trmVar x)
  then show ?case
  proof (cases "j = x")
    case True
    then have "i \<noteq> x" using trmVar.prems(1) by blast
    then show ?thesis by (simp add: free_trm)
  next
    case False
    then show ?thesis by (metis sub1_trm_var_ne trmVar.prems(2))
  qed
next
  case (trmOpr op nb T)
  then have "i+nb \<noteq> j+nb" by simp
  have "\<And>t. t \<in> set T \<Longrightarrow> \<not>free (i+nb) t"
  proof -
    fix t
    assume mem: "t \<in> set T"
    have "[j \<Zpinj> t'] (trmOpr op nb T) = trmOpr op nb (map (sub1 (j+nb) (trm_lift 0 nb t')) T)"
      by (simp add: lift_trm_eq sub1_trm_opr)
    then have "\<not>free (i+nb) ([j+nb \<Zpinj> (trm_lift 0 nb t')] t)"
      using mem free_vars_memb free_vars_oprI trmOpr.prems(2) by fastforce
    then show "\<not>free (i+nb) t" using \<open>i + nb \<noteq> j + nb\<close> mem trmOpr.IH by blast
  qed
  then show ?case using free_trm_opr_ex by blast
qed

lemma sub_var_free: "\<And>i x. trm_free i t \<Longrightarrow> trm_free x ([i \<Zpinj> trmVar x] t)"
proof (induction t)
  case (trmVar x')
  then show ?case by simp
next
  case (trmOpr op nb T)
  then obtain t where "t \<in> set T \<and> trm_free (i+nb) t" using trm_free_opr by blast
  then have "trm_free (x+nb) ([i+nb \<Zpinj> trmVar (x+nb)] t)" using trmOpr.IH by auto
  then show ?case
    by (metis free_trm nfree_sub split_sub sub1_same_eq sub1_trm_free_iff_ex_ne trmOpr.prems)
qed


subsection "Distributivity of single-variable substitution"

(* the distributivity elimination rules are more broadly typed than the introduction rules *)
lemma sub1_dist1I: "(\<And>i s a. [i\<Zpinj>(s::trm)](c a) = c ([i\<Zpinj>s]a)) \<Longrightarrow> sub1_dist1 c"
  by (simp add: sub1_dist1_def)
lemma sub1_dist1E: "sub1_dist1 c \<Longrightarrow> [i\<Zpinj>s](c a) = c ([i\<Zpinj>s]a)"
  by (simp add: sub1_def sub1_dist1_def)

lemma sub1_dist2I: "(\<And>i s a b. [i\<Zpinj>(s::trm)](c a b) = c ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)) \<Longrightarrow> sub1_dist2 c"
  by (simp add: sub1_dist2_def)
lemma sub1_dist2E: "sub1_dist2 c \<Longrightarrow> [i\<Zpinj>s](c a b) = c ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  by (simp add: sub1_def sub1_dist2_def)

(* sub1_dist2 is equivalent to sub1_dist1 on an equivalent constructor taking a pair *)
lemma sub1_dist2_dist1: "sub1_dist2 c \<longleftrightarrow> sub1_dist1 (case_prod c)"
  by (simp add: sub1_def sub1_dist1_def sub1_dist2_def trms_map_prod_def)


subsection "Variable renaming functions"

(* lift all terms produced by a renaming function by b variables starting at 0 *)
definition renf_lift :: "nat \<Rightarrow> (var \<Rightarrow> var) \<Rightarrow> (var \<Rightarrow> var)" where
  "renf_lift b f i \<equiv> if i < b then i else f (i-b)"

(* apply a renaming function f to rename the variables in a term *)
fun trm_renf :: "(var \<Rightarrow> var) \<Rightarrow> trm \<Rightarrow> trm" where
    "trm_renf f (trmVar vr) = trmVar (f vr)"
  | "trm_renf f (trmOpr op b T) = trmOpr op b (map (trm_renf (renf_lift b f)) T)"

(* lifting expressed as a renaming function *)
definition renf_lifter :: "var \<Rightarrow> nat \<Rightarrow> (var \<Rightarrow> var)" where
  "renf_lifter v n i \<equiv> if i < v then i else i+n"


subsection "Simultaneous substitution of any number of variables using a HOL function"

(* this is an experimental simplification of the substitution map (subm) approach below;
   if this proves strictly better than it might eventually obsolete the subm formulation. *)

(* the identity substitution function does nothing by mapping all variables to themselves *)
definition subf_id :: "var \<Rightarrow> trm" where
  "subf_id v \<equiv> trmVar v"

(* lift all terms produced by a substitution function by b variables starting at v *)
definition subf_lift :: "var \<Rightarrow> nat \<Rightarrow> (var \<Rightarrow> trm) \<Rightarrow> (var \<Rightarrow> trm)" where
  "subf_lift v b f i \<equiv> if i < v then trm_lift v b (f i)
                         else if i < v+b then trmVar i else trm_lift v b (f (i-b))"

(* the set of variables that a substitution function maps to anything but themselves *)
definition subf_vars :: "(var \<Rightarrow> trm) \<Rightarrow> var set" where
  "subf_vars f \<equiv> {v. f v \<noteq> trmVar v}"

(* substitution functions are equivalent for term t if they do the same to t's free variables *)
definition subf_equiv :: "(var \<Rightarrow> trm) \<Rightarrow> (var \<Rightarrow> trm) \<Rightarrow> trm \<Rightarrow> bool" where
  "subf_equiv f g t \<equiv> \<forall>i \<in> free_vars t. f i = g i"

(* the set of variables that a substitution function affects *)
definition subf_vdom :: "(var \<Rightarrow> trm) \<Rightarrow> var set" where
  "subf_vdom f \<equiv> {i. f i \<noteq> trmVar i}"

(* the set of variables that occur free in a substitution function's outputs *)
definition subf_vrng :: "(var \<Rightarrow> trm) \<Rightarrow> var set" where
  "subf_vrng f \<equiv> {j. free j (f ` subf_vdom f)}"

(* rename variables using a variable-to-variable mapping function *)
definition subf_rename :: "(var \<Rightarrow> var) \<Rightarrow> (var \<Rightarrow> trm)" where
  "subf_rename vf i \<equiv> trmVar (vf i)"

(* a substitution function is a renaming if each variable maps uniquely to some [other] variable *)
definition subf_renaming :: "(var \<Rightarrow> trm) \<Rightarrow> bool" where
  "subf_renaming f \<equiv> \<forall>i. \<exists>!j. f i = trmVar j"

(* variable number v is fresh for the substitute terms for all variables less than h *)
definition subf_freshlt :: "var \<Rightarrow> var \<Rightarrow> (var \<Rightarrow> trm) \<Rightarrow> bool" where
  "subf_freshlt h j f \<equiv> \<forall>i<h. fresh j (f i)"

(* crop a substitution function to affect only variables numbered less than h *)
definition subf_crop :: "var \<Rightarrow> (var \<Rightarrow> trm) \<Rightarrow> (var \<Rightarrow> trm)" where
  "subf_crop h f i \<equiv> if i < h then f i else trmVar i"

(* apply substitution function f to a term *)
fun trm_subf :: "(var \<Rightarrow> trm) \<Rightarrow> trm \<Rightarrow> trm" where
    "trm_subf f (trmVar vr) = f vr"
  | "trm_subf f (trmOpr op b T) = trmOpr op b (map (trm_subf (subf_lift 0 b f)) T)"

definition subf :: "(var \<Rightarrow> trm) \<Rightarrow> 'a::trms \<Rightarrow> 'a" (infixr "\<downharpoonleft>" 190) where
  "subf f a \<equiv> trms_map (trm_subf f) a"

(* distributivity of single-valued substitution over term constructors *)
definition subf_dist1 :: "('a::trms \<Rightarrow> 'b::trms) \<Rightarrow> bool" where
  "subf_dist1 c \<equiv> \<forall>f a. f\<downharpoonleft>(c a) = c (f\<downharpoonleft>a)"
definition subf_dist2 :: "('a::trms \<Rightarrow> 'b::trms \<Rightarrow> 'c::trms) \<Rightarrow> bool" where
  "subf_dist2 c \<equiv> \<forall>f a b. f\<downharpoonleft>(c a b) = c (f\<downharpoonleft>a) (f\<downharpoonleft>b)"


lemma subf_trm_eq: "subf f t = trm_subf f t" by (simp add: subf_def trms_map_trm_def)

lemma subf_trm_var: "subf f (trmVar vr) = f vr" by (simp add: subf_trm_eq)
lemma subf_trm_opr: "subf f (trmOpr op b T) = trmOpr op b (map (trm_subf (subf_lift 0 b f)) T)"
  by (simp add: subf_trm_eq)

lemma subf_fset_eq: "subf f S = (subf f) |`| S"
  by (metis (no_types, lifting) ext subf_def trms_map_fset_def)

lemma subf_fset_empty [simp]: "subf f {||} = {||}"
  by (simp add: subf_fset_eq)
lemma subf_fset_eqI: "\<forall>t |\<in>| S. f \<downharpoonleft> t = g \<downharpoonleft> t \<Longrightarrow> f \<downharpoonleft> S = g \<downharpoonleft> S"
  by (metis fset.map_cong0 subf_fset_eq)

lemma subf_list_eq: "subf f L = map (subf f) L"
  by (simp add: subf_def trms_map_list_def)

(* compose two substitution functions sequentially, applying f first then g *)
definition subf_comp :: "(var \<Rightarrow> trm) \<Rightarrow> (var \<Rightarrow> trm) \<Rightarrow> (var \<Rightarrow> trm)" where
  "subf_comp g f i \<equiv> g \<downharpoonleft> f i"

lemma subf_lift_subf_id [simp]: "subf_lift v n subf_id = subf_id"
proof -
  have "\<And>i. subf_lift v n subf_id i = trmVar i"
  proof -
    fix i
    show "subf_lift v n subf_id i = trmVar i"
    proof (cases "i < v")
      show "i < v \<Longrightarrow> subf_lift v n subf_id i = trmVar i"
        by (simp add: subf_id_def subf_lift_def)
    next
      assume gev: "\<not> i < v"
      show "subf_lift v n subf_id i = trmVar i"
      proof (cases "i < v+n")
        show "i < v+n \<Longrightarrow> subf_lift v n subf_id i = trmVar i"
          by (simp add: gev subf_lift_def)
      next
        show "\<not> i < v+n \<Longrightarrow> subf_lift v n subf_id i = trmVar i"
          by (simp add: subf_id_def subf_lift_def)
      qed
    qed
  qed
  then show ?thesis
    using subf_id_def by auto
qed

lemma subf_id_subf_trm: "subf_id \<downharpoonleft> (t::trm) = t"
proof (induction t)
  fix x
  show "subf_id \<downharpoonleft> (trmVar x) = trmVar x"
    by (simp add: subf_id_def subf_trm_eq)
next
  fix op nb T
  thm trm_subf.simps
  thm subf_trm_opr
  assume ih: "\<And>t::trm. t \<in> set T \<Longrightarrow> subf_id \<downharpoonleft> t = t"
  then have "\<And>t::trm. t \<in> set T \<Longrightarrow> subf_lift 0 nb subf_id \<downharpoonleft> t = t" by simp
  then show "subf_id \<downharpoonleft> trmOpr op nb T = trmOpr op nb T"
    by (simp add: list.map_ident_strong subf_trm_eq)
qed

lemma subf_id_subf_trm_fset: "subf_id \<downharpoonleft> (S::trm fset) = S"
  by (simp add: fset.map_ident_strong subf_fset_eq subf_id_subf_trm)

lemma subf_equivI: "(\<And>i. free i t \<Longrightarrow> f i = g i) \<Longrightarrow> subf_equiv f g t"
  by (simp add: free_vars_def subf_equiv_def)

lemma subf_equivE: "subf_equiv f g t \<Longrightarrow> free i t \<Longrightarrow> f i = g i"
  by (simp add: free_vars_def subf_equiv_def)

(* if two substitution functions map the free variables in a term identically,
   then the functions yield identical substitution results for that term  *)
lemma subf_trm_equiv: "subf_equiv f g t \<Longrightarrow> f \<downharpoonleft> (t::trm) = g \<downharpoonleft> t"
proof (unfold subf_equiv_def, induction t arbitrary: f g)
  fix x f g
  show "\<forall>i\<in>free_vars (trmVar x). f i = g i \<Longrightarrow> f \<downharpoonleft> (trmVar x) = g \<downharpoonleft> (trmVar x)"
    by (simp add: free_trm free_vars_def subf_trm_var)
next
  fix op nb T f g
  thm subf_trm_opr
  assume ih: "\<And>(t::trm) f g. t \<in> set T \<Longrightarrow> \<forall>i\<in>free_vars t. f i = g i \<Longrightarrow> f \<downharpoonleft> t = g \<downharpoonleft> t" and
         eq: "\<forall>i\<in>free_vars (trmOpr op nb T). (f::var\<Rightarrow>trm) i = g i"
  define f' where "f' \<equiv> subf_lift 0 nb f"
  define g' where "g' \<equiv> subf_lift 0 nb g"
  have "\<And>t i. (t::trm) \<in> set T \<Longrightarrow> \<forall>i\<in>free_vars t. f' i = g' i"
  proof (intro ballI impI)
    fix t i
    assume t: "t \<in> set T" and i: "i \<in> free_vars t"
    show "f' i = g' i"
    proof (cases "i < nb")
      show "i < nb \<Longrightarrow> f' i = g' i"
        by (simp add: f'_def g'_def subf_lift_def)
    next
      assume "\<not> i < nb"
      then have "i-nb \<in> free_vars (trmOpr op nb T)"
        by (metis add.commute add_diff_inverse_nat free_vars_def free_vars_oprI i mem_Collect_eq t)
      then show "f' i = g' i"
        by (simp add: eq f'_def g'_def subf_lift_def)
    qed
  qed
  then have ih': "\<And>t. t \<in> set T \<Longrightarrow> f' \<downharpoonleft> t = g' \<downharpoonleft> t"
    using ih by presburger
  then have "map (trm_subf f') T = map (trm_subf g') T"
    by (simp add: subf_trm_eq)
  then show "f \<downharpoonleft> trmOpr op nb T = g \<downharpoonleft> trmOpr op nb T"
    by (simp add: f'_def g'_def subf_trm_opr)
qed

lemma "f \<downharpoonleft> (t::trm) = g \<downharpoonleft> t \<Longrightarrow> subf_equiv f g t"
  oops

lemma "subf_equiv f1 f2 t \<longleftrightarrow> subf f1 t = subf f2 t"
  oops

(* lifts starting at the same variable position are additive *)
lemma subf_lift_lift [simp]: "(subf_lift v n (subf_lift v m f)) = (subf_lift v (n+m) f)"
proof -
  have "\<And>t::trm. (subf_lift v n (subf_lift v m f))\<downharpoonleft>t = (subf_lift v (n+m) f)\<downharpoonleft>t"
  proof -
    fix t
    show "(subf_lift v n (subf_lift v m f))\<downharpoonleft>(t::trm) = (subf_lift v (n+m) f)\<downharpoonleft>t"
    proof (induction t arbitrary: n m)
      fix i n m
      show "subf_lift v n (subf_lift v m f) \<downharpoonleft> trmVar i = subf_lift v (n + m) f \<downharpoonleft> trmVar i"
      proof (cases "i < v+n+m")
        assume "i < v + n + m"
        then show "subf_lift v n (subf_lift v m f) \<downharpoonleft> trmVar i = subf_lift v (n + m) f \<downharpoonleft> trmVar i"
          by (simp add: add.commute less_diff_conv2 subf_lift_def subf_trm_var)
      next
        assume "\<not> i < v + n + m"
        then show "subf_lift v n (subf_lift v m f) \<downharpoonleft> trmVar i = subf_lift v (n + m) f \<downharpoonleft> trmVar i"
          by (simp add: add.commute less_diff_conv2 subf_lift_def subf_trm_var)
      qed
    next
      fix op nb T n m
      assume ih: "\<And>t n m. (t::trm) \<in> set T 
                             \<Longrightarrow> subf_lift v n (subf_lift v m f) \<downharpoonleft> t = subf_lift v (n + m) f \<downharpoonleft> t"
      then show "subf_lift v n (subf_lift v m f) \<downharpoonleft> trmOpr op nb T =
                 subf_lift v (n + m) f \<downharpoonleft> trmOpr op nb T"
        by (simp add: add.commute less_diff_conv2 subf_equiv_def subf_lift_def subf_trm_equiv)
    qed
  qed
  then show ?thesis
    by (metis (no_types, lifting) ext subf_trm_var)
qed

lemma subf_renaming_rename: "subf_renaming (subf_rename vf)"
  by (simp add: subf_rename_def subf_renaming_def)

lemma subf_renaming_id: "subf_renaming (subf_id)"
  by (simp add: subf_id_def subf_renaming_def)

(* XXX strengthen 0\<Rightarrow>v *)
lemma subf_renaming_lift: "subf_renaming f \<Longrightarrow> subf_renaming (subf_lift 0 b f)"
proof -
  assume rf: "subf_renaming f"
  show "subf_renaming (subf_lift 0 b f)"
  proof (unfold subf_renaming_def, intro allI)
    fix i
    show "\<exists>!j. subf_lift 0 b f i = trmVar j"
    proof (cases "i < b")
      show "i < b \<Longrightarrow> \<exists>!j. subf_lift 0 b f i = trmVar j"
        by (simp add: subf_lift_def)
    next
      assume "\<not> i < b"
      then obtain j where "subf_lift 0 b f i = trmVar j"
        by (smt (z3) Suc_pred Zero_not_Suc add.right_neutral add_Suc_right add_left_cancel diff_0_eq_0
            diff_Suc_Suc diff_right_commute diff_self_eq_0 lessI less_nat_zero_code rf trm.distinct(1)
            trm.exhaust trm.inject(1) trm.size(3,4) trm_encode.cases trm_lift.simps(1) subf_lift_def
            subf_renaming_def zero_less_diff)
      then show "\<exists>!j. subf_lift 0 b f i = trmVar j"
        by simp
    qed
  qed
qed

lemma subf_freshltI: "(\<And>i. i < h \<Longrightarrow> fresh j (f i)) \<Longrightarrow> subf_freshlt h j f"
  by (simp add: subf_freshlt_def)

lemma subf_freshltE: "subf_freshlt h j f \<Longrightarrow> i < h \<Longrightarrow> (fresh j (f i) \<Longrightarrow> P) \<Longrightarrow> P"
  using subf_freshlt_def by blast

lemma subf_freshlt_mono: "subf_freshlt h j f \<Longrightarrow> j \<le> j' \<Longrightarrow> subf_freshlt h j' f"
  using fresh_mono subf_freshlt_def by auto

lemma subf_freshlt_ex: "\<exists>j. subf_freshlt h j f"
proof (induction h)
  show "\<exists>j. subf_freshlt 0 j f" by (simp add: subf_freshlt_def)
next
  fix h
  show "\<exists>j. subf_freshlt h j f \<Longrightarrow> \<exists>j. subf_freshlt (Suc h) j f"
  proof (elim exE)
    fix j
    assume j: "subf_freshlt h j f"
    obtain jh where "fresh jh (f h)" using fresh_trm_ex by blast
    then have "subf_freshlt (Suc h) (max j jh) f"
      by (metis fresh_mono j less_Suc_eq max.cobounded1 max.cobounded2 subf_freshlt_def)
    then show "\<exists>j. subf_freshlt (Suc h) j f" by auto
  qed
qed

lemma subf_freshlt_lift: "subf_freshlt h j f \<Longrightarrow> subf_freshlt (h+l) (j+l) (subf_lift 0 l f)"
proof (intro subf_freshltI)
  fix i
  assume f: "subf_freshlt h j f" and i: "i < h + l"
  show "fresh (j + l) (subf_lift 0 l f i)"
  proof (cases "i < l")
    show "i < l \<Longrightarrow> fresh (j + l) (subf_lift 0 l f i)"
      by (simp add: free_def fresh_def subf_lift_def trms_trm_memb)
  next
    assume ige: "\<not> i < l"
    then have "i-l < h" using i by linarith
    then have "fresh j (f (i-l))" using f subf_freshlt_def by blast
    then have "fresh (j+l) (lift 0 l (f (i-l)))" by (rule fresh_trm_lift)
    then show "fresh (j + l) (subf_lift 0 l f i)"
      by (simp add: ige lift_trm_eq subf_lift_def)
  qed
qed

lemma subf_crop_var_lt: "i < h \<Longrightarrow> subf_crop h f \<downharpoonleft> trmVar i = f \<downharpoonleft> trmVar i"
  by (simp add: subf_crop_def subf_trm_var)

lemma subf_crop_var_ge: "i \<ge> h \<Longrightarrow> subf_crop h f \<downharpoonleft> trmVar i = trmVar i"
  by (simp add: subf_crop_def subf_trm_var)

(* subf_crop 0 is a no-op *)
lemma subf_crop_0: "subf_crop 0 f = subf_id"
  using subf_crop_var_ge subf_id_def subf_trm_var by auto

(* if h is fresh for term t, then cropping f to h does not change f's effect on t *)
lemma subf_crop_trm_fresh: "fresh h (t::trm) \<Longrightarrow> subf_crop h f \<downharpoonleft> t = f \<downharpoonleft> t"
  by (metis fresh_def subf_crop_var_lt subf_equivI subf_trm_equiv subf_trm_var)

lemma subf_crop_trm_fset_fresh: "fresh h (S::trm fset) \<Longrightarrow> subf_crop h f \<downharpoonleft> S = f \<downharpoonleft> S"
  by (meson freshI fresh_fsetE subf_crop_trm_fresh subf_fset_eqI)

lemma subf_lift_crop: "subf_lift 0 nb (subf_crop h f) = subf_crop (h+nb) (subf_lift 0 nb f)"
proof -
  have "\<And>i. subf_lift 0 nb (subf_crop h f) i = subf_crop (h+nb) (subf_lift 0 nb f) i"
    using subf_crop_def subf_lift_def by auto
  then show ?thesis by auto
qed

lemma subf_vdom_nfree: "\<forall>i \<in> subf_vdom f. \<not>free i t \<Longrightarrow> f\<downharpoonleft>(t::trm) = t"
  by (metis (mono_tags, lifting) mem_Collect_eq subf_equivI subf_id_def subf_id_subf_trm
      subf_trm_equiv subf_vdom_def)

lemma subf_vdom_disjoint_free_vars: "subf_vdom f \<inter> free_vars t = {} \<Longrightarrow> f\<downharpoonleft>(t::trm) = t"
  by (simp add: disjoint_iff free_vars_memb subf_vdom_nfree)

lemma subf_vdom_sub1_eq: "(\<And>i s::trm. i \<in> subf_vdom f \<Longrightarrow> [i\<Zpinj>s]t = t) \<Longrightarrow> f\<downharpoonleft>(t::trm) = t"
  by (simp add: sub1_trm_free_iff_ex_ne subf_vdom_nfree)

lemma subf_dist2_dist1: "subf_dist2 c \<longleftrightarrow> subf_dist1 (case_prod c)"
  by (simp add: subf_def subf_dist1_def subf_dist2_def trms_map_prod_def)


subsection "Simultaneous substitution of any number of variables using a HOL map"

(* XXX note that this formulation maps from trm instead of nat mainly for the
   not-so-great cosmetic reasons; perhaps this should be reconsidered at some point. *)

(* XXX perhaps these functions could just go into the class instantiations below *)
definition subm_lift :: "nat \<Rightarrow> (var \<rightharpoonup> trm) \<Rightarrow> (var \<rightharpoonup> trm)" where
  "subm_lift nb M v \<equiv> if v < nb then None else lift 0 nb (M (v-nb))"

(*print_statement lift_def*)

(* simultaneously substitute terms for free variables within a term using a map *)
fun trm_subm :: "(var \<rightharpoonup> trm) \<Rightarrow> trm \<Rightarrow> trm" where
    "trm_subm M (trmVar vr) = (case M vr of Some t \<Rightarrow> t | None \<Rightarrow> trmVar vr)"
  | "trm_subm M (trmOpr op b T) = trmOpr op b (map (trm_subm (subm_lift b M)) T)"

definition subm :: "(var \<rightharpoonup> trm) \<Rightarrow> 'a::trms \<Rightarrow> 'a" (infix "\<downharpoonright>" 190) where
  "subm M a \<equiv> trms_map (trm_subm M) a"

(* rename variables using a variable-to-variable mapping function *)
definition subm_rename :: "(var \<Rightarrow> var) \<Rightarrow> (var \<rightharpoonup> trm)" where
  "subm_rename f i \<equiv> Some (trmVar (f i))"

(* a substitution map is a renaming if each variable maps uniquely to some [other] variable *)
definition subm_renaming :: "(var \<rightharpoonup> trm) \<Rightarrow> bool" where
  "subm_renaming M \<equiv> \<forall>i\<in>dom M. \<exists>!j\<in>dom M. M i = Some (trmVar j)"

(* a substitution map is lower-bounded by v if it leaves variables less than v untouched *)
definition trm_subm_lb :: "var \<Rightarrow> (var \<rightharpoonup> trm) \<Rightarrow> bool" where
  "trm_subm_lb m M \<equiv> \<forall>i<m. M i = None"

(* crop a substitution map to affect only variables numbered less than h *)
definition subm_crop :: "var \<Rightarrow> (var \<rightharpoonup> trm) \<Rightarrow> (var \<rightharpoonup> trm)" where
  "subm_crop h M i \<equiv> if i < h then M i else None"


lemma subm_lift_empty [simp]: "subm_lift nb \<emptyset>\<^sub>m = \<emptyset>\<^sub>m"
  using subm_lift_def by auto

lemma subm_trm_def: "M\<downharpoonright>a \<equiv> trm_subm M a" by (simp add: subm_def trms_map_trm_def)

lemma subm_trm_empty: "\<emptyset>\<^sub>m\<downharpoonright>t = (t::trm)"
  unfolding subm_trm_def
proof (induction t, simp)
  fix op nb T
  show "(\<And>t. t \<in> set T \<Longrightarrow> trm_subm \<emptyset>\<^sub>m t = t) \<Longrightarrow>
       trm_subm (\<lambda>x. None) (trmOpr op nb T) = trmOpr op nb T"
  proof (simp)
    show "(\<And>t. t \<in> set T \<Longrightarrow> trm_subm \<emptyset>\<^sub>m t = t) \<Longrightarrow> map (trm_subm \<emptyset>\<^sub>m) T = T"
      by (induction T, auto)
  qed
qed

lemma subm_trm_var_Some: "M v = Some t \<Longrightarrow> M \<downharpoonright> trmVar v = t"
  by (simp add: subm_trm_def)
lemma subm_trm_var_None: "M v = None \<Longrightarrow> M \<downharpoonright> trmVar v = trmVar v"
  by (simp add: subm_trm_def)

thm subm_def
thm trms_set_def

lemma subm_set_def: "M\<downharpoonright>S \<equiv> (\<lambda>t. M\<downharpoonright>t) ` S" by (simp add: subm_def trms_map_set_def)

lemma subm_set_empty [simp]: "M\<downharpoonright>{} = {}" unfolding subm_set_def by (simp)

lemma subm_fset_def: "M\<downharpoonright>S \<equiv> (\<lambda>t. M\<downharpoonright>t) |`| S" by (simp add: subm_def trms_map_fset_def)

lemma subm_fset_empty [simp]: "M\<downharpoonright>{||} = {||}" unfolding subm_fset_def by (simp)

lemma subm_list_def: "M\<downharpoonright>L \<equiv> map (subm M) L"
  by (smt (verit, ccfv_SIG) map_ext subm_def trms_map_list_def)

lemma subm_renaming_rename: "subm_renaming (subm_rename vf)"
  by (simp add: domI subm_rename_def subm_renaming_def)

lemma trm_subm_empty [simp]: "trm_subm empty t = t"
  using subm_trm_def subm_trm_empty by auto

lemma subm_lift_lt: "v < nb \<Longrightarrow> subm_lift nb M v = None"
  by (simp add: subm_lift_def)
lemma subm_lift_ge: "nb \<le> v \<Longrightarrow> subm_lift nb M v = lift 0 nb (M (v-nb))"
  by (simp add: subm_lift_def)
lemma subm_lift_ge_option: "nb \<le> v \<Longrightarrow> subm_lift nb M v = trm_option_lift 0 nb (M (v-nb))"
  by (simp add: subm_lift_ge trm_option_lift_eq)

lemma trm_subm_lift_0 [simp]: "subm_lift 0 M = M"
proof -
  have "\<And>v. subm_lift 0 M v = M v"
  proof -
    fix v
    have "lift 0 0 (M v) = M v"
      by (metis lift_option_None lift_option_Some lift_trm_eq option.exhaust trm_lift_0)
    then show "subm_lift 0 M v = M v"
      by (simp add: subm_lift_def)
  qed
  then show "subm_lift 0 M = M"
    by (auto)
qed

lemma trm_subm_lift_singleton: "subm_lift n [v \<mapsto> s] t = [v+n \<mapsto> trm_lift 0 n s] t"
  using lift_trm_eq subm_lift_def by force

lemma trm_subm_singleton_var_eq: "trm_subm [v \<mapsto> s] (trmVar v) = s"
  by simp

lemma trm_subm_singleton_var_ne: "v \<noteq> vr \<Longrightarrow> trm_subm [v \<mapsto> s] (trmVar vr) = trmVar vr"
  by simp

lemma trm_subm_singleton_opr: "trm_subm [v \<mapsto> s] (trmOpr op nb T) =
                                trmOpr op nb (map (trm_subm [v+nb \<mapsto> trm_lift 0 nb s]) T)"
  using trm_subm.simps(2) trm_subm_lift_singleton by presburger

lemma subm_lift_lift [simp]: "subm_lift nb1 (subm_lift nb2 M) = subm_lift (nb1+nb2) M"
proof -
  have "\<And>i. subm_lift nb1 (subm_lift nb2 M) i = subm_lift (nb1+nb2) M i"
  proof -
    fix i
    show "subm_lift nb1 (subm_lift nb2 M) i = subm_lift (nb1+nb2) M i"
    proof (cases "i < nb1+nb2")
      case True
      then show ?thesis by (simp add: less_diff_conv2 subm_lift_def)
    next
      case False
      then have "subm_lift nb1 (subm_lift nb2 M) i = lift 0 nb1 (lift 0 nb2 (M (i-(nb1+nb2))))"
        by (simp add: subm_lift_ge)
      also have "... = lift 0 (nb1+nb2) (M (i-(nb1+nb2)))"
        by simp
      finally show ?thesis
        by (simp add: False subm_lift_def)
    qed
  qed
  then show ?thesis by auto
qed

(*
lemma multilift_subm: "(foldr subm_lift xs M)\<downharpoonright>(t::trm) = (subm_lift (fold (+) xs 0) M)\<downharpoonright>t"
proof (induction t arbitrary: xs)
  case (trmVar x)
  then show ?case
  proof (induction xs arbitrary: x, simp)
    fix a xs x
    assume ih: "\<And>x . foldr subm_lift xs M \<downharpoonright> trmVar x = subm_lift (fold (+) xs 0) M \<downharpoonright> trmVar x"
    then show "foldr subm_lift (a#xs) M \<downharpoonright> trmVar x = subm_lift (fold (+) (a#xs) 0) M \<downharpoonright> trmVar x"
    proof (cases "x < a")
      case True
      then show ?thesis by (simp add: fold_plus_sum_list_rev subm_trm_var_None)
    next
      case False
      let ?M1 = "(foldr subm_lift xs M)"
      let ?M2 = "subm_lift (fold (+) xs 0) M"
      have "subm_lift (fold (+) (a#xs) 0) M \<downharpoonright> trmVar (x) = subm_lift (fold (+) ([a,fold (+) (xs) 0]) 0) M \<downharpoonright> trmVar (x)"
        by (simp add: add.commute fold_plus_sum_list_rev)
      then have splitr: "subm_lift (fold (+) (a#xs) 0) M \<downharpoonright> trmVar (x) = subm_lift a ?M2 \<downharpoonright> trmVar (x)"
        by (simp add: add.commute lift_lift_sub)
      show ?thesis
      proof (cases "?M1 (trmVar (x-a))")
        case None
        then have "?M2 \<downharpoonright> (trmVar (x-a)) = trmVar (x-a)" using ih by (metis subm_trm_var_None)
        then have "?M2 (trmVar (x-a)) = None \<or> subm_lift (fold (+) xs 0) M (trmVar (x-a)) = Some (trmVar (x-a))"
          by (metis not_Some_eq subm_trm_var_Some)
        then have rhs: "subm_lift a ?M2 \<downharpoonright> (trmVar x) = trmVar x"
          by (smt (verit, best) add.commute add_diff_inverse_nat nat_diff_split_asm not_gr_zero subm_trm_var_None subm_trm_var_Some trm_lift.simps(1) trm_option_lift.elims subm_lift.simps(1) zero_less_diff)
        have "foldr subm_lift (a#xs) M (trmVar x) = None" by (simp add: None)
        then have "foldr subm_lift (a#xs) M \<downharpoonright> (trmVar x) = trmVar x" using subm_trm_var_None by blast
        then show ?thesis using rhs splitr by argo
      next
        case (Some t)
        show ?thesis
        proof (cases "t = trmVar (x-a)")
          case True
          then have "?M2 \<downharpoonright> (trmVar (x-a)) = trmVar (x-a)" using ih by (metis Some subm_trm_var_Some)
          then have "?M2 (trmVar (x-a)) = None \<or> subm_lift (fold (+) xs 0) M (trmVar (x-a)) = Some (trmVar (x-a))"
            by (metis not_Some_eq subm_trm_var_Some)
          then have rhs: "subm_lift a ?M2 \<downharpoonright> (trmVar x) = trmVar x"
            by (smt (verit, best) add.commute add_diff_inverse_nat nat_diff_split_asm not_gr_zero subm_trm_var_None subm_trm_var_Some trm_lift.simps(1) trm_option_lift.elims subm_lift.simps(1) zero_less_diff)
          have "foldr subm_lift (a#xs) M (trmVar x) = trm_option_lift 0 a (Some (trmVar (x-a)))" by (simp add: False Some True)
          then have "foldr subm_lift (a#xs) M \<downharpoonright> (trmVar x) = trmVar x" using False subm_trm_var_Some by force
          then show ?thesis using rhs splitr by argo
        next
          case False
          have "?M1 \<downharpoonright> (trmVar (x-a)) = t" using subm_trm_var_Some Some by blast
          then have "?M2 \<downharpoonright> (trmVar (x-a)) = t" using ih by auto
          then have "?M2 (trmVar (x-a)) = Some t"
            by (metis False subm_trm_var_None subm_trm_var_Some trm_option_lift.elims)
          then show ?thesis using Some splitr subm_trm_def by force
        qed
      qed
    qed
  qed
next
  case (trmOpr op nb ts)
  have "\<And>t. t \<in> set ts \<Longrightarrow> subm_lift nb (foldr subm_lift xs M)\<downharpoonright>t = subm_lift nb (subm_lift (fold (+) xs 0) M) \<downharpoonright> t"
  proof -
    fix t
    assume "t \<in> set ts"
    have "subm_lift nb (foldr subm_lift xs M)\<downharpoonright>t = (foldr subm_lift (nb#xs) M)\<downharpoonright>t" by simp
    also have "... = subm_lift (fold (+) (nb#xs) 0) M \<downharpoonright> t" using \<open>t \<in> set ts\<close> trmOpr by blast
    also have "... = subm_lift (nb+(fold (+) (xs) 0)) M \<downharpoonright> t"
      by (simp add: add.commute fold_plus_sum_list_rev)
    also have "... = subm_lift (fold (+) ([nb,fold (+) (xs) 0]) 0) M \<downharpoonright> t"
      by (simp add: add.commute)
    finally show "subm_lift nb (foldr subm_lift xs M)\<downharpoonright>t = subm_lift nb (subm_lift (fold (+) xs 0) M) \<downharpoonright> t"
      by (metis (no_types, lifting) \<open>t \<in> set ts\<close> comp_apply foldr.simps(1) foldr_Cons o_id trmOpr)
  qed
  then show ?case
    by (smt (verit, ccfv_SIG) map_eq_conv subm_trm_def trm_subm.simps(2))
qed

lemma subm_lift_lift [simp]: "(subm_lift nb1 (subm_lift nb2 M))\<downharpoonright>(t::trm) = (subm_lift (nb1+nb2) M)\<downharpoonright>t"
proof -
  have "(subm_lift nb1 (subm_lift nb2 M))\<downharpoonright>(t::trm) = (foldr subm_lift [nb1,nb2] M)\<downharpoonright>t" by simp
  also have "... = (subm_lift (fold (+) [nb1,nb2] 0) M)\<downharpoonright>t" using multilift_subm by blast
  also have "... = (subm_lift (nb1+nb2) M)\<downharpoonright>t" by (simp add: add.commute)
  finally show ?thesis by simp
qed

lemma subm_lift_lift': "(subm_lift nb1 (subm_lift nb2 M)) (t::trm) = (subm_lift (nb1+nb2) M) t"
proof (cases t)
  case (trmVar x1)
  then show ?thesis using lift_lift_sub' by auto
next
  case (trmOpr x21 x22 x23)
  then show ?thesis
    by (metis not_Some_eq trm_lift_lift trm_option_lift.simps(1,2) subm_lift.simps(2))
qed
*)

lemma subm_lift_split: "subm_lift nb (M ++ N) \<downharpoonright> (t::trm) = ((subm_lift nb M) ++ (subm_lift nb N)) \<downharpoonright> t"
proof (induction t arbitrary: M N nb)
  case (trmVar x)
  then show ?case
    by (smt (verit) linorder_not_less map_add_Some_iff map_add_dom_app_simps(1,3) subm_lift_ge_option
        subm_lift_lt subm_trm_def trm_option_lift.elims trm_subm.simps(1))
next
  case (trmOpr op' nb' T')
  have "subm_lift nb (M ++ N) \<downharpoonright> trmOpr op' nb' T' = trmOpr op' nb' (map (trm_subm (subm_lift (nb'+nb) (M ++ N))) T')"
    using subm_lift_lift subm_trm_def by auto
  also have "... = trmOpr op' nb' (map (trm_subm ((subm_lift (nb'+nb) M) ++ (subm_lift (nb'+nb) N))) T')"
    using subm_trm_def trmOpr by auto
  also have "... = trmOpr op' nb' (map (trm_subm ((subm_lift nb' (subm_lift nb M)) ++ (subm_lift nb' (subm_lift nb N)))) T')"
    by simp
  also have "... = trmOpr op' nb' (map (trm_subm (subm_lift nb' ((subm_lift nb M) ++ (subm_lift nb N)))) T')"
    using subm_trm_def trmOpr by force
  finally show ?case using subm_trm_def by auto
qed

lemma subm_noop: "M\<downharpoonright>(t::trm) = t \<Longrightarrow> (M ++ N)\<downharpoonright>t = N\<downharpoonright>t"
proof (induction t arbitrary: M N)
  case (trmVar x)
  then show ?case
    by (smt (z3) map_add_None map_add_SomeD option.exhaust subm_trm_def subm_trm_var_None trm_subm.simps(1))
next
  case (trmOpr op nb T)
  then have noop: "\<And>t. t \<in> set T \<Longrightarrow> (subm_lift nb M) \<downharpoonright> t = t"
    by (metis map_eq_conv map_ident subm_trm_def trm.inject(2) trm_subm.simps(2))
  have "(M ++ N) \<downharpoonright> trmOpr op nb T = trmOpr op nb (map (trm_subm (subm_lift nb (M ++ N))) T)"
    using subm_trm_def by simp
  also have "... = trmOpr op nb (map (trm_subm ((subm_lift nb M) ++ (subm_lift nb N))) T)"
    using subm_lift_split subm_trm_def by force
  also have "... = trmOpr op nb (map (trm_subm (subm_lift nb N)) T)"
    using noop trmOpr subm_trm_def by simp
  finally show ?case using subm_trm_def by auto
qed

lemma var_subm_lift [simp]: "(subm_lift nb [i \<mapsto> t'])\<downharpoonright>(t::trm) = [i+nb \<mapsto> trm_lift 0 nb t']\<downharpoonright>t"
proof (induction t arbitrary: i nb t')
  case (trmVar x)
  then show ?case using trm_subm_lift_singleton by presburger
next
  case (trmOpr op nb2 ts)
  then have "\<And>t. t \<in> set ts \<Longrightarrow> (subm_lift nb2 (subm_lift nb [i \<mapsto> t'])) \<downharpoonright> t = 
                                 (subm_lift nb2 [i+nb \<mapsto> trm_lift 0 nb t']) \<downharpoonright> t"
  proof -
    fix t
    assume "t \<in> set ts"
    then have "(subm_lift (nb+nb2) [i \<mapsto> t']) \<downharpoonright> t = [i+nb+nb2 \<mapsto> trm_lift 0 (nb+nb2) t'] \<downharpoonright> t"
      by (metis ab_semigroup_add_class.add_ac(1) trmOpr)
    then have eq1: "subm_lift nb2 (subm_lift nb [i \<mapsto> t']) \<downharpoonright> t = [i+nb+nb2 \<mapsto> trm_lift 0 (nb+nb2) t'] \<downharpoonright> t"
      by (simp add: add.commute)
    have eq2: "subm_lift nb2 [i+nb \<mapsto> trm_lift 0 nb t'] \<downharpoonright> t = [i+nb+nb2 \<mapsto> trm_lift 0 (nb+nb2) t'] \<downharpoonright> t"
      by (smt (verit, best) \<open>t \<in> set ts\<close> add.commute trmOpr trm_lift_lift)
    then show "(subm_lift nb2 (subm_lift nb [i \<mapsto> t'])) \<downharpoonright> t = (subm_lift nb2 [i+nb \<mapsto> trm_lift 0 nb t']) \<downharpoonright> t"
      using eq1 by presburger
  qed
  then have "map (trm_subm (subm_lift nb2 (subm_lift nb [i \<mapsto> t']))) ts = 
             map (trm_subm (subm_lift nb2 [i+nb \<mapsto> trm_lift 0 nb t'])) ts"
    by (simp add: subm_trm_def)
  then show ?case
    using subm_trm_def trm_subm.simps(2) by presburger
qed

lemma subm_var_eq [simp]: "vs = vr \<Longrightarrow> M(vs\<mapsto>ts)\<downharpoonright>trmVar vr = ts"
  unfolding subm_trm_def
  by (simp)

lemma subm_var_ne [simp]: "vs \<noteq> vr \<Longrightarrow> M(vs\<mapsto>t)\<downharpoonright>trmVar vr = M\<downharpoonright>(trmVar vr)"
  unfolding subm_trm_def
  by (induction t, auto)

lemma subm_set_list [simp]: "M\<downharpoonright>(set L) = set (M\<downharpoonright>L)"
  unfolding subm_set_def subm_list_def
  by (auto)

lemma subm_opr_nb0: "M \<downharpoonright> trmOpr op 0 T = trmOpr op 0 (map (\<lambda>t. M \<downharpoonright> t) T)"
  unfolding subm_trm_def by (simp)

lemma subm_opr0 [simp]: "M\<downharpoonright>(trmOpr op 0 []) = trmOpr op 0 []"
  unfolding subm_trm_def by (simp)

lemma subm_opr1 [simp]: "M\<downharpoonright>(trmOpr op 0 [a]) = trmOpr op 0 [M\<downharpoonright>a]"
  unfolding subm_trm_def by (simp)

lemma subm_opr2 [simp]: "M\<downharpoonright>(trmOpr op 0 [a,b]) = trmOpr op 0 [M\<downharpoonright>a,M\<downharpoonright>b]"
  unfolding subm_trm_def by (simp)

lemma subm_opr3 [simp]: "M\<downharpoonright>(trmOpr op 0 [a,b,c]) = trmOpr op 0 [M\<downharpoonright>a,M\<downharpoonright>b,M\<downharpoonright>c]"
  unfolding subm_trm_def by (simp)

lemma subm_trm_not_free: "\<not>trm_free i t \<Longrightarrow> [i \<mapsto> t']\<downharpoonright>t = t"
proof -
  assume tf: "\<not>trm_free i t"
  then show "[i \<mapsto> t']\<downharpoonright>t = t"
  proof (induction t arbitrary: i t')
    case (trmVar x)
    then have "i \<noteq> x" by auto
    then show ?case by (simp add: subm_trm_var_None)
  next
    case (trmOpr op nb ts)
    then have "\<And>t. t \<in> set ts \<Longrightarrow> \<not>trm_free (i+nb) t" using trm_not_free_opr by simp
    then have inv: "\<And>t. t \<in> set ts \<Longrightarrow> [i+nb \<mapsto> trm_lift 0 nb t']\<downharpoonright>t = t" using trmOpr.IH by blast
    have "\<And>t. t \<in> set ts \<Longrightarrow> [i+nb \<mapsto> trm_lift 0 nb t']\<downharpoonright>t = (subm_lift nb [i \<mapsto> t'])\<downharpoonright>t" by simp
    then have "\<And>t. t \<in> set ts \<Longrightarrow> subm_lift nb [i \<mapsto> t']\<downharpoonright>t = t" using inv by simp
    then show ?case
      by (smt (verit, del_insts) map_eq_conv map_ident subm_trm_def trm_subm.simps(2))
  qed
qed

lemma subm_trm_not_free': "\<not>trm_free i t \<Longrightarrow> ([i \<mapsto> t'] ++ M)\<downharpoonright>t = M\<downharpoonright>t"
  using subm_noop subm_trm_not_free by auto

lemma trm_subm_lb_lift: "trm_subm_lb m M \<Longrightarrow> trm_subm_lb (m+b) (subm_lift b M)"
  by (simp add: subm_lift_def trm_subm_lb_def)

(* if M leaves variables under v untouched, and term t is fresh for v, then M is a no-op on t *)
lemma trm_subm_fresh_lb_noop:
  "trm_fresh m t \<Longrightarrow> trm_subm_lb m M \<Longrightarrow> M\<downharpoonright>t = t"
proof (induction t arbitrary: m M)
  fix v m M
  assume "trm_fresh m (trmVar v)" and lb: "trm_subm_lb m M"
  then show "M \<downharpoonright> trmVar v = trmVar v"
    by (simp add: subm_trm_var_None trm_fresh_def trm_subm_lb_def)
next
  fix op nb T m M
  assume ih: "\<And>t m M. t \<in> set T \<Longrightarrow> trm_fresh m t \<Longrightarrow> trm_subm_lb m M \<Longrightarrow> M \<downharpoonright> t = t" and
         fr: "trm_fresh m (trmOpr op nb T)" and lb: "trm_subm_lb m M"
  have "\<forall>t \<in> set T. subm_lift nb M \<downharpoonright> t = t"
  proof (intro ballI)
    fix t
    assume t: "t \<in> set T"
    have frt: "trm_fresh (m+nb) t" using fr t trm_fresh_opr by blast
    have lbl: "trm_subm_lb (m+nb) (subm_lift nb M)" by (simp add: lb trm_subm_lb_lift)
    show "subm_lift nb M \<downharpoonright> t = t" using frt ih lbl t by blast
  qed
  then show "M \<downharpoonright> trmOpr op nb T = trmOpr op nb T"
    by (simp add: map_idI subm_trm_def)
qed

lemma subm_crop_var_lt: "i < h \<Longrightarrow> subm_crop h M \<downharpoonright> trmVar i = M \<downharpoonright> trmVar i"
  by (simp add: subm_crop_def subm_trm_def)

lemma subm_crop_var_ge: "i \<ge> h \<Longrightarrow> subm_crop h M \<downharpoonright> trmVar i = trmVar i"
  by (simp add: subm_crop_def subm_trm_def)

(* subm_crop 0 is a no-op *)
lemma subm_crop_0: "subm_crop 0 M = empty"
  using subm_crop_def by auto

(* substituting in a closed term does nothing *)
lemma trm_subm_closed: "trm_closed t \<Longrightarrow> M\<downharpoonright>t = t"
  by (simp add: trm_subm_fresh_lb_noop trm_subm_lb_def)


subsection "Relating single-variable substitution to multi-variable substitution"

(* a sub1 is equivalent to a subm using a singleton map *)
lemma trm_sub1_eq_subm: "[v\<Zpinj>s](t::trm) = [v \<mapsto> s]\<downharpoonright>t"
proof (induction t arbitrary: v s)
  fix x v s
  show "[v\<Zpinj>s]trmVar x = [v \<mapsto> s] \<downharpoonright> trmVar x"
    by (simp add: sub1_trm_eq subm_trm_not_free)
next
  fix op nb T v s
  assume ih: "\<And>(t::trm) v s. t \<in> set T \<Longrightarrow> [v\<Zpinj>s]t = [v \<mapsto> s] \<downharpoonright> t"
  then have "\<And>t. t \<in> set T \<Longrightarrow> trm_sub1 (v + nb) (trm_lift 0 nb s) t = 
                                trm_subm (subm_lift nb [v \<mapsto> s]) t"
    using sub1_trm_eq subm_trm_def var_subm_lift by auto
  then show "[v\<Zpinj>s]trmOpr op nb T = [v \<mapsto> s] \<downharpoonright> trmOpr op nb T"
    by (simp add: sub1_trm_eq subm_trm_def)
qed


subsection "Distributivity of map-based substitution"

(* distributivity of map-based substitution over term constructors *)
definition subm_dist0 :: "('a::trms) \<Rightarrow> bool" where
  "subm_dist0 c \<equiv> \<forall>M. M\<downharpoonright>c = c"
definition subm_dist1 :: "('a::trms \<Rightarrow> 'b::trms) \<Rightarrow> bool" where
  "subm_dist1 c \<equiv> \<forall>M a. M\<downharpoonright>(c a) = c (M\<downharpoonright>a)"
definition subm_dist2 :: "('a::trms \<Rightarrow> 'b::trms \<Rightarrow> 'c::trms) \<Rightarrow> bool" where
  "subm_dist2 c \<equiv> \<forall>M a b. M\<downharpoonright>(c a b) = c (M\<downharpoonright>a) (M\<downharpoonright>b)"

lemma subm_dist0I: "(\<And>M. M\<downharpoonright>c = c) \<Longrightarrow> subm_dist0 c" by (simp add: subm_dist0_def)
lemma subm_dist1I: "(\<And>M a. M\<downharpoonright>(c a) = c (M\<downharpoonright>a)) \<Longrightarrow> subm_dist1 c" by (simp add: subm_dist1_def)
lemma subm_dist2I: "(\<And>M a b. M\<downharpoonright>(c a b) = c (M\<downharpoonright>a) (M\<downharpoonright>b)) \<Longrightarrow> subm_dist2 c" by (simp add: subm_dist2_def)

(* relationship of substitution distributivity with freeness distributivity *)
lemma sub1_dist_free_ca_a: "sub1_dist1 c \<Longrightarrow> free i (c (a::trm) :: trm) \<Longrightarrow> free i a"
proof -
  assume d: "sub1_dist1 c" and "free i (c a)"
  then obtain s::trm where "[i\<Zpinj>s]c a \<noteq> c a" using sub1_trm_free_ex_ne by auto
  then have "c ([i\<Zpinj>s]a) \<noteq> c a" by (metis d sub1_dist1_def)
  then have "[i\<Zpinj>s]a \<noteq> a" by auto
  then show "free i a" using sub1_trm_nfree_eq by blast
qed

lemma sub1_dist_free_a_ca: "sub1_dist1 c \<Longrightarrow> inj c \<Longrightarrow> free i a \<Longrightarrow> free i (c (a::trm) :: trm)"
proof -
  assume d: "sub1_dist1 c" and i: "inj c" and "free i a"
  then obtain s where s: "[i\<Zpinj>(s::trm)]a \<noteq> a" using sub1_trm_free_ex_ne by auto
  then have "c ([i\<Zpinj>(s::trm)]a) \<noteq> c a" by (simp add: i inj_eq)
  then have "[i\<Zpinj>(s::trm)]c a \<noteq> c a" by (metis d sub1_dist1_def)
  then show "free i (c a)" using sub1_trm_nfree_eq by blast
qed

lemma sub1_dist_free_iff: "sub1_dist1 c \<Longrightarrow> inj c \<Longrightarrow> free i (c (a::trm) :: trm) \<longleftrightarrow> free i a"
  using sub1_dist_free_a_ca sub1_dist_free_ca_a by blast

lemma sub1_dist_free_dist: "sub1_dist1 (c :: trm \<Rightarrow> trm) \<Longrightarrow> inj c \<Longrightarrow> free_dist1 c"
  by (simp add: free_dist1_def sub1_dist_free_iff)


subsection "Relating the two formulations of infinite-variable substitution"

definition subf_to_subm :: "(var \<Rightarrow> trm) \<Rightarrow> (var \<rightharpoonup> trm)" where
    "subf_to_subm f v \<equiv> if f v \<noteq> trmVar v then Some (f v) else None"

definition subm_to_subf :: "(var \<rightharpoonup> trm) \<Rightarrow> (var \<Rightarrow> trm)" where
    "subm_to_subf M v \<equiv> case M v of Some t \<Rightarrow> t | None \<Rightarrow> trmVar v"

lemma subf_to_subm_to_subf: "subm_to_subf (subf_to_subm f) = f"
  using subf_to_subm_def subm_to_subf_def by auto

lemma subf_lift_subm_to_subf: "subf_lift 0 b (subm_to_subf M) = subm_to_subf (subm_lift b M)"
proof -
  have "\<And>i. subf_lift 0 b (subm_to_subf M) i = subm_to_subf (subm_lift b M) i"
  proof -
    fix i
    show "subf_lift 0 b (subm_to_subf M) i = subm_to_subf (subm_lift b M) i"
    proof (cases "i < b")
      case True
      then show ?thesis by (simp add: subf_lift_def subm_lift_def subm_to_subf_def)
    next
      case False
      then show ?thesis
      proof (cases "M (i-b)")
        case None
        then show ?thesis by (simp add: subf_lift_def subm_lift_def subm_to_subf_def)
      next
        case (Some a)
        then show ?thesis using False subf_lift_def subm_lift_ge_option subm_to_subf_def by auto
      qed
    qed
  qed
  then show ?thesis by auto
qed

lemma subm_to_subf_eqv: "subm_to_subf M\<downharpoonleft>(t::trm) = M\<downharpoonright>t"
proof (induction t arbitrary: M)
  fix i M
  show "subm_to_subf M \<downharpoonleft> trmVar i = M \<downharpoonright> trmVar i"
    by (simp add: subf_trm_var subm_to_subf_def subm_trm_def)
next
  fix op b T M
  assume ih: "\<And>t M. (t::trm) \<in> set T \<Longrightarrow> subm_to_subf M \<downharpoonleft> t = M \<downharpoonright> t"
  then show "subm_to_subf M \<downharpoonleft> trmOpr op b T = M \<downharpoonright> trmOpr op b T"
    by (simp add: subf_lift_subm_to_subf subf_trm_eq subm_trm_def)
qed

lemma subf_to_subm_eqv: "subf_to_subm f\<downharpoonright>(t::trm) = f\<downharpoonleft>t"
  by (metis subf_to_subm_to_subf subm_to_subf_eqv)


subsection "Equivalence of substitution maps"

(* substitution maps are equivalent for term t if they do the same to t's free variables;
   this is easiest to handle by reducing the substitution maps to substitution functions *)
definition subm_equiv :: "(var \<rightharpoonup> trm) \<Rightarrow> (var \<rightharpoonup> trm) \<Rightarrow> trm \<Rightarrow> bool" where
  "subm_equiv M M' \<equiv> subf_equiv (subm_to_subf M) (subm_to_subf M')"

lemma subm_equiv_varI: "(\<And>i. free i t \<Longrightarrow> M \<downharpoonright> trmVar i = M' \<downharpoonright> trmVar i) \<Longrightarrow> subm_equiv M M' t"
  by (simp add: subf_equivI subm_equiv_def subm_to_subf_def subm_trm_def)

lemma subm_equiv_varE: "subm_equiv M M' t \<Longrightarrow> free i t \<Longrightarrow> M \<downharpoonright> trmVar i = M' \<downharpoonright> trmVar i"
  by (simp add: free_vars_memb subf_equiv_def subm_equiv_def subm_to_subf_def subm_trm_def)

(* if two substitution functions map the free variables in a term identically,
   then the functions yield identical substitution results for that term  *)
lemma subm_trm_equiv: "subm_equiv M M' t \<Longrightarrow> M \<downharpoonright> (t::trm) = M' \<downharpoonright> t"
  by (metis subf_trm_equiv subm_equiv_def subm_to_subf_eqv)

(* if h is fresh for term t, then the crop of M to h is equivalent to M *)
lemma subm_crop_trm_fresh_equiv: "fresh h (t::trm) \<Longrightarrow> subm_equiv (subm_crop h M) M t"
  by (simp add: fresh_def subm_crop_var_lt subm_equiv_varI)

(* if h is fresh for term t, then cropping M to h does not change M's effect on t *)
lemma subm_crop_trm_fresh: "fresh h (t::trm) \<Longrightarrow> subm_crop h M \<downharpoonright> t = M \<downharpoonright> t"
  using subm_crop_trm_fresh_equiv subm_trm_equiv by blast

(* useful special cases *)
lemma subm_crop_trm_fresh_1_equiv: "fresh 1 (t::trm) \<Longrightarrow> subm_equiv (M(0 \<mapsto> x)) [0 \<mapsto> x] t"
  by (simp add: fresh_def subm_equiv_varI)
lemma subm_crop_trm_fresh_2_equiv: "fresh 2 (t::trm) \<Longrightarrow> subm_equiv (M(0 \<mapsto> x,1 \<mapsto> y)) [0 \<mapsto> x,1 \<mapsto> y] t"
  by (smt (verit, del_insts) Suc_1 fresh_def fun_upd_apply less_Suc_eq_le less_one linorder_not_less
      not_less_iff_gr_or_eq subf_equivI subm_equiv_def subm_to_subf_def)

lemma subm_crop_trm_fresh_1: "fresh 1 (t::trm) \<Longrightarrow> M(0 \<mapsto> x) \<downharpoonright> t = [0 \<mapsto> x] \<downharpoonright> t"
  using subm_crop_trm_fresh_1_equiv subm_trm_equiv by blast
lemma subm_crop_trm_fresh_2: "fresh 2 (t::trm) \<Longrightarrow> M(0 \<mapsto> x,1 \<mapsto> y) \<downharpoonright> t = [0 \<mapsto> x,1 \<mapsto> y] \<downharpoonright> t"
  using subm_crop_trm_fresh_2_equiv subm_trm_equiv by blast

lemma subm_crop_trm_fset_fresh: "fresh h (S::trm fset) \<Longrightarrow> subm_crop h M \<downharpoonright> S = M \<downharpoonright> S"
  by (metis fresh_def fresh_fsetE fset.map_cong0 subm_crop_trm_fresh subm_def
      trms_map_fset_def)

lemma subm_lift_crop: "subm_lift nb (subm_crop h M) = subm_crop (h+nb) (subm_lift nb M)"
  oops (* should be provable but later *)


subsection "Substitution of a list of terms for a finite initial subset of variables"

(* TODO: clean up and move proof (actually not used anywhere) *)
(* lemma tmp: "subm_lift nb (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None) (trmVar x) = subm_lift nb M (trmVar x)"
 *   by (cases "x < nb", auto)
 *
 * lemma "trm_subm M t = trm_subm (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None) t"
 * proof (induction t arbitrary: M, simp)
 *   fix op nb T M
 *   assume ih: "\<And>t M. t \<in> set T \<Longrightarrow> trm_subm M t = trm_subm (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None) t"
 *   have "\<And>t. t \<in> set T \<Longrightarrow> trm_subm (subm_lift nb (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None)) t
 *         = trm_subm (subm_lift nb M) t"
 *   proof -
 *     fix t
 *     assume "t \<in> set T"
 *     then have "trm_subm (subm_lift nb (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None)) t
 *                = trm_subm (\<lambda>x. case x of trmVar _ \<Rightarrow> (subm_lift nb (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None)) x
 *                                        | trmOpr _ _ _ \<Rightarrow> None) t"
 *       using ih by blast
 *     also have "... = trm_subm (\<lambda>x. case x of trmVar _ \<Rightarrow> (subm_lift nb M) x | trmOpr _ _ _ \<Rightarrow> None) t"
 *     proof -
 *       { fix tt :: trm
 *       obtain nn :: "trm \<Rightarrow> nat" and nna :: "trm \<Rightarrow> nat" and nnb :: "trm \<Rightarrow> nat" and tts :: "trm \<Rightarrow> trm list" where
 *         ff1: "\<And>t f fa. trmVar (nn t) = t \<or> (case t of trmVar x \<Rightarrow> f x::trm option | trmOpr x xa xb \<Rightarrow> fa x xa xb) = fa (nna t) (nnb t) (tts t)"
 *         by (metis (no_types) trm.exhaust trm.simps(6))
 *       have "(case tt of trmVar n \<Rightarrow> subm_lift nb (\<lambda>t. case t of trmVar n \<Rightarrow> M t | trmOpr n na ts \<Rightarrow> None) tt | trmOpr n na ts \<Rightarrow> None) = (case tt of trmVar n \<Rightarrow> subm_lift nb M tt | trmOpr n na ts \<Rightarrow> None) \<or> (\<exists>n f. subm_lift n (\<lambda>t. case t of trmVar n \<Rightarrow> f t | trmOpr n na ts \<Rightarrow> None) tt \<noteq> subm_lift n f tt)"
 *         by meson
 *       then have "(case tt of trmVar n \<Rightarrow> subm_lift nb (\<lambda>t. case t of trmVar n \<Rightarrow> M t | trmOpr n na ts \<Rightarrow> None) tt | trmOpr n na ts \<Rightarrow> None) = (case tt of trmVar n \<Rightarrow> subm_lift nb M tt | trmOpr n na ts \<Rightarrow> None)"
 *         using ff1 by (smt (z3) tmp) }
 *       then show ?thesis
 *         by simp
 *     qed
 *     also have "... = trm_subm (subm_lift nb M) t" by (metis (no_types) \<open>t \<in> set T\<close> ih)
 *     finally show "trm_subm (subm_lift nb (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None)) t
 *         = trm_subm (subm_lift nb M) t"
 *       by auto
 *   qed
 *   then show "trm_subm M (trmOpr op nb T) = trm_subm (\<lambda>x. case x of trmVar _ \<Rightarrow> M x | trmOpr _ _ _ \<Rightarrow> None) (trmOpr op nb T)"
 *     by auto
 * qed *)

definition subl_id :: "nat \<Rightarrow> trm list" where
  "subl_id n \<equiv> map trmVar [0..<n]"

definition subl_lift :: "nat \<Rightarrow> trm list \<Rightarrow> trm list" where
  "subl_lift nb M \<equiv> subl_id nb @ map (trm_lift 0 nb) M"

(* use a substitution list to substitute variables in a term; assumes the list is long enough *)
fun trm_subl :: "trm list \<Rightarrow> trm \<Rightarrow> trm" where
  "trm_subl M (trmVar vr) = (if vr < length M then M ! vr else trmVar vr)" |
  "trm_subl M (trmOpr op nb T) = trmOpr op nb (map (trm_subl (subl_lift nb M)) T)"

definition subm_to_subl :: "(var \<rightharpoonup> trm) \<Rightarrow> nat \<Rightarrow> trm list" where
  "subm_to_subl M n \<equiv> map (\<lambda>v. case M v of Some t \<Rightarrow> t | None \<Rightarrow> trmVar v) [0..<n]"

definition subl_to_subm :: "trm list \<Rightarrow> (var \<rightharpoonup> trm)" where
  "subl_to_subm l x \<equiv> if x < length l then Some (l ! x) else None"


lemma trm_subl_var_lt: "vr < length M \<Longrightarrow> trm_subl M (trmVar vr) = M ! vr" by simp
lemma trm_subl_var_ge: "vr \<ge> length M \<Longrightarrow> trm_subl M (trmVar vr) = trmVar vr" by simp


lemma subm_to_subl_len: "length (subm_to_subl M n) = n"
  unfolding subm_to_subl_def
  by (induction n, auto)

lemma trm_subl_lift_len: "length (subl_lift nb M) = nb + length M"
  by (simp add: subl_id_def subl_lift_def)

lemma subm_to_subl_idx: "x < n \<Longrightarrow> subm_to_subl M n ! x = (case M x of Some t \<Rightarrow> t | None \<Rightarrow> trmVar x)"
  unfolding subm_to_subl_def
  by (metis (lifting) add_0 diff_zero length_upt nth_map nth_upt)

lemma subl_lift_bound: "x < nb \<Longrightarrow> trm_subl (subl_lift nb M) (trmVar x) = trmVar x"
  unfolding subl_lift_def subl_id_def using trm_subl.simps(1) by (simp add: nth_append_left)
lemma subl_lift_unbound: "x < length M + nb \<Longrightarrow> x \<ge> nb
                           \<Longrightarrow> trm_subl (subl_lift nb M) (trmVar x) = 
                               trm_lift 0 nb (trm_subl M (trmVar (x-nb)))"
  unfolding subl_lift_def subl_id_def
  by (simp add: less_diff_conv2 nth_append_right)

lemma subl_lift_lift: "subl_lift nb1 (subl_lift nb2 M) = subl_lift (nb1+nb2) M"
proof -
  have "subl_lift nb1 (subl_lift nb2 M) = 
        subl_id nb1 @ map (trm_lift 0 nb1) (subl_id nb2) @ 
        map (trm_lift 0 nb1) (map (trm_lift 0 nb2) M)"
    unfolding subl_lift_def using map_append by simp
  also have "... = subl_id nb1 @ map (\<lambda>x. trmVar (x+nb1)) [0..<nb2] @ map (trm_lift 0 nb1) (map (trm_lift 0 nb2) M)"
    by (simp add: subl_id_def)
  also have "... = subl_id nb1 @ map trmVar [nb1..<nb1+nb2] @ map (trm_lift 0 nb1) (map (trm_lift 0 nb2) M)"
    by (simp add: map_equality_iff)
  also have "... = subl_id (nb1+nb2) @ map (trm_lift 0 nb1) (map (trm_lift 0 nb2) M)"
    by (metis append.assoc subl_id_def le_add_same_cancel2 map_append nat_less_le nle_le not_add_less2 upt_add_eq_append)
  also have "... = subl_id (nb1+nb2) @ map (trm_lift 0 (nb1+nb2)) M"
    by simp
  finally show "subl_lift nb1 (subl_lift nb2 M) = subl_lift (nb1+nb2) M"
    by (simp add: subl_lift_def)
qed

lemma subl_lift_0: "subl_lift 0 M = M"
  unfolding subl_lift_def subl_id_def using trm_lift_0_noop by (simp add: list.map_ident_strong)

lemma subl_id_length: "length (subl_id n) = n" by (simp add: subl_id_def)

lemma subl_id_eqI: "length L = n \<Longrightarrow> (\<And>i. i < length L \<Longrightarrow> L ! i = trmVar i) \<Longrightarrow> L = subl_id n"
  by (simp add: map_upt_eqI subl_id_def)
lemma subl_id_eqE: "L = subl_id n \<Longrightarrow> i < n \<Longrightarrow> L ! i = trmVar i"
  by (simp add: subl_id_def)

lemma subl_lift_id [simp]: "subl_lift nb (subl_id n) = subl_id (nb+n)"
proof (intro subl_id_eqI)
  show "length (subl_lift nb (subl_id n)) = nb + n"
    by (simp add: subl_id_length trm_subl_lift_len)
next
  fix i
  assume i: "i < length (subl_lift nb (subl_id n))"
  show "subl_lift nb (subl_id n) ! i = trmVar i"
  proof (cases "i < nb")
    case True
    then show "subl_lift nb (subl_id n) ! i = trmVar i"
      using subl_lift_bound trm_subl_lift_len by auto
  next
    case False
    then show "subl_lift nb (subl_id n) ! i = trmVar i"
      by (metis append.right_neutral i list.map(1) subl_id_eqE subl_id_length subl_lift_def
          subl_lift_lift)
  qed
qed

lemma trm_subl_id [simp]: "trm_subl (subl_id n) t = t"
proof (induction t arbitrary: n)
  fix i n
  show "trm_subl (subl_id n) (trmVar i) = trmVar i" by (simp add: subl_id_def)
next
  fix op b T n
  assume "\<And>t n. t \<in> set T \<Longrightarrow> trm_subl (subl_id n) t = t"
  then show "trm_subl (subl_id n) (trmOpr op b T) = trmOpr op b T"
    by (simp add: list.map_ident_strong)
qed

lemma trm_subl_empty [simp]: "trm_subl [] t = t"
proof (induction t)
  fix i
  show "trm_subl [] (trmVar i) = trmVar i" by simp
next
  fix op b T
  assume "\<And>t. t \<in> set T \<Longrightarrow> trm_subl [] t = t"
  then show "trm_subl [] (trmOpr op b T) = trmOpr op b T"
    by (simp add: list.map_ident_strong subl_lift_def)
qed

lemma subm_lift_subl: "trm_fresh (n+nb) t 
                       \<Longrightarrow> trm_subl (subl_lift nb (subm_to_subl M n)) t = 
                           trm_subl (subm_to_subl (subm_lift nb M) (n+nb)) t"
proof (induction t arbitrary: nb n M)
  case (trmVar x)
  then show ?case
  proof (cases "x < nb")
    case True
    then show ?thesis using subl_lift_bound subm_lift_def subm_to_subl_idx by force
  next
    case False
    then have "trm_subl (subl_lift nb (subm_to_subl M n)) (trmVar x) = trm_lift 0 nb (trm_subl (subm_to_subl M n) (trmVar (x-nb)))"
      using subl_lift_unbound subm_to_subl_len trmVar trm_fresh_def by force
    then have lhs: "trm_subl (subl_lift nb (subm_to_subl M n)) (trmVar x)
      = trm_lift 0 nb (case M (x-nb) of Some t \<Rightarrow> t | None \<Rightarrow> trmVar (x-nb))"
      using False less_diff_conv2 subm_to_subl_idx subm_to_subl_len trmVar trm_fresh_def by auto
    have rhs: "trm_subl (subm_to_subl (subm_lift nb M) (n+nb)) (trmVar x) = (case subm_lift nb M x of Some t \<Rightarrow> t | None \<Rightarrow> trmVar x)"
      using subm_to_subl_idx subm_to_subl_len trmVar trm_fresh_def by force
    show ?thesis
    proof (cases "subm_lift nb M x")
      case None
      then show ?thesis
        by (metis False add_less_same_cancel2 le_add_diff_inverse2 lhs linorder_not_less option.discI
            option.simps(4) rhs subm_lift_ge_option trm_lift.simps(1) trm_option_lift.elims)
    next
      case (Some a)
      then show ?thesis
        by (smt (verit, ccfv_threshold) One_nat_def lhs lift_option_None lift_option_Some lift_trm_eq
            list.size(3) map_eq_map_tailrec map_eq_map_tailrec option.discI option.simps(5) rhs subm_lift_def
            subm_trm_def subm_trm_var_Some trm_lift_0 trm_option_lift.elims trm_subm.simps(1)
            trm_subm_lift_0)
    qed
  qed
next
  case (trmOpr op nb' T)
  then have fr: "\<And>t. t \<in> set T \<Longrightarrow> trm_fresh (n+nb+nb') t"
    using trm_fresh_opr by blast
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_subl (subl_lift nb' (subl_lift nb (subm_to_subl M (n)))) t
    = trm_subl (subl_lift nb' (subm_to_subl (subm_lift nb M) (n+nb))) t"
  proof -
    fix t
    assume mem: "t \<in> set T"
    have "trm_subl (subl_lift nb' (subl_lift nb (subm_to_subl M (n)))) t = trm_subl (subl_lift (nb+nb') (subm_to_subl M (n))) t"
      by (simp add: add.commute subl_lift_lift)
    also have "... = trm_subl (subm_to_subl (subm_lift (nb+nb') M) (n+nb+nb')) t"
      by (metis fr group_cancel.add1 trmOpr.IH mem)
    also have "... = trm_subl (subm_to_subl (subm_lift nb' (subm_lift nb M)) (n+nb+nb')) t"
      by (simp add: add.commute)
    finally show "trm_subl (subl_lift nb' (subl_lift nb (subm_to_subl M (n)))) t = trm_subl (subl_lift nb' (subm_to_subl (subm_lift nb M) (n+nb))) t"
      using fr mem trmOpr.IH by presburger
  qed
  then show ?case by simp
qed

lemma subl_to_subm_lift: "trm_subm (subm_lift nb (subl_to_subm M)) t = 
                          trm_subm (subl_to_subm (subl_lift nb M)) t"
proof (induction t arbitrary: nb M)
  case (trmVar x)
  then show ?case
  proof (cases "x < nb")
    case True
    then show ?thesis
      by (metis option.case_eq_if option.sel subl_lift_bound subl_to_subm_def subm_lift_def
          trm_subl_var_lt trm_subm.simps(1))
  next
    case False
    then have ge: "x \<ge> nb" by simp
    show ?thesis
    proof (cases "x < nb+length M")
      case True
      then have eqs: "(subm_lift nb (subl_to_subm M)) x = Some (trm_lift 0 nb (M ! (x-nb)))"
        by (simp add: ge less_diff_conv2 subl_to_subm_def subm_lift_ge_option)
      then have lhs: "trm_subm (subm_lift nb (subl_to_subm M)) (trmVar x) = trm_lift 0 nb (M ! (x-nb))"
        by simp
      have "trm_subm (subl_to_subm (subl_lift nb M)) (trmVar x) = trm_lift 0 nb (M ! (x-nb))"
        by (simp add: True add.commute ge less_diff_conv2 nth_append_right subl_id_length subl_lift_def
            subl_to_subm_def)
      then show ?thesis using lhs by simp
    next
      case False
      have "(subl_to_subm M) (x-nb) = None"
        by (simp add: False add.commute ge less_diff_conv2 subl_to_subm_def)
      then have "(subm_lift nb (subl_to_subm M)) x = None" by (simp add: subm_lift_def)
      then have l: "trm_subm (subm_lift nb (subl_to_subm M)) (trmVar x) = trmVar x" by simp
      have "length (subl_lift nb M) = nb+length M" by (simp add: trm_subl_lift_len)
      then have "(subl_to_subm (subl_lift nb M)) x = None" by (simp add: False subl_to_subm_def)
      then have r: "trm_subm (subl_to_subm (subl_lift nb M)) (trmVar x) = trmVar x" by simp
      show ?thesis using l r by argo
    qed
  qed
next
  case (trmOpr op nb' T)
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_subm (subm_lift nb' (subm_lift nb (subl_to_subm M))) t
                        = trm_subm (subm_lift nb' (subl_to_subm (subl_lift nb M))) t"
  proof -
    fix t
    assume mem: "t \<in> set T"
    have "trm_subm (subm_lift nb' (subm_lift nb (subl_to_subm M))) t = trm_subm (subm_lift (nb'+nb) (subl_to_subm M)) t"
      using subm_lift_lift subm_trm_def by auto
    also have "... = trm_subm (subl_to_subm (subl_lift (nb'+nb) M)) t"
      by (metis (no_types, opaque_lifting) trmOpr.IH trmOpr.prems mem)
    also have "... = trm_subm (subl_to_subm (subl_lift nb' (subl_lift nb M))) t"
      using subl_lift_lift by auto
    finally show "trm_subm (subm_lift nb' (subm_lift nb (subl_to_subm M))) t = trm_subm (subm_lift nb' (subl_to_subm (subl_lift nb M))) t"
      by (metis trmOpr.IH trmOpr.prems mem)
  qed
  then show ?case by simp
qed

lemma subm_to_subl_eqv: "trm_fresh v t \<Longrightarrow> trm_subm M t = trm_subl (subm_to_subl M v) t"
proof (induction t arbitrary: M v)
  case (trmVar x)
  then have "v > x" by (simp add: trm_fresh_def)
  then have "subm_to_subl M v ! x = (case M x of Some t \<Rightarrow> t | None \<Rightarrow> trmVar x)"
    by (simp add: subm_to_subl_idx)
  then show ?case by (simp add: \<open>x < v\<close> subm_to_subl_len)
next
  case (trmOpr op nb T)
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_subl (subl_lift nb (subm_to_subl M v)) t = trm_subl (subm_to_subl (subm_lift nb M) (v + nb)) t"
    using subm_lift_subl trmOpr.prems trm_fresh_opr by blast
  then have "\<And>t. t \<in> set T \<Longrightarrow> trm_subl (subl_lift nb (subm_to_subl M v)) t = trm_subm (subm_lift nb M) t"
    by (metis trmOpr.IH trmOpr.prems trm_fresh_opr)
  then show ?case by simp
qed

lemma subl_to_subm_eqI:
  assumes "\<And>i. i < length L \<Longrightarrow> M i = Some (L ! i)"
    and   "\<And>i. i \<ge> length L \<Longrightarrow> M i = None"
  shows "M = subl_to_subm L"
proof -
  have "\<And>i. M i = subl_to_subm L i"
  proof -
    fix i
    show "M i = subl_to_subm L i"
      by (simp add: assms(1,2) subl_to_subm_def)
  qed
  then show ?thesis by auto
qed

lemma subl_to_subm_eqv: "trm_subm (subl_to_subm M) t = trm_subl M t"
proof (induction t arbitrary: M)
  case (trmVar x)
  then show ?case by (simp add: subl_to_subm_def)
next
  case (trmOpr op nb T)
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_subm (subm_lift nb (subl_to_subm M)) t = trm_subl (subl_lift nb M) t"
  proof -
    fix t
    assume t: "t \<in> set T"
    then have "trm_subm (subm_lift nb (subl_to_subm M)) t = trm_subm (subl_to_subm (subl_lift nb M)) t"
      using subl_to_subm_lift by auto
    then show "trm_subm (subm_lift nb (subl_to_subm M)) t = trm_subl (subl_lift nb M) t"
      by (simp add: t trmOpr)
  qed
  then show ?case by simp
qed

lemma subl_app: "trm_fresh (length M) t \<Longrightarrow> trm_subl (M@N) t = trm_subl M t"
proof (induction t arbitrary: M N)
  case (trmVar x)
  then show ?case by (simp add: nth_append_left trm_fresh_def)
next
  case (trmOpr op nb T)
  have "subl_lift nb (M@N) = subl_lift nb M @ map (trm_lift 0 nb) N"
    by (simp add: subl_lift_def)
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_fresh (length (subl_lift nb M)) t" by (metis add.commute trmOpr.prems trm_fresh_opr trm_subl_lift_len)
  then have "\<And>t. t \<in> set T \<Longrightarrow> trm_subl (subl_lift nb (M@N)) t = trm_subl (subl_lift nb M) t"
    by (simp add: \<open>subl_lift nb (M @ N) = subl_lift nb M @ map (trm_lift 0 nb) N\<close> trmOpr.IH)
  then show ?case by simp
qed

definition fset_subl :: "trm list \<Rightarrow> trm fset \<Rightarrow> trm fset" where
  "fset_subl M ts \<equiv> (trm_subl M) |`| ts"

definition list_subl :: "trm list \<Rightarrow> trm list \<Rightarrow> trm list" where
  "list_subl M ts \<equiv> map (trm_subl M) ts"

lemma subm_to_subl_fset: "(\<And>t. t |\<in>| T \<Longrightarrow> trm_fresh x t) 
                          \<Longrightarrow> fset_subl (subm_to_subl M x) T = M \<downharpoonright> T"
  by (metis fset.map_cong fset_subl_def subm_fset_def subm_to_subl_eqv
    subm_trm_def)

lemma subm_empty_eq_subl_empty: "empty = subl_to_subm []"
  using subl_to_subm_eqI by fastforce

(* special-case equivalences for particular numbers of substitutions *)
lemma subl_to_subm_1: "[0\<mapsto>x] = subl_to_subm [x]"
proof (intro subl_to_subm_eqI)
  fix i
  show "i < length [x] \<Longrightarrow> [0 \<mapsto> x] i = Some ([x] ! i)" by simp
next
  fix i
  show "length [x] \<le> i \<Longrightarrow> [0 \<mapsto> x] i = None" by simp
qed

lemma subl_to_subm_2: "[0\<mapsto>x,1\<mapsto>y] = subl_to_subm [x,y]"
proof (intro subl_to_subm_eqI)
  fix i
  show "i < length [x, y] \<Longrightarrow> [0 \<mapsto> x, 1 \<mapsto> y] i = Some ([x, y] ! i)"
    by (simp add: nth_Cons')
next
  fix i
  show "length [x, y] \<le> i \<Longrightarrow> [0 \<mapsto> x, 1 \<mapsto> y] i = None" by simp
qed

lemma subl_eqv_subm_1: "[0\<mapsto>x]\<downharpoonright>t = trm_subl [x] t"
  by (simp add: subl_to_subm_1 subl_to_subm_eqv subm_trm_def)

lemma subl_eqv_subm_2: "[0\<mapsto>x, 1\<mapsto>y]\<downharpoonright>t = trm_subl [x,y] t"
  using subl_to_subm_2 subl_to_subm_eqv subm_trm_def by fastforce


subsection "Patteron constructors"

(* a pattern constructor's output comes from substituting its arguments into some pattern *)
definition pcon1 :: "(trm \<Rightarrow> trm) \<Rightarrow> bool" where
  "pcon1 c \<equiv> \<exists>p. fresh 1 p \<and> (\<forall>a. c a = trm_subl [a] p)"
definition pcon2 :: "(trm \<Rightarrow> trm \<Rightarrow> trm) \<Rightarrow> bool" where
  "pcon2 c \<equiv> \<exists>p. fresh 2 p \<and> (\<forall>a b. c a b = trm_subl [a,b] p)"

(*
thm sub1_dist1_def
thm subf_dist1_def

lemma "pcon1 c \<Longrightarrow> sub1_dist1 c"
proof (unfold sub1_dist1_def, intro allI)
  fix i s a
  assume "pcon1 c"
  then obtain p where f: "fresh 1 p" and s: "\<And>a. c a = trm_subl [a] p" using pcon1_def by blast
  have "[i\<Zpinj>s]trm_subl [a] p = trm_subl [[i\<Zpinj>s]a] p"
  proof (induction p)
    fix x
    show "[i\<Zpinj>s]trm_subl [a] (trmVar x) = trm_subl [[i\<Zpinj>s]a] (trmVar x)" sledgehamme
  qed

  show "[i\<Zpinj>s]c a = c ([i\<Zpinj>s]a)" sledgehamme
qed

lemma "sub1_dist1 c \<Longrightarrow> subf_dist1 c"
proof (unfold subf_dist1_def, intro allI)
  fix f a
  assume d1: "sub1_dist1 c"
  show "f \<downharpoonleft> c a = c (f \<downharpoonleft> a)"
  proof (cases "f \<downharpoonleft> c a = c (f \<downharpoonleft> a)", simp)
    assume "f \<downharpoonleft> c a \<noteq> c (f \<downharpoonleft> a)"
    oops
*)

(* distributivity of multi-valued substitution implies the same for single-valued substitution *)
lemma subm_dist1_sub1: "subm_dist1 (c :: trm \<Rightarrow> trm) \<Longrightarrow> sub1_dist1 c"
proof (unfold sub1_dist1_def, intro allI)
  fix i s a
  assume d: "subm_dist1 c"
  have "[i\<Zpinj>s]c a = [i\<mapsto>s]\<downharpoonright>c a" using trm_sub1_eq_subm by blast
  also have "... = c ([i\<mapsto>s]\<downharpoonright>a)" using d subm_dist1_def by auto
  finally show "[i\<Zpinj>s]c a = c ([i\<Zpinj>s]a)" by (simp add: trm_sub1_eq_subm)
qed

lemma subm_dist2_sub1: "subm_dist2 (c :: trm \<Rightarrow> trm \<Rightarrow> trm) \<Longrightarrow> sub1_dist2 c"
proof (unfold sub1_dist2_def, intro allI)
  fix i s a b
  assume d: "subm_dist2 c"
  have "[i\<Zpinj>s]c a b = [i\<mapsto>s]\<downharpoonright>c a b" using trm_sub1_eq_subm by blast
  also have "... = c ([i\<mapsto>s]\<downharpoonright>a) ([i\<mapsto>s]\<downharpoonright>b)" using d subm_dist2_def by auto
  finally show "[i\<Zpinj>s]c a b = c ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)" by (simp add: trm_sub1_eq_subm)
qed

lemma subm_dist1_subf: "subm_dist1 (c :: trm \<Rightarrow> trm) \<Longrightarrow> subf_dist1 c"
proof (unfold subf_dist1_def, intro allI)
  fix f a
  assume "subm_dist1 c"
  then have "subf_to_subm f\<downharpoonright>c a = c(subf_to_subm f \<downharpoonright> a)" using subm_dist1_def by blast
  then show "f \<downharpoonleft> c a = c (f \<downharpoonleft> a)" by (simp add: subf_to_subm_eqv)
qed

lemma subf_dist1_subm: "subf_dist1 (c :: trm \<Rightarrow> trm) \<Longrightarrow> subm_dist1 c"
proof (unfold subm_dist1_def, intro allI)
  fix M a
  assume "subf_dist1 c"
  then have "subm_to_subf M\<downharpoonleft>c a = c(subm_to_subf M \<downharpoonleft> a)" using subf_dist1_def by blast
  then show "M \<downharpoonright> c a = c (M \<downharpoonright> a)" using subm_to_subf_eqv by auto
qed

lemma subm_dist1_iff_subf_dist1: "subm_dist1 (c :: trm \<Rightarrow> trm) \<longleftrightarrow> subf_dist1 c"
  using subf_dist1_subm subm_dist1_subf by blast


end
