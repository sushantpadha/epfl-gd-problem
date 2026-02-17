section "Recursive set theory"

theory Recursive_Set
  imports Step_Recursion
begin


subsection "Recursive sets of natural numbers"

(* an nset or natural-number set is just a natural number that encodes a set of natural numbers *)
type_synonym nset = nat

(* predicate: n encodes a PR step function representing HOL natural-number predicate P *)
definition nset_rep :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "nset_rep n P \<equiv> \<exists>i::pridx. spnp (pr2fi i) P \<and> n = \<lbrace>i\<rbrace>"

(* predicate: index i is the least-coded PR function representing HOL natural-number predicate P *)
definition nset_min :: "nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "nset_min n P \<equiv> nset_rep n P \<and> (LEAST m. nset_rep m P) = n"

(* predicate: n is an nset representing HOL set S *)
definition nset_set :: "nat \<Rightarrow> (nat set) \<Rightarrow> bool" where
  "nset_set n S \<equiv> nset_min n (\<lambda>x. x \<in> S)"

(* predicate: natural number n represents a recursive set of natural numbers *)
definition nset :: "nat \<Rightarrow> bool" where
  "nset n \<equiv> \<exists>P. nset_min n P"

(* predicate: an nset exists representing HOL predicate P *)
abbreviation nset_exp :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "nset_exp P \<equiv> \<exists>n. nset_min n P"

(* predicate: an nset exists representing HOL set S *)
abbreviation nset_exs :: "(nat set) \<Rightarrow> bool" where
  "nset_exs S \<equiv> \<exists>n. nset_set n S"

(* nset membership test, always yielding False if S is not an nset *)
definition nset_memb :: "nat \<Rightarrow> nset \<Rightarrow> bool" (infix "\<in>\<^sub>n" 50) where
  "nset_memb a S \<equiv> \<exists>P. nset_min S P \<and> P a"


subsection "nset_rep"

lemma nset_repI: "spnp (pr2fi i) P \<Longrightarrow> n = \<lbrace>i::pridx\<rbrace> \<Longrightarrow> nset_rep n P"
  by (unfold nset_rep_def, auto)

lemma nset_repE: "nset_rep n P \<Longrightarrow> (\<And>i. spnp (pr2fi i) P \<Longrightarrow> n = \<lbrace>i::pridx\<rbrace> \<Longrightarrow> Q) \<Longrightarrow> Q"
  by (unfold nset_rep_def, auto)


subsection "nset_min"

(* intro/elim rules based on nset_rep *)
lemma nset_minI: "nset_rep n P \<Longrightarrow> (LEAST m. nset_rep m P) = n \<Longrightarrow> nset_min n P"
  by (unfold nset_min_def, simp)

lemma nset_minE: "nset_min n P \<Longrightarrow> (nset_rep n P \<Longrightarrow> (LEAST m. nset_rep m P) = n \<Longrightarrow> Q) \<Longrightarrow> Q"
  by (unfold nset_min_def, simp)

lemma nset_min_rep: "nset_min n P \<Longrightarrow> nset_rep n P"
  by (unfold nset_min_def, simp)

lemma nset_min_le: "nset_min n P \<Longrightarrow> nset_rep n' P \<Longrightarrow> n \<le> n'"
  by (metis nset_min_def wellorder_Least_lemma(2))

lemma nset_min_unique: "nset_min n P \<Longrightarrow> nset_min n' P \<Longrightarrow> n = n'"
  by (simp add: nset_min_def)


subsection "nset_exp: existence of an nset representing a HOL predicate"

(* intro/elim rules based on spnp *)
lemma nset_exp_spnpI: "spnp f P \<Longrightarrow> nset_exp P"
  by (metis LeastI n2pr_iff_pr2fi nset_minI nset_repI spnpE)

lemma nset_exp_spnpE: "nset_exp P \<Longrightarrow> (\<And>f. spnp f P \<Longrightarrow> Q) \<Longrightarrow> Q"
  using nset_min_def nset_rep_def by blast


subsection "nset_exs: existence of an nset representing a HOL set"

lemma nset_exs_recfI: "recf (\<lambda>x. \<lbrace>x \<in> S\<rbrace>) \<Longrightarrow> nset_exs S"
  by (metis (no_types, lifting) nset_exp_spnpI nset_set_def recfE spnp_def)

lemma nset_exs_recfE: "nset_exs S \<Longrightarrow> (recf (\<lambda>x. \<lbrace>x \<in> S\<rbrace>) \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis (mono_tags, lifting) nset_min_def nset_repE nset_set_def recfI spnp_def)

lemma nset_exs_recpI: "recp (\<lambda>x. x \<in> S) \<Longrightarrow> nset_exs S"
  using nset_exp_spnpI nset_set_def by auto

lemma nset_exs_recpE: "nset_exs S \<Longrightarrow> (recp (\<lambda>x. x \<in> S) \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis nset_exp_spnpE nset_set_def)


subsection "nset construction"

(* the empty set exists as an nset *)
lemma nset_empty: "nset_exs {}"
proof -
  have "recp (\<lambda>x. False)" by (simp add: recp_const)
  then have "recp (\<lambda>x. x \<in> {})" by (simp)
  then show "nset_exs {}" by (rule nset_exs_recpI)
qed

(* the set of all natural numbers exists as an nset *)
lemma nset_univ: "nset_exs UNIV"
proof -
  have "recp (\<lambda>x. True)" by (simp add: recp_const)
  then have "recp (\<lambda>x. x \<in> UNIV)" by (simp)
  then show "nset_exs UNIV" by (rule nset_exs_recpI)
qed

(* any finite set of natural numbers exists as an nset *)
lemma nset_finite: "finite S \<Longrightarrow> nset_exs S"
proof (induction rule: finite_induct)
  show "nset_exs {}" by (rule nset_empty)
next
  fix n F
  assume fF: "finite F" and nin: "n \<notin> F" and nF: "nset_exs F"
  let ?F = "\<lambda>x. \<lbrace>x \<in> F\<rbrace>"
  let ?G = "\<lambda>x. \<lbrace>x = n\<rbrace>"
  let ?h = "\<lambda>x y. \<lbrace>x \<noteq> 0 \<or> y \<noteq> 0\<rbrace>"
  from nF have rF: "recf (\<lambda>x. \<lbrace>x \<in> F\<rbrace>)" by (elim nset_exs_recfE)
  have rG: "recf (\<lambda>x. \<lbrace>x = n\<rbrace>)" by (simp add: n2pr_eqI recf_primrec1)
  have eq: "(\<lambda>x. ?h (?F x) (?G x)) = (\<lambda>x. \<lbrace>x \<in> insert n F\<rbrace>)"
    using encode_bool_ne0 by auto
  have h: "n2pr ?h" by (auto)
  from h and rF and rG have "recf (\<lambda>x. ?h (?F x) (?G x))" by (rule recf_compI)
  then have "recf (\<lambda>x. \<lbrace>x \<in> insert n F\<rbrace>)"
    using eq by auto
  then show "nset_exs (insert n F)"
    by (intro nset_exs_recfI)
qed

(* pairwise set union *)
lemma nset_union: "nset_exs A \<Longrightarrow> nset_exs B \<Longrightarrow> nset_exs (A \<union> B)"
proof (elim nset_exs_recfE, intro nset_exs_recfI)
  assume A: "recf (\<lambda>x. \<lbrace>x \<in> A\<rbrace>)" and B: "recf (\<lambda>x. \<lbrace>x \<in> B\<rbrace>)"
  let ?F = "\<lambda>x. \<lbrace>x \<in> A\<rbrace>"
  let ?G = "\<lambda>x. \<lbrace>x \<in> B\<rbrace>"
  let ?h = "\<lambda>x y. \<lbrace>x \<noteq> 0 \<or> y \<noteq> 0\<rbrace>"
  have eq: "(\<lambda>x. ?h (?F x) (?G x)) = (\<lambda>x. \<lbrace>x \<in> A \<union> B\<rbrace>)"
    using encode_bool_ne0 by auto
  have h: "n2pr ?h" by (auto)
  from h and A and B have "recf (\<lambda>x. ?h (?F x) (?G x))" by (rule recf_compI)
  then show "recf (\<lambda>x. \<lbrace>x \<in> A \<union> B\<rbrace>)"
    using eq by auto
qed

(* pairwise set intersection *)
lemma nset_inter: "nset_exs A \<Longrightarrow> nset_exs B \<Longrightarrow> nset_exs (A \<inter> B)"
proof (elim nset_exs_recfE, intro nset_exs_recfI)
  assume A: "recf (\<lambda>x. \<lbrace>x \<in> A\<rbrace>)" and B: "recf (\<lambda>x. \<lbrace>x \<in> B\<rbrace>)"
  let ?F = "\<lambda>x. \<lbrace>x \<in> A\<rbrace>"
  let ?G = "\<lambda>x. \<lbrace>x \<in> B\<rbrace>"
  let ?h = "\<lambda>x y. \<lbrace>x \<noteq> 0 \<and> y \<noteq> 0\<rbrace>"
  have eq: "(\<lambda>x. ?h (?F x) (?G x)) = (\<lambda>x. \<lbrace>x \<in> A \<inter> B\<rbrace>)"
    using encode_bool_ne0 by auto
  have h: "n2pr ?h" by (auto)
  from h and A and B have "recf (\<lambda>x. ?h (?F x) (?G x))" by (rule recf_compI)
  then show "recf (\<lambda>x. \<lbrace>x \<in> A \<inter> B\<rbrace>)"
    using eq by auto
qed

(* set complement *)
lemma nset_complement: "nset_exs A \<Longrightarrow> nset_exs (-A)"
proof (elim nset_exs_recfE, intro nset_exs_recfI)
  assume A: "recf (\<lambda>x. \<lbrace>x \<in> A\<rbrace>)"
  let ?F = "\<lambda>x. \<lbrace>x \<in> A\<rbrace>"
  let ?h = "\<lambda>x y. \<lbrace>x = 0\<rbrace>"
  have eq: "(\<lambda>x. ?h (?F x) (?F x)) = (\<lambda>x. \<lbrace>x \<in> -A\<rbrace>)"
    using encode_bool_ne0 by fastforce
  have h: "n2pr ?h" by (auto)
  from h and A and A have "recf (\<lambda>x. ?h (?F x) (?F x))" by (rule recf_compI)
  then show "recf (\<lambda>x. \<lbrace>x \<in> -A\<rbrace>)"
    using eq by auto
qed



subsection "Hereditary recursive sets"

(* a hereditary set is just a certain subclass of nset, still encoded as a natural number *)
type_synonym hset = nset

inductive hset :: "hset \<Rightarrow> bool" where
  "hset n" if "nset_set n S" and "\<forall>m \<in> S. hset m"

definition hset_set :: "hset \<Rightarrow> nat set \<Rightarrow> bool" where
  "hset_set n S \<equiv> nset_set n S \<and> hset n"

abbreviation hset_exs :: "(nat set) \<Rightarrow> bool" where
  "hset_exs S \<equiv> \<exists>n. hset_set n S"

(* a hereditary set contains no infinite descending chains *)

(* the empty set *)
lemma hset_empty: "hset_exs {}"
  using hset.intros hset_set_def nset_empty by auto

(* any finite set of natural numbers is a hereditary set 
lemma hset_finite: "finite S \<Longrightarrow> hset_exs S"
  sledgehamme
*)

(* pairwise set union 
lemma hset_union: "hset_exs A \<Longrightarrow> hset_exs B \<Longrightarrow> hset_exs (A \<union> B)"
  sledgehammer
*)

(* pairwise set intersection 
lemma hset_inter: "hset_exs A \<Longrightarrow> hset_exs B \<Longrightarrow> hset_exs (A \<inter> B)"
  sledgehammer
*)



subsection "Ordinals"



subsection "Classical sets"

(* sets that can include undecided-membership pseudo-elements *)


end