(* Cantor's diagonalization argument adapted to primitive-recursive functions *)
theory Cantor
  imports Indexed_Recursion
begin


subsection "Definitions and axioms"

(* given a primitive-recursive step function index, for all argument values x,
   does it terminate by yielding nonzero at some step count y? *)
definition stepf_terminates :: "pridx \<Rightarrow> bool" where
  "stepf_terminates f \<equiv> \<forall>x. \<exists>y. pr2fi f x y \<noteq> 0"

(* if so, the result it terminates with is the value at the least such y minus one *)
definition stepf_result :: "pridx \<Rightarrow> nat \<Rightarrow> nat" where
  "stepf_result f x \<equiv> pr2fi f x (LEAST y. pr2fi f x y \<noteq> 0) - 1"


(* pretend we have a primitive-recursive checker for HOL proofs of step-function termination *)
type_synonym proof_code = nat
axiomatization proof_check :: "pridx \<Rightarrow> proof_code \<Rightarrow> bool"
  where proof_check_true: "proof_check f p \<equiv> stepf_terminates f"
    and proof_check_pr:   "pr2t proof_check"

(* whether a (f,p) pair represents a natural-number set *)
abbreviation nset :: "pridx \<Rightarrow> proof_code \<Rightarrow> bool" where
  "nset f p \<equiv> proof_check f p"

(* the HOL set of natural numbers that an nset pair represents *)
definition nset_set :: "pridx \<Rightarrow> proof_code \<Rightarrow> nat set" where
  "nset_set f p \<equiv> {x. stepf_result f x \<noteq> 0}"

(* for any nset we can express in HOL, a checkable HOL proof exists *)
axiomatization
  where have_hol_proof: "\<exists>f p. nset f p \<and> nset_set f p = S"

(* the set of nsets having codes less than n *)
definition nsets_lt :: "nat \<Rightarrow> (pridx \<times> proof_code) set" where
  "nsets_lt n \<equiv> {(f,p). nset f p \<and> \<lbrace>(f,p)\<rbrace> < n}"

(* n is the unique n'th nset in an enumeration of them *)
definition nth_nset :: "nat \<Rightarrow> pridx \<Rightarrow> proof_code \<Rightarrow> bool" where
  "nth_nset n f p \<equiv> nset f p \<and> card (nsets_lt \<lbrace>(f,p)\<rbrace>) = n"


(* form Cantor's diagonal nset *)
definition cantor_nset :: "nat set" where
  "cantor_nset = {n. \<exists>f p. nth_nset n f p \<and> n \<notin> nset_set f p}"


subsection "Development of the argument"

(* there is at most one (f,p) pair representing the nth nset *)
lemma nth_nset_unique: "nth_nset n f p \<Longrightarrow> nth_nset n f' p' \<Longrightarrow> f = f' \<and> p = p'"
proof (induction n arbitrary: f p f' p')
  fix n f p f' p'
  assume ih: "\<And>f p f' p'. nth_nset n f p \<Longrightarrow> nth_nset n f' p' \<Longrightarrow> f = f' \<and> p = p'"
    and  fp: "nth_nset (Suc n) f p" and fp': "nth_nset (Suc n) f' p'"
  show "f = f' \<and> p = p'"
  proof (cases "nth_nset n f p")
    assume "nth_nset n f p"
    then have "nsets_lt (Suc n) = insert (f,p) (nsets_lt n)"
      unfolding nsets_lt_def by (auto)
  qed
qed

(* prove that for each n, cantor_nset is not equal to nth_nset n *)
lemma cantor_neq_nset: "nth_nset n f p \<Longrightarrow> cantor_nset \<noteq> nset_set f p"
proof (cases "n \<in> nset_set f p")
  assume "nth_nset n f p" and "n \<notin> nset_set f p"
  then have "\<exists>f p. nth_nset n f p \<and> n \<notin> nset_set f p" by (auto)
  then have "n \<in> cantor_nset" unfolding cantor_nset_def by (auto)
next
  assume "nth_nset n f p" and "n \<in> nset_set f p"
  then have "\<exists>f p. nth_nset n f p \<and> n \<in> nset_set f p" by (auto)
  then have "n \<notin> cantor_nset" unfolding cantor_nset_def by (auto)
qed


(* but there exists a HOL proof that cantor_nset is a set of natural numbers *)

(* therefore (f,p) is an nset and has a code *)

(* but then this nset is both equal and unequal to itself *)


end