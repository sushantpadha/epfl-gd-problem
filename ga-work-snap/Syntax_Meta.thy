section "Logical meta-syntax as first-class objects in HOL"

theory Syntax_Meta
  imports Syntax_Substitution Proof
begin


subsection "Term syntax constructs for logic metasyntax"

(* This inference rule framework does not handle specializatio (substitution for variables);
   we treat that as a metalogical special case to keep the inference-rule framework simpler.
   This way, we can constrain explicit inference rules in this framework to specify substitutions
   only for one specific variable, namely variable 0, and not for arbitrary variable numbers;
   this is fine since the generic substitution rule enables renaming of variables. *)

(* metavariables are just natural numbers, like variables *)
type_synonym meta_var = nat

(* A metavariable assignment is just a list mapping concrete terms to a prefix of metavariables.
   Actual metavariable numbers start with 1; 0 is reserved to denote concrete variable 0,
   and A!0 in any assignment we use must always be \<^bold>v0 as an invariant assumed below. *)
type_synonym meta_asn = "trm list"

(* predicate: meta-assignment A is valid for a rule set that uses up to n metavariables *)
definition meta_asn_valid :: "nat \<Rightarrow> meta_asn \<Rightarrow> bool" where
  "meta_asn_valid n A \<equiv> length A = Suc n \<and> A!0 = trmVar 0"

(* unnecessarily general
datatype meta_trm =
    mtTrm trm
  | mtSub var trm meta_trm
*)

(* This type represents a lifting level and substitution potentially applicable to
   any individual term within an entailment in an inference rule,
   as well as to \<Gamma>, the metavariable representing a finite set of background hypotheses. 
type_synonym meta_liftsubs = "nat \<times> trm"    (* (lifting level, substitute term) *)
*)

(* A term pattern occurring within a sequent specifies either:
   - the substitution of a pattern term p for variable 0 in the term denoted by metavariable v, or
   - the term denoted by some metavariable v lifted by exactly one variable slot.
   We don't need a case for patterns without substitution due to the mtPat shorthand below. *)
datatype meta_trm =
    mtSub trm meta_var        (* replace \<^bold>v0 with substitution of pattern p in A!v *)
  | mtLift meta_var           (* lift term A!v by one variable slot starting at 0 *)
(*type_synonym meta_trm = "trm \<times> bool \<times> trm"   (* (s,l,t) *)*)

(* mtPat is a virtual constructor for pattern meta-terms not requiring substitution,
   which we handle with a substitution term that just replaces \<^bold>v0 with \<^bold>v0.
   This works because we require metavariable 0 to map to \<^bold>v0 in any meta_asn. *)
abbreviation mtPat :: "trm \<Rightarrow> meta_trm" where
  "mtPat p \<equiv> mtSub p 0"

(* A sequent or entailment within an inference rule consists of:
   - an implicit finite set of background hypotheses \<Gamma>;
   - whether the background hypotheses in the finite set \<Gamma> should each be lifted by 1;
   - a list of meta_trms inserting antecedents into \<Gamma>, allowing lifting and substitution;
   - a single meta_trm representing the consequent, allowing lifting and substitution *)
type_synonym meta_seq = "bool \<times> meta_trm list \<times> meta_trm"
(* unnecessarily general
datatype meta_seq =
    meAny nat "meta_trm list" meta_trm      (* any substitution variable *)
  | meVar var nat "meta_trm list" meta_trm  (* specific substitution variable *)
*)

(* An inference rule specifies:
   - a list of sequents representing the rule's premises
   - a sequent representing the rule's conclusion *)
type_synonym meta_rule = "meta_seq list \<times> meta_seq"


(* test whether a meta_trm matches a particular concrete term t under a metavariable assignment *)

(* Pattern substitution for metavariables takes a pattern term p and
   interprets variable numbers 1 through |A| within p as metavariables,
   replacing them verbatim with corresponding terms from metavariable assignment A.
   Metavariable substitution does *not* do lifting within binding operators,
   since it is the responsibility of the rule itself to handle binding correctly.
   Important invariants this definition assumes:
   - A!0 = \<^bold>v0: i.e., "metavariable" 0 always denotes the literal (non-meta-)variable zero
   - A is long enough to provide substitutions for all metavariables in the pattern term
*)
fun meta_pat_subs :: "meta_asn \<Rightarrow> trm \<Rightarrow> trm" where
    "meta_pat_subs A (trmVar mv) = A ! mv"
  | "meta_pat_subs A (trmOpr op nb T) = trmOpr op nb (map (meta_pat_subs A) T)"

(* overcomplicated
fun meta_sub1 :: "var \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where
    "meta_sub1 v t (trmVar vr) = (if vr = v then t else trmVar vr)"
  | "meta_sub1 v t (trmOpr op nb T) = trmOpr op nb (map (meta_sub1 v t) T)"
fun meta_suba :: "var \<Rightarrow> meta_asn \<Rightarrow> trm \<Rightarrow> trm" where
    "meta_suba v [] p = p"
  | "meta_suba v (t#ts) p = meta_suba (Suc v) ts (meta_sub1 v t p)"
*)

(* apply a metavariable assignment to a meta_trm to instantiate a concrete trm *)
fun meta_trm_subs :: "meta_asn \<Rightarrow> meta_trm \<Rightarrow> trm" where
    "meta_trm_subs A (mtSub pt mv) = [0 \<Zpinj> meta_pat_subs A pt](A!mv)"
  | "meta_trm_subs A (mtLift mv) = \<upharpoonleft>(A!mv)"

(* given a finite set of background hypotheses, a metavariable assignment, and a rule sequent,
   instantiate the rule sequent to yield a concrete sequent for premise/conclusion matching *)
fun meta_seq_subs :: "trm fset \<Rightarrow> meta_asn \<Rightarrow> meta_seq \<Rightarrow> trm fset \<times> trm" where
  "meta_seq_subs B A (lb,Hp,cp) = (lift 0 \<lbrace>lb\<rbrace> B |\<union>| fset_of_list (map (meta_trm_subs A) Hp),
                                   meta_trm_subs A cp)"

(* given a conclusion sequent c that we would like to deduce from already-proven sequents P,
   test whether a given rule supports this conclusion under given B and A. *)
fun meta_rule_match :: "trm fset \<Rightarrow> meta_asn \<Rightarrow> meta_rule \<Rightarrow>
                              prf_judgment list \<Rightarrow> prf_judgment \<Rightarrow> bool" where
  "meta_rule_match B A (sp,sc) P c = ((\<forall>p \<in> set sp. meta_seq_subs B A p \<in> set P) \<and>
                                     meta_seq_subs B A sc = c)"

(* now need a theorem to the effect that if B,A exist for which meta_rule_match is true,
   then there exist B',A' whose codes are upper bounded by some PR function
   of the other arguments especially c... *)



(* earlier attempt probably obsolete... *)

subsection "Term syntax constructs for logic metasyntax"

(* XXX I'm not sure this metasyntax really needs to or should be using trm syntax;
   perhaps it should use its own separate datatype with distinct HOL constructors,
   particularly to avoid the confusion of mixing target-logic operator numbers
   with metasyntactic operators and such? *)

(* the metalogical entailment operator as explicit term syntax *)
(* XXX maybe this should just be trm_entails and trm_entails should be named something else,
   like just 'entailment'? *)
locale trm_meta_entails =
  fixes trm_entails :: "trm \<Rightarrow> trm \<Rightarrow> trm"  (infix "\<^bold>\<turnstile>" 100)

(* a term constant metasyntactically representing a list of antecedents in an entailment *)
locale trm_meta_gamma =
  fixes trm_gamma :: "trm" ("\<^bold>\<Gamma>")

(* metasyntactic insertion of a term into a list of terms *)
locale trm_meta_insert =
  fixes trm_insert :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<triangleright>" 164)

(* substitution of a single variable as explicit term syntax *)
locale trm_meta_sub1 =
  fixes trm_sub1 :: "var \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("\<^bold>[_\<^bold>\<Zpinj>_\<^bold>]_" [100,100,106] 105)

(* we represent a metalogical inference rule in HOL as a pair consisting of
   a list of premises and a conclusion *)
type_synonym trm_meta_rule = "trm list \<times> trm"

(* XXX with a bit of syntactic cleverness we could make rules look a lot nicer *)


end