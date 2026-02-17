section "Proofs in Hilbert-style natural deduction"

theory Proof
  imports Inference Syntax_Primrec
begin


(* A judgment in Hilbert-style natural deduction is a pair 
   consisting of a finite set of hypotheses or antecedents and a succedent or consequent.
   Hypotheses could be a 'trm list' but then we would need contraction and reordering rules.
   We need sets of hypotheses to be finite so that functions that process judgments and proofs
   can be (primitive-)recursive. *)
type_synonym prf_judgment = "trm fset \<times> trm"

(* A proof is just a list of judgments, in reverse order of derivation,
   with the head of the list representing the final most-derived conclusion. *)
type_synonym prf_proof = "prf_judgment list"


(* check whether a proof contains a particular judgment *)
abbreviation prf_contains :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<C>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) 
  where "prf_contains P H c \<equiv> (H,c) \<in> set P"


(* Proofs in Hilbert-style natural deduction. *)
locale prf_derives =
  (* The derives function checks whether a new judgment may be added to
     (i.e., prepended as the new head of) an existing list of judgments,
     which are just assumed to be valid (not checked by this function!) *)
  fixes derives :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<D>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50)
begin

(* Check a (reverse) proof for validity: i.e., that each derivation it contains is valid.
   In ordinary formal systems we expect this function to be primitive recursive. *)
fun valid :: "prf_proof \<Rightarrow> bool" where
    "valid ([]) = True"
  | "valid ((H,c)#P) = (valid P \<and> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk>)"

(* Check that a given proof is valid and that its conclusion yields a particular judgment
   In ordinary formal systems we expect this function to be primitive recursive. *)
(* XXX might want a binder version of this at some point for reflection. *)
inductive proves :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<P>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    "((H,c)#P) \<P>\<lbrakk>H \<turnstile> c\<rbrakk>" if "valid ((H,c)#P)"


(* whether conclusion c is provable from assumptions \<Gamma> with a proof of length l *)
(* XXX not sure whether this is useful *)
definition prvin :: "nat \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("\<box>_\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
  "\<box>l\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<equiv> \<exists>P. length P = l \<and> P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

(* conclusion c is unconditionally provable in l inferences *)
abbreviation prvinu :: "nat \<Rightarrow> trm \<Rightarrow> bool" ("\<box>_:_" [51,50] 50) where "\<box>l:c \<equiv> \<box>l\<lbrakk>\<emptyset> \<turnstile> c\<rbrakk>"


(* XXX when we strengthen to assume derives is primitive recursive,
   then valid and proves should be primitive recursive as well. *)

(* the empty "proof" proves nothing *)
lemma proves_emptyE: "[] \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P"
  by (cases rule: proves.cases, auto)
lemma proves_empty [simp]: "[] \<P>\<lbrakk>H \<turnstile> c\<rbrakk> = False"
  by (intro iffI, auto elim: proves_emptyE)

(* introduction and elimination rules based on prior proof validity and derives *)
lemma provesI: "P' = (H,c)#P \<Longrightarrow> valid P \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P' \<P>\<lbrakk>H \<turnstile> c\<rbrakk>"
  by (simp, intro proves.intros, simp)
lemma provesE: "P' \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> (\<And>P. P' = (H,c)#P \<Longrightarrow> valid P \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> p"
  by (cases rule: proves.cases, auto)

lemma proves_contains: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk>"
  by (cases rule: proves.cases, auto)
lemma proves_containsE: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> (P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> p"
  by (auto dest: proves_contains)

lemma proves_valid: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> valid P"
  by (cases rule: proves.cases, auto)
lemma proves_validE: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> (valid P \<Longrightarrow> p) \<Longrightarrow> p"
  by (auto dest: proves_valid)

lemma contains_append1: "P1 \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P1 @ P2 \<C>\<lbrakk>H \<turnstile> c\<rbrakk>" by (auto)
lemma contains_append2: "P2 \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P1 @ P2 \<C>\<lbrakk>H \<turnstile> c\<rbrakk>" by (auto)

lemma contains_proves: "P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> valid P \<Longrightarrow> \<exists>P'. P' \<P>\<lbrakk>H \<turnstile> c\<rbrakk>"
proof (induction P, auto)
  fix P
  assume v: "valid P" and D: "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk>"
  from v and D have "(H,c)#P \<P>\<lbrakk>H \<turnstile> c\<rbrakk>" by (intro provesI, simp)
  then show "\<exists>P'. P' \<P>\<lbrakk>H \<turnstile> c\<rbrakk>" by (auto)
qed
lemma contains_provesE: "P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> valid P \<Longrightarrow> (\<And>P'. P' \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> p"
  by (auto dest: contains_proves)

lemma contains_consE: "j#P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> (P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> (j = (H,c) \<Longrightarrow> p) \<Longrightarrow> p"
  by (auto)

lemma valid_consE: "valid (j#P) \<Longrightarrow> (\<And>H c. valid P \<Longrightarrow> j = (H,c) \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> p"
  by (cases j, simp)

lemma valid_appendE: "valid (P1 @ P2) \<Longrightarrow> valid P2"
  by (induction P1, auto)

(* proof induction rule... 
lemma proves_induct: 
  assumes P: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk>" and h: "valid P \<Longrightarrow> (\<And>H c. P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> p H c) \<Longrightarrow> p H c"
  shows "p H c"
proof -
  from P have v: "valid P" by (rule proves_valid)
qed
*)


(* logical entailment: hypotheses H entails (proves) consequent c
   whenever (H,c) is the concluding judgment of some valid proof.
   In ordinary formal systems we expect this predicate to denote a recursively enumerable set,
   since the existential quantifier represents an unbounded search for a proof
   but the proof itself, if found, is verifiable primitive recursively. *)
inductive entails :: "trm fset \<Rightarrow> trm \<Rightarrow> bool" (infix "\<turnstile>" 50) where
  "\<Gamma> \<turnstile> c" if "P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

sublocale entails entails .

(* recover lost syntax 
notation provable ("\<box>_" [50] 50)*)

(* entailment introduction and elimination rules in terms of proves *)
lemma entails_provesI: "P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<Gamma> \<turnstile> c"
  by (intro entails.intros, auto)
lemma entails_provesE: "\<Gamma> \<turnstile> c \<Longrightarrow> (\<And>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> p"
  by (rule entails.cases, auto)

(* entailment introduction in terms of derives *)
lemma entails_derivesI: "valid P \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<Gamma> \<turnstile> c"
proof -
  assume v: "valid P" and D: "P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  from v and D have P: "(\<Gamma>,c)#P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" by (intro provesI, simp)
  from P show "\<Gamma> \<turnstile> c" by (rule entails_provesI)
qed

(* entailment elimination in terms of contains *)
lemma entails_containsE: "\<Gamma> \<turnstile> c \<Longrightarrow> (\<And>P. valid P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> p) \<Longrightarrow> p"
  by (rule entails.cases, auto dest: proves_valid proves_contains)

(* a rule to rewrite a single-proof inference rule to build on two different proofs *)
(* XXX not a very useful rule, maybe drop *)
lemma entails_contains2:
  assumes h: "\<And>P. P \<C>\<lbrakk>\<Gamma>1 \<turnstile> c1\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma>2 \<turnstile> c2\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma>3 \<turnstile> c3\<rbrakk>" and
          p1: "P1 \<C>\<lbrakk>\<Gamma>1 \<turnstile> c1\<rbrakk>" and p2: "P2 \<C>\<lbrakk>\<Gamma>2 \<turnstile> c2\<rbrakk>"
  shows "P1 @ P2 \<D>\<lbrakk>\<Gamma>3 \<turnstile> c3\<rbrakk>"
proof -
  from p1 have p1': "P1 @ P2 \<C>\<lbrakk>\<Gamma>1 \<turnstile> c1\<rbrakk>" by (simp)
  from p2 have p2': "P1 @ P2 \<C>\<lbrakk>\<Gamma>2 \<turnstile> c2\<rbrakk>" by (simp)
  from p1' and p2' show "P1 @ P2 \<D>\<lbrakk>\<Gamma>3 \<turnstile> c3\<rbrakk>" by (rule h)
qed

(* true but not a very useful elimination rule unfortunatly... 
lemma entails_containsE2:
  assumes hc1: "H1 \<turnstile> c1" and hc2: "H2 \<turnstile> c2" and 
          h: "\<And>P. valid P \<Longrightarrow> P \<C>\<lbrakk>H1 \<turnstile> c1\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>H2 \<turnstile> c2\<rbrakk> \<Longrightarrow> p"
  shows "p"
proof -
  from hc1 and hc2 show "p"
  proof (elim entails_containsE)
    fix P1 P2
    assume v1: "valid P1" and P1: "P1 \<C>\<lbrakk>H1 \<turnstile> c1\<rbrakk>" and v2: "valid P2" and P2: "P2 \<C>\<lbrakk>H2 \<turnstile> c2\<rbrakk>"
    from v1 and v2 have v12: "valid (P1@P2)" by (rule valid_appendI)
    from P1 have P1': "P1@P2 \<C>\<lbrakk>H1 \<turnstile> c1\<rbrakk>" by (rule contains_append1)
    from P2 have P2': "P1@P2 \<C>\<lbrakk>H2 \<turnstile> c2\<rbrakk>" by (rule contains_append2)
    from v12 and P1' and P2' show "p" by (rule h)
  qed
qed
*)

(*
lemma entails_containsE2:
  assumes p1: "P1 \<C>\<lbrakk>H1 \<turnstile> c1\<rbrakk>" and v1: "valid P1" and h: "\<And>P2. P2 \<C>\<lbrakk>H2 \<turnstile> c2\<rbrakk> \<Longrightarrow> \<Gamma>3 \<turnstile> c3"
  shows "\<Gamma>3 \<turnstile> c3"
proof -
qed
*)

lemma entails_iff_ex_prvin: "\<Gamma> \<turnstile> c \<longleftrightarrow> (\<exists>l. \<box>l\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>)"
  using entails.simps prf_derives.prvin_def by force


end


(* consistent substitution of a term for a single variable as a derivation rule *)
locale prf_derives_sub1 = well_formed_term + prf_derives +
  assumes pr_sub1: "P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>[i\<Zpinj>(s::trm)]H \<turnstile> [i\<Zpinj>s]c\<rbrakk>"
begin

sublocale entails_sub1 entails
proof (unfold_locales)
  fix \<Gamma> c i s
  show "\<Gamma> \<turnstile> c \<Longrightarrow> [i\<Zpinj>(s::trm)]\<Gamma> \<turnstile> [i\<Zpinj>s]c"
  proof (elim entails_containsE)
    fix P
    assume v: "valid P" and C: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
    from C have D: "P \<D>\<lbrakk>[i\<Zpinj>s]\<Gamma> \<turnstile> [i\<Zpinj>s]c\<rbrakk>" by (simp add: pr_sub1)
    from v and D show "[i\<Zpinj>s]\<Gamma> \<turnstile> [i\<Zpinj>s]c" by (rule entails_derivesI)
  qed
qed

end

locale prf_derives_wfsub1 = well_formed_term + prf_derives +
  assumes pr_sub1: "P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> wft s \<Longrightarrow> P \<D>\<lbrakk>[i\<Zpinj>s]H \<turnstile> [i\<Zpinj>s]c\<rbrakk>"
begin

sublocale entails_wfsub1 wft entails
proof (unfold_locales)
  fix \<Gamma> c i s
  assume w: "wft s"
  show "\<Gamma> \<turnstile> c \<Longrightarrow> [i\<Zpinj>(s::trm)]\<Gamma> \<turnstile> [i\<Zpinj>s]c"
  proof (elim entails_containsE)
    fix P
    assume v: "valid P" and C: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
    from C have D: "P \<D>\<lbrakk>[i\<Zpinj>s]\<Gamma> \<turnstile> [i\<Zpinj>s]c\<rbrakk>" by (simp add: pr_sub1 w)
    from v and D show "[i\<Zpinj>s]\<Gamma> \<turnstile> [i\<Zpinj>s]c" by (rule entails_derivesI)
  qed
qed

end


(* consistent substitution of terms for arbitrarily-many variables as a derivation rule *)
locale prf_derives_subm = prf_derives +
  assumes pr_subs: "P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>M\<downharpoonright>H \<turnstile> M\<downharpoonright>c\<rbrakk>"
begin

sublocale entails_subm entails
proof (unfold_locales)
  fix \<Gamma> c M
  show "\<Gamma> \<turnstile> c \<Longrightarrow> M \<downharpoonright> \<Gamma> \<turnstile> M \<downharpoonright> c"
  proof (elim entails_containsE)
    fix P
    assume v: "valid P" and C: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
    from C have D: "P \<D>\<lbrakk>M\<downharpoonright>\<Gamma> \<turnstile> M\<downharpoonright>c\<rbrakk>" by (rule pr_subs)
    from v and D show "M \<downharpoonright> \<Gamma> \<turnstile> M \<downharpoonright> c" by (rule entails_derivesI)
  qed
qed

end


(* Proof derivations that are monotonic over the set of judgments proven:
   that is, derives cares only that the proof contains particular judgments it needs. *)
locale prf_derives_mono = prf_derives +
  assumes derives_mono: "set P \<subseteq> set P' \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P' \<D>\<lbrakk>H \<turnstile> c\<rbrakk>"
begin

(* With derivation monotonicity, we can freely append proofs to get still-valid proofs *)
lemma valid_appendI: "valid P1 \<Longrightarrow> valid P2 \<Longrightarrow> valid (P1 @ P2)"
proof (induction P1, auto)
  fix H c P1
  have "set P1 \<subseteq> set (P1 @ P2)" by (simp)
  then show "P1 \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> P1 @ P2 \<D>\<lbrakk>H \<turnstile> c\<rbrakk>" by (rule derives_mono)
qed

(* eliminate two entailments into a common proof *)
lemma entails_contains2E:
  assumes c1: "\<Gamma> \<turnstile> c1" and c2: "\<Gamma> \<turnstile> c2"
    and   h: "\<And>P. valid P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<Longrightarrow> p"
  shows "p"
proof -
  from c1 and c2 show "p"
  proof (elim entails_containsE)
    fix P1 P2
    assume v1: "valid P1" and c1: "P1 \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk>" and v2: "valid P2" and c2: "P2 \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>"
    from v1 and v2 have v': "valid (P1 @ P2)" by (rule valid_appendI)
    from c1 have c1': "P1 @ P2 \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk>" by (rule contains_append1)
    from c2 have c2': "P1 @ P2 \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" by (rule contains_append2)
    from v' and c1' and c2' show "p" by (rule h)
  qed
qed

end


(* proof derivation rules that yield only well-formed formulas *)
locale prf_derives_wff = well_formed_formula + prf_derives +
  assumes derives_wff: "valid P \<Longrightarrow> (\<And>\<Gamma> c. P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> wff c) \<Longrightarrow> P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> wff c"
begin

lemma valid_wff: "valid P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> wff c"
proof (induction P arbitrary: H c, simp)
  fix a P H c
  show "(\<And>H c. valid P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> wff c) \<Longrightarrow> valid (a # P) \<Longrightarrow> a # P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> wff c"
    by (metis contains_consE derives_wff prf_derives.valid_consE valid.simps(2))
qed

lemma proves_wff: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> wff c"
  using proves_contains proves_valid valid_wff by blast

sublocale entails_wff wff entails
proof (unfold_locales)
  fix \<Gamma> c
  show "\<Gamma> \<turnstile> c \<Longrightarrow> wff c"
    using entails.simps proves_wff by blast
qed

end


lemma n2pr_prf_contains [intro!]: "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>H x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>P x y \<C>\<lbrakk>H x y \<turnstile> c x y\<rbrakk>\<rbrace>)"
  using n2pr_inset n2pr_Pair by auto

(* Proof derivation predicates that are primitive recursive *)
locale prf_derives_primrec = prf_derives +
  assumes n2pr_derivesI [intro!]:
            "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>H x y\<rbrace>) \<Longrightarrow>n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>)
             \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>P x y \<D>\<lbrakk>H x y \<turnstile> c x y\<rbrakk>\<rbrace>)"
begin

(* XXX old formulation using Recursion_Typed.thy, but basically obsolete
locale prf_derives_primrec = prf_derives +
  assumes derives_primrec: "pr3 derives"

lemma n2pr_derivesI [intro!]:
  assumes P: "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>)" and H: "n2pr (\<lambda>x y. \<lbrace>H x y\<rbrace>)" and c: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>)"
  shows "n2pr (\<lambda>x y. \<lbrace>P x y \<D>\<lbrakk>H x y \<turnstile> c x y\<rbrakk>\<rbrace>)"
proof -
  from derives_primrec show "n2pr (\<lambda>x y. \<lbrace>P x y \<D>\<lbrakk>H x y \<turnstile> c x y\<rbrakk>\<rbrace>)"
  proof (elim pr3E)
    fix nf
    assume "n2pr nf" and eq: "\<And>P H c. nf \<langle>\<lbrace>P\<rbrace>,\<lbrace>H\<rbrace>\<rangle> \<lbrace>c\<rbrace> = \<lbrace>P \<D>\<lbrakk>H \<turnstile> c\<rbrakk>\<rbrace>"
    then have "n2pr (\<lambda>x y. nf \<langle>\<lbrace>P x y\<rbrace>,\<lbrace>H x y\<rbrace>\<rangle> \<lbrace>c x y\<rbrace>)"
      by (metis (no_types) H P c n2pr_comp_subI n2pr_cpair)
    then show "n2pr (\<lambda>x y. \<lbrace>P x y \<D>\<lbrakk>H x y \<turnstile> c x y\<rbrakk>\<rbrace>)" by (simp add: eq)
  qed
qed
*)

lemma n2pr_validI [intro!]: "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>valid (P x y)\<rbrace>)"
proof -
  assume P: "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>)"
  let ?f = "\<lambda>P. list_all (\<lambda>l. tl l \<D>\<lbrakk>fst (hd l) \<turnstile> snd (hd l)\<rbrakk>) (map (\<lambda>i. drop i P) [0..<length P])"
  have correct: "\<And>P. ?f P = valid P"
  proof -
    fix P
    show "?f P = valid P"
    proof (induction P, simp)
      fix a P
      let ?step_valid = "\<lambda>l. tl l \<D>\<lbrakk>fst (hd l) \<turnstile> snd (hd l)\<rbrakk>"
      assume ih: "?f P = valid P"
      have map_eq: "map (\<lambda>i. drop i (a#P)) [1..<length (a#P)] = map (\<lambda>i. drop i (P)) [0..<length (P)]"
        by (smt (verit, best) One_nat_def diff_Suc_Suc drop_Suc_Cons length_Cons length_upt map_Suc_upt map_equality_iff nth_map)
      have "list_all ?step_valid (map (\<lambda>i. drop i (a#P)) [0..<length (a#P)]) =
        list_all ?step_valid ((a#P) # (map (\<lambda>i. drop i (a#P)) [1..<length (a#P)]))"
        by (metis (no_types, lifting) Nat.add_0_right One_nat_def add_Suc_shift drop0 list.sel(3) list.size(4) map_tl map_upt_Suc tl_upt)
      also have "... = (?step_valid (a#P) \<and> valid P)" using map_eq ih by simp
      finally show "list_all ?step_valid (map (\<lambda>i. drop i (a#P)) [0..<length (a#P)]) = valid (a#P)"
        by (metis (no_types, lifting) list.sel(1,3) prf_derives.valid.simps(2) prod.collapse)
    qed
  qed
  have "n2pr (\<lambda>x y. \<lbrace>?f (P x y)\<rbrace>)"
  proof -
    have l: "n2pr (\<lambda>x y. \<lbrace>[0..<length (P x y)]\<rbrace>)" by (simp add: n2pr_upt P n2pr_length)
    have "\<forall>P i. drop_enc \<lbrace>P\<rbrace> \<lbrace>i\<rbrace> = \<lbrace>drop i P\<rbrace>" by (simp add: drop_enc_correct)
    then have map: "n2pr (\<lambda>x y. \<lbrace>map (\<lambda>i. drop i (P x y)) [0..<length (P x y)]\<rbrace>)"
      using n2pr_map_capture[of drop_enc "\<lambda>P i. drop i P" P "\<lambda>x y. [0..<length (P x y)]"] l P n2pr_drop_enc by blast
    let ?nf = "\<lambda>x y. \<lbrace>(\<lambda>l. tl l \<D>\<lbrakk>fst (hd l) \<turnstile> snd (hd l)\<rbrakk>) (decode_undef x :: prf_proof)\<rbrace>"
    have nf: "n2pr ?nf"
    proof (intro n2pr_derivesI)
      show "n2pr (\<lambda>x y. \<lbrace>tl (decode_undef x :: prf_proof)\<rbrace>)" by auto
      show "n2pr (\<lambda>x y. \<lbrace>fst (hd (decode_undef x :: prf_proof))\<rbrace>)" using n2pr_hd n2pr_swap by fastforce
      show "n2pr (\<lambda>x y. \<lbrace>snd (hd (decode_undef x :: prf_proof))\<rbrace>)" using n2pr_hd n2pr_swap by fastforce
    qed
    have "\<forall>a. \<lbrace>(tl (decode_undef \<lbrace>a\<rbrace>)) \<D>\<lbrakk>fst (hd ((decode_undef \<lbrace>a\<rbrace>)::prf_proof)) \<turnstile> snd (hd ((decode_undef \<lbrace>a\<rbrace>)::prf_proof))\<rbrakk>\<rbrace>
      = \<lbrace>(tl a) \<D>\<lbrakk>fst (hd a) \<turnstile> snd (hd a)\<rbrakk>\<rbrace>"
    proof
      fix a :: prf_proof
      have "decode_undef \<lbrace>a\<rbrace> = a" using decode_undef_encode by blast
      then show "\<lbrace>tl (decode_undef \<lbrace>a\<rbrace>) \<D>\<lbrakk>fst (hd ((decode_undef \<lbrace>a\<rbrace>)::prf_proof)) \<turnstile> snd (hd ((decode_undef \<lbrace>a\<rbrace>)::prf_proof))\<rbrakk>\<rbrace> = \<lbrace>tl a \<D>\<lbrakk>fst (hd a) \<turnstile> snd (hd a)\<rbrakk>\<rbrace>"
        by argo
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>list_all (\<lambda>l. tl l \<D>\<lbrakk>fst (hd l) \<turnstile> snd (hd l)\<rbrakk>) (map (\<lambda>i. drop i (P x y)) [0..<length (P x y)])\<rbrace>)"
      using n2pr_list_all[of ?nf "\<lambda>l. tl l \<D>\<lbrakk>fst (hd l) \<turnstile> snd (hd l)\<rbrakk>"] map nf by presburger
  qed
  then show ?thesis using correct by simp
qed

lemma n2pr_provesI [intro!]: "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>H x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) \<Longrightarrow>
  n2pr (\<lambda>x y. \<lbrace>(P x y) \<P>\<lbrakk>H x y \<turnstile> c x y\<rbrakk>\<rbrace>)"
proof -
  assume P: "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>)" and H: "n2pr (\<lambda>x y. \<lbrace>H x y\<rbrace>)" and c: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>)"
  let ?f = "\<lambda>P H c. (\<lbrace>P\<rbrace> \<noteq> 0) \<and> (\<lbrace>hd P\<rbrace> = \<lbrace>(H,c)\<rbrace>) \<and> valid P"
  have correct: "\<And>P H c. ?f P H c = proves P H c"
  proof -
    fix P H c
    show "?f P H c = proves P H c"
    proof (cases "P \<noteq> []")
      case True
      assume nonemp: "P \<noteq> []"
      then show ?thesis
      proof (cases "hd P = (H,c)")
        case True
        then have "P = (H,c)#tl P" using nonemp list.collapse by force
        then show ?thesis
          by (metis True encode_list_eq0 nonemp prf_derives.proves.intros prf_derives.proves_validE)
      next
        case False
        then have "\<not>proves P H c" using proves.simps by force
        then show ?thesis using False by auto
      qed
    next
      case False
      then have "\<not>proves P H c" using proves.simps by force
      then show ?thesis using False by auto
    qed
  qed

  have h1: "n2pr (\<lambda>x y. \<lbrace>\<lbrace>P x y\<rbrace> \<noteq> 0\<rbrace>)"
    using P n2pr_eqI n2pr_not n2pr_const by presburger
  have h2: "n2pr (\<lambda>x y. \<lbrace>\<lbrace>hd (P x y)\<rbrace> = \<lbrace>((H x y), (c x y))\<rbrace>\<rbrace>)"
    using n2pr_Pair n2pr_eqI P H c n2pr_hd by auto
  then have "n2pr (\<lambda>x y. \<lbrace>(\<lbrace>hd (P x y)\<rbrace> = \<lbrace>(H x y,c x y)\<rbrace>) \<and> valid (P x y)\<rbrace>)"
    using n2pr_and n2pr_validI P by fastforce
  then have "n2pr (\<lambda>x y. \<lbrace>?f (P x y) (H x y) (c x y)\<rbrace>)"
    using h1 n2pr_and by fastforce
  then show ?thesis using correct by simp
qed


subsection "Provability with a proof of length k"

lemma prvinI: "P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> length P = l \<Longrightarrow> \<box>l\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  using prvin_def by auto
lemma prvinE: "\<box>l\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> (\<And>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> length P = l \<Longrightarrow> p) \<Longrightarrow> p"
  using prvin_def by auto


end (* locale *)


(*
(* Explicit axioms and inference rules in Hilbert-style proof systems *)
locale trm_inference = trm_judgment +
  fixes axioms :: "trm set"
    and infrules :: "(trm_jdgmt list \<times> trm_jdgmt) set"
begin

(* test whether judgment j is a valid next derivation in a proof pr *)
inductive derives :: "trm_prf \<Rightarrow> trm_jdgmt \<Rightarrow> bool" where
    "derives P ({},c)" if "c \<in> axioms"
  | "derives P j" if "(iprems,iconcl) \<in> infrules" and
                            "\<forall>prem \<in> set iprems. judgment_subs S prem \<in> set P" and
                            "j = judgment_subs S iconcl"

interpretation trm_proof derives .

end
*)


(* alternative: proof trees *)

definition hyp_not_free :: "var \<Rightarrow> trm fset \<Rightarrow> bool" where
  "hyp_not_free v H \<equiv> \<forall>t |\<in>| H. \<not>trm_free v t"


(* a proof system in which unconditionally true hypotheses may be discharged *)
locale prf_derives_dishyp = prf_derives +
  assumes derives_dishyp: "Pc \<P>\<lbrakk>h \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> Ph \<P>\<lbrakk>\<emptyset> \<turnstile> h\<rbrakk> \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
begin
sublocale entails_dishyp entails
proof (unfold_locales)
  fix h \<Gamma> c
  show "h \<triangleright> \<Gamma> \<turnstile> c \<Longrightarrow> \<emptyset> \<turnstile> h \<Longrightarrow> \<Gamma> \<turnstile> c"
    by (meson derives_dishyp entails.cases entails_provesI)
qed
end

end
