theory Domain
  imports Main
begin


subsection "Locale-based definition of domains"


(* An ordered set in general is a pair (B,R) where B is a set and R is a relation on B. *)
type_synonym 'a oset = "'a set \<times> 'a rel"

locale oset =
  fixes set_rel :: "'a oset"
  assumes rel_subset: "snd set_rel \<subseteq> fst set_rel \<times> fst set_rel"
begin

definition B :: "'a set" where
  "B \<equiv> fst set_rel"

definition R :: "'a rel" where
  "R \<equiv> snd set_rel"

(* we'll use the customary symbol '\<sqsubseteq>' to represent the predicate-relation version of R *)
definition less_eq :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix "\<sqsubseteq>" 50)  where 
  "x \<sqsubseteq> y \<equiv> (x,y) \<in> R"

(* b is an upper bound of set S if every element of S approximates b *)
definition upper_bound :: "'a set \<Rightarrow> 'a \<Rightarrow> bool" where
  "upper_bound S b \<equiv> \<forall>s \<in> S. s \<sqsubseteq> b"

(* b is a lower bound of S if b approximates every element of S *)
definition lower_bound :: "'a set \<Rightarrow> 'a \<Rightarrow> bool" where
  "lower_bound S b \<equiv> \<forall>s \<in> S. b \<sqsubseteq> s"

(* set S is consistent if it has an upper bound in B *)
definition consistent :: "'a set \<Rightarrow> bool" where
  "consistent S \<equiv> \<exists>b. upper_bound S b"

(* b is a least upper bound if it is an upper bound that approximates all upper bounds in B *)
definition least_upper_bound :: "'a set \<Rightarrow> 'a \<Rightarrow> bool" where
  "least_upper_bound S b \<equiv> upper_bound S b \<and> (\<forall>u \<in> B. upper_bound S u \<longrightarrow> b \<sqsubseteq> u)"

(* the least-upper-bound or supremum operator \<Squnion> yields the least upper bound of S if it exists *)
definition lub :: "'a set \<Rightarrow> 'a" ("\<Squnion>_" [90] 90) where
  "lub S \<equiv> THE b. least_upper_bound S b"

(* S is a directed set if every finite subset of S is consistent *)
definition directed :: "'a set \<Rightarrow> bool" where
  "directed S \<equiv> \<forall>A \<subseteq> S. finite A \<longrightarrow> consistent A"

(* b is a least element of B if it approximates every element in B *)
definition least :: "'a \<Rightarrow> bool" where
  "least b \<equiv> \<forall>u \<in> B. b \<sqsubseteq> u"

(* the symbol '\<bottom>' denotes the least element of (B,\<sqsubseteq>), assuming it exists and is unique *)
definition bot :: "'a" ("\<bottom>") where
  "bot \<equiv> THE b. least b"

(* S is a lower set if S is downward-closed within B *)
definition lower :: "'a set \<Rightarrow> bool" where
  "lower S \<equiv> \<forall>s \<in> S. \<forall>b \<in> B. b \<sqsubseteq> s \<longrightarrow> b \<in> S"

(* I is an ideal if it is a directed lower set *)
definition ideal :: "'a set \<Rightarrow> bool" where
  "ideal I \<equiv> directed I \<and> lower I"

(* the principal ideal of an element b is the set of all elements that approximate b *)
definition principal_ideal :: "'a \<Rightarrow> 'a set" where
  "principal_ideal b \<equiv> {a \<in> B. a \<sqsubseteq> b}"


(* c is a compact (aka finite) element if every ideal whose lub c approximates already contains c *)
(* the compact (aka finite) elements of a partially ordered set *)
(* XXX I think this could equivalently use "c = \<Squnion>I" instead of "c \<sqsubseteq> \<Squnion>I" in the definition;
   not sure which choice is more intuitive or convenient. *)
definition compact :: "'a \<Rightarrow> bool" where
  "compact c \<equiv> \<forall>I \<subseteq> B. ideal I \<longrightarrow> c \<sqsubseteq> \<Squnion>I \<longrightarrow> c \<in> I"

(* total elements have no strictly greater element *)
definition total :: "'a \<Rightarrow> bool" where
  "total b \<equiv> \<forall>c \<in> B. b \<sqsubseteq> c \<longrightarrow> b = c"

(* partial elements have some strictly greater element *)
definition partial :: "'a \<Rightarrow> bool" where
  "partial b \<equiv> \<exists>c \<in> B. b \<sqsubseteq> c \<and> b \<noteq> c"

lemma directedI [intro]: "(\<forall>A \<subseteq> S. finite A \<longrightarrow> consistent A) \<Longrightarrow> directed S"
  unfolding directed_def by simp
lemma lowerI [intro]: "(\<forall>s \<in> S. \<forall>b \<in> B. b \<sqsubseteq> s \<longrightarrow> b \<in> S) \<Longrightarrow> lower S" unfolding lower_def by simp

lemma rel_in_set: "a \<sqsubseteq> b \<Longrightarrow> a \<in> B \<and> b \<in> B"
  using B_def R_def less_eq_def rel_subset by auto

lemma least_in_set: "\<lbrakk>B \<noteq> {}; least b\<rbrakk> \<Longrightarrow> b \<in> B"
proof -
  assume "B \<noteq> {}" and Hb: "least b"
  then obtain a where "a \<in> B" by auto
  from this and Hb have "b \<sqsubseteq> a" using least_def by simp
  then show "b \<in> B" using rel_in_set by simp
qed

lemma upper_bound_in_set: "\<lbrakk>A \<noteq> {}; upper_bound A b\<rbrakk> \<Longrightarrow> b \<in> B"
proof -
  assume "A \<noteq> {}" and Hb: "upper_bound A b"
  then obtain a where "a \<in> A" by auto
  from this and Hb have "a \<sqsubseteq> b" using upper_bound_def by simp
  then show "b \<in> B" using rel_in_set by simp
qed

lemma consistent_imp_dir: "consistent A \<Longrightarrow> directed A"
  by (meson consistent_def directed_def subsetD upper_bound_def)

lemma lub_if_in_set: "\<lbrakk>upper_bound A b; b \<in> A\<rbrakk> \<Longrightarrow> least_upper_bound A b"
  using least_upper_bound_def upper_bound_def by blast

lemma consistent_in_set: "consistent S \<Longrightarrow> S \<subseteq> B" using consistent_def rel_in_set upper_bound_def by auto
lemma directed_in_set: "directed S \<Longrightarrow> S \<subseteq> B"
proof
  fix x S
  assume "directed S" and "x \<in> S"
  then have "{x} \<subseteq> S" by simp
  have "finite {x}" using finite_def by auto
  then have "consistent {x}" using \<open>directed S\<close> \<open>{x} \<subseteq> S\<close> directed_def by auto
  then have "{x} \<subseteq> B" using consistent_in_set by auto
  then show "x \<in> B" by simp
qed
(* lemma "lower S \<Longrightarrow> S \<subseteq> B" TODO: is this true? *)
lemma ideal_in_set: "B \<noteq> {} \<Longrightarrow> ideal I \<Longrightarrow> I \<subseteq> B" by (simp add: directed_in_set ideal_def)

end


(* A partially-ordered set or poset is a reflexive, transitive, and antisymmetric ordered set. *)
locale poset = oset +
  assumes refl: "refl_on B R"
    and   trans: "trans_on B R"
    and   antisym: "antisym_on B R"
begin

(* prove interesting properties that depend on partial ordering *)

lemma antisymEqI [intro]: "\<lbrakk>a \<sqsubseteq> b; b \<sqsubseteq> a\<rbrakk> \<Longrightarrow> a = b"
  by (meson antisym_onD less_eq_def local.antisym local.refl refl_onD1)

lemma principal_ideal_ideal: "ideal (principal_ideal b)"
proof -
  have "consistent (principal_ideal b)" using consistent_def principal_ideal_def upper_bound_def by auto
  then have dir: "directed (principal_ideal b)" using consistent_imp_dir by simp
  have "lower (principal_ideal b)"
    by (smt (verit, del_insts) less_eq_def local.trans lower_def mem_Collect_eq principal_ideal_def rel_in_set trans_on_def)
  then show "ideal (principal_ideal b)" using dir ideal_def by simp
qed

lemma x_in_principal_ideal: "\<forall>x \<in> B. x \<in> principal_ideal x"
  using less_eq_def local.refl principal_ideal_def refl_onD by fastforce

lemma lub_unique: "\<lbrakk>A \<noteq> {}; least_upper_bound A b; least_upper_bound A b'\<rbrakk> \<Longrightarrow> b = b'"
  by (simp add: antisymEqI least_upper_bound_def upper_bound_in_set)
lemma least_unique: "\<lbrakk>B \<noteq> {}; least b; least b'\<rbrakk> \<Longrightarrow> b = b'" using least_def least_in_set by blast
lemma lub_makes_sense: "B \<noteq> {} \<Longrightarrow> least_upper_bound S b \<Longrightarrow> lub S = b"
  by (metis (no_types, opaque_lifting) empty_iff least_def lub_def lub_unique oset.least_upper_bound_def oset_axioms poset.least_unique poset_axioms the_equality upper_bound_def)

end

(* just to see what's going on in terms of what the locale is producing... *)
print_locale! poset
thm poset_def


(* oh yeah\<And>! yuo can just "reach into " locales, just by providing the parameters! 

(* it seems we need to define equivalents to some of the above intra-locale definitions
   with explicit (B,R) parameters for use outside/between poset locale contexts...
   we can use local interpretation within the relevant proofs to prove correspondences.
   (or am I missing some Isabelle feature that would make this less necessary or tedious?) *)

definition bot_of :: "'a set \<Rightarrow> 'a rel \<Rightarrow> 'a" where
  "bot_of B R \<equiv> poset.bot B R"

definition lub_of :: "'a set \<Rightarrow> 'a rel \<Rightarrow> 'a set \<Rightarrow> 'a" where
  "lub_of B R S \<equiv> THE b. least_upper_bound S b ..."
*)


(* isomorphic partial orders:
   particularly important for "transporting" posets across HOL types or encodings *)
definition isomorphic_posets :: "'a oset \<Rightarrow> 'b oset \<Rightarrow> bool" where
  "isomorphic_posets A B \<equiv> \<exists>f. bij_betw f (fst A) (fst B) \<and> 
                            (\<forall>x y. (x,y) \<in> snd A \<longleftrightarrow> (f x,f y) \<in> snd B)"

(* prove that we can "traverse back and forth" without losing anything *)


(* (B,\<sqsubseteq>) is a bounded-complete partial order if every consistent subset of B has a lub *)
locale bounded_complete_poset = poset +
  assumes bounded_complete: "\<forall>A \<subseteq> B. consistent A \<longrightarrow> (\<exists>b \<in> B. least_upper_bound A b)"


(* (B,\<sqsubseteq>) is directed-complete if every directed subset has a least upper bound *)
locale directed_complete_poset = poset +
  assumes directed_complete: "\<forall>A \<subseteq> B. directed A \<longrightarrow> (\<exists>b \<in> B. least_upper_bound A b)"

print_locale! directed_complete_poset
thm directed_complete_poset_def


(* (B,\<sqsubseteq>) is algebraic if every element is the lub of all the compact elements approximating it *)
locale algebraic_poset = poset +
  assumes algebraic: "\<forall>b \<in> B. least_upper_bound {c \<in> B. compact c \<and> c \<sqsubseteq> b} b"

thm algebraic_poset_def
thm algebraic_poset_axioms_def

(* we finally have the machinery to define a locale representing a Scott domain *)
locale scott_domain = directed_complete_poset + bounded_complete_poset + algebraic_poset
begin

(* This is actually true in DCPOs and BCPOs alone--better to move this to one of those? *)
lemma least_ex: "\<exists>!b \<in> B. least b"
proof -
  have con: "consistent {}" by (simp add: consistent_def upper_bound_def)
  then obtain b where "least_upper_bound {} b" using bounded_complete by auto
  then have b_least: "least b" by (simp add: least_def least_upper_bound_def upper_bound_def)
  then have "b \<in> B" using con bounded_complete least_in_set by auto 
  then show ?thesis using b_least least_def by auto
qed

lemma lub_ex: "\<lbrakk>A \<subseteq> B; directed A; consistent A\<rbrakk> \<Longrightarrow> \<exists>!b \<in> B. least_upper_bound A b"
proof -
  assume sub: "A \<subseteq> B" and dir: "directed A" and con: "consistent A"
  then obtain b where lub: "least_upper_bound A b" using bounded_complete by blast
  then have "b \<in> B"
    by (meson least_ex least_upper_bound_def rel_in_set upper_bound_def)
  then show ?thesis using lub least_upper_bound_def by auto
qed


end



(* S is countable if there is a function from natural numbers whose image is S *)
(* XXX not necessarily the best definition of countable, and doesn't need the order;
   maybe HOL has a better built-in equivalent to this that I just haven't found yet? *)
definition countable :: "'a set \<Rightarrow> bool" where
  "countable S \<equiv> \<exists>f::(nat \<Rightarrow> 'a). range f = S"


subsection "Constructing a domain from a finitary basis"

(* a poset is a finitary basis if its basis set B is countable,
   and every finite consistent subset of B has a least upper bound. *)
locale finitary_basis = poset +
  assumes countable: "\<exists>f::(nat \<Rightarrow> 'a). range f = B"
    and complete: "\<forall>A \<subseteq> B. finite A \<longrightarrow> consistent A \<longrightarrow> (\<exists>b. least_upper_bound A b)"
begin

(* constructing a domain from a finitary basis *)
definition domain_B :: "'a set set" where
  "domain_B \<equiv> {I. ideal I}"
definition domain_R :: "'a set rel" where
  "domain_R \<equiv> {(x,y) \<in> (domain_B \<times> domain_B). x \<subseteq> y}"

lemma nonempty: "domain_B \<noteq> {}" using domain_B_def principal_ideal_ideal by auto

lemma set_rel: "snd (domain_B, domain_R) \<subseteq> fst (domain_B, domain_R) \<times> fst (domain_B, domain_R)"
  using domain_B_def domain_R_def by auto
lemma extract_B: "x \<in> oset.B (domain_B, domain_R) \<longleftrightarrow> x \<in> domain_B"
  by (metis fst_conv oset.B_def oset_def set_rel)
lemma extract_R: "x \<in> oset.R (domain_B, domain_R) \<longleftrightarrow> x \<in> domain_R"
  by (metis snd_conv oset.R_def oset_def set_rel)

(* A constructed domain is a poset *)
interpretation constructed_domain: poset "(domain_B, domain_R)"
proof
  show "snd (domain_B, domain_R) \<subseteq> fst (domain_B, domain_R) \<times> fst (domain_B, domain_R)"
    using set_rel .
  show "refl_on (oset.B (domain_B, domain_R)) (oset.R (domain_B, domain_R))"
  proof
    show "oset.R (domain_B, domain_R) \<subseteq> oset.B (domain_B, domain_R) \<times> oset.B (domain_B, domain_R)"
      using set_rel oset.R_def oset.B_def oset.intro by blast
    show "\<And>x. x \<in> oset.B (domain_B, domain_R) \<Longrightarrow> (x, x) \<in> oset.R (domain_B, domain_R)"
    proof -
      fix x
      assume "x \<in> oset.B (domain_B, domain_R)"
      then have id: "ideal x" using domain_B_def extract_B by blast
      have "x \<subseteq> x" by auto
      from this and id show "(x, x) \<in> oset.R (domain_B, domain_R)"
        using \<open>x \<in> oset.B (domain_B, domain_R)\<close> domain_R_def extract_B extract_R by auto
    qed
  qed
  show "trans_on (oset.B (domain_B, domain_R)) (oset.R (domain_B, domain_R))"
  proof (intro trans_onI)
    fix x y z
    assume x_le_y: "(x, y) \<in> oset.R (domain_B, domain_R)" and
           y_le_z: "(y, z) \<in> oset.R (domain_B, domain_R)"
    then have xRy: "(x, y) \<in> domain_R" using extract_R by blast
    then have x_sub_y: "x \<subseteq> y" by (simp add: domain_R_def)
    from y_le_z have yRz: "(y, z) \<in> domain_R" using extract_R by blast
    then have y_sub_z: "y \<subseteq> z" by (simp add: domain_R_def)
    from x_sub_y and y_sub_z have x_sub_z: "x \<subseteq> z" by auto
    from xRy have idx: "ideal x" by (simp add: domain_R_def domain_B_def)
    from yRz have idz: "ideal z" by (simp add: domain_R_def domain_B_def)
    from x_sub_z idx idz show "(x, z) \<in> oset.R (domain_B, domain_R)"
      using domain_R_def extract_R xRy yRz by auto
  qed
  show "antisym_on (oset.B (domain_B, domain_R)) (oset.R (domain_B, domain_R))"
  proof (intro antisym_onI)
    fix x y
    assume x_le_y: "(x, y) \<in> oset.R (domain_B, domain_R)" and
           y_le_x: "(y, x) \<in> oset.R (domain_B, domain_R)"
    then have x_sub_y: "x \<subseteq> y" using domain_R_def extract_R by auto
    from y_le_x have "(y, x) \<in> domain_R" using extract_R by auto
    then have y_sub_x: "y \<subseteq> x" by (simp add: domain_R_def)
    from x_sub_y and y_sub_x show x_eq_y: "x = y" by auto
  qed
qed

lemma union_ideals_ideal: "\<forall>A\<subseteq>oset.B (domain_B, domain_R). oset.directed (domain_B, domain_R) A \<longrightarrow> ideal (\<Union> A)"
proof (intro allI impI)
  fix A
  assume "A \<subseteq> oset.B (domain_B, domain_R)" and dir: "oset.directed (domain_B, domain_R) A"
  then have AsubB: "A \<subseteq> domain_B" using constructed_domain.B_def by auto
  have "lower (\<Union> A)"
  proof (intro lowerI ballI impI)
    fix s b
    assume "s \<in> \<Union> A" and "b \<in> B" and "b \<sqsubseteq> s"
    then obtain X where "X \<in> A" and "s \<in> X" by fastforce
    then have "ideal X" using AsubB domain_B_def by auto
    then have "\<forall>b \<in> B. b \<sqsubseteq> s \<longrightarrow> b \<in> X" using \<open>s \<in> X\<close> ideal_def lower_def by fastforce
    then have "b \<in> X" using \<open>b \<in> B\<close> \<open>b \<sqsubseteq> s\<close> by blast
    then show "b \<in> \<Union> A" using \<open>X \<in> A\<close> by blast
  qed
  have "directed (\<Union> A)"
  proof (intro directedI allI impI)
    fix Aa
    assume "Aa \<subseteq> (\<Union> A)" and "finite Aa"
    then obtain B where "B \<subseteq> A \<and> finite B \<and> Aa \<subseteq> \<Union>B" by (meson finite_subset_Union)
    then show "consistent Aa"
    proof (cases "B = {}")
      case True
      then show ?thesis
        using \<open>B \<subseteq> A \<and> finite B \<and> Aa \<subseteq> \<Union> B\<close> consistent_def upper_bound_def by auto
    next
      case False
      then have "oset.consistent (domain_B, domain_R) B"
        using \<open>B \<subseteq> A \<and> finite B \<and> Aa \<subseteq> \<Union> B\<close> dir oset.directed_def oset_def set_rel by blast
      then obtain b where "oset.upper_bound (domain_B, domain_R) B b"
        by (meson oset.consistent_def oset_def set_rel)
      then have "b \<in> domain_B"
        by (metis False fst_conv oset.B_def oset.upper_bound_in_set oset_def set_rel)
      then have "ideal b" using domain_B_def by auto
      then have "directed b" using ideal_def by auto
      have "Aa \<subseteq> b"
      proof
        fix x
        assume "x \<in> Aa"
        then obtain I where "I \<in> B \<and> x \<in> I" using \<open>B \<subseteq> A \<and> finite B \<and> Aa \<subseteq> \<Union> B\<close> by blast
        then have "oset.less_eq (domain_B, domain_R) I b"
          by (meson \<open>oset.upper_bound (domain_B, domain_R) B b\<close> oset.upper_bound_def oset_def set_rel)
        then have "(I, b) \<in> domain_R"
          by (metis oset.R_def oset.less_eq_def oset_def set_rel snd_conv)
        then have "I \<subseteq> b" using domain_R_def by auto
        then show "x \<in> b" using \<open>I \<in> B \<and> x \<in> I\<close> by blast
      qed
      then show "consistent Aa" using \<open>directed b\<close> \<open>finite Aa\<close> directed_def by blast
    qed
  qed
  then show "ideal (\<Union> A)" by (simp add: \<open>lower (\<Union> A)\<close> ideal_def)
qed

lemma union_ideals_lub: "\<forall>A\<subseteq>oset.B (domain_B, domain_R). oset.directed (domain_B, domain_R) A \<longrightarrow> oset.least_upper_bound (domain_B, domain_R) A (\<Union> A)"
proof (intro allI impI)
  fix A
  assume elB: "A \<subseteq> oset.B (domain_B, domain_R)" and dir: "oset.directed (domain_B, domain_R) A"
  then have "ideal (\<Union> A)" using union_ideals_ideal by blast
  then have "(\<Union> A) \<in> oset.B (domain_B, domain_R)"
    by (metis CollectI domain_B_def fst_conv oset.B_def oset_def set_rel)
  have "\<forall>s \<in> A. oset.less_eq (domain_B, domain_R) s (\<Union> A)"
    by (smt (verit, del_insts) SigmaI Sigma_cong UnionI \<open>A \<subseteq> oset.B (domain_B, domain_R)\<close> \<open>ideal (\<Union> A)\<close> domain_B_def domain_R_def fst_conv mem_Collect_eq oset.B_def oset.R_def oset.intro oset.less_eq_def set_rel snd_conv split_conv subset_eq)
  have "oset.upper_bound (domain_B, domain_R) A (\<Union> A)"
    by (meson \<open>\<forall>s\<in>A. oset.less_eq (domain_B, domain_R) s (\<Union> A)\<close> oset.intro oset.upper_bound_def set_rel)
  have "\<forall>u \<in> domain_B. oset.upper_bound (domain_B, domain_R) A u \<longrightarrow> oset.less_eq (domain_B, domain_R) (\<Union> A) u"
  proof (intro ballI impI)
    fix u
    assume "u \<in> domain_B" and "oset.upper_bound (domain_B, domain_R) A u"
    then have "\<forall>s \<in> A. oset.less_eq (domain_B, domain_R) s u"
      by (meson oset.upper_bound_def oset_def set_rel)
    then have "\<forall>s \<in> A. s \<subseteq> u"
      by (metis (mono_tags, lifting) Sigma_cong domain_R_def mem_Collect_eq oset.R_def oset.intro oset.less_eq_def set_rel snd_conv split_conv)
    then have "(\<Union> A) \<subseteq> u" by blast
    then show "oset.less_eq (domain_B, domain_R) (\<Union> A) u"
      by (smt (verit, best) CollectI Sigma_cong \<open>ideal (\<Union> A)\<close> \<open>u \<in> domain_B\<close> domain_B_def domain_R_def mem_Sigma_iff oset.R_def oset.less_eq_def oset_def prod.simps(2) set_rel split_pairs)
  qed
  then show "oset.least_upper_bound (domain_B, domain_R) A (\<Union> A)"
    by (metis \<open>oset.upper_bound (domain_B, domain_R) A (\<Union> A)\<close> fst_conv oset.B_def oset.intro oset.least_upper_bound_def set_rel)
qed

lemma principal_compact: "\<forall>b \<in> B. oset.compact (domain_B, domain_R) (principal_ideal b)"
proof
  fix b
  assume "b \<in> B"
  have "\<forall>I \<subseteq> domain_B. oset.ideal (domain_B, domain_R) I \<longrightarrow> oset.less_eq (domain_B, domain_R) (principal_ideal b) (oset.lub (domain_B, domain_R) I) \<longrightarrow> (principal_ideal b) \<in> I"
  proof (intro allI impI)
    fix I
    assume "I \<subseteq> domain_B" and "oset.ideal (domain_B, domain_R) I" and le: "oset.less_eq (domain_B, domain_R) (principal_ideal b) (oset.lub (domain_B, domain_R) I)"
    then have "oset.least_upper_bound (domain_B, domain_R) I (\<Union> I)"
      by (meson oset.directed_in_set oset.ideal_def oset.intro set_rel union_ideals_lub)
    then have "oset.lub (domain_B, domain_R) I = \<Union> I"
      by (simp add: constructed_domain.B_def constructed_domain.lub_makes_sense nonempty)
    then have "oset.less_eq (domain_B, domain_R) (principal_ideal b) (\<Union> I)" using le by auto
    then have "(principal_ideal b, \<Union>I) \<in> domain_R"
      by (metis oset.R_def oset.intro oset.less_eq_def set_rel snd_conv)
    then have "principal_ideal b \<subseteq> \<Union>I" by (simp add: domain_R_def)
    have "b \<in> principal_ideal b" by (simp add: \<open>b \<in> B\<close> x_in_principal_ideal)
    then have "b \<in> \<Union> I" using \<open>principal_ideal b \<subseteq> \<Union> I\<close> by auto
    then obtain X where "X \<in> I" and "b \<in> X" by blast
    then have "principal_ideal b \<subseteq> X"
      by (smt (verit, best) \<open>I \<subseteq> domain_B\<close> domain_B_def ideal_def mem_Collect_eq oset.lower_def oset_axioms principal_ideal_def subset_iff)
    then have "(principal_ideal b, X) \<in> domain_R"
      using \<open>I \<subseteq> domain_B\<close> \<open>X \<in> I\<close> domain_B_def domain_R_def principal_ideal_ideal by auto
    then have "oset.less_eq (domain_B, domain_R) (principal_ideal b) X"
      by (metis oset.R_def oset.intro oset.less_eq_def set_rel snd_conv)
    then show "principal_ideal b \<in> I"
      by (meson \<open>X \<in> I\<close> \<open>oset.ideal (domain_B, domain_R) I\<close> oset.ideal_def oset.intro oset.lower_def oset.rel_in_set set_rel)
  qed
  then show "oset.compact (domain_B, domain_R) (principal_ideal b)"
    by (metis fst_conv oset.B_def oset.compact_def oset.intro set_rel)
qed

(* A constructed domain is a domain *)
interpretation constructed_domain: scott_domain "(domain_B, domain_R)"
proof
  show bcpo: "\<forall>A\<subseteq>oset.B (domain_B, domain_R). oset.directed (domain_B, domain_R) A \<longrightarrow> (\<exists>b\<in>oset.B (domain_B, domain_R). oset.least_upper_bound (domain_B, domain_R) A b)"
    by (metis domain_B_def fst_conv mem_Collect_eq oset.B_def oset.intro set_rel union_ideals_ideal union_ideals_lub)
  show dcpo: "\<forall>A\<subseteq>oset.B (domain_B, domain_R). oset.consistent (domain_B, domain_R) A \<longrightarrow> (\<exists>b\<in>oset.B (domain_B, domain_R). oset.least_upper_bound (domain_B, domain_R) A b)"
    by (metis bcpo oset.consistent_imp_dir oset.intro set_rel)
  show "\<forall>b\<in>oset.B (domain_B, domain_R).
       oset.least_upper_bound (domain_B, domain_R) {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b} b"
  proof
    fix b
    assume "b \<in> oset.B (domain_B, domain_R)"
    have dir: "oset.directed (domain_B, domain_R) {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b}"
      by (metis (no_types, lifting) Sigma_cong mem_Collect_eq oset.consistent_def oset.consistent_imp_dir oset.intro oset.upper_bound_def set_rel)
    have ub: "oset.upper_bound (domain_B, domain_R) {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b} b"
      by (metis (no_types, lifting) CollectD Sigma_cong oset.intro oset.upper_bound_def set_rel)
    have sub: "\<Union>{c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b} \<subseteq> b"
    proof
      fix x
      assume "x \<in> \<Union> {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b}"
      then obtain c where "oset.less_eq (domain_B, domain_R) c b" and "x \<in> c" by auto
      then have "c \<subseteq> b" using oset.less_eq_def domain_R_def
        by (metis (mono_tags, lifting) Sigma_cong domain_R_def mem_Collect_eq old.prod.case oset.R_def oset.less_eq_def oset_def set_rel snd_conv)
      then show "x \<in> b" using \<open>x \<in> c\<close> by auto
    qed
    have sup: "\<Union>{c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b} \<supseteq> b"
    proof
      fix x
      assume "x \<in> b"
      then have "x \<in> B"
        by (metis \<open>b \<in> oset.B (domain_B, domain_R)\<close> directed_in_set domain_B_def fst_conv ideal_def in_mono mem_Collect_eq oset.B_def oset.intro set_rel)
      have "ideal b"
        by (metis CollectD \<open>b \<in> oset.B (domain_B, domain_R)\<close> domain_B_def fst_conv oset.B_def oset.intro set_rel)
      then have "principal_ideal x \<subseteq> b" using \<open>x \<in> b\<close> ideal_def lower_def principal_ideal_def by auto
      then have "(principal_ideal x, b) \<in> domain_R"
        by (simp add: \<open>ideal b\<close> domain_B_def domain_R_def principal_ideal_ideal)
      then have le: "oset.less_eq (domain_B, domain_R) (principal_ideal x) b"
        by (metis oset.R_def oset.less_eq_def oset_def set_rel snd_conv)
      have com: "oset.compact (domain_B, domain_R) (principal_ideal x)" using \<open>x \<in> B\<close> principal_compact by simp
      then have "principal_ideal x \<in> {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b}"
        by (metis (no_types, lifting) Sigma_cong le mem_Collect_eq oset.intro oset.rel_in_set set_rel)
      have "x \<in> principal_ideal x" by (simp add: \<open>x \<in> B\<close> x_in_principal_ideal)
      then show "x \<in> \<Union> {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b}"
        using \<open>principal_ideal x \<in> {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b}\<close> by blast
    qed
    have "\<Union>{c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b} = b"
      using sub sup by blast
    then show "oset.least_upper_bound (domain_B, domain_R) {c \<in> oset.B (domain_B, domain_R). oset.compact (domain_B, domain_R) c \<and> oset.less_eq (domain_B, domain_R) c b} b"
      by (metis (no_types, lifting) dir mem_Collect_eq subsetI union_ideals_lub)
  qed
qed


end

print_locale! finitary_basis
thm finitary_basis_def


subsection "Domains using natural numbers as the base HOL type"

(* we'll use these as our common domain "lingua franca" for domain composition *)
type_synonym nat_fbasis = "nat rel"       (* finitary bases on HOL natural number type *)
type_synonym nat_domain = "nat set rel"   (* domains on HOL natural number type *)


subsection "Flat domains"

(* Construct a flat domain relation universe U *)
(* XXX should we explicitly construct a finitary basis first here then a domain from that?
   in this case that seems unnecessary but might still be useful for consistency... *)
inductive_set flat_domain :: "'a set \<Rightarrow> 'a option rel"
  for U :: "'a set"
  where
    "(None,None) \<in> flat_domain U"
  | "(None,Some x) \<in> flat_domain U" if "x \<in> U"
  | "(Some x,Some x) \<in> flat_domain U" if "x \<in> U"

(* prove refl, trans, antisym *)

(*
interpretation flat_domain: domain_notation "flat_domain U :: 'a option rel" 
  for U :: "'a set" 
  .

interpretation flat_domain: scott_domain "flat_domain U :: 'a option rel" 
  for U :: "'a set" 
proof (unfold_locales)
qed
*)

(* encoding flat domains into a generic nat_domain that we can compose arbitrarily...
   define order_preserving_map, basically as in the locales tutorial
   then use this to define isomorphism meaning there exist order-preserving maps both ways...
   then define a "coded flat domain" which requires its underlying HOL type 'a to be encodable;
   then use this to produce a concrete mapping from the flat domain onto a 'nat rel' domain,
   and prove the isomorphism.
 *)


subsection "The flat boolean domain"

definition flat_bool_domain :: "bool option rel" where
  "flat_bool_domain \<equiv> flat_domain UNIV"


subsection "The flat natural-number domain"

definition flat_nat_domain :: "nat option rel" where
  "flat_nat_domain \<equiv> flat_domain UNIV"


subsection "Domain composition by squash product, identifying bottom elements"

(* we assume here a single common HOL background type across all the domains to be squashed:
   this isn't a real limitation for example if that common background type is 'nat'
   and all the "real" types that we want to squash together can be encoded into nat. *)

(* squash a finite list of domains together to yield a squash-product domain *)
inductive_set product_domain :: "'a rel list \<Rightarrow> (nat \<times> 'a) option rel"
  for L :: "'a rel list"
  where
    "(None,None) \<in> product_domain L"
  | "(None,Some (i,x)) \<in> product_domain L" if "i < len L" and "x \<in> Domain (L!i)" (* and x not bot! *)
  | "(Some (i,x),Some (i,y)) \<in> product_domain L" if "i < len L" and "(x,y) \<in> L!i" (* and x.y not bot! *)

(* prove that this yields a domain provided all relations in the list are domains *)



subsection "Approximable mappings and continuous function domains"

(* again assume a common HOL background type underlying the argument and return value domains *)

(* define, based especially on chapter 2 of https://arxiv.org/pdf/1605.05858v4 *)

(* An approximable mapping is monotone and maps (the image of) an ideal in A into an ideal in B.
   We use HOL predicate-relations to represent approximable mappings so they can cross HOL types. *)
(* we could use the fancy locale tooling to do this in a locale assuming two posets;
   is that worth the trouble to do? maybe but not sure... *)
definition approx_map :: "'a oset \<Rightarrow> 'b oset \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> bool) \<Rightarrow> bool" where
  "approx_map A B F \<equiv> 
    F (oset.bot A) (oset.bot B) \<and>
    (\<forall>a b b'. F a b \<longrightarrow> F a b' \<longrightarrow> F a (oset.lub B {b,b'})) \<and>
    (\<forall>a b b'. F a b \<longrightarrow> (b,b') \<in> snd B \<longrightarrow> F a b') \<and>
    (\<forall>a a' b. F a b \<longrightarrow> (a,a') \<in> snd A \<longrightarrow> F a' b)"

(* Map(A,B) is the poset of approximable mappings from A to B, ordered by the subset relationship *)
definition Map :: "'a oset \<Rightarrow> 'b oset \<Rightarrow> ('a \<Rightarrow> 'b \<Rightarrow> bool) oset" where
  "Map A B \<equiv> ({F. approx_map A B F}, 
              {(F,G). approx_map A B F \<and> approx_map A B G \<and> (\<forall>a b. G a b \<longrightarrow> F a b)})"

(* prove that this is a poset *)

(* prove that the image of an approximal mapping under an ideal is an ideal *)

(* continuous functions and their relationship to approximable mappings... *)


(* encode function domains into natural number domains of type 'nat rel' for composition;
   prove isomorphism as for flat domains as discussed above.
   encoding (nat,nat) pairs into nat via Cantor pairings should do the trick. *)



subsection "Domain-based type systems"

(* A domain-based type system is a (codable) HOL type that serves to index target-language types.
   the 'basis_of' map assigns to each valid target-language type a finitary basis for a domain. *)
class type_system =
  fixes basis_of :: "'a \<Rightarrow> nat oset"
  assumes "\<forall>t. finitary_basis (basis_of t)"

(* also, need to produce a composite value domain containing elements for
   all values of all target-language types... *)

(* XXX alternatively, we could keep a bit more HOL typing in the picture,
   by using (nat \<times> nat) pairs as the "elementary" values,
   where the first nat is a coded type tag
   and the second is the nat-coded value of that type. *)
(* Or as a further alternative, keep the first 'nat' as a nat-codable HOL type
   representing the types of a particular target language such as PCF,
   as sketched below... *)


subsection "Type classes for value bases/domains that include certain types..."

(* the HOL type 'a represents type tags specific to a target language. *)

type_synonym 'a typed_basis_element = "'a \<times> nat"
type_synonym 'a typed_domain_element = "('a \<times> nat) set"

class bool_type_domain =
  fixes bool_type :: "'a"                       (* the boolean type tag *)
    and bool_elem :: "bool \<Rightarrow> ('a \<times> nat) set"    (* inject a bool into the value domain *)

class nat_type_domain =
  fixes nat_type :: "'a"                       (* the natural number type tag *)
    and nat_elem :: "nat \<Rightarrow> ('a \<times> nat) set"    (* inject a nat into the value domain *)

class fun_type_domain =
  fixes fun_type :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"                (* function type constructor *)
    and fun_elem :: "(('a \<times> nat) set \<Rightarrow> ('a \<times> nat) set) \<Rightarrow> ('a \<times> nat) set"


subsection "PCF type system"

(* this probably belongs in another .thy file, but just to sketch how we need to use domains... *)

datatype pcf_type
  = tNat                    (* the base type of natural numbers *)
  | tBool                   (* the base type of boolean values *)
  | tFun pcf_type pcf_type  (* the constructed type of functions from type t1 to type t2 *)


(* Now we need domains corresponding to each of these types... 
   Here's one approach, the most compositional one:
   Use the flat bool and nat domains defined above as the base types.
   Then we need to define domains for the function types inductively,
   which we can do by primitive recursion over PCF types... *)
fun pcf_domain :: "pcf_type \<Rightarrow> nat rel" where
    "pcf_domain (tNat) = {}"  (* XXX flat nat domain *)
  | "pcf_domain (tBool) = {}"  (* XXX flat nat domain *)
  | "pcf_domain (tFun ta tr) = {}"  (* XXX function domain from pcf_domain ta to pcf_domain tr *)



(* Sketch of an alternative approach:
   more directly construct a finitary basis for PCF's full value type
   from finite approximations that we can resent using recursive HOL datatypes.
   Then construct the PCF value domain "all at once" from that finitary basis. *)

(* a necessarily-finite relation expressed as a list of pairs *)
type_synonym 'a listrel = "('a \<times> 'a) list"

(* recursively define a finite list-relation datatype for GA values that can express
   finite approximations to PCF values of type nat, bool, or function;
   the corresponding set type can then express infinite closures of these list-relations *)
datatype galrv
  = lrvBot
  | lrvNat nat
  | lrvBool bool
  | lrvFun "galrv listrel"


(* convert a list-based finite function approximation to a corresponding HOL function,
   mapping all argument values not covered by the finite list-relation to bottom *)
definition galrv_fun :: "galrv listrel \<Rightarrow> galrv \<Rightarrow> galrv" where
  "galrv_fun F x \<equiv> if \<exists>y. (x,y) \<in> set F then SOME y. (x,y) \<in> set F else lrvBot"


(* define a preorder relation defining the approximation ordering between finite approximations *)
inductive_set galrv_preorder_le :: "galrv rel" where
    "(x,x) \<in> galrv_preorder_le"
  | "(lrvBot,y) \<in> galrv_preorder_le"
  | "(lrvFun F,lrvFun G) \<in> galrv_preorder_le"
    if "single_valued (set F)" and "single_valued (set G)" and
       "\<forall>x. (galrv_fun F x,galrv_fun G x) \<in> galrv_preorder_le"

(*
(* classify equivalent elements of this finite approximation relation to yield a partial ordering *)
definition galrv_poset_univ :: "galrv set set" where
  "galrv_poset_univ \<equiv> order_rel_univ (UNIV::(galrv set)) galrv_preorder_le"

definition galrv_poset_le :: "galrv set relp" where
  "galrv_poset_le \<equiv> order_rel_le (UNIV::(galrv set)) galrv_preorder_le"


(* now construct a domain from sets of the above equivalence classes to fill in limit elements *)
definition galrv_dom_univ :: "galrv set set set" where
  "galrv_dom_univ \<equiv> cons_domain_univ galrv_poset_univ galrv_poset_le"

definition galrv_dom_le :: "galrv set set relp" where
  "galrv_dom_le \<equiv> cons_domain_le galrv_poset_univ galrv_poset_le"
*)

(* prove that the partially-ordered result is a finitary basis,
   then generically construct a PCF value domain from that... *)


end