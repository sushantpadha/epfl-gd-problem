(* Recursion theory generalized to apply to arbitrary codable HOL types *)
theory Recursion_Typed
  imports Recursion
begin


section "Primitive recursiveness of functions taking and returning codable HOL types"

(* These predicates generalize the basic natural-number formulation above
   by interpreting functions on arbitrary Gödel-codable HOL types as natural-number functions.
   An unavoidable cost to this type generality is that we much more often
   need to specify types and type-class constraints explicitly. *)

(* primitive-recursive predicates for HOL functions of arbitrary codable types *)
definition pr1t :: "('a::coding \<Rightarrow> 'b::coding) \<Rightarrow> bool" where
  "pr1t f \<equiv> \<exists>nf. n2pr nf \<and> (\<forall>x. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>)"
definition pr2t :: "('a::coding \<Rightarrow> 'b::coding \<Rightarrow> 'c::coding) \<Rightarrow> bool" where
  "pr2t f \<equiv> \<exists>nf. n2pr nf \<and> (\<forall>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>)"
definition pr3t :: "('a::coding \<Rightarrow> 'b::coding \<Rightarrow> 'c::coding \<Rightarrow> 'd::coding) \<Rightarrow> bool" where
  "pr3t f \<equiv> \<exists>nf. n2pr nf \<and> (\<forall>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>)"


(* intro/elim rules based on the underlying inductive definition on natural-number functions *)
lemma pr2I: "n2pr nf \<Longrightarrow> (\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>) \<Longrightarrow> pr2t f" 
  unfolding pr2t_def by (auto)

lemma pr2E: "pr2t f \<Longrightarrow> (\<And>nf. n2pr nf \<Longrightarrow> (\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>) \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding pr2t_def by (auto)


(* on natural-number functions, pr2t means the same as n2pr *)
lemma n2pr_pr2t: "n2pr nf \<Longrightarrow> pr2t nf" 
  by (intro pr2I, auto)

lemma pr2t_n2pr: "pr2t nf \<Longrightarrow> n2pr nf"
proof (elim pr2E)
  fix nf'
  assume pr: "n2pr nf'" and eq: "\<And>x y. nf' \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>nf x y\<rbrace>"
  from eq have eqnf: "nf' = nf" by (auto)
  from pr show "n2pr nf" by (simp add: eqnf)
qed

lemma pr2t_iff_n2pr: "pr2t nf \<longleftrightarrow> n2pr nf"
  by (auto simp: pr2t_n2pr n2pr_pr2t)


(* further intro/elim rules for working within the broader HOL function-type system *)
(* XXX if not used anywhere, maybe not needed? *)
lemma pr2tI2: "pr2t nf \<Longrightarrow> (\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>) \<Longrightarrow> pr2t f" 
  by (rule pr2I, simp add: pr2t_iff_n2pr)

lemma pr2tE2: "pr2t f \<Longrightarrow> (\<And>nf. pr2t nf \<Longrightarrow> (\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>) \<Longrightarrow> P) \<Longrightarrow> P"
  by (rule pr2E, auto simp: pr2t_iff_n2pr)


(* the primitive-recursive initial functions, generalized to arbitrary HOL types *)
lemma pr2t_0 [intro]: "pr2t (\<lambda>(x::'a::coding) (y::'b::coding). 0::nat)"
  by (rule pr2I, rule n2prIni, rule initf0, simp)

lemma pr2t_Suc [intro]: "pr2t (\<lambda>x y. Suc x)"
  by (rule pr2I, rule n2prIni, rule initfS, simp)

lemma pr2t_projL [intro]: "pr2t (\<lambda>x y. x)"
  by (rule pr2I, rule n2prIni, rule initfL, simp)

lemma pr2t_projR [intro]: "pr2t (\<lambda>x y. y)"
  by (rule pr2I, rule n2prIni, rule initfR, simp)


(* all constant functions are primitive recursive *)
lemma pr2t_const [simp]: "pr2t (\<lambda>x y. n::'r::coding)"
  by (rule pr2I, auto)


(* compose a function by substitution, across arbitrary codable HOL types *)
fun pr2t_comp_sub :: "('ga::coding \<Rightarrow> 'gb::coding \<Rightarrow> 'gc::coding) \<Rightarrow>
                ('ha::coding \<Rightarrow> 'hb::coding \<Rightarrow> 'ga::coding) \<Rightarrow> 
                ('ha::coding \<Rightarrow> 'hb::coding \<Rightarrow> 'gb::coding) \<Rightarrow> 
                ('ha::coding \<Rightarrow> 'hb::coding \<Rightarrow> 'gc::coding)" where
  "pr2t_comp_sub g h1 h2 x y = g (h1 x y) (h2 x y)"

lemma pr2t_comp_subD:
  assumes eq: "\<And>x y. f x y = pr2t_comp_sub g h1 h2 x y" and g: "pr2t g" and h1: "pr2t h1" and h2: "pr2t h2"
  shows "pr2t f"
proof -
  from g show "pr2t f"
  proof (rule pr2E)
    fix ng
    assume prng: "n2pr ng" and eqg: "(\<And>x y. ng \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>g x y\<rbrace>)"
    from h1 show "pr2t f"
    proof (rule pr2E)
      fix nh1
      assume prnh1: "n2pr nh1" and eqh1: "(\<And>x y. nh1 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>h1 x y\<rbrace>)"
      from h2 show "pr2t f"
      proof (rule pr2E)
        fix nh2
        assume prnh2: "n2pr nh2" and eqh2: "(\<And>x y. nh2 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>h2 x y\<rbrace>)"

        have "\<And>x y. ng (nh1 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nh2 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>g (h1 x y) (h2 x y)\<rbrace>"
          by (simp add: eqg eqh1 eqh2)
        then have nfeq: "\<And>x y. ng (nh1 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nh2 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>f x y\<rbrace>"
          by (simp add: eq)

        have pr2nf: "\<And>nx ny. ng (nh1 nx ny) (nh2 nx ny) = n2comp_sub ng nh1 nh2 nx ny" by (simp)
        then have "n2pr (\<lambda>nx ny. ng (nh1 nx ny) (nh2 nx ny))"
          by (rule n2pr_comp_sub, auto simp: prng prnh1 prnh2)
        then have "n2pr (\<lambda>x y. ng (nh1 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nh2 \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>))"
          by (simp)
        then show "pr2t f"
          by (rule pr2I, auto simp: nfeq)
      qed
    qed
  qed
qed

lemma pr2t_comp_subI: "pr2t g \<Longrightarrow> pr2t h1 \<Longrightarrow> pr2t h2 \<Longrightarrow> pr2t (\<lambda>x y. g (h1 x y) (h2 x y))"
proof -
  assume g: "pr2t g" and h1: "pr2t h1" and h2: "pr2t h2"
  have eq: "\<And>x y. g (h1 x y) (h2 x y) = pr2t_comp_sub g h1 h2 x y" by (simp)
  from eq and g and h1 and h2 show "pr2t (\<lambda>x y. g (h1 x y) (h2 x y))" by (rule pr2t_comp_subD)
qed


(* type-generalized swapping of a primitive-recursive function's arguments *)
lemma pr2t_swap:
  assumes g: "pr2t (\<lambda>x y. f x y)"
  shows "pr2t (\<lambda>x y. f y x)"
proof -
  have "\<And>x y. f y x = pr2t_comp_sub (\<lambda>x y. f x y) (\<lambda>x y. y) (\<lambda>x y. x) x y" by (simp)
  then show "pr2t (\<lambda>x y. f y x)" by (rule pr2t_comp_subD, auto simp: g pr2t_projL pr2t_projR)
qed


(* define a function by primitive recursion, across arbitrary codable HOL types *)
fun pr2t_comp_rec :: "('x::coding \<Rightarrow> nat \<Rightarrow> 'r::coding) \<Rightarrow>
                ('h::coding \<Rightarrow> 'r::coding \<Rightarrow> 'r::coding) \<Rightarrow> 
                ('x::coding \<Rightarrow> nat \<Rightarrow> 'h::coding) \<Rightarrow> 
                ('x::coding \<Rightarrow> nat \<Rightarrow> 'r::coding)" where
  "pr2t_comp_rec g h h' x (0) = g x 0" |
  "pr2t_comp_rec g h h' x (Suc y) = h (h' x y) (pr2t_comp_rec g h h' x y)"

lemma pr2t_comp_recI:
  assumes base: "\<And>x. f x 0 = (g::n2f) x 0" and step: "\<And>x y. f x (Suc y) = h (h' x y) (f x y)"
  shows "f = pr2t_comp_rec g h h'"
proof -
  have "\<And>x y. f x y = pr2t_comp_rec g h h' x y"
  proof -
    fix x y
    show "f x y = pr2t_comp_rec g h h' x y"
    proof (induction y, simp add: base)
      fix y
      assume hyp: "f x y = pr2t_comp_rec g h h' x y"
      have "f x (Suc y) = h (h' x y) (f x y)"
        by (rule step)
      then have "f x (Suc y) = h (h' x y) (pr2t_comp_rec g h h' x y)"
        by (simp add: hyp)
      then show "f x (Suc y) = pr2t_comp_rec g h h' x (Suc y)"
        by (simp)
    qed
  qed
  then show "f = pr2t_comp_rec g h h'"
    by (auto)
qed



subsubsection "Primitive-recursiveness of single-argument HOL functions"

(* introduce or eliminate pr1t based on n2pr *)
lemma pr1tI: "n2pr nf \<Longrightarrow> (\<And>x. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>) \<Longrightarrow> pr1t f" 
  unfolding pr1t_def by (auto)
lemma pr1tE: "pr1t f \<Longrightarrow> (\<And>nf. n2pr nf \<Longrightarrow> (\<And>x. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>) \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding pr1t_def by (auto)

(* introduce or eliminate pr1t based on pr2t using natural-number functions *)
(* XXX maybe unecessary, delete and rename I3/E3 below to I2/E2 *)
lemma pr1tI2: "pr2t nf \<Longrightarrow> (\<And>x. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>) \<Longrightarrow> pr1t f" 
  by (rule pr1tI, simp add: pr2t_iff_n2pr)
lemma pr1tE2: "pr1t f \<Longrightarrow> (\<And>nf. pr2t nf \<Longrightarrow> (\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>) \<Longrightarrow> P) \<Longrightarrow> P"
  by (rule pr1tE, auto simp: pr2t_iff_n2pr)


(* introduce or eliminate pr1t based on pr2t *)
lemma pr1tI3: "pr2t (\<lambda>(x::'a::coding) (y::'a::coding). f x) \<Longrightarrow> pr1t f"
  by (elim pr2E, intro pr1tI, auto)

lemma pr1tE3: "pr1t f \<Longrightarrow> (pr2t (\<lambda>(x::'a::coding) (y::'a::coding). f x) \<Longrightarrow> P) \<Longrightarrow> P"
proof (elim pr1tE)
  fix nf
  assume pr: "n2pr nf" and eq: "\<And>x. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>" and P: "pr2t (\<lambda>x y. f x) \<Longrightarrow> P"
  let ?ng = "\<lambda>nx ny. nf nx nx"
  from pr have pr': "n2pr ?ng" by (rule n2pr_dupx)
  from eq have eq': "\<And>x y. ?ng \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x\<rbrace>" by (auto)
  from pr' and eq' have "pr2t (\<lambda>x y. f x)" by (rule pr2I)
  then show "P" by (rule P)
qed


(* constant functions are primitive recursive *)
lemma pr1t_const: "pr1t (\<lambda>x. c::'a::coding)"
proof -
  have "n2pr (\<lambda>x y. \<lbrace>c\<rbrace>)" by (rule n2pr_const)
  then show "pr1t (\<lambda>x. c::'a::coding)" by (rule pr1tI, simp)
qed

(* the single-argument identity function is primitive recursive *)
lemma pr1t_id: "pr1t id"
  by (rule pr1tI, auto)

(* single-argument function composition is primitive recursive *)
lemma pr1t_comp: "pr1t (f::'b::coding \<Rightarrow> 'c::coding) \<Longrightarrow> 
                pr1t (g::'a::coding \<Rightarrow> 'b::coding) \<Longrightarrow> pr1t (f \<circ> g)"
proof (elim pr1tE3)
  assume f: "pr2t (\<lambda>(x::'b) (y::'b). f x::'c)" and 
         g: "pr2t (\<lambda>(x::'a) (y::'a). g x::'b)"
  have eq: "\<And>x y. (f \<circ> g) x = pr2t_comp_sub (\<lambda>x y. f x) (\<lambda>x y. g x) (\<lambda>x y. g x) x y" by (simp)
  then have "pr2t (\<lambda>(x::'a) (y::'a). (f \<circ> g) x)"
    by (rule pr2t_comp_subD, auto simp: f g pr2t_projL)
  then show "pr1t (f \<circ> g)"
    by (rule pr1tI3)
qed



subsubsection "Primitive-recursiveness of three-argument HOL functions"

(* introduce or eliminate pr3t based on n2pr *)
lemma pr3tI: "n2pr nf \<Longrightarrow> (\<And>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>) \<Longrightarrow> pr3t f" 
  unfolding pr3t_def by (auto)
lemma pr3tE: "pr3t f \<Longrightarrow> (\<And>nf. n2pr nf \<Longrightarrow> (\<And>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>) \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding pr3t_def by (auto)

(* introduce or eliminate pr3t based on pr2t *)
lemma pr3tI2: "pr2t (\<lambda>(xy::('x::coding \<times> 'y::coding)) (z::'z::coding). f (fst xy) (snd xy) z) 
              \<Longrightarrow> pr3t f"
proof -
  assume "pr2t (\<lambda>xy z. f (fst xy) (snd xy) z)"
  then show "pr3t f"
  proof (elim pr2E)
    fix nf
    assume pr: "n2pr nf" and xy: "\<And>xy z. nf \<lbrace>xy\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>f (fst xy) (snd xy) z\<rbrace>"
    then have "\<And>xy z. nf \<langle>\<lbrace>fst xy\<rbrace>,\<lbrace>snd xy\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f (fst xy) (snd xy) z\<rbrace>"
      by (unfold encode_prod_def)
    then have xyz: "\<forall>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>" by (auto)
    from pr and xyz have "n2pr nf \<and> (\<forall>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>)" by (rule conjI)
    then show "pr3t f" unfolding pr3t_def by (intro exI)
  qed
qed

lemma pr3tE2:
  assumes f: "pr3t f"
    and   h: "pr2t (\<lambda>(xy::('x::coding \<times> 'y::coding)) (z::'z::coding). f (fst xy) (snd xy) z) \<Longrightarrow> P"
  shows "P"
proof -
  from f have "\<exists>nf. n2pr nf \<and> (\<forall>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>)" unfolding pr3t_def .
  then show "P"
  proof (elim exE conjE)
    fix nf
    assume pr: "n2pr nf" and xyz: "\<forall>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>"
    from xyz have "\<And>xy z. nf \<langle>\<lbrace>fst xy\<rbrace>,\<lbrace>snd xy\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f (fst xy) (snd xy) z\<rbrace>" by (simp)
    then have xyz': "\<And>xy z. nf \<lbrace>xy\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>f (fst xy) (snd xy) z\<rbrace>" by (unfold encode_prod_def)
    from pr and xyz' have "pr2t (\<lambda>xy z. f (fst xy) (snd xy) z)" by (intro pr2I)
    then show "P" by (rule h)
  qed
qed

(* XXX fill this in once we have pairing proved primitive recursive *)



subsubsection "Primitive recursiveness lemmas from the pure natural-number development"


(* primitive recursive functions already proven for natural numbers port directly *)
lemma pr2t_add: "pr2t ((+)::(nat \<Rightarrow> nat \<Rightarrow> nat))" by (rule n2pr_pr2t, rule n2pr_add)
lemma pr2t_mul: "pr2t ((*)::(nat \<Rightarrow> nat \<Rightarrow> nat))" by (rule n2pr_pr2t, rule n2pr_mul)
lemma pr2t_exp: "pr2t ((^)::(nat \<Rightarrow> nat \<Rightarrow> nat))" by (rule n2pr_pr2t, rule n2pr_exp)
lemma pr2t_comp_sub: "pr2t ((-)::(nat \<Rightarrow> nat \<Rightarrow> nat))" by (rule n2pr_pr2t, rule n2pr_sub)

(* safe-introduction rules help in proving arithmetic functions primitive recursive *)
lemma p2_addI [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t ((\<lambda>x y. f x y + g x y) :: n2f)"
  by (intro n2pr_pr2t, auto simp: pr2t_n2pr)
lemma p2_mulI [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t ((\<lambda>x y. f x y * g x y) :: n2f)"
  by (intro n2pr_pr2t, auto simp: pr2t_n2pr)
lemma p2_expI [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t ((\<lambda>x y. f x y ^ g x y) :: n2f)"
  by (intro n2pr_pr2t, auto simp: pr2t_n2pr)
lemma p2_subI [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t ((\<lambda>x y. f x y - g x y) :: n2f)"
  by (intro n2pr_pr2t, auto simp: pr2t_n2pr)
lemma p2_modI [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t ((\<lambda>x y. f x y mod g x y) :: n2f)"
  by (intro n2pr_pr2t, auto simp: pr2t_n2pr)
lemma p2_divI [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t ((\<lambda>x y. f x y div g x y) :: n2f)"
  by (intro n2pr_pr2t, auto simp: pr2t_n2pr)
lemma p2_sqrtI [intro!]: "pr2t f \<Longrightarrow> pr2t ((\<lambda>x y. floor_sqrt (f x y)) :: n2f)"
  by (intro n2pr_pr2t, auto simp: pr2t_n2pr)


(* primitive recursive predicates derived from natural-number functions returning 0 or 1 *)
lemma pr2t_n2pr_pred: "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>) \<Longrightarrow> pr2t p"
  by (intro pr2I, auto)

lemma pr2t_eq: "pr2t ((=)::(nat \<Rightarrow> nat \<Rightarrow> bool))" by (rule pr2t_n2pr_pred, rule n2pr_eq)
lemma pr2t_ne: "pr2t ((\<noteq>)::(nat \<Rightarrow> nat \<Rightarrow> bool))" by (rule pr2t_n2pr_pred, rule n2pr_ne)
lemma pr2t_le: "pr2t ((\<le>)::(nat \<Rightarrow> nat \<Rightarrow> bool))" by (rule pr2t_n2pr_pred, rule n2pr_le)
lemma pr2t_lt: "pr2t ((<)::(nat \<Rightarrow> nat \<Rightarrow> bool))" by (rule pr2t_n2pr_pred, rule n2pr_lt)

(* Generalize these into rules that work on arbitrary codable HOL types *)

(* convert a 2-argument n2pr predicate into a safe-introduction rule for arbitrary codable types *)
lemma p2_eqI [intro!]: "pr2t a \<Longrightarrow> pr2t b \<Longrightarrow> pr2t ((\<lambda>x y. a x y = b x y))"
proof (elim pr2E)
  fix nfa nfb
  assume nfa: "n2pr nfa" and eqa: "\<And>x y. nfa \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>a x y\<rbrace>" and
         nfb: "n2pr nfb" and eqb: "\<And>x y. nfb \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>b x y\<rbrace>"
  have "n2pr (\<lambda>nx ny. \<lbrace>nfa nx ny = nfb nx ny\<rbrace>)" by (auto intro: nfa nfb)
  then show "pr2t (\<lambda>x y. a x y = b x y)"
    by (intro pr2I, auto simp: eqa eqb encode_bool_def)
qed

lemma p2_neI [intro!]: "pr2t a \<Longrightarrow> pr2t b \<Longrightarrow> pr2t ((\<lambda>x y. a x y \<noteq> b x y))"
proof (elim pr2E)
  fix nfa nfb
  assume nfa: "n2pr nfa" and eqa: "\<And>x y. nfa \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>a x y\<rbrace>" and
         nfb: "n2pr nfb" and eqb: "\<And>x y. nfb \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>b x y\<rbrace>"
  have "n2pr (\<lambda>nx ny. \<lbrace>nfa nx ny \<noteq> nfb nx ny\<rbrace>)" by (auto intro: nfa nfb)
  then show "pr2t (\<lambda>x y. a x y \<noteq> b x y)"
    by (intro pr2I, auto simp: eqa eqb encode_bool_def)
qed

(* the corresponding inequality rules work only on HOL types with order-preserving encodings *)
lemma p2_leI [intro!]: "pr2t (a::'x::coding \<Rightarrow> 'y::coding \<Rightarrow> 'z::ordcoding) \<Longrightarrow> pr2t b 
                        \<Longrightarrow> pr2t ((\<lambda>x y. a x y \<le> b x y))"
proof (elim pr2E)
  fix nfa nfb
  assume nfa: "n2pr nfa" and eqa: "\<And>x y. nfa \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>a x y\<rbrace>" and
         nfb: "n2pr nfb" and eqb: "\<And>x y. nfb \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>b x y\<rbrace>"
  have "n2pr (\<lambda>nx ny. \<lbrace>nfa nx ny \<le> nfb nx ny\<rbrace>)" by (auto intro: nfa nfb)
  then show "pr2t (\<lambda>x y. a x y \<le> b x y)"
    by (intro pr2I, auto simp: eqa eqb encode_bool_def encode_less_eq)
qed

lemma p2_ltI [intro!]: "pr2t (a::'x::coding \<Rightarrow> 'y::coding \<Rightarrow> 'z::ordcoding) \<Longrightarrow> pr2t b 
                        \<Longrightarrow> pr2t ((\<lambda>x y. a x y < b x y))"
proof (elim pr2E)
  fix nfa nfb
  assume nfa: "n2pr nfa" and eqa: "\<And>x y. nfa \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>a x y\<rbrace>" and
         nfb: "n2pr nfb" and eqb: "\<And>x y. nfb \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>b x y\<rbrace>"
  have "n2pr (\<lambda>nx ny. \<lbrace>nfa nx ny < nfb nx ny\<rbrace>)" by (auto intro: nfa nfb)
  then show "pr2t (\<lambda>x y. a x y < b x y)"
    by (intro pr2I, auto simp: eqa eqb encode_bool_def encode_less)
qed



subsubsection "Boolean operators"

(* XXX could probably simplify based on newer n2pr boolean ops logic above *)

lemma pr2t_bool_decode: "pr2t (\<lambda>x y. \<lbrace>f x y\<rbrace>) = pr2t (\<lambda>x y. f x y)"
  by (auto simp: pr2t_def)

lemma pr2t_not_x: "pr2t (\<lambda>x y. \<not>x)"
proof -
  have "\<And>x. \<lbrace>\<not> x\<rbrace> = \<lbrace>\<lbrace>x\<rbrace> = 0\<rbrace>" by (simp add: encode_bool_def)
  then show "pr2t (\<lambda>x y. \<not>x)" by (intro pr2I, auto simp: n2pr_eq0)
qed

lemma pr1t_not: "pr1t Not"
  by (intro pr1tI3, rule pr2t_not_x)

lemma pr2t_and: "pr2t ((\<and>)::(bool \<Rightarrow> bool \<Rightarrow> bool))"
proof -
  have eq: "\<And>x y. \<lbrace>x \<and> y\<rbrace> = \<lbrace>x\<rbrace> * \<lbrace>y\<rbrace>" unfolding encode_bool_def by (simp)
  from n2pr_mul have "pr2t (\<lambda>x y. \<lbrace>x\<rbrace> * \<lbrace>y\<rbrace>)" by (intro pr2I, auto)
  then have "pr2t (\<lambda>x y. \<lbrace>x \<and> y\<rbrace>)" by (simp add: eq)
  then have "pr2t (\<lambda>x y. x \<and> y)" by (simp add: pr2t_bool_decode)
  then show "pr2t (\<and>)" by (simp)
qed

lemma pr2t_andI [intro!]: "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<and> q x y)"
proof -
  from pr2t_and show "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<and> q x y)" by (rule pr2t_comp_subI)
qed

lemma pr2t_or: "pr2t ((\<or>)::(bool \<Rightarrow> bool \<Rightarrow> bool))"
proof -
  have pr2t_not_y: "pr2t (\<lambda>x y. \<not>y)" by (rule pr2t_swap, rule pr2t_not_x)
  have eq: "\<And>x y. (\<not>x \<and> \<not>y) = pr2t_comp_sub (\<lambda>x y. x \<and> y) (\<lambda>x y. \<not>x) (\<lambda>x y. \<not>y) x y" by (simp)
  then have pr: "pr2t (\<lambda>x y. \<not>x \<and> \<not>y)"
    by (rule pr2t_comp_subD, auto simp: pr2t_and pr2t_not_x pr2t_not_y)
  have eq': "\<And>x y. (\<not>(\<not>x \<and> \<not>y)) = pr2t_comp_sub (\<lambda>x y. \<not>x) (\<lambda>x y. \<not>x \<and> \<not>y) (\<lambda>x y. x) x y" by (simp)
  then have pr': "pr2t (\<lambda>x y. \<not>(\<not>x \<and> \<not>y))"
    by (rule pr2t_comp_subD, auto simp: pr2t_projL pr2t_not_x pr)
  then show "pr2t ((\<or>)::(bool \<Rightarrow> bool \<Rightarrow> bool))"
    by (simp) (* De Morgan's laws *)
qed

lemma pr2t_orI [intro!]: "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<or> q x y)"
proof -
  from pr2t_or show "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<or> q x y)" by (rule pr2t_comp_subI)
qed

lemma pr2t_imp: "pr2t ((\<longrightarrow>)::(bool \<Rightarrow> bool \<Rightarrow> bool))"
proof -
  have eq: "\<And>x y. (x \<longrightarrow> y) = pr2t_comp_sub (\<lambda>x y. x \<or> y) (\<lambda>x y. \<not>x) (\<lambda>x y. y) x y" by (simp)
  then show pr: "pr2t (\<lambda>x y. x \<longrightarrow> y)"
    by (rule pr2t_comp_subD, auto simp: pr2t_or pr2t_not_x pr2t_projR)
qed

lemma pr2t_impI [intro!]: "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<longrightarrow> q x y)"
proof -
  from pr2t_imp show "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<longrightarrow> q x y)" by (rule pr2t_comp_subI)
qed

lemma pr2t_iff: "pr2t ((\<longleftrightarrow>)::(bool \<Rightarrow> bool \<Rightarrow> bool))"
proof -
  have imp': "pr2t (\<lambda>x y. y \<longrightarrow> x)" by (rule pr2t_swap, rule pr2t_imp)
  have eq: "\<And>x y. (x \<longleftrightarrow> y) = pr2t_comp_sub (\<lambda>x y. x \<and> y) (\<lambda>x y. x \<longrightarrow> y) (\<lambda>x y. y \<longrightarrow> x) x y" by (auto)
  then show pr: "pr2t (\<lambda>x y. x \<longleftrightarrow> y)"
    by (rule pr2t_comp_subD, auto simp: pr2t_and pr2t_imp imp')
qed

lemma pr2t_iffI [intro!]: "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<longleftrightarrow> q x y)"
proof -
  from pr2t_iff show "pr2t p \<Longrightarrow> pr2t q \<Longrightarrow> pr2t (\<lambda>x y. p x y \<longleftrightarrow> q x y)" by (rule pr2t_comp_subI)
qed

(* if/then/else conditionals *)
lemma pr2t_if [intro!]: "pr2t (\<lambda>x y. c x y) \<Longrightarrow> pr2t (\<lambda>x y. t x y) \<Longrightarrow> pr2t (\<lambda>x y. f x y)
                         \<Longrightarrow> pr2t (\<lambda>x y. if c x y then t x y else f x y)"
proof -
  assume "pr2t (\<lambda>x y. c x y)" and "pr2t (\<lambda>x y. t x y)" and "pr2t (\<lambda>x y. f x y)"
  then show "pr2t (\<lambda>x y. if c x y then t x y else f x y)"
  proof (elim pr2E)
    fix nfc nft nff
    assume nc: "n2pr nfc" and eqc: "\<And>x y. nfc \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>c x y\<rbrace>"
      and  nt: "n2pr nft" and eqt: "\<And>x y. nft \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>t x y\<rbrace>"
      and  nf: "n2pr nff" and eqf: "\<And>x y. nff \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"
    let ?nf = "\<lambda>x y. if nfc \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> \<noteq> 0 then nft \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> else nff \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>"
    from nc and nt and nf have nr: "n2pr ?nf" 
      by (intro n2pr_if, auto)
    have eq: "\<And>x y. ?nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>if c x y then t x y else f x y\<rbrace>" 
      by (auto intro: eqc eqt eqf simp: eqc encode_bool_simps)
    from nr and eq show "pr2t (\<lambda>x y. if c x y then t x y else f x y)"
      by (intro pr2I)
  qed
qed



subsubsection "Encoding of simple types"

(* nat *)
lemma pr2t_encode_nat: "pr2t (\<lambda>(x::nat) y. encode x)"
  unfolding encode_nat_def by (auto)

lemma pr1t_encode_nat: "pr1t (encode::nat \<Rightarrow> any)"
  unfolding encode_nat_def by (intro pr1tI3, auto)

lemma pr2t_encode_natI [intro!]: "pr2t f \<Longrightarrow> pr2t (\<lambda>x y. (encode::nat \<Rightarrow> any) (f x y))"
proof -
  assume f: "pr2t f"
  from pr2t_encode_nat and f and f show "pr2t (\<lambda>x y. \<lbrace>f x y\<rbrace>)" by (rule pr2t_comp_subI)
qed

(* bool *)
lemma pr1t_encode_bool: "pr1t (encode :: bool \<Rightarrow> any)"
proof -
  have pr: "n2pr (\<lambda>x y. x)" by (rule n2pr_projL)
  then show "pr1t encode" by (intro pr1tI, unfold encode_bool_def encode_nat_def, auto)
qed

lemma pr2t_encode_boolI: "pr2t f \<Longrightarrow> pr2t (\<lambda>x y. (encode::bool \<Rightarrow> any) (f x y))"
proof -
  assume f: "pr2t f"
  from pr1t_encode_bool have b: "pr2t (\<lambda>(x::bool) (y::bool). encode x)" by (elim pr1tE3)
  from b and f and f show "pr2t (\<lambda>x y. \<lbrace>f x y\<rbrace>)" by (rule pr2t_comp_subI)
qed



subsubsection "If/then/else conditionals"

(*
lemma pr3_ifI [intro!]: "pr2t c \<Longrightarrow> pr2t t \<Longrightarrow> pr2t f \<Longrightarrow> pr2t (\<lambda>x y. if c x y then t x y else f x y)"
proof (elim pr2E)
  fix nfc nft nff
  assume "n2pr nfc" and "\<And>x y. nfc \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>c x y\<rbrace>"
    and  "n2pr nft" and "\<And>x y. nft \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>t x y\<rbrace>"
    and  "n2pr nff" and "\<And>x y. nff \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"

  let ?nf = "\<lambda>x y. \<lbrace>c x y\<rbrace>*\<lbrace>t x y\<rbrace> + \<lbrace>\<not>c x y\<rbrace>*\<lbrace>f x y\<rbrace>"
  have "n2pr ?nf" by (auto)

  show "pr2t (\<lambda>x y. if c x y then t x y else f x y)"
qed

(* if/then/else conditionals *)
lemma pr3_if: "pr3t (If :: bool \<Rightarrow> 'a::coding \<Rightarrow> 'a \<Rightarrow> 'a)"
proof (rule pr3tI2, rule pr2tI2)
  let ?nf = "\<lambda>xy z. (cpx xy)*(cpy xy) + (1-cpx xy)*z"
  have "pr2t ?nf" by (auto)
qed
*)



(* prove that various useful functions and predicates are primitive recursive
   (XXX convert these axioms into theorems) 
axiomatization where
  prPr:  "pr2t (cpair)" and
  prPx:  "pr1t (cpx)" and
  prPy:  "pr1t (cpy)"
*)


subsubsection "Product types"

lemma pr2t_Pair [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t (\<lambda>x y. (f x y, g x y))"
proof (elim pr2E)
  fix nf ng
  assume nf: "n2pr nf" and ef: "\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>" and
         ng: "n2pr ng" and eg: "\<And>x y. ng \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>g x y\<rbrace>"
  let ?r = "\<lambda>x y. \<langle>nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>, ng \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>\<rangle>"
  have nr: "n2pr ?r" by (auto intro: nf ng)
  have er: "\<And>x y. ?r \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>(f x y, g x y)\<rbrace>" 
    by (simp add: encode_prod_def ef eg)
  from nr and er show "pr2t (\<lambda>x y. (f x y, g x y))"
    by (intro pr2I)
qed

lemma pr2t_fst [intro!]: "pr2t f \<Longrightarrow> pr2t (\<lambda>x y. fst (f x y))"
proof (elim pr2E)
  fix nf
  assume nf: "n2pr nf" and ef: "\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"
  let ?r = "\<lambda>x y. cpx (nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>)"
  have nr: "n2pr ?r" by (auto intro: nf)
  have er: "\<And>x y. ?r \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>fst (f x y)\<rbrace>" 
    by (simp add: ef encode_prod_def)
  from nr and er show "pr2t (\<lambda>x y. fst (f x y))"
    by (intro pr2I)
qed

lemma pr2t_snd [intro!]: "pr2t f \<Longrightarrow> pr2t (\<lambda>x y. snd (f x y))"
proof (elim pr2E)
  fix nf
  assume nf: "n2pr nf" and ef: "\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"
  let ?r = "\<lambda>x y. cpy (nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>)"
  have nr: "n2pr ?r" by (auto intro: nf)
  have er: "\<And>x y. ?r \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>snd (f x y)\<rbrace>" 
    by (simp add: ef encode_prod_def)
  from nr and er show "pr2t (\<lambda>x y. snd (f x y))"
    by (intro pr2I)
qed


subsubsection "Lists"

lemma pr2t_Cons [intro!]: "pr2t f \<Longrightarrow> pr2t g \<Longrightarrow> pr2t (\<lambda>x y. f x y # g x y)"
proof (elim pr2E)
  fix nf ng
  assume nf: "n2pr nf" and ef: "\<And>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>" and
         ng: "n2pr ng" and eg: "\<And>x y. ng \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>g x y\<rbrace>"
  let ?r = "\<lambda>x y. Suc \<langle>nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>, ng \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>\<rangle>"
  have nr: "n2pr ?r" by (auto intro: nf ng)
  have er: "\<And>x y. ?r \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y # g x y\<rbrace>" 
    by (simp add: encode_prod_def ef eg)
  from nr and er show "pr2t (\<lambda>x y. f x y # g x y)"
    by (intro pr2I)
qed

(*
lemma pr2t_drop [intro!]: "pr2t fn \<Longrightarrow> pr2t fl \<Longrightarrow> pr2t (\<lambda>x y. drop (fn x y) (fl x y))"
proof (elim pr2E)
  fix nfn nfl
  assume nfn: "n2pr nfn" and ef: "\<And>x y. nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>fn x y\<rbrace>" and
         nfl: "n2pr nfl" and eg: "\<And>x y. nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>fl x y\<rbrace>"
  let ?pr = "n2comp_rec (\<lambda>x y. x) (\<lambda>x y. cpy (y-1)) (\<lambda>x y. x)"
  let ?r = "\<lambda>x y. ?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>)"
  have npr: "n2pr ?pr" by (auto intro: n2prRec)
  have nr: "n2pr ?r" 
  proof -
    have "n2pr (\<lambda>n na. n2comp_rec (\<lambda>n na. n) (\<lambda>n na. cpy (na - 1)) (\<lambda>n na. n) (nfl n na) (nfn n na))"
      by (metis (no_types) nfl nfn npr pr2t_iff_n2pr pr2t_comp_subI)
    then show ?thesis
      by auto
  qed
  have er: "\<And>x y. ?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>drop (fn x y) (fl x y)\<rbrace>"
  proof -
    fix x y
    show "?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>drop (fn x y) (fl x y)\<rbrace>"
    proof (induction "fn x y")
      assume "0 = fn x y"
      then have fn: "fn x y = 0" by (simp)
      then have "nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = 0" by (simp add: ef)
      then have "?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>" by (simp)
      then have "?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>fl x y\<rbrace>" by (simp add: eg)
      then show "?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>drop (fn x y) (fl x y)\<rbrace>"
        by (simp add: fn)
    next
      fix n
      assume "n = fn x y \<Longrightarrow> ?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>drop (fn x y) (fl x y)\<rbrace>" and
             "Suc n = fn x y"
      show "?pr (nfl \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) (nfn \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>) = \<lbrace>drop (fn x y) (fl x y)\<rbrace>"
    qed
  qed

    by (simp add: encode_prod_def ef eg)
  from nr and er show "pr2t (\<lambda>x y. f x y # g x y)"
    by (intro pr2I)
  show "pr2t (\<lambda>x y. drop (fn x y) (fl x y))"
  qed

  thm n2comp_rec.simps

lemma pr2t_length: "pr2t f \<Longrightarrow> pr2t (\<lambda>x y. length (f x y))"
proof -
qed
*)


section "General recursiveness of functions on arbitrary codable HOL types"

(* XXX maybe I want to replace this definition of general-recursiveness
   for purposes of further reasoning with one based on just reinterpreting
   primitive-recursive functions as step functions defining computations... *)

(* primitive-recursive predicates for HOL functions of arbitrary codable types *)
definition gr1t :: "('a::coding \<Rightarrow> 'b::coding) \<Rightarrow> bool" where
  "gr1t f \<equiv> \<exists>nf. n2gr nf \<and> (\<forall>x. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>)"
definition gr2t :: "('a::coding \<Rightarrow> 'b::coding \<Rightarrow> 'c::coding) \<Rightarrow> bool" where
  "gr2t f \<equiv> \<exists>nf. n2gr nf \<and> (\<forall>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>)"
definition gr3t :: "('a::coding \<Rightarrow> 'b::coding \<Rightarrow> 'c::coding \<Rightarrow> 'd::coding) \<Rightarrow> bool" where
  "gr3t f \<equiv> \<exists>nf. n2gr nf \<and> (\<forall>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>)"


subsection "Recursiveness and recursive enumerability of HOL sets"

(* XXX align this with recursive enumerability in Step_Recursion.thy *)

(* a recursive set is one for which a recursive predicate decides membership and non-membership *)
definition rec_set :: "'a::coding set \<Rightarrow> bool" where
  "rec_set S \<equiv> \<exists>p. gr1t p \<and> (\<forall>x. x \<in> S \<longleftrightarrow> p x)"

(* a recursively-enumerable set is one for which a recursive function enumerates all values *)
definition rec_enum_set :: "'a::coding set \<Rightarrow> bool" where
  "rec_enum_set S \<equiv> \<exists>f::nat \<Rightarrow> 'a. gr1t f \<and> (\<forall>v. v \<in> S \<longleftrightarrow> (\<exists>n. f n = v))"


end