(* Formulation of basic recursion theory in terms of 2-argument functions of natural numbers *)
theory Recursion
  imports Coding FSet_Ext
begin


(* Standard textbook formulations of recursion theory typically aim for a certain generality,
   by defining primitive recursion and general recursion for k-ary natural-number functions,
   taking k natural-number arguments, for any natural-number arity k, and yielding a natural number.
   This formulation deviates from that tradition by focusing on 2-argument natural-number functions,
   thus keeping the basic formulation even more simple and constrained.

   This approach in particular simplifies formulation in terms of Isabelle HOL functions,
   whose type-system limitations allow us to reason about functions of any particular finite arity
   but do not provide a direct way to reason "across" HOL functions of arbitrary arity
   (e.g., to quantify over HOL types or over functions of varying HOL function types).
   There are a variety of obvious potential workarounds by which we could address the general case,
   such as focusing on HOL functions taking lists of natural numbers (of type "nat list \<Rightarrow> nat").
   But such workarounds still induce complexity beyond targeting a single fixed function type.

   We justify the premise that "2-argument functions are enough" by observing that
   2-argument functions appear sufficient to define the fundamental arithmetic operations
   of addition, subtraction, multiplication, exponentiation, and so on.
   Only a few of these fundamental operations are in turn sufficient to define pairing functions,
   such as Cantor's pairing, with which we can encode natural-number tuples into a single number.

   Fixing our focus on 2-argument natural-number functions does present one technical challenge.
   The usual way to compose a new k-ary function from existing functions via primitive recursion
   takes as inputs a (k-1)-ary function g defining the base case where the counting argument is 0,
   and a (k+1)-ary function h defining the "inductive step" case  iterated by the counting argument.
   The latter (k+1)-ary step function h takes as its arguments all the (k-1) constant arguments,
   the prior iteration's value of the counting argument, and the prior iteration's output value.
   If our basic formulation of recursion focuses exclusively on 2-argument functions,
   then the (k-1)-ary function g isn't a problem since we can just fix the second argument at 0,
   but for the other input to primitive-recursive composition we want a 3-argument step function h,
   which we have no way to compose in an exclusively 2-argument formulation.
   To solve this difficulty, we observe that at least in formulating basic arithmetic operations,
   the concrete step functions h that we need sometimes need a constant argument,
   and sometimes need the prior iteration's value of the counting argument, but never both.
   We therefore compensate for the lack of 3-argument functions for primitive-recursive composition
   by definition *two* different forms of primitive-recursive composition,
   where the step function h gets the constant argument in one of these composition rules,
   and the step function h gets the counting argument in the other composition rule.

   Confirming rigorously whether this 2-argument formulation of recursion theory "works"
   would be a nice little formalization challenge achievable by getting only enough arithmetic
   through the "primitive-recursive" predicate to prove (say) Cantor pairings primitive recursive;
   from there on it's clear that any number of constant arguments may be coded into one.
   A limited preliminary literature search found no obvious mention or exploration of
   the possibility of simplifying/restricting recursion formulations to 2-argument functions,
   although (assuming it works) this simplification seems simple and moderately obvious enough
   that it would be a bit of a surprise if it hadn't been done before by someone, sometime.
   So that's a currently-open "prior work" question.

   XXX a further quesiton: can we achieve pairings with only one of these rules,
   e.g., n2prPrl, which passes only the constant argument to the step function?

   Update: 2-argument formulation indeed works; I found the relevant historical references.
   Rosza Peter 1934 first observed this, in a hard-to-find paper in German:
      R. Peter "Ober den Zusammenhang der verschiedenen Begriffe der rekursiven Funktion, Math. Ann. vol. 110 (1934) pp. 612-632, especially pp. 619-620.
   Raphael Robinson pushed this direction further in "Primitive Recursive Functions" 1947
      https://www.semanticscholar.org/paper/Primitive-recursive-functions-Robinson/4b9820ba0dbf97a6f7f080d1d682f3e2096ae22c
   Robinson published a short addendum in 1955 with refinements using Cantor's pairing function:
      PRIMITIVE RECURSIVE FUNCTIONS. II
      https://www.ams.org/journals/proc/1955-006-04/S0002-9939-1955-0073535-4/S0002-9939-1955-0073535-4.pdf
   David Nelson also used some of this in an investigation of intuitionistic number theory 1947
      https://www.ams.org/journals/tran/1947-061-02/S0002-9947-1947-0025420-1/S0002-9947-1947-0025420-1.pdf
   Upshot: getting down to 2-argument primitive recursion (1 counting + 1 constant parameter)
   is straightforward and works fine using a pairing function;
   it's also possible to get down to 1-argument primitive recursion (no constant parameters)
   by starting with various choices of slightly more elaborate initial functions.
   For our practical purposes here, the 2-argument formulation seems like an ideal balance.
*)


section "Definitions for primitive and general recursiion"

(* functions taking natural-number arguments and yielding a natural number *)
type_synonym n2f = "nat \<Rightarrow> nat \<Rightarrow> nat"

(* initial functions *)
inductive n2init :: "n2f \<Rightarrow> bool" where
  initf0: "n2init (\<lambda>x y. 0)" |         (* constant zero function *)
  initfS: "n2init (\<lambda>x y. Suc x)" |     (* successor function *)
  initfL: "n2init (\<lambda>x y. x)" |         (* left-argument projection function *)
  initfR: "n2init (\<lambda>x y. y)"           (* right-argument projection function *)

(* compose a function by substitution, from three 2-argument functions g, h1, and h2 *)
fun n2comp_sub :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "n2comp_sub g h1 h2 x y = g (h1 x y) (h2 x y)"

(* compose a function primitive-recursively from three 2-argument functions:
   - g represents the base case, taking constant argument x and yielding f(x,0)
   - h provides the induction step, computing f(x,y+1) based on f(x,y)
   - h' combines the constant argument x with the prior-iteration-count argument y,
     because we "want" h to take 3 parameters but it can only take 2 *)
fun n2comp_rec :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "n2comp_rec g h h' x (0) = g x 0" |
  "n2comp_rec g h h' x (Suc y) = h (h' x y) (n2comp_rec g h h' x y)"

(* The minimization operator \<mu>, yielding one plus the least y such that g x y is nonzero,
   or else yielding 0 if g x y is zero for all y.
   Slightly different than Kleene's formulation just to make it more immediately useful,
   especially when g is a step function yielding a nonzero result when a computation terminates. *)
definition n2comp_mu :: "n2f \<Rightarrow> n2f" where
  "n2comp_mu g x y \<equiv> if \<exists>y. g x y \<noteq> 0 then Suc (LEAST y. g x y \<noteq> 0) else 0"

(* the successor of the result of a partial general-recursive function if it terminates,
   or zero if it does not terminate *)
(* XXX rename n2comp_sfr for step function recursion? *)
definition n2comp_pgr :: "n2f \<Rightarrow> n2f" where
  "n2comp_pgr g x y \<equiv> if n2comp_mu g \<langle>x,y\<rangle> 0 \<noteq> 0 then g x (n2comp_mu g \<langle>x,y\<rangle> 0 - 1) else 0"

(* inductive definition of 2-argument primitive-recursive functions on natural numbers *)
(* XXX rename this pr2 *)
inductive n2pr :: "n2f \<Rightarrow> bool" where
  n2prIni:  "n2pr f" if "n2init f" |      (* the initial functions *)
  n2prSub:  "n2pr f" if "f = n2comp_sub g h1 h2" and "n2pr g" and "n2pr h1" and "n2pr h2" |
  n2prRec:  "n2pr f" if "f = n2comp_rec g h h'" and "n2pr g" and "n2pr h" and "n2pr h'"

(* inductive definition of 2-argument general-recursive total functions on natural numbers *)
(* XXX a more conventional definition would repeat the Ini and Rec rules instead of using n2pr *)
inductive n2gr :: "n2f \<Rightarrow> bool" where
  n2grPr:   "n2gr f" if "n2pr f" |
  n2grSub:  "n2gr f" if "f = n2comp_sub g h1 h2" and "n2gr g" and "n2gr h1" and "n2gr h2" |
  n2grMu:   "n2gr f" if "f = n2comp_mu g" and "n2gr g" and "\<forall>x. \<exists>y. g x y \<noteq> 0"

(* a more traditional "standalone" formulation of general recursion not dependent on n2pr *)
(* XXX rename this tr2 for "total recursive" since it's not fully-general (partial) recursion *)
inductive n2grt :: "n2f \<Rightarrow> bool" where
  n2grtIni:  "n2grt f" if "n2init f" |      (* the initial functions *)
  n2grtSub:  "n2grt f" if "f = n2comp_sub g h1 h2" and "n2grt g" and "n2grt h1" and "n2grt h2" |
  n2prtRec:  "n2grt f" if "f = n2comp_rec g h h'" and "n2grt g" and "n2grt h" and "n2grt h'" |
  n2grtMu:   "n2grt f" if "f = n2comp_mu g" and "n2grt g" and "\<forall>x. \<exists>y. g x y \<noteq> 0"

(* an even-more-general formulation of partial, not just total, general recursion *)
(* XXX should this eventually replace n2gr and n2grt? *)
inductive gr2 :: "n2f \<Rightarrow> bool" where
  gr2Ini:  "gr2 f" if "n2init f" |      (* the initial functions *)
  gr2Sub:  "gr2 f" if "f = n2comp_sub g h1 h2" and "gr2 g" and "gr2 h1" and "gr2 h2" |
  gr2Rec:  "gr2 f" if "f = n2comp_rec g h h'" and "gr2 g" and "gr2 h" and "gr2 h'" |
  gr2Pgr:  "gr2 f" if "f = n2comp_pgr g" and "gr2 g"

subsection "Conditional primitive recursion"

(* function f is conditionally primitive recursive *)
definition n2prc :: "(nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> n2f \<Rightarrow> bool" where
  "n2prc c f \<equiv> \<exists>f'. n2pr f' \<and> (\<forall>x y. c x y \<longrightarrow> f x y = f' x y)"

lemma n2prc_if_n2pr: "n2pr f \<Longrightarrow> n2prc c f"
  using n2prc_def by blast


subsection "Basic primitive-recursive functions on HOL natural numbers"

(* The purpose here is to prove that a bunch of functions are in the n2pr inductive predicate.
   For this development, we for now use the n2f type exclusively for natural-number functions;
   later we'll add the machinery to broaden support to arbitrary codable HOL types. *)

(* the initial functions are primitive recursive *)
lemma n2pr_0: "n2pr (\<lambda>x y. 0)"
  by (rule n2prIni, rule initf0)

lemma n2pr_Suc [simp]: "n2pr (\<lambda>x y. Suc x)"
  by (rule n2prIni, rule initfS)

lemma n2pr_projL [simp]: "n2pr (\<lambda>x y. x)"
  by (rule n2prIni, rule initfL)

lemma n2pr_projR [simp]: "n2pr (\<lambda>x y. y)"
  by (rule n2prIni, rule initfR)

subsubsection "Primitive-recursive function composition rules"

(* function composition by primitive recursion *)
lemma n2comp_primrecI [intro]:
  assumes base: "\<And>x. f x 0 = (g::n2f) x 0" and step: "\<And>x y. f x (Suc y) = h (h' x y) (f x y)"
  shows "f = n2comp_rec g h h'"
proof -
  have "\<And>x y. f x y = n2comp_rec g h h' x y"
  proof -
    fix x y
    show "f x y = n2comp_rec g h h' x y"
    proof (induction y, simp add: base)
      fix y
      assume hyp: "f x y = n2comp_rec g h h' x y"
      have "f x (Suc y) = h (h' x y) (f x y)"
        by (rule step)
      then have "f x (Suc y) = h (h' x y) (n2comp_rec g h h' x y)"
        by (simp add: hyp)
      then show "f x (Suc y) = n2comp_rec g h h' x (Suc y)"
        by (simp)
    qed
  qed
  then show "f = n2comp_rec g h h'"
    by (auto)
qed

(* introduce a primitive-recursive function composed by substitution *)
lemma n2pr_comp_sub: "(\<And>x y. f x y = n2comp_sub g h1 h2 x y) \<Longrightarrow> n2pr g \<Longrightarrow> n2pr h1 \<Longrightarrow> n2pr h2 \<Longrightarrow> n2pr f"
proof -
  assume "\<And>x y. f x y = n2comp_sub g h1 h2 x y"
  then have "\<And>x. f x = n2comp_sub g h1 h2 x" by (auto)
  then have "f = n2comp_sub g h1 h2" by (auto)
  then show "n2pr g \<Longrightarrow> n2pr h1 \<Longrightarrow> n2pr h2 \<Longrightarrow> n2pr f" by (rule n2prSub)
qed

(* introduce primitive recursiveness of a composition based on that of its subcomponents *)
lemma n2pr_comp_subI [intro]: "n2pr g \<Longrightarrow> n2pr h1 \<Longrightarrow> n2pr h2 \<Longrightarrow> n2pr (\<lambda>x y. g (h1 x y) (h2 x y))"
proof -
  assume g: "n2pr g" and h1: "n2pr h1" and h2: "n2pr h2"
  have eq: "\<And>x y. g (h1 x y) (h2 x y) = n2comp_sub g h1 h2 x y" by (simp)
  from eq and g and h1 and h2 show "n2pr (\<lambda>x y. g (h1 x y) (h2 x y))" by (rule n2pr_comp_sub)
qed

lemma n2pr_comp_primrecI: "n2pr g \<Longrightarrow> n2pr h \<Longrightarrow> n2pr h' 
                            \<Longrightarrow> n2pr (n2comp_rec g h h')"
  by (auto intro: n2prRec)

(* a primitive recursive function's arguments s may be permuted (i.e., swapped) *)
lemma n2pr_swap:
  assumes g: "n2pr (\<lambda>x y. f x y)"
  shows "n2pr (\<lambda>x y. f y x)"
proof -
  have "\<And>x y. f y x = n2comp_sub (\<lambda>x y. f x y) (\<lambda>x y. y) (\<lambda>x y. x) x y" by (simp)
  then show "n2pr (\<lambda>x y. f y x)" by (rule n2pr_comp_sub, auto simp: g)
qed

(* trivial common case: taking the successor of y instead of x *)
lemma n2pr_Suc_y [simp]: "n2pr (\<lambda>x y. Suc y)"
  by (rule n2pr_swap, rule n2pr_Suc)

(* from a function f, construct a g that only calls f with copies of g's first argument *)
lemma n2pr_dupx: 
  assumes f: "n2pr f"
  shows "n2pr (\<lambda>x y. f x x)"
proof -
  have "\<And>x y. f x x = n2comp_sub (\<lambda>x y. f x y) (\<lambda>x y. x) (\<lambda>x y. x) x y" by (simp)
  then show "n2pr (\<lambda>x y. f x x)" by (rule n2pr_comp_sub, auto simp: f)
qed

(* all natural-number constant functions are primitive recursive *)
lemma n2pr_const [simp]: "n2pr (\<lambda>x y. n)"
proof (induction n)
  show "n2pr (\<lambda>x y. 0)" by (rule n2pr_0)
next
  fix n
  assume ih: "n2pr (\<lambda>x y. n)"
  have "\<And>x y. Suc n = n2comp_sub (\<lambda>x y. Suc x) (\<lambda>x y. n) (\<lambda>x y. x) x y" by (simp)
  then show "n2pr (\<lambda>x y. Suc n)" by (rule n2pr_comp_sub, auto simp: ih)
qed

(* a convenient automated introduction rules for the successor *)
lemma n2pr_SucI [intro!]: "n2pr f \<Longrightarrow> n2pr (\<lambda>x y. Suc (f x y))"
proof -
  from n2pr_Suc show "n2pr f \<Longrightarrow> n2pr (\<lambda>x y. Suc (f x y))" by (rule n2pr_comp_subI)
qed


subsubsection "Basic natural number arithmetic"

(* addition is primitive recursive *)
lemma n2pr_add [simp]: "n2pr (+)"
proof -
  have sucR: "n2pr (\<lambda>x y. Suc y)" by (rule n2pr_swap, rule n2pr_Suc)
  have "(+) = n2comp_rec (\<lambda>x y. x) (\<lambda>x y. Suc y) (\<lambda>x y. x)" by (auto)
  then show "n2pr (+)" by (elim n2prRec, auto)
qed

lemma n2pr_addI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y + g x y)"
proof -
  from n2pr_add show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y + g x y)" by (rule n2pr_comp_subI)
qed

(* multiplication is primitive recursive *)
lemma n2pr_mul [simp]: "n2pr (*)"
proof -
  have "(*) = n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. x + y) (\<lambda>x y. x)" by (auto)
  then show "n2pr (*)" by (elim n2prRec, auto)
qed

lemma n2pr_mulI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y * g x y)"
proof -
  from n2pr_mul show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y * g x y)" by (rule n2pr_comp_subI)
qed

(* exponentiation is primitive recursive *)
lemma n2pr_exp [simp]: "n2pr (^)"
proof -
  have "(^) = n2comp_rec (\<lambda>x y. 1) (\<lambda>x y. x * y) (\<lambda>x y. x)" by (auto)
  then show "n2pr (^)" by (elim n2prRec, auto)
qed

lemma n2pr_expI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y ^ g x y)"
proof -
  from n2pr_exp show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y ^ g x y)" by (rule n2pr_comp_subI)
qed

(* predecessor is primitive recursive *)
lemma n2pr_pred_y: "n2pr (\<lambda>x y. y - Suc 0)"
proof -
  have "\<And>x y. y - Suc 0 = n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. x) (\<lambda>x y. y) x y"
  proof -
    fix x y
    show "y - Suc 0 = n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. x) (\<lambda>x y. y) x y" by (cases y, auto)
  qed
  then have "(\<lambda>x y. y - Suc 0) = n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. x) (\<lambda>x y. y)" by (auto)
  then show "n2pr (\<lambda>x y. y - Suc 0)" by (elim n2prRec, auto)
qed
lemma n2pr_pred_x: "n2pr (\<lambda>x y. x - Suc 0)"
  by (rule n2pr_swap, rule n2pr_pred_y)

(* subtraction is primitive recursive *)
lemma n2pr_sub [simp]: "n2pr (-)"
proof -
  have "(-) = n2comp_rec (\<lambda>x y. x) (\<lambda>x y. y - Suc 0) (\<lambda>x y. x)" by (auto)
  then show "n2pr (-)" proof (elim n2prRec, auto simp: n2pr_pred_y)
  qed
qed

lemma n2pr_subI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y - g x y)"
proof -
  from n2pr_sub show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y - g x y)" by (rule n2pr_comp_subI)
qed



subsubsection "Natural number comparisons"

(* test for equal to zero *)
lemma n2pr_eq0: "n2pr (\<lambda>x y. \<lbrace>x = 0\<rbrace>)"
proof -
  have eq: "\<And>x. \<lbrace>x = 0\<rbrace> = (1 - x)" by (auto)
  have "\<And>x y. 1 - x = n2comp_sub (-) (\<lambda> x y. 1) (\<lambda> x y. x) x y" by (auto)
  then have "n2pr (\<lambda>x y. 1 - x)" by (rule n2pr_comp_sub, auto)
  then show "n2pr (\<lambda>x y. \<lbrace>x = 0\<rbrace>)" by (simp add: eq)
qed

(* natural number inequalities *)
lemma n2pr_le [simp]: "n2pr (\<lambda>x y. \<lbrace>x \<le> y\<rbrace>)"
proof -
  have "\<And>x y. \<lbrace>x \<le> y\<rbrace> = n2comp_sub (\<lambda>x y. \<lbrace>x = 0\<rbrace>) (\<lambda>x y. x - y) (\<lambda>x y. 0) x y" by (simp)
  then show "n2pr (\<lambda>x y. \<lbrace>x \<le> y\<rbrace>)" by (rule n2pr_comp_sub, auto intro: n2pr_eq0)
qed
lemma n2pr_le_sym: "n2pr (\<lambda>x y. \<lbrace>y \<le> x\<rbrace>)" by (rule n2pr_swap, rule n2pr_le)

lemma n2pr_leI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y \<le> g x y\<rbrace>)"
proof -
  from n2pr_le show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y \<le> g x y\<rbrace>)" by (rule n2pr_comp_subI)
qed

lemma n2pr_eq [simp]: "n2pr (\<lambda>x y. \<lbrace>x = y\<rbrace>)"
proof -
  have "\<And>(x::nat) y. (x = y) = ((x \<le> y) \<and> (y \<le> x))" by (auto)
  then have "\<And>(x::nat) y. \<lbrace>x = y\<rbrace> = \<lbrace>(x \<le> y) \<and> (y \<le> x)\<rbrace>" by (auto)
  then have "\<And>(x::nat) y. \<lbrace>x = y\<rbrace> = \<lbrace>x \<le> y\<rbrace> * \<lbrace>y \<le> x\<rbrace>" by (auto simp: encode_bool_def)
  then have "\<And>x y. \<lbrace>x = y\<rbrace> = n2comp_sub (\<lambda>x y. x * y) (\<lambda>x y. \<lbrace>x \<le> y\<rbrace>) (\<lambda>x y. \<lbrace>y \<le> x\<rbrace>) x y"  by (auto)
  then show "n2pr (\<lambda>x y. \<lbrace>x = y\<rbrace>)" by (rule n2pr_comp_sub, auto simp: n2pr_le_sym)
qed

lemma n2pr_eqI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y = g x y\<rbrace>)"
proof -
  from n2pr_eq show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y = g x y\<rbrace>)" by (rule n2pr_comp_subI)
qed

lemma n2pr_ne [simp]: "n2pr (\<lambda>x y. \<lbrace>x \<noteq> y\<rbrace>)"
proof -
  have "\<And>(x::nat) y. \<lbrace>x \<noteq> y\<rbrace> = n2comp_sub (\<lambda>x y. \<lbrace>x = 0\<rbrace>) (\<lambda>x y. \<lbrace>x = y\<rbrace>) (\<lambda>x y. 0) x y" 
    by (auto simp: encode_bool_def)
  then show "n2pr (\<lambda>x y. \<lbrace>x \<noteq> y\<rbrace>)" by (rule n2pr_comp_sub, auto simp: n2pr_eq0)
qed

lemma n2pr_neI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y \<noteq> g x y\<rbrace>)"
proof -
  from n2pr_ne show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y \<noteq> g x y\<rbrace>)" by (rule n2pr_comp_subI)
qed

lemma n2pr_lt [simp]: "n2pr (\<lambda>x y. \<lbrace>x < y\<rbrace>)"
proof -
  have "\<And>(x::nat) y. \<lbrace>x < y\<rbrace> = n2comp_sub (\<lambda>x y. x * y) (\<lambda>x y. \<lbrace>x \<le> y\<rbrace>) (\<lambda>x y. \<lbrace>x \<noteq> y\<rbrace>) x y" 
    by (auto simp: encode_bool_def)
  then show "n2pr (\<lambda>x y. \<lbrace>x < y\<rbrace>)" by (rule n2pr_comp_sub, auto)
qed
lemma n2pr_lt_sym: "n2pr (\<lambda>x y. \<lbrace>y < x\<rbrace>)" by (rule n2pr_swap, rule n2pr_lt)

lemma n2pr_ltI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y < g x y\<rbrace>)"
proof -
  from n2pr_lt show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>f x y < g x y\<rbrace>)" by (rule n2pr_comp_subI)
qed



subsubsection "Boolean operations in terms of natural numbers"

(* XXX maybe we could simplify some of the above reasoning by moving these up *)

lemma n2pr_not [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>\<not> a x y\<rbrace>)"
proof -
  assume a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)"
  have "\<And>x y. \<lbrace>\<not> a x y\<rbrace> = n2comp_sub (\<lambda>x y. 1 - x) (\<lambda>x y. \<lbrace>a x y\<rbrace>) (\<lambda>x y. x) x y"
    by (auto simp: encode_bool_def)
  then show "n2pr (\<lambda>x y. \<lbrace>\<not> a x y\<rbrace>)" by (rule n2pr_comp_sub, auto intro: a)
qed

lemma n2pr_and [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y \<and> b x y\<rbrace>)"
proof -
  assume a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and b: "n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>)"
  have "\<And>x y. \<lbrace>a x y \<and> b x y\<rbrace> = n2comp_sub (\<lambda>x y. x * y) (\<lambda>x y. \<lbrace>a x y\<rbrace>) (\<lambda>x y. \<lbrace>b x y\<rbrace>) x y"
    by (auto simp: encode_bool_def)
  then show "n2pr (\<lambda>x y. \<lbrace>a x y \<and> b x y\<rbrace>)" by (rule n2pr_comp_sub, auto intro: a b)
qed

lemma n2pr_or [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y \<or> b x y\<rbrace>)"
proof -
  assume a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and b: "n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>)"
  then have "n2pr (\<lambda>x y. \<lbrace>\<not>a x y \<and> \<not>b x y\<rbrace>)" by (auto intro: a b)
  then have "n2pr (\<lambda>x y. \<lbrace>\<not>(\<not>a x y \<and> \<not>b x y)\<rbrace>)" by (rule n2pr_not)
  then show "n2pr (\<lambda>x y. \<lbrace>a x y \<or> b x y\<rbrace>)" by (simp)
qed

(* if/then/else conditionals *)
(* XXX shouldn't be safe intro now given the strong alternative *)
lemma n2pr_if [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. t x y) \<Longrightarrow> n2pr (\<lambda>x y. f x y)
                         \<Longrightarrow> n2pr (\<lambda>x y. if c x y then t x y else f x y)"
proof -
  assume c: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>)" and t: "n2pr (\<lambda>x y. t x y)" and f: "n2pr (\<lambda>x y. f x y)"
  let ?f = "\<lambda>x y. \<lbrace>c x y\<rbrace> * t x y + \<lbrace>\<not> c x y\<rbrace> * f x y"
  have eq: "\<And>x y. ?f x y = (if c x y then t x y else f x y)" by (auto simp: encode_bool_simps)
  from c and t and f have "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace> * t x y + \<lbrace>\<not> c x y\<rbrace> * f x y)" by (auto)
  then show "n2pr (\<lambda>x y. if c x y then t x y else f x y)" by (simp add: eq)
qed

lemma n2pr_if_strong [intro]: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) \<Longrightarrow> n2prc c t \<Longrightarrow> n2prc (\<lambda>x y. \<not>c x y) f \<Longrightarrow>
                        n2pr (\<lambda>x y. if c x y then t x y else f x y)"
proof -
  assume c: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>)" and t: "n2prc c t" and f: "n2prc (\<lambda>x y. \<not>c x y) f"
  from t obtain t' where "n2pr t'" and eqt: "\<And>x y. c x y \<Longrightarrow> t x y = t' x y" using n2prc_def by auto
  from f obtain f' where "n2pr f'" and eqf: "\<And>x y. \<not>c x y \<Longrightarrow> f x y = f' x y" using n2prc_def by auto
  let ?g = "\<lambda>x y. if c x y then t' x y else f' x y"
  have pr: "n2pr ?g" by (simp add: \<open>n2pr f'\<close> \<open>n2pr t'\<close> c n2pr_if)
  have "\<And>x y. (if c x y then t x y else f x y) = ?g x y" by (simp add: eqt eqf)
  then have "(\<lambda>x y. if c x y then t x y else f x y) = ?g" by simp
  then show ?thesis by (simp add: pr)
qed

(* case decomposition of natural numbers 
lemma n2pr_case_nat [intro!]: "n2pr n \<Longrightarrow> n2pr z \<Longrightarrow> n2pr (\<lambda>x y. s (n x y - 1) x y)
                               \<Longrightarrow> n2pr (\<lambda>x y. case n x y of 0 \<Rightarrow> z x y | Suc p \<Rightarrow> s p x y)"
proof -
qed
*)

(* decode is primitive recursive provided the type's in-range test is primitive recursive *)
lemma n2pr_decodeI: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode (t::'a::coding) (n x y)\<rbrace>) 
      \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>decode (n x y)::'a\<rbrace>)"
proof -
  assume n: "n2pr n" and h: "n2pr (\<lambda>x y. \<lbrace>iscode (t::'a::coding) (n x y)\<rbrace>)"
  define inr where "inr \<equiv> \<lambda>x y. iscode (t::'a::coding) (n x y)"
  show "n2pr (\<lambda>x y. \<lbrace>decode (n x y)::'a\<rbrace>)"
  proof (cases "\<forall>x y. inr x y")
    assume "\<forall>x y. inr x y"
    then show "n2pr (\<lambda>x y. \<lbrace>decode (n x y)::'a\<rbrace>)"
      by (simp add: inr_def iscode_encode_decode n)
  next
    assume "\<not>(\<forall>x y. inr x y)"
    then obtain ux uy where undef: "\<not>inr ux uy" by blast
    define u where "u \<equiv> decode (n ux uy)::'a"
    define d where "d \<equiv> \<lambda>x y. if inr x y then \<lbrace>decode (n x y)::'a\<rbrace> else \<lbrace>u\<rbrace>"
    have nd: "n2pr d"
    proof (unfold d_def, intro n2pr_if_strong)
      show "n2pr (\<lambda>x y. \<lbrace>inr x y\<rbrace>)"
        by (simp add: h inr_def)
    next
      define f' where "f' \<equiv> \<lambda>x y. if inr x y then n x y else 0"
      have "n2pr n \<and> (\<forall>x y. inr x y \<longrightarrow> iscode (t::'a::coding) (n x y))"
        by (simp add: inr_def n)
      then show "n2prc inr (\<lambda>x y. \<lbrace>decode (n x y)::'a\<rbrace>)"
        by (metis (no_types, lifting) iscode_encode_decode n2prc_def)
    next
      show "n2prc (\<lambda>x y. \<not> inr x y) (\<lambda>x y. \<lbrace>u\<rbrace>)"
        by (simp add: n2prc_if_n2pr)
    qed
    have deq: "\<And>x y. d x y = \<lbrace>decode (n x y)::'a\<rbrace>"
    proof -
      fix x y
      show "d x y = \<lbrace>decode (n x y)::'a\<rbrace>"
      proof (cases "inr x y")
        show "inr x y \<Longrightarrow> d x y = \<lbrace>decode (n x y)::'a\<rbrace>"
          by (simp add: d_def)
      next
        assume ninr: "\<not> inr x y"
        then have "\<not>iscode (t::'a::coding) (n x y)"
          by (simp add: inr_def)
        then have "decode (n x y) = u"
          using inr_def notcode_decode_eq u_def undef by blast
        then show "d x y = \<lbrace>decode (n x y)::'a\<rbrace>"
          by (simp add: d_def)
      qed
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>decode (n x y)::'a\<rbrace>)"
      using nd by presburger
  qed
qed

(*
lemma n2pr_decode_bool [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>decode (n x y)::bool\<rbrace>)"
proof (intro n2pr_decode)
  assume n: "n2pr n"
  have eq: "\<And>x y. \<lbrace>decode (n x y)::bool\<rbrace> = n x y \<longleftrightarrow> n x y < 2"
    by (meis (full_types) One_nat_def decode_encode encode_bool_false encode_bool_true less_2_cases_iff)
  have "n2pr (\<lambda>x y. \<lbrace>n x y < 2\<rbrace>)"
    by (auto simp: n)
  then show "n2pr (\<lambda>x y. \<lbrace>\<lbrace>decode (n x y)::bool\<rbrace> = n x y\<rbrace>)"
    by (simp add: eq)
qed
*)

(* a class of types whose in-range test function is primitive recursive:
   the vacuous precondition is merely to bind the type t of iscode *)
class n2pr_coding = coding +
  assumes n2pr_coding_iscode: "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
begin

definition iscode_enc :: "'a \<Rightarrow> n2f" where
  "iscode_enc t x y \<equiv> \<lbrace>iscode t x\<rbrace>"

end

lemma n2pr_coding_decodeI [intro]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>decode (n x y)::'a::n2pr_coding\<rbrace>)"
proof (intro n2pr_decodeI)
  assume n: "n2pr n"
  fix t
  show "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode (t::'a) (n x y)\<rbrace>)"
    by (metis (no_types, lifting) ext encode_eqE2 iscode_encode_decode n2pr_comp_subI
        n2pr_coding_iscode)
qed

lemma n2pr_coding_rangeI [intro]:
  assumes n: "n2pr n"
  shows "n2pr (\<lambda>x y. \<lbrace>n x y \<in> range (encode::('a :: n2pr_coding) \<Rightarrow> nat)\<rbrace>)"
proof -
  fix t
  have eq: "\<And>x y. n x y \<in> range (encode::'a \<Rightarrow> nat) = iscode (t::'a) (n x y)"
    by (simp add: iscode_def)
  have "n2pr (\<lambda>x y. \<lbrace>iscode (t::'a) x\<rbrace>)"
    using iscode_def n2pr_coding_iscode by blast
  then have "n2pr (\<lambda>x y. \<lbrace>iscode (t::'a) (n x y)\<rbrace>)"
    using n n2pr_swap by blast
  then show "n2pr (\<lambda>x y. \<lbrace>n x y \<in> range (encode::'a \<Rightarrow> nat)\<rbrace>)"
    by (simp add: eq)
qed


(* can't (yet) figure out subtyping in order to make bicoding a subtype of n2pr_coding
context bicoding
begin

lemma n2pr_iscode_bicoding: "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
proof -
  have "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>True\<rbrace>)" by simp
  then show "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
    by (simp add: encode_decode_bij iscode_encode_decode)
qed

subclass n2pr_coding .

end
*)

lemma n2pr_iscode_bicoding: "iscode (t::'a::bicoding) x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
proof -
  have "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>True\<rbrace>)" by simp
  then show "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
    by (simp add: encode_decode_bij iscode_encode_decode)
qed

instantiation nat :: n2pr_coding
begin
instance proof qed (rule n2pr_iscode_bicoding)
end

instantiation bool :: n2pr_coding
begin

lemma n2pr_iscode_bool: "iscode (t::bool) x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
proof -
  have "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>x \<le> 1\<rbrace>)"
    by (simp add: n2pr_leI)
  then show "iscode t x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
    using iscode_bool_le1 by auto
qed

instance proof qed (rule n2pr_iscode_bool)
end


subsection "Primitive recursiveness of HOL function compositions"

lemma n2pr_comp1I: "n2pr (\<lambda>x y. \<lbrace>g (decode x)\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>h x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>g (h x y)\<rbrace>)"
proof -
  assume g: "n2pr (\<lambda>x y. \<lbrace>g (decode x)\<rbrace>)" and h: "n2pr (\<lambda>x y. \<lbrace>h x y\<rbrace>)"
  define g_enc where "g_enc \<equiv> \<lambda>x y::nat. \<lbrace>g (decode x)\<rbrace>"
  have "\<And>x y. \<lbrace>g (h x y)\<rbrace> = g_enc \<lbrace>h x y\<rbrace> 0"
    by (simp add: decode_encode g_enc_def)
  have "n2pr (\<lambda>x y. \<lbrace>g (decode \<lbrace>h x y\<rbrace>)\<rbrace>)"
    using g h n2pr_comp_subI by blast
  then show "n2pr (\<lambda>x y. \<lbrace>g (h x y)\<rbrace>)"
    by (simp add: decode_encode)
qed

lemma n2pr_comp2I: "n2pr (\<lambda>x y. \<lbrace>g (decode x) (decode y)\<rbrace>) \<Longrightarrow>
                    n2pr (\<lambda>x y. \<lbrace>h1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>h2 x y\<rbrace>)
                    \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>g (h1 x y) (h2 x y)\<rbrace>)"
proof -
  assume g: "n2pr (\<lambda>x y. \<lbrace>g (decode x) (decode y)\<rbrace>)" and
         h1: "n2pr (\<lambda>x y. \<lbrace>h1 x y\<rbrace>)" and h2: "n2pr (\<lambda>x y. \<lbrace>h2 x y\<rbrace>)"
  define g_enc where "g_enc \<equiv> \<lambda>x y::nat. \<lbrace>g (decode x) (decode y)\<rbrace>"
  have "\<And>x y. \<lbrace>g (h1 x y) (h2 x y)\<rbrace> = g_enc \<lbrace>h1 x y\<rbrace> \<lbrace>h2 x y\<rbrace>"
    by (simp add: decode_encode g_enc_def)
  have "n2pr (\<lambda>x y. \<lbrace>g (decode \<lbrace>h1 x y\<rbrace>) (decode \<lbrace>h2 x y\<rbrace>)\<rbrace>)"
    using g h1 h2 n2pr_comp_subI by blast
  then show "n2pr (\<lambda>x y. \<lbrace>g (h1 x y) (h2 x y)\<rbrace>)"
    by (simp add: decode_encode)
qed

lemma n2pr_fun_compI: "n2pr (\<lambda>x y. \<lbrace>f (decode x)\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>g (decode x)\<rbrace>) \<Longrightarrow>
                       n2pr (\<lambda>x y. \<lbrace>h x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(f \<circ> g) (h x y)\<rbrace>)"
proof -
  assume f: "n2pr (\<lambda>x y. \<lbrace>f (decode x)\<rbrace>)" and g: "n2pr (\<lambda>x y. \<lbrace>g (decode x)\<rbrace>)" and 
         h: "n2pr (\<lambda>x y. \<lbrace>h x y\<rbrace>)"
  have "n2pr (\<lambda>x y. \<lbrace>g (decode \<lbrace>h x y\<rbrace>)\<rbrace>)"
    using g h n2pr_comp_subI by blast
  then have "n2pr (\<lambda>x y. \<lbrace>g (h x y)\<rbrace>)"
    by (simp add: decode_encode)
  then have "n2pr (\<lambda>x y. \<lbrace>f (decode \<lbrace>g (h x y)\<rbrace>)\<rbrace>)"
    using f by auto
  then have "n2pr (\<lambda>x y. \<lbrace>f (g (h x y))\<rbrace>)"
    by (simp add: decode_encode)
  then show "n2pr (\<lambda>x y. \<lbrace>(f \<circ> g) (h x y)\<rbrace>)"
    by simp
qed

lemma n2pr_fun_compowI: "n2pr (\<lambda>x y. \<lbrace>g (decode y)::'a::coding\<rbrace>) \<Longrightarrow> n2pr n \<Longrightarrow>
                         n2pr (\<lambda>x y. \<lbrace>h x y::'a::coding\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(g ^^ (n x y)) (h x y)\<rbrace>)"
proof -
  assume g: "n2pr (\<lambda>x y. \<lbrace>g (decode y)\<rbrace>)" and n: "n2pr n" and h: "n2pr (\<lambda>x y. \<lbrace>h x y\<rbrace>)"
  define f where "f \<equiv> n2comp_rec (\<lambda>x y. x) (\<lambda>x y. \<lbrace>g (decode y)\<rbrace>) (\<lambda>x y. 0)"
  have fpr: "n2pr f"
    by (simp add: f_def g n2pr_comp_primrecI)
  have "\<And>x y i. \<lbrace>(g ^^ i) (h x y)\<rbrace> = f \<lbrace>h x y\<rbrace> i"
  proof -
    fix x y i
    show "\<lbrace>(g ^^ i) (h x y)\<rbrace> = f \<lbrace>h x y\<rbrace> i"
    proof (induction i)
      show "\<lbrace>(g ^^ 0) (h x y)\<rbrace> = f \<lbrace>h x y\<rbrace> 0"
        by (simp add: f_def)
    next
      fix i
      assume ih: "\<lbrace>(g ^^ i) (h x y)\<rbrace> = f \<lbrace>h x y\<rbrace> i"
      then show "\<lbrace>(g ^^ Suc i) (h x y)\<rbrace> = f \<lbrace>h x y\<rbrace> (Suc i)"
        by (metis comp_apply decode_encode f_def funpow.simps(2) n2comp_rec.simps(2))
    qed
  qed
  then show "n2pr (\<lambda>x y. \<lbrace>(g ^^ n x y) (h x y)\<rbrace>)"
    using fpr h n by auto
qed


subsubsection "More natural number arithmetic"

(* pairwise maximum and minimum *)
lemma n2pr_max: "n2pr (max)"
proof -
  have eq: "\<And>(x::nat) (y::nat). max x y = (if x \<le> y then y else x)"
  proof -
    fix x y
    show "max (x::nat) (y::nat) = (if x \<le> y then y else x)"
      by (cases "x \<le> y", auto)
  qed
  then have "(\<lambda>(x::nat) (y::nat). max x y) = (\<lambda>x y. if x \<le> y then y else x)" by (simp)
  then have eq: "(max :: nat \<Rightarrow> nat \<Rightarrow> nat) = (\<lambda>x y. if x \<le> y then y else x)" by (simp)
  have "n2pr (\<lambda>x y. if x \<le> y then y else x)" by (auto)
  then show "n2pr (max)" by (simp add: eq)
qed

lemma n2pr_maxI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. max (f x y) (g x y))"
proof -
  from n2pr_max show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. max (f x y) (g x y))" by (rule n2pr_comp_subI)
qed

lemma n2pr_min: "n2pr (min)"
proof -
  have eq: "\<And>(x::nat) (y::nat). min x y = (if x \<le> y then x else y)"
  proof -
    fix x y
    show "min (x::nat) (y::nat) = (if x \<le> y then x else y)"
      by (cases "x \<le> y", auto)
  qed
  then have "(\<lambda>(x::nat) (y::nat). min x y) = (\<lambda>x y. if x \<le> y then x else y)" by (simp)
  then have eq: "(min :: nat \<Rightarrow> nat \<Rightarrow> nat) = (\<lambda>x y. if x \<le> y then x else y)" by (simp)
  have "n2pr (\<lambda>x y. if x \<le> y then x else y)" by (auto)
  then show "n2pr (min)" by (simp add: eq)
qed

lemma n2pr_minI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. min (f x y) (g x y))"
proof -
  from n2pr_min show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. min (f x y) (g x y))" by (rule n2pr_comp_subI)
qed


(* remainder/modulus *)
(* XXX only after proving this discovered existing mod_Suc lemma, which might simplify this a lot *)
lemma n2pr_mod [simp]: "n2pr (mod)"
proof -
  let ?i = "\<lambda>x y. \<lbrace>Suc y < x \<or> x = 0\<rbrace>"
  let ?m = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. ?i x y + y * ?i x y) (\<lambda>x y. x)"

  (* the indicator function ?i, in the way Isabelle wants to expand it, is primitive recursive *)
  have pri: "n2pr (\<lambda>x y. \<lbrace>Suc y < x \<or> x = 0\<rbrace> + y * \<lbrace>Suc y < x \<or> x = 0\<rbrace>)"
    by (auto)

  (* the function ?m correctly computes y mod x *)
  have "\<And>x y. y mod x = ?m x y"
  proof -
    fix x y
    show "y mod x = ?m x y"
    proof (cases "0 < x")

      (* normal case of nonzero modulus *)
      assume [simp]: "0 < (x::nat)"
      show "y mod x = ?m x y"
      proof (induction y)
        show "0 mod x = ?m x 0" by (simp)
      next
        fix y
        assume ih: "y mod x = ?m x y"
        from ih have eq: "y mod x = ?m x y" by (simp)

        have "y mod x < x" by (simp)
        have "Suc (y mod x) \<le> x" by (simp add: Suc_le_eq)
        then have le: "Suc (?m x y) \<le> x" by (simp add: eq)

        have suc: "Suc (?m x y) mod x = ?m x (Suc y)"
        proof (cases "Suc (?m x y) < x")
          assume "Suc (?m x y) < x"
          then show "Suc (?m x y) mod x = ?m x (Suc y)" by (simp add: encode_bool_simps)
        next
          assume "\<not> Suc (?m x y) < x"
          with le have eqx: "Suc (?m x y) = x" by (auto)
          from eqx have l0: "Suc (?m x y) mod x = 0" by (simp)
          from eqx have i: "?i x (?m x y) = 0" by (auto)
          have r0: "?m x (Suc y) = 0" by (auto simp: i)
          from l0 and r0 show "Suc (?m x y) mod x = ?m x (Suc y)" by (simp)
        qed

        have "(y mod x + 1) mod x = (y + 1) mod x" by (rule mod_add_left_eq)
        then have "Suc (y mod x) mod x = (Suc y) mod x" by (simp)
        then have "(Suc y) mod x = Suc (y mod x) mod x" by (rule sym)
        then have "(Suc y) mod x = Suc (?m x y) mod x" by (simp add: eq)
        then show "(Suc y) mod x = ?m x (Suc y)" by (simp add: suc)
      qed
    next
      (* corner case of zero modulus *)
      assume "\<not> 0 < x"
      then have x0: "0 = (x::nat)" by (simp)
      then have i: "?i x (?m x y) = 1" by (auto)
      have "?m x y = y"
      proof (induction y, auto)
        fix y
        show "?m x y = y \<Longrightarrow> \<lbrace>Suc y < x \<or> x = 0\<rbrace> + y * \<lbrace>Suc y < x \<or> x = 0\<rbrace> = Suc y"
          by (simp add: x0 encode_bool_simps)
      qed
      then have "y mod 0 = ?m x y" by (simp)
      then show "y mod x = ?m x y" by (simp add: x0)
    qed
  qed
  then have "(\<lambda>x y. y mod x) = ?m" by (simp)
  then have "n2pr (\<lambda>x y. y mod x)"
    by (elim n2prRec, auto intro: pri)
  then have "n2pr (\<lambda>x y. x mod y)"
    by (rule n2pr_swap)
  then show "n2pr (mod)" .
qed

lemma n2pr_modI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y mod g x y)"
proof -
  from n2pr_mod show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y mod g x y)" by (rule n2pr_comp_subI)
qed

(* division *)
lemma n2pr_div: "n2pr (div)"
proof -
  let ?d = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. x + y) (\<lambda>x y. \<lbrace>Suc y mod x = 0\<rbrace>)"
  have "\<And>x y. y div x = ?d x y"
  proof -
    fix x y
    show "y div x = ?d x y"
    proof (induction y, auto)
      fix y
      assume ih: "y div x = ?d x y"
      show "Suc y div x = \<lbrace>Suc y mod x = 0\<rbrace> + ?d x y"
      proof (cases "Suc y mod x = 0", simp add: encode_bool_simps)
        assume "Suc y mod x = 0"
        then have "Suc y div x = Suc (y div x)" by (simp add: div_Suc)
        then show "Suc y div x = Suc (?d x y)" by (simp add: ih)
      next
        assume nz: "Suc y mod x \<noteq> 0"
        then have "Suc y div x = y div x" by (simp add: div_Suc )
        then have "Suc y div x = ?d x y" by (simp add: ih)
        then show "Suc y div x = \<lbrace>Suc y mod x = 0\<rbrace> + ?d x y" by (simp add: nz encode_bool_simps)
      qed
    qed
  qed
  then have "(\<lambda>x y. y div x) = ?d" by (simp)
  then have "n2pr (\<lambda>x y. y div x)"
    by (elim n2prRec, auto)
  then have "n2pr (\<lambda>x y. x div y)"
    by (rule n2pr_swap)
  then show "n2pr (div)" .
qed

lemma n2pr_divI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y div g x y)"
proof -
  from n2pr_div show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. f x y div g x y)" by (rule n2pr_comp_subI)
qed

(* square root *)
lemma n2pr_sqrtI [intro!]: "n2pr a \<Longrightarrow> n2pr (\<lambda>x y. floor_sqrt (a x y))"
proof -
  assume a: "n2pr a"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. max x y) (\<lambda>x y. if (Suc y)\<^sup>2 \<le> x then Suc y else 0)"

  have feq: "\<And>x. ?f x x = floor_sqrt x"
  proof -
    fix x
    let ?r = "floor_sqrt x"

    (* prove that ?f finds and "locks in" the square-root of x at iteration y = r *)
    have fr: "\<And>y. ?r \<le> y \<Longrightarrow> ?f x y = ?r"
    proof -
      fix y
        (* strengthen our induction hypothesis a bit *)
      have "(?f x y \<le> ?r) \<and> (?r \<le> y \<longrightarrow> ?f x y = ?r)"
      proof (induction y, simp)
        fix y
        assume ih: "(?f x y \<le> ?r) \<and> (?r \<le> y \<longrightarrow> ?f x y = ?r)"
        from ih have fle: "?f x y \<le> ?r" by (simp)
        from ih have feq: "?r \<le> y \<Longrightarrow> ?f x y = ?r" by (simp)
        have lex: "?r\<^sup>2 \<le> x" by (rule floor_sqrt_power2_le)
        show "(?f x (Suc y) \<le> ?r) \<and> (?r \<le> (Suc y) \<longrightarrow> ?f x (Suc y) = ?r)"
        proof (cases "Suc y \<le> ?r")
          assume le: "Suc y \<le> ?r"
          then have lersq: "(Suc y)\<^sup>2 \<le> ?r\<^sup>2" by (simp)
          from lersq and lex have "(Suc y)\<^sup>2 \<le> x" by (rule le_trans)
          then have eqmax: "?f x (Suc y) = max (Suc y) (?f x y)" by (simp)
          with fle and le have lesuc: "?f x (Suc y) \<le> ?r" by (auto)
          have eqsuc: "?r \<le> Suc y \<longrightarrow> ?f x (Suc y) = ?r"
          proof (intro impI)
            assume "?r \<le> Suc y"
            with le have eq: "?r = Suc y" by (simp)
            with fle and eqmax show "?f x (Suc y) = ?r" by (auto)
          qed
          with fle show "(?f x (Suc y) \<le> ?r) \<and> (?r \<le> (Suc y) \<longrightarrow> ?f x (Suc y) = ?r)" by (auto)
        next
          assume rne: "\<not> Suc y \<le> ?r"
          have nlex: "\<not> (Suc y)\<^sup>2 \<le> x"
          proof (cases "(Suc y)\<^sup>2 \<le> x", simp)
            assume "(Suc y)\<^sup>2 \<le> x"
            then have "floor_sqrt ((Suc y)\<^sup>2) \<le> ?r" by (rule mono_floor_sqrt')
            then have "Suc y \<le> ?r" by (simp)
            with rne show "False" by (auto)
          qed
          then have "?f x (Suc y) = max (0) (?f x y)" by (simp)
          then have eq: "?f x (Suc y) = ?f x y" by (simp)
          with ih and rne show "(?f x (Suc y) \<le> ?r) \<and> (?r \<le> (Suc y) \<longrightarrow> ?f x (Suc y) = ?r)" by (auto)
        qed
      qed
      then show "?r \<le> y \<Longrightarrow> ?f x y = ?r" by (simp)
    qed

    (* now we just need to invoke the discrete square-root finder with a sufficiently large y *)
    have lesq: "\<And>r::nat. r \<le> r\<^sup>2" by (simp add: power2_eq_square)
    have rlersq: "?r \<le> ?r\<^sup>2" by (rule lesq)
    have rsqlex: "?r\<^sup>2 \<le> x" by (rule floor_sqrt_power2_le)
    from rlersq and rsqlex have "?r \<le> x" by (rule le_trans)
    then show "?f x x = ?r" by (rule fr)
  qed

  (* show that ?f is primitive recursive *)
  have "?f = ?f" by (simp)
  then have f: "n2pr ?f"
    by (elim n2prRec, auto)
  from f and a and a have "n2pr (\<lambda>x y. ?f (a x y) (a x y))" by (rule n2pr_comp_subI)
  then show "n2pr (\<lambda>x y. floor_sqrt (a x y))" by (simp add: feq)
qed



subsection "Cantor pairings"

lemma n2pr_cpair: "n2pr (cpair)"
  unfolding cpair_def
  by (auto)

lemma n2pr_cpairI [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<langle>f x y,g x y\<rangle>)"
proof -
  from n2pr_cpair show "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. \<langle>f x y,g x y\<rangle>)" by (rule n2pr_comp_subI)
qed

lemma n2pr_cpzwI: "n2pr f \<Longrightarrow> n2pr (\<lambda>x y. cpzw (f x y))"
  unfolding cpzw_def by (auto)

lemma n2pr_cpwtI: "n2pr f \<Longrightarrow> n2pr (\<lambda>x y. cpwt (f x y))"
  unfolding cpwt_def by (auto)

lemma n2pr_cpyI [intro!]: "n2pr f \<Longrightarrow> n2pr (\<lambda>x y. cpy (f x y))"
  unfolding cpy_def by (auto intro: n2pr_cpzwI n2pr_cpwtI)

lemma n2pr_cpxI [intro!]: "n2pr f \<Longrightarrow> n2pr (\<lambda>x y. cpx (f x y))"
  unfolding cpx_def by (auto intro: n2pr_cpzwI)



subsubsection "Product types based on pairings"

lemma n2pr_Pair [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>) 
                           \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(a x y, b x y)\<rbrace>)"
  unfolding encode_prod_def by (auto)

lemma n2pr_fst [intro!]: "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fst (p x y)\<rbrace>)"
proof -
  assume "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>)"
  then have "n2pr (\<lambda>x y. cpx \<lbrace>p x y\<rbrace>)" by (auto)
  then show "n2pr (\<lambda>x y. \<lbrace>fst (p x y)\<rbrace>)" by (simp add: encode_prod_def)
qed

lemma n2pr_snd [intro!]: "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>snd (p x y)\<rbrace>)"
proof -
  assume "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>)"
  then have "n2pr (\<lambda>x y. cpy \<lbrace>p x y\<rbrace>)" by (auto)
  then show "n2pr (\<lambda>x y. \<lbrace>snd (p x y)\<rbrace>)" by (simp add: encode_prod_def)
qed


subsubsection "Option types"

(*
lemma n2pr_option_case [intro!]: 
  assumes a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and n: "n2pr (\<lambda>x y. \<lbrace>n x y\<rbrace>)" and 
          s: "n2pr (\<lambda>xy z. \<lbrace>s (decode (cpx xy)) (decode (cpy xy)) z\<rbrace>)" 
  shows "n2pr (\<lambda>x y. \<lbrace>case a x y of None \<Rightarrow> n x y | Some z \<Rightarrow> s \<langle>x,y\<rangle> \<lbrace>z\<rbrace>\<rbrace>)"
proof -
qed
*)


subsection "Bounded quantifiers"

lemma n2pr_ball_ltI [intro!]:
  assumes b: "n2pr b" and p: "n2pr (\<lambda>xy z. \<lbrace>p (cpx xy) (cpy xy) z\<rbrace>)"
  shows "n2pr (\<lambda>x y. \<lbrace>\<forall>z<b x y. p x y z\<rbrace>)"
proof -
  define p2 where "p2 \<equiv> \<lambda>xy z. p (cpx xy) (cpy xy) z"
  have p2: "n2pr (\<lambda>xy z. \<lbrace>p2 xy z\<rbrace>)"
    by (simp add: p p2_def)

  define f where "f \<equiv> n2comp_rec (\<lambda>x y. 1) (\<lambda>x y. x*y) (\<lambda>xy z. \<lbrace>p2 xy z\<rbrace>)"
  have "\<And>x y b. f \<langle>x,y\<rangle> b = \<lbrace>\<forall>z<b. p x y z\<rbrace>"
  proof -
    fix x y b
    show "f \<langle>x,y\<rangle> b = \<lbrace>\<forall>z<b. p x y z\<rbrace>"
    proof (induction b)
      show "f \<langle>x,y\<rangle> 0 = \<lbrace>\<forall>z<0. p x y z\<rbrace>"
        by (simp add: encode_bool_true f_def)
    next
      fix b
      show "f \<langle>x,y\<rangle> b = \<lbrace>\<forall>z<b. p x y z\<rbrace> \<Longrightarrow> f \<langle>x,y\<rangle> (Suc b) = \<lbrace>\<forall>z<Suc b. p x y z\<rbrace>"
        by (smt (verit, del_insts) All_less_Suc cpair_cpx_simp cpair_cpy_simp encode_boolI f_def lambda_one mult_eq_0_iff
            n2comp_rec.simps(2) p2_def)
    qed
  qed
  have f: "n2pr f"
    by (simp add: f_def n2pr_comp_primrecI p2)
  then show "n2pr (\<lambda>x y. \<lbrace>\<forall>z<b x y. p x y z\<rbrace>)"
  proof -
    have "\<forall>n na. \<lbrace>\<forall>nb<b n na. p n na nb\<rbrace> = n2comp_sub f cpair b n na"
      by (simp add: \<open>\<And>y x b. f \<langle>x,y\<rangle> b = \<lbrace>\<forall>z<b. p x y z\<rbrace>\<close>)
    then show ?thesis
      using f b n2pr_comp_sub n2pr_cpair by moura
  qed
qed

lemma n2pr_bex_ltI [intro!]: 
  assumes b: "n2pr b" and p: "n2pr (\<lambda>xy z. \<lbrace>p (cpx xy) (cpy xy) z\<rbrace>)"
  shows "n2pr (\<lambda>x y. \<lbrace>\<exists>z<b x y. p x y z\<rbrace>)"
proof -
  from p have np: "n2pr (\<lambda>xy z. \<lbrace>\<not> p (cpx xy) (cpy xy) z\<rbrace>)"
    by (simp add: n2pr_not)
  from b and np have "n2pr (\<lambda>x y. \<lbrace>\<forall>z<b x y. \<not> p x y z\<rbrace>)"
    by (rule n2pr_ball_ltI)
  then have "n2pr (\<lambda>x y. \<lbrace>\<not>(\<exists>z<b x y. p x y z)\<rbrace>)"
    by linarith
  then have "n2pr (\<lambda>x y. \<lbrace>\<not>\<not>(\<exists>z<b x y. p x y z)\<rbrace>)"
    by fastforce
  then show "n2pr (\<lambda>x y. \<lbrace>\<exists>z<b x y. p x y z\<rbrace>)"
    by (simp)
qed

lemma n2pr_ball_leI [intro!]:
  assumes b: "n2pr b" and p: "n2pr (\<lambda>xy z. \<lbrace>p (cpx xy) (cpy xy) z\<rbrace>)"
  shows "n2pr (\<lambda>x y. \<lbrace>\<forall>z\<le>b x y. p x y z\<rbrace>)"
proof -
  have eq: "\<And>x y. (\<forall>z<Suc (b x y). p x y z) = (\<forall>z\<le>b x y. p x y z)"
    by (simp add: less_Suc_eq_le)
  have "n2pr (\<lambda>x y. \<lbrace>\<forall>z<Suc (b x y). p x y z\<rbrace>)"
    by (simp add: b n2pr_SucI n2pr_ball_ltI p)
  then show "n2pr (\<lambda>x y. \<lbrace>\<forall>z\<le>b x y. p x y z\<rbrace>)"
    by (simp add: eq)
qed

lemma n2pr_bex_leI [intro!]: 
  assumes b: "n2pr b" and p: "n2pr (\<lambda>xy z. \<lbrace>p (cpx xy) (cpy xy) z\<rbrace>)"
  shows "n2pr (\<lambda>x y. \<lbrace>\<exists>z\<le>b x y. p x y z\<rbrace>)"
proof -
  have eq: "\<And>x y. (\<exists>z<Suc (b x y). p x y z) = (\<exists>z\<le>b x y. p x y z)"
    by (simp add: less_Suc_eq_le)
  have "n2pr (\<lambda>x y. \<lbrace>\<exists>z<Suc (b x y). p x y z\<rbrace>)"
    by (simp add: b n2pr_SucI n2pr_bex_ltI p)
  then show "n2pr (\<lambda>x y. \<lbrace>\<exists>z\<le>b x y. p x y z\<rbrace>)"
    by (simp add: eq)
qed


subsection "Bounded minimization"

definition mub :: "n2f \<Rightarrow> n2f" where
  "mub f x b \<equiv> if \<exists>y<b. f x y \<noteq> 0 then Suc (LEAST y. f x y \<noteq> 0) else 0"

lemma mub0I: "\<forall>y<b. f x y = 0 \<Longrightarrow> mub f x b = 0"
  by (meson mub_def)

lemma mubSucI:
  assumes y: "f x y \<noteq> 0" and b: "y < b" and lt: "\<forall>z<y. f x z = 0"
  shows "mub f x b = Suc y"
proof -
  have "y = (LEAST y. f x y \<noteq> 0)"
    by (metis (mono_tags, lifting) Least_equality linorder_not_le lt y)
  then show "mub f x b = Suc y"
    using b mub_def y by presburger
qed

lemma mub0E: "mub f x b = 0 \<Longrightarrow> (\<forall>y<b. f x y = 0 \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis mub_def nat.simps(3))

lemma mubSucE: 
  assumes eq: "mub f x b = Suc y" and h: "y < b \<Longrightarrow> f x y \<noteq> 0 \<Longrightarrow> \<forall>z<y. f x z = 0 \<Longrightarrow> P"
  shows "P"
proof -
  have b: "y < b"
    by (smt (verit, ccfv_threshold) Zero_not_Suc eq less_trans_Suc mub_def not_less_Least not_less_eq)
  have y: "f x y \<noteq> 0"
    by (smt (verit, ccfv_SIG) LeastI_ex Suc_inject eq mub_def old.nat.distinct(2))
  have lt: "\<forall>z<y. f x z = 0"
    by (smt (verit) Zero_not_Suc diff_Suc_1' eq mub_def not_less_Least)
  from b and y and lt show "P" by (rule h)
qed

lemma mub_eq0: "\<forall>y. f x y = 0 \<Longrightarrow> mub f x b = 0"
  by (simp add: mub_def)

lemma mub_ne0: "f x y \<noteq> 0 \<Longrightarrow> y < b \<Longrightarrow> f x (mub f x b - 1) \<noteq> 0"
  by (metis (mono_tags, lifting) LeastI diff_Suc_1 mub_def)

lemma mub_lt: "\<forall>y < mub f x b - 1. f x y = 0"
  by (smt (verit, del_insts) diff_Suc_1 diff_is_0_eq' less_zeroE mub_def not_less_Least zero_le)

lemma n2pr_mub [intro]:
  assumes pre: "n2pr e"
  shows "n2pr (mub e)"
proof -
  define g where "g::n2f \<equiv> \<lambda>x y. 0"
  define h where "h::n2f \<equiv> \<lambda>x y. if y \<noteq> 0 then y else x"
  define h' where "h'::n2f \<equiv> \<lambda>x y. if e x y \<noteq> 0 then Suc y else 0"
  define f where "f \<equiv> n2comp_rec g h h'"
  have eq: "\<And>x b. f x b = mub e x b"
  proof -
    fix x b
    show "f x b = mub e x b"
    proof (induction b)
      show "f x 0 = mub e x 0"
        by (simp add: f_def g_def mub_def)
    next
      fix b
      assume ih: "f x b = mub e x b"
      show "f x (Suc b) = mub e x (Suc b)"
      proof (cases "mub e x b = 0")
        show "mub e x b \<noteq> 0 \<Longrightarrow> f x (Suc b) = mub e x (Suc b)"
          by (metis (lifting) ih f_def h_def less_Suc_eq mub_def n2comp_rec.simps(2))
      next
        assume "mub e x b = 0"
        show "f x (Suc b) = mub e x (Suc b)"
        proof (cases "e x b = 0")
          show "e x b = 0 \<Longrightarrow> f x (Suc b) = mub e x (Suc b)"
            using f_def h'_def h_def ih less_Suc_eq mub_def by fastforce
        next
          show "e x b \<noteq> 0 \<Longrightarrow> f x (Suc b) = mub e x (Suc b)"
            by (smt (verit, best) f_def h'_def h_def ih lessI mubSucI mub_def n2comp_rec.simps(2) nat.distinct(1))
        qed
      qed
    qed
  qed
  have prg: "n2pr g" by (simp add: g_def)
  have prh: "n2pr h" by (auto simp: h_def)
  have prh': "n2pr h'" by (auto simp: h'_def pre)
  from prg prh prh' have pf: "n2pr f" by (simp add: f_def n2pr_comp_primrecI)
  show "n2pr (mub e)" using eq pf by presburger
qed

lemma n2pr_mubI [intro!]: "n2pr f \<Longrightarrow> n2pr X \<Longrightarrow> n2pr Y \<Longrightarrow> n2pr (\<lambda>x y. mub f (X x y) (Y x y))"
  by (simp add: n2pr_comp_subI n2pr_mub)

(* relationship of bounded mu to unbounded mu operator *)
lemma mub_mu: "\<forall>x. \<exists>y. f x y \<noteq> 0 \<Longrightarrow> \<forall>x. \<exists>b. mub f x b = n2comp_mu f x y'"
  by (metis mub_def n2comp_mu_def not_less_less_Suc_eq)



subsection "General recursion"

(* introduce primitive recursiveness of a composition based on that of its subcomponents *)



(* The purpose here is to prove that a bunch of functions are in the n2pr inductive predicate.
   For this development, we for now use the n2f type exclusively for natural-number functions;
   later we'll add the machinery to broaden support to arbitrary codable HOL types. *)

(* the initial functions *)
lemma n2gr_0: "n2gr (\<lambda>x y. 0)" by (simp add: n2grPr)
lemma n2gr_Suc [simp]: "n2gr (\<lambda>x y. Suc x)" by (simp add: n2grPr)
lemma n2gr_projL [simp]: "n2gr (\<lambda>x y. x)" by (simp add: n2grPr)
lemma n2gr_projR [simp]: "n2gr (\<lambda>x y. y)" by (simp add: n2grPr)

(* function composition *)
lemma n2gr_comp_sub: "(\<And>x y. f x y = n2comp_sub g h1 h2 x y) \<Longrightarrow> n2gr g \<Longrightarrow> n2gr h1 \<Longrightarrow> n2gr h2 \<Longrightarrow> n2gr f"
  using n2grSub by presburger
lemma n2gr_comp_subI [intro]: "n2gr g \<Longrightarrow> n2gr h1 \<Longrightarrow> n2gr h2 \<Longrightarrow> n2gr (\<lambda>x y. g (h1 x y) (h2 x y))"
  using n2comp_sub.simps n2grSub by presburger
(*
lemma n2gr_comp_primrecI: "n2gr g \<Longrightarrow> n2gr h \<Longrightarrow> n2gr h' \<Longrightarrow> n2gr (n2comp_rec g h h')"
*)
lemma n2gr_swap: "n2gr (\<lambda>x y. f x y) \<Longrightarrow> n2gr (\<lambda>x y. f y x)"
  using n2gr_comp_subI n2gr_projL n2gr_projR by blast
lemma n2gr_Suc_y [simp]: "n2gr (\<lambda>x y. Suc y)" by (simp add: n2grPr)
lemma n2gr_dupx: "n2gr f \<Longrightarrow> n2gr (\<lambda>x y. f x x)" using n2gr_comp_subI n2gr_projL by blast
lemma n2gr_const [simp]: "n2gr (\<lambda>x y. n)" by (simp add: n2grPr)
lemma n2gr_SucI [intro!]: "n2gr f \<Longrightarrow> n2gr (\<lambda>x y. Suc (f x y))"
  using n2gr_Suc_y n2gr_comp_subI by blast

(* Basic natural-number arithmetic *)
lemma n2gr_add [simp]: "n2gr (+)" by (simp add: n2grPr)
lemma n2gr_addI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. f x y + g x y)"
  by (simp add: n2gr_comp_subI)
lemma n2gr_mul [simp]: "n2gr (*)" by (simp add: n2grPr)
lemma n2gr_mulI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. f x y * g x y)"
  by (simp add: n2gr_comp_subI)
lemma n2gr_exp [simp]: "n2gr (^)" by (simp add: n2grPr)
lemma n2gr_expI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. f x y ^ g x y)"
  by (simp add: n2gr_comp_subI)
lemma n2gr_pred_y: "n2gr (\<lambda>x y. y - Suc 0)" by (simp add: n2grPr n2pr_pred_y)
lemma n2gr_pred_x: "n2gr (\<lambda>x y. x - Suc 0)" by (simp add: n2grPr n2pr_pred_x)
lemma n2gr_sub [simp]: "n2gr (-)" by (simp add: n2grPr)
lemma n2gr_subI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. f x y - g x y)"
  by (simp add: n2gr_comp_subI)

(* Natural number comparisons *)
lemma n2gr_eq0: "n2gr (\<lambda>x y. \<lbrace>x = 0\<rbrace>)" by (simp add: n2grPr n2pr_eq0)
lemma n2gr_le [simp]: "n2gr (\<lambda>x y. \<lbrace>x \<le> y\<rbrace>)" by (simp add: n2grPr)
lemma n2gr_le_sym: "n2gr (\<lambda>x y. \<lbrace>y \<le> x\<rbrace>)" by (simp add: n2grPr n2pr_le_sym)
lemma n2gr_leI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. \<lbrace>f x y \<le> g x y\<rbrace>)"
  using n2gr_comp_subI n2gr_le by blast
lemma n2gr_eq [simp]: "n2gr (\<lambda>x y. \<lbrace>x = y\<rbrace>)" by (simp add: n2grPr)
lemma n2gr_eqI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. \<lbrace>f x y = g x y\<rbrace>)" by auto
lemma n2gr_ne [simp]: "n2gr (\<lambda>x y. \<lbrace>x \<noteq> y\<rbrace>)" by (simp add: n2grPr)
lemma n2gr_neI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. \<lbrace>f x y \<noteq> g x y\<rbrace>)"
  using n2gr_comp_subI n2gr_ne by blast
lemma n2gr_lt [simp]: "n2gr (\<lambda>x y. \<lbrace>x < y\<rbrace>)" by (simp add: n2grPr)
lemma n2gr_lt_sym: "n2gr (\<lambda>x y. \<lbrace>y < x\<rbrace>)" by (simp add: n2grPr n2pr_lt_sym)
lemma n2gr_ltI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. \<lbrace>f x y < g x y\<rbrace>)"
  using n2gr_comp_subI n2gr_lt by blast

(* "Boolean operations in terms of natural numbers"
...*)

(* "More natural number arithmetic"
...*)

(* Cantor pairings *)
lemma n2gr_cpair: "n2gr (cpair)" by (simp add: n2grPr n2pr_cpair)
lemma n2gr_cpairI [intro!]: "n2gr f \<Longrightarrow> n2gr g \<Longrightarrow> n2gr (\<lambda>x y. \<langle>f x y,g x y\<rangle>)"
  by (simp add: n2gr_comp_subI n2gr_cpair)
lemma n2gr_cpzwI: "n2gr f \<Longrightarrow> n2gr (\<lambda>x y. cpzw (f x y))" using n2grPr n2pr_cpzwI by auto
lemma n2gr_cpwtI: "n2gr f \<Longrightarrow> n2gr (\<lambda>x y. cpwt (f x y))" using n2grPr n2pr_cpwtI by auto
lemma n2gr_cpyI [intro!]: "n2gr f \<Longrightarrow> n2gr (\<lambda>x y. cpy (f x y))" using n2grPr n2pr_cpyI by auto
lemma n2gr_cpxI [intro!]: "n2gr f \<Longrightarrow> n2gr (\<lambda>x y. cpx (f x y))" using n2grPr n2pr_cpxI by auto


subsection "The minimization or \<mu> operator"

lemma n2comp_mu_eq_least: "g x y \<noteq> 0 \<Longrightarrow> n2comp_mu g x y' = Suc (LEAST y. g x y \<noteq> 0)"
  using n2comp_mu_def by presburger
lemma n2comp_mu_eq_0: "\<forall>y. g x y = 0 \<Longrightarrow> n2comp_mu g x y' = 0"
  by (simp add: n2comp_mu_def)

lemma n2comp_mu_eqSucI: "g x y \<noteq> 0 \<Longrightarrow> \<forall>z<y. g x z = 0 \<Longrightarrow> n2comp_mu g x y' = Suc y"
proof -
  assume y: "g x y \<noteq> 0" and ly: "\<forall>z<y. g x z = 0"
  then have least: "(LEAST y. g x y \<noteq> 0) = y"
    by (meson LeastI antisym_conv3 ly not_less_Least y)
  have "n2comp_mu g x y' = Suc (LEAST y. g x y \<noteq> 0)"
    using n2comp_mu_def y by presburger
  then show "n2comp_mu g x y' = Suc y"
    using least by blast
qed

lemma n2comp_mu_eqSucE: "n2comp_mu g x y' = Suc y \<Longrightarrow> (g x y \<noteq> 0 \<Longrightarrow> \<forall>z<y. g x z = 0 \<Longrightarrow> P) \<Longrightarrow> P"
proof -
  assume eq: "n2comp_mu g x y' = Suc y" and
         h: "g x y \<noteq> 0 \<Longrightarrow> \<forall>z<y. g x z = 0 \<Longrightarrow> P"
  define y where "y \<equiv> LEAST y. g x y \<noteq> 0"
  obtain yex where yex: "g x yex \<noteq> 0"
    using eq n2comp_mu_def by fastforce
  then have eqsuc: "n2comp_mu g x y = Suc y"
    using n2comp_mu_def y_def by presburger
  have y: "g x y \<noteq> 0"
    using LeastI_ex y_def yex by force
  have ly: "\<forall>z<y. g x z = 0"
    using not_less_Least y_def by auto
  show "P"
    using eqsuc eq h ly n2comp_mu_def y by auto
qed

lemma n2gr_n2comp_muI [intro!]: "n2gr g \<Longrightarrow> \<forall>x. \<exists>y. g x y \<noteq> 0 \<Longrightarrow> n2gr (\<lambda>x y. n2comp_mu g x y)"
  by (simp add: n2grMu)


subsection "Traditional formulation n2grt and its equivalence to n2gr formulation"

lemma n2pr_n2grt: "n2pr f \<Longrightarrow> n2grt f"
proof (induction rule: n2pr.induct)
  fix f
  show "n2init f \<Longrightarrow> n2grt f"
    by (simp add: n2grtIni)
next
  fix f g h1 h2
  show "f = n2comp_sub g h1 h2 \<Longrightarrow> n2grt g \<Longrightarrow> n2grt h1 \<Longrightarrow> n2grt h2 \<Longrightarrow> n2grt f"
    using n2grtSub by blast
next
  fix f g h h'
  show "f = n2comp_rec g h h' \<Longrightarrow> n2grt g \<Longrightarrow> n2grt h \<Longrightarrow> n2grt h' \<Longrightarrow> n2grt f"
    using n2prtRec by blast
qed

lemma n2gr_n2grt: "n2gr f \<Longrightarrow> n2grt f"
proof (induction rule: n2gr.induct)
  fix f
  show "n2pr f \<Longrightarrow> n2grt f"
    by (rule n2pr_n2grt)
next
  fix f g h1 h2
  show "f = n2comp_sub g h1 h2 \<Longrightarrow> n2grt g \<Longrightarrow> n2grt h1 \<Longrightarrow> n2grt h2 \<Longrightarrow> n2grt f"
    using n2grtSub by blast
next
  fix f g
  show "f = n2comp_mu g \<Longrightarrow> n2gr g \<Longrightarrow> n2grt g \<Longrightarrow> \<forall>x. \<exists>y. g x y \<noteq> 0 \<Longrightarrow> n2grt f"
    by (simp add: n2grtMu)
qed

(*
lemma "n2grt f = n2gr f"
proof (intro iffI)
  show "n2grt f \<Longrightarrow> n2gr f"
  proof (induction rule: n2grt.induct)
    fix f
    show "n2init f \<Longrightarrow> n2gr f"
      by (simp add: n2grPr n2prIni)
  next
    fix f g h1 h2
    show "f = n2comp_sub g h1 h2 \<Longrightarrow> n2grt g \<Longrightarrow> n2gr g \<Longrightarrow> n2grt h1 \<Longrightarrow> n2gr h1 \<Longrightarrow> n2grt h2 \<Longrightarrow> n2gr h2 \<Longrightarrow> n2gr f"
      using n2grSub by force
  next
    fix f g h h'
    show "f = n2comp_rec g h h' \<Longrightarrow> n2grt g \<Longrightarrow> n2gr g \<Longrightarrow> n2grt h \<Longrightarrow> n2gr h \<Longrightarrow> n2grt h' \<Longrightarrow> n2gr h' \<Longrightarrow> n2gr f"
      ...
  qed
qed
*)


end
