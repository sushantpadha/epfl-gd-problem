(* Interpretation of primitive-recursive functions as step functions defining computations *)
theory Step_Recursion
  imports Indexed_Recursion List_Recursion
begin

(* A step count is just a natural number *)
type_synonym step = nat

(* step function decision: given input argument x, f(x,y) yields Suc r
   exactly at step y after yielding nothing (0) at all lower steps *)
definition sfd :: "n2f \<Rightarrow> nat \<Rightarrow> step \<Rightarrow> nat \<Rightarrow> bool" where
  "sfd f x y r \<equiv> f x y = Suc r \<and> (\<forall>z<y. f x z = 0)"

(* step function decision using a primitive-recursive function index *)
abbreviation sfdi :: "pridx \<Rightarrow> nat \<Rightarrow> step \<Rightarrow> nat \<Rightarrow> bool" where
  "sfdi i x y r \<equiv> sfd (pr2fi i) x y r"

(* step function f on input x decides on result r eventually, for some step count y *)
definition sfde :: "n2f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sfde f x r \<equiv> \<exists>y. sfd f x y r"

(* step function f on input x never terminates producing any result *)
definition sfnt :: "n2f \<Rightarrow> nat \<Rightarrow> bool" where
  "sfnt f x \<equiv> \<forall>y. f x y = 0"

(* step function f given input x possibly decides on result r or otherwise never terminates *)
definition sfpd :: "n2f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sfpd f x r \<equiv> sfde f x r \<or> sfnt f x"

(* a step function is well-behaved when it "locks in"
   the first nonzero result it produces as y increases *)
definition sflocked :: "n2f \<Rightarrow> bool" where
  "sflocked f \<equiv> \<forall>x s s' r. s \<le> s' \<longrightarrow> f x s = Suc r \<longrightarrow> f x s' = Suc r"

(* produce a locked step function from an arbitrary function that might not be *)
primrec sflock :: "n2f \<Rightarrow> n2f" where
    "sflock f x (0) = f x (0)"
  | "sflock f x (Suc s) = (if sflock f x s = 0 then f x (Suc s) else sflock f x s)"

(* predicate: f is a well-behaved step function that is both primitive recursive and locked *)
definition sfpr :: "n2f \<Rightarrow> bool" where
  "sfpr f \<equiv> n2pr f \<and> sflocked f"

(* step function by primitive-recursive index: the locked version of any indexed PR function *)
definition sfi :: "pridx \<Rightarrow> n2f" where
    "sfi f \<equiv> sflock (pr2fi f)"

(* step function result:
   r is the step-result of a step function f on argument x at step s
   if r+1 is the first nonzero result f yields at any step \<le> s. *)
definition sfr :: "n2f \<Rightarrow> any \<Rightarrow> step \<Rightarrow> any \<Rightarrow> bool" where
  "sfr f x s r \<equiv> sflock f x s = Suc r"

(* step function domain predicate: the set of x values for which there is a terminating y *)
definition sfdomp :: "n2f \<Rightarrow> (nat \<Rightarrow> bool)" where
  "sfdomp f x \<equiv> \<exists>y. f x y \<noteq> 0"

(* step function domain as a set *)
definition sfdom :: "n2f \<Rightarrow> nat set" where
  "sfdom f \<equiv> {x. sfdomp f x}"

(* step function image predicate: set of results produced by given inputs *)
definition sfimgp :: "(nat \<Rightarrow> bool) \<Rightarrow> n2f \<Rightarrow> (nat \<Rightarrow> bool)" where
  "sfimgp p f r \<equiv> \<exists>x y. p x \<and> sfd f x y r"

definition sfimg :: "nat set \<Rightarrow> n2f \<Rightarrow> nat set" where
  "sfimg S f \<equiv> {r. sfimgp (\<lambda>x. x \<in> S) f r}"

(* step function range predicate: set of results produced by terminating executions *)
definition sfrngp :: "n2f \<Rightarrow> (nat \<Rightarrow> bool)" where
  "sfrngp f r \<equiv> \<exists>x y. sfd f x y r"

(* step function range as a set *)
definition sfrng :: "n2f \<Rightarrow> nat set" where
  "sfrng f \<equiv> {x. sfrngp f x}"

(* a total PR step function yielding the same results as a HOL natural-number function *)
definition spnf :: "n2f \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "spnf sf nf \<equiv> n2pr sf \<and> (\<forall>x. sfde sf x (nf x))"

(* a total PR step function yielding the same boolean results as a HOL natural-number predicate *)
definition spnp :: "n2f \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "spnp sf np \<equiv> n2pr sf \<and> (\<forall>x. sfde sf x \<lbrace>np x\<rbrace>)"

(* convert any primitive-recursive function g into a step function f taking a pair as input *)
definition sf_from_n2pr :: "n2f \<Rightarrow> n2f" where
  "sf_from_n2pr g x y \<equiv> Suc (g (cpx x) (cpy x))"

(*
lemma "n2pr g \<Longrightarrow> sfd (sf_from_n2pr g) \<langle>x,y\<rangle> 0 (g x y)"
*)

(* compose a step function f from a primitive-recursive function g and two step functions h1,h2 *)
definition sfcomp :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "sfcomp g h1 h2 x y \<equiv> if sflock h1 x y = 0 then 0 else if sflock h2 x y = 0 then 0
                         else Suc (g (sflock h1 x y - 1) (sflock h2 x y - 1))"
(* equivalent but not so easy to prove primitive recursive
definition sfcomp :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "sfcomp g h1 h2 x y \<equiv> case h1 x y of 0 \<Rightarrow> 0 | Suc r1 \<Rightarrow>
                         (case h2 x y of 0 \<Rightarrow> 0 | Suc r2 \<Rightarrow> Suc (g r1 r2))"
*)

(* sfpar f g returns the first result produced by either f or g, slightly preferring f *)
definition sfpar :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "sfpar f g \<equiv> sflock (\<lambda>x y. if f x y \<noteq> 0 then f x y else g x y)"

(* sfonly f returns result r if/when f ever returns r, and otherwise never terminates *)
definition sfonly :: "n2f \<Rightarrow> nat \<Rightarrow> n2f" where
  "sfonly f r x y \<equiv> if sflock f x y = Suc r then Suc r else 0"

(* sfonly2 f g similarly returns r only if/when both f and g terminate with result r *)
definition sfonly2 :: "n2f \<Rightarrow> n2f \<Rightarrow> nat \<Rightarrow> n2f" where
  "sfonly2 f g r x y \<equiv> if sflock f x y = Suc r \<and> sflock g x y = Suc r then Suc r else 0"

(* HOL function f is recursive, i.e., has a PR step function that represents it *)
definition recf :: "(nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "recf f \<equiv> \<exists>sf. spnf sf f"

(* HOL predicate p is recursive, i.e., has a PR step function that represents it *)
abbreviation recp :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "recp p \<equiv> \<exists>sf. spnp sf p"

(* HOL set s is a recursive set of natural numbers *)
definition recs :: "nat set \<Rightarrow> bool" where
  "recs S \<equiv> recp (\<lambda>x. x \<in> S)"

(* natural number n encodes general-recursive function f *)
definition recfcode :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "recfcode n f \<equiv> \<exists>sfi. spnf (pr2fi sfi) f \<and> n = \<lbrace>sfi\<rbrace>"

(* recursively enumerable predicates *)
definition renp :: "(nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "renp p \<equiv> \<exists>sf. n2pr sf \<and> p = sfdomp sf"

(* HOL set s is a recursively-enumerable set *)
definition rens :: "nat set \<Rightarrow> bool" where
  "rens S \<equiv> renp (\<lambda>x. x \<in> S)"

(* bottom: the standard step function that never terminates for any argument *)
definition sfBot :: n2f where "sfBot x y = 0"
definition sfiBot :: pridx where "sfiBot \<equiv> prInit rInit0"


subsection "Locked functions"

(* We could alternatively formulate this as monotonicity with respect to step count,
   if we consider the output to be a information ordering. *)

lemma sflockedI: "(\<And>x s s' r. s \<le> s' \<Longrightarrow> f x s = Suc r \<Longrightarrow> f x s' = Suc r) \<Longrightarrow> sflocked f"
  by (unfold sflocked_def, simp)

(* if a locked function yields result r at step s, it yields result r at all higher steps *)
lemma sflockedE: "sflocked f \<Longrightarrow> s \<le> s' \<Longrightarrow> f x s = Suc r \<Longrightarrow> f x s' = Suc r"
  by (unfold sflocked_def, simp)

(* if a locked function yields no result at step s', it yields no result at all lower steps *)
lemma sflocked0E: "sflocked f \<Longrightarrow> s' \<le> s \<Longrightarrow> f x s = 0 \<Longrightarrow> f x s' = 0"
  using not0_implies_Suc sflocked_def by fastforce

lemma sflock_ne0E: "sflocked f \<Longrightarrow> f x y \<noteq> 0 \<Longrightarrow> y \<le> z \<Longrightarrow> f x z \<noteq> 0"
  by (meson sflocked0E)

(* the constant function is a locked step function *)
lemma sflocked_const [simp]: "sflocked (\<lambda>x y. c)"
  by (simp add: sflocked_def)

(* a locked step function yields at most one unique nonzero result *)
lemma sflocked_unique: "sflocked f \<Longrightarrow> f x s = Suc r \<Longrightarrow> f x s' = Suc r' \<Longrightarrow> r = r'"
  by (metis nat.inject nat_le_linear sflockedE)


subsection "Force-locking an arbitrary function to yield a locked step function"

lemma sflock_pred0: "\<forall>s'<s. f x s' = 0 \<Longrightarrow> sflock f x s = f x s"
  by (induction s, auto)

lemma sflock_delta: "sflock f x s = Suc r \<Longrightarrow> sflock f x (s+d) = Suc r"
  by (induction d, auto)

lemma sflock_mono: "sflock f x s = Suc r \<Longrightarrow> s \<le> s' \<Longrightarrow> sflock f x s' = Suc r"
  using nat_le_iff_add sflock_delta by force

lemma sflock_mono_ne0: "sflock f x s \<noteq> 0 \<Longrightarrow> s \<le> s' \<Longrightarrow> sflock f x s' \<noteq> 0"
  by (metis list_decode.cases sflock_mono)

lemma sflock_ne0: "f x s \<noteq> 0 \<Longrightarrow> sflock f x s \<noteq> 0"
  by (metis not0_implies_Suc sflock.simps(1,2))

(* force-locking a step function yields a locked step function *)
lemma sflocked_lock: "sflocked (sflock f)"
  using sflock_mono sflocked_def by blast

(* locking an already-locked step function does nothing *)
lemma sflock_locked: assumes l: "sflocked f" shows "sflock f = f"
proof -
  have "\<And>x y. sflock f x y = f x y"
  proof -
    fix x y
    show "sflock f x y = f x y"
    proof (induction y)
      show "sflock f x 0 = f x 0" by simp
    next
      fix y
      show "sflock f x y = f x y \<Longrightarrow> sflock f x (Suc y) = f x (Suc y)"
        by (metis l le_add2 not0_implies_Suc plus_1_eq_Suc sflock.simps(2) sflocked_def)
    qed
  qed
  then show ?thesis by auto
qed

(* a locked step function has at most two results, one of them zero *)
lemma sflocked_result: "\<exists>r. range (sflock f x) \<subseteq> {0,r}"
proof (cases "\<exists>s. sflock f x s \<noteq> 0")
  assume "\<exists>s. sflock f x s \<noteq> 0"
  then obtain sr where sr: "sflock f x sr \<noteq> 0" by (elim exE)
  then have "\<forall>s. sflock f x s = 0 \<or> sflock f x s = sflock f x sr"
    by (metis linorder_linear old.nat.exhaust sflock_mono)
  then have "range (sflock f x) \<subseteq> {0,sflock f x sr}"
    by (simp add: image_subsetI)
  then show "\<exists>r. range (sflock f x) \<subseteq> {0,r}" by auto
next
  assume "\<nexists>s. sflock f x s \<noteq> 0"
  then have "range (sflock f x) \<subseteq> {0,0}" by simp
  then show "\<exists>r. range (sflock f x) \<subseteq> {0,r}" by auto
qed

(* if a step function ever terminates, its nonzero result is unique *)
lemma sflocked_ex1r: "sflock f x s \<noteq> 0 \<Longrightarrow> \<exists>!r. range (sflock f x) \<subseteq> {0,Suc r}"
proof (intro ex1I)
  assume "sflock f x s \<noteq> 0"
  then have "\<forall>s'. sflock f x s' = 0 \<or> sflock f x s' = sflock f x s"
    by (metis nat_le_linear not0_implies_Suc sflock_mono)
  then have "range (sflock f x) \<subseteq> {0, sflock f x s}"
    by (simp add: image_subset_iff)
  then show "range (sflock f x) \<subseteq> {0, Suc (sflock f x s - 1)}"
    by auto
next
  fix r
  show "sflock f x s \<noteq> 0 \<Longrightarrow> range (sflock f x) \<subseteq> {0, Suc r} \<Longrightarrow> r = sflock f x s - 1"
    by (metis One_nat_def UNIV_I diff_Suc_1' empty_iff image_subset_iff insert_iff)
qed

(* primitive-recursive functions are closed under force-locking *)
lemma sflock_primrec [intro!]: "n2pr f \<Longrightarrow> n2pr (sflock f)"
proof -
  assume f: "n2pr f"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if y = 0 then x else y) f"
  have eq: "\<And>x y. ?f x (Suc y) = sflock f x y"
  proof -
    fix x y
    show "?f x (Suc y) = sflock f x y"
      by (induction y, auto)
  qed
  have pr: "n2pr ?f"
    by (simp add: f n2pr_comp_primrecI n2pr_eqI n2pr_if)
  then have "n2pr (\<lambda>x y. ?f x (Suc y))"
    by (auto simp del: n2comp_rec.simps)
  with eq and pr show "n2pr (sflock f)"
    by (simp)
qed

lemma n2pr_sflock_subI [intro!]: "n2pr g \<Longrightarrow> n2pr h1 \<Longrightarrow> n2pr h2 \<Longrightarrow> n2pr (\<lambda>x y. sflock g (h1 x y) (h2 x y))"
  by auto

(* given any PR function index, produce an index for a locked version of that function *)
definition sflockfi :: "pridx \<Rightarrow> pridx" where
  "sflockfi f \<equiv> prSucy (prRec (prInit rInit0)
                               (SOME h. \<forall>x y. pr2fi h x y = (if y \<noteq> 0 then y else x))
                               f)"

lemma pr2fi_sflockfi: "pr2fi (sflockfi f) = sflock (pr2fi f)"
proof -
  define g where "g \<equiv> prInit rInit0"
  have "pr2fi g = (\<lambda>x y. 0)" by (simp add: g_def)

  define P where "P \<equiv> \<lambda>h. \<forall>x y. pr2fi h x y = (if y \<noteq> 0 then y else x)"
  define h where "h \<equiv> SOME h. P h"
  have "n2pr (\<lambda>x y. if y \<noteq> 0 then y else x)" by auto
  then have "\<exists>i. pr2fi i = (\<lambda>x y. if y \<noteq> 0 then y else x)" by (simp add: n2pr_pr2fi)
  then have "\<exists>h. P h" by (meson P_def)
  then have "P h" by (simp add: h_def someI_ex)
  then have h_eq: "pr2fi h = (\<lambda>x y. if y \<noteq> 0 then y else x)" using P_def by auto

  have "sflockfi f = prSucy (prRec g h f)"
    by (simp add: P_def g_def h_def sflockfi_def)
  then have "\<And>x y. pr2fi (sflockfi f) x y = pr2fi (prRec g h f) x (Suc y)"
    by (simp)
  then have eq: "\<And>x y. pr2fi (sflockfi f) x y = n2comp_rec (\<lambda>x y. 0) (pr2fi h) (pr2fi f) x (Suc y)"
    by (simp add: g_def)

  have "\<And>x y. pr2fi (sflockfi f) x y = sflock (pr2fi f) x y"
  proof -
    fix x y
    show "pr2fi (sflockfi f) x y = sflock (pr2fi f) x y"
    proof (induction y)
      show "pr2fi (sflockfi f) x 0 = sflock (pr2fi f) x 0"
        by (simp add: eq h_eq)
    next
      fix y
      show "pr2fi (sflockfi f) x y = sflock (pr2fi f) x y \<Longrightarrow>
            pr2fi (sflockfi f) x (Suc y) = sflock (pr2fi f) x (Suc y)"
        by (simp add: eq h_eq)
    qed
  qed
  then show ?thesis
    by auto
qed

(* forming a code for the locked version of a function code is primitive recursive *)
lemma n2pr_sflockfiI [intro!]: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>sflockfi (f x y)\<rbrace>)"
  by (unfold sflockfi_def, auto)


subsection "Well-behaved step functions (sfpr)"

lemma sfprI: "n2pr f \<Longrightarrow> sflocked f \<Longrightarrow> sfpr f" using sfpr_def by simp

lemma sfprE: "sfpr f \<Longrightarrow> (n2pr f \<Longrightarrow> sflocked f \<Longrightarrow> P) \<Longrightarrow> P" using sfpr_def by simp


subsection "Step function result"

lemma sfr_mono: "sfr f x y r \<Longrightarrow> y \<le> y' \<Longrightarrow> sfr f x y' r"
  using sflock_mono sfr_def by blast

lemma sfr_unique: "sfr f x y r \<Longrightarrow> sfr f x y' r' \<Longrightarrow> r = r'"
  by (metis linorder_linear nat.inject sfr_def sfr_mono)


subsection "Step function decision (sfd)"

lemma sfdI: "f x y = Suc r \<Longrightarrow> \<forall>z<y. f x z = 0 \<Longrightarrow> sfd f x y r"
  by (unfold sfd_def, simp)

lemma sfdE: "sfd f x y r \<Longrightarrow> (f x y = Suc r \<Longrightarrow> \<forall>z<y. f x z = 0 \<Longrightarrow> P) \<Longrightarrow> P"
  by (unfold sfd_def, simp)

lemma sfd_mono_sfr: "sfd f x s r \<Longrightarrow> s \<le> s' \<Longrightarrow> sfr f x s' r"
  by (metis sfdE sflock_mono sflock_pred0 sfr_def)

lemma sfd_sflock [simp]: "sfd (sflock f) x s r \<longleftrightarrow> sfd f x s r"
proof (intro iffI)
  assume sfd: "sfd (sflock f) x s r"
  have "sflock f x s = Suc r"
    by (meson sfd sfdE)
  then have eq: "f x s = Suc r"
    by (metis sfd sfd_def sflock_ne0 sflock_pred0)
  have "\<forall>z<s. sflock f x z = 0"
    by (meson sfd sfdE)
  then have lt: "\<forall>z<s. f x z = 0"
    by (metis old.nat.exhaust sflock.simps(1,2))
  show "sfd f x s r"
    by (simp add: eq lt sfdI)
next
  show "sfd f x s r \<Longrightarrow> sfd (sflock f) x s r"
    using sfd_def sflock_pred0 by force
qed

lemma sfr_ex_sfd: "sfr f x s r \<Longrightarrow> \<exists>s'\<le>s. sfd f x s' r"
proof -
  assume sfr: "sfr f x s r"
  then have "sflock f x s = Suc r"
    by (simp add: sfr_def)
  then obtain sl where sl_le: "sl \<le> s" and sl_ne0: "sflock f x sl \<noteq> 0" and 
                       sl_least: "sl = (LEAST s'. sflock f x s' \<noteq> 0)"
    by (metis (mono_tags, lifting) LeastI Least_le Zero_not_Suc)
  have sflock_res: "sflock f x sl = Suc r"
    by (metis \<open>sflock f x s = Suc r\<close> list_decode.cases sflock_mono sl_le sl_ne0)
  have "\<forall>s'<sl. sflock f x s' = 0"
    using not_less_Least sl_least by blast
  then have lt: "\<forall>s'<sl. f x s' = 0"
    by (metis not0_implies_Suc sflock.simps(1,2))
  then have "sfd f x sl r"
    using sfd_def sflock_pred0 sflock_res by presburger
  then show "\<exists>s'\<le>s. sfd f x s' r"
    using sl_le by auto
qed

(* if a locked step function ever yields a result at some step y,
   then it decides on that result in some potentially-earlier step *)
lemma sflocked_sfd_exE:
  assumes l: "sflocked f" and y: "f x y = Suc r" shows "\<exists>s\<le>y. sfd f x s r"
proof -
  obtain s where lst: "s = (LEAST y. f x y \<noteq> 0)" and ne0: "f x s \<noteq> 0"
    by (metis (mono_tags, lifting) LeastI Zero_not_Suc y)
  have eq: "f x s = Suc r" by (metis l list_decode.cases ne0 sflocked_unique y)
  have lt: "\<forall>z<s. f x z = 0" using lst not_less_Least by blast
  have "sfd f x s r" by (simp add: eq lt sfdI)
  then show "\<exists>s\<le>y. sfd f x s r" by (metis Zero_not_Suc linorder_not_le lt y)
qed

lemma sfd_or_sfnt: "(\<exists>y r. sfd f x y r) \<or> sfnt f x"
  by (metis old.nat.exhaust sflock_ne0 sfnt_def sfr_def sfr_ex_sfd)


subsection "Step function decides on a particular result eventually (sfde)"

lemma sfdeI: "f x y = Suc r \<Longrightarrow> \<forall>z<y. f x z = 0 \<Longrightarrow> sfde f x r"
  using sfd_def sfde_def by auto

lemma sfdeE: "sfde f x r \<Longrightarrow> (\<And>y. f x y = Suc r \<Longrightarrow> \<forall>z<y. f x z = 0 \<Longrightarrow> P) \<Longrightarrow> P"
  using sfd_def sfde_def by auto

lemma sfd_sfde: "sfd f x y r \<Longrightarrow> sfde f x r"
  using sfd_def sfde_def by auto

lemma sfr_sfde: "sfr f x y r \<Longrightarrow> sfde f x r"
  by (meson sfde_def sfr_ex_sfd)

lemma sfde_sflock: "sfde (sflock f) x r = sfde f x r"
  by (simp add: sfde_def)

lemma sflocked_sfde: "sflocked f \<Longrightarrow> f x y = Suc r \<Longrightarrow> sfde f x r"
  using sfde_def sflocked_sfd_exE by blast

lemma sfde_or_sfnt: "(\<exists>r. sfde f x r) \<or> sfnt f x"
  using sfd_or_sfnt sfd_sfde by blast

(* if the underlying step function only ever yields resultes no larger than h,
   then any eventual step function decision is no larger than h. *)
lemma sfde_le: "sfde f x r \<Longrightarrow> (\<And>y. f x y \<le> Suc h) \<Longrightarrow> r \<le> h"
  by (metis Suc_le_mono sfdeE)


subsection "Step function nontermination"

lemma sfnt_nex_sfd: "sfnt f x \<longleftrightarrow> (\<nexists>y r. sfd f x y r)"
  by (metis bot_nat_0.extremum_strict gr0_conv_Suc linorder_neqE_nat sfd_def sflock_ne0 sfnt_def
      sfr_def sfr_ex_sfd)

lemma sfnt_nex_sfde: "sfnt f x \<longleftrightarrow> (\<nexists>r. sfde f x r)"
  using sfde_def sfnt_nex_sfd by blast


subsection "Step function possibly decides on a result (or else doesn't terminate)"

lemma sfpd_sfdI: "(\<And>y z. sfd f x y z \<Longrightarrow> z = r) \<Longrightarrow> sfpd f x r"
  using sfde_def sfnt_nex_sfd sfpd_def by force

lemma sfpd_sfdE: "sfpd f x r \<Longrightarrow> sfd f x y z \<Longrightarrow> z = r"
  by (metis nle_le sfd_mono_sfr sfde_def sfnt_nex_sfd sfpd_def sfr_unique)

lemma sfpd_sflockI: "(\<And>y. sflock f x y \<noteq> 0 \<Longrightarrow> sflock f x y = Suc r) \<Longrightarrow> sfpd f x r"
  by (metis sfde_sflock sflock_ne0 sflocked_lock sflocked_sfde sfnt_def sfpd_def)

lemma sfpd_sflockE: "sfpd f x r \<Longrightarrow>  sflock f x y \<noteq> 0 \<Longrightarrow> sflock f x y = Suc r"
  by (metis list_decode.cases sfde_def sfde_sflock sflocked_lock sflocked_sfde sfpd_sfdE)


subsection "Step function domain"

lemma sfdompI: "f x y \<noteq> 0 \<Longrightarrow> sfdomp f x"
  using sfdomp_def by auto

lemma sfdompE: "sfdomp f x \<Longrightarrow> (\<And>y. f x y \<noteq> 0 \<Longrightarrow> P) \<Longrightarrow> P"
  using sfdomp_def by auto

lemma sfdomp_sfr: "sfdomp f x \<Longrightarrow> \<exists>y r. sfr f x y r"
  by (metis not0_implies_Suc sfdompE sflock_ne0 sfr_def)

lemma sfdomp_sfd: "sfdomp f x \<Longrightarrow> \<exists>y r. sfd f x y r"
  using sfdomp_sfr sfr_ex_sfd by blast

lemma sfdomI: "f x y \<noteq> 0 \<Longrightarrow> x \<in> sfdom f"
  using sfdom_def sfdomp_def by auto

lemma sfdomE: "x \<in> sfdom f \<Longrightarrow> (\<And>y. f x y \<noteq> 0 \<Longrightarrow> P) \<Longrightarrow> P"
  using sfdom_def sfdomp_def by auto

lemma sfdom_sfnt: "x \<notin> sfdom f \<longleftrightarrow> sfnt f x"
  by (simp add: sfdom_def sfdomp_def sfnt_def)


subsection "Step function image"

lemma sfimgpI: "p x \<Longrightarrow> sfd f x y r \<Longrightarrow> sfimgp p f r" 
  using sfimgp_def by auto

lemma sfimgpE: "sfimgp p f r \<Longrightarrow> (\<And>x y. p x \<Longrightarrow> sfd f x y r \<Longrightarrow> P) \<Longrightarrow> P"
  using sfimgp_def by auto

lemma sfimgI: "x \<in> S \<Longrightarrow> sfd f x y r \<Longrightarrow> r \<in> sfimg S f" 
  using sfimgp_def sfimg_def by auto

lemma sfimgE: "r \<in> sfimg S f \<Longrightarrow> (\<And>x y. x \<in> S \<Longrightarrow> sfd f x y r \<Longrightarrow> P) \<Longrightarrow> P"
  using sfimgp_def sfimg_def by auto


subsection "Step function range"

lemma sfrngpI: "sfd f x y r \<Longrightarrow> sfrngp f r"
  using sfrngp_def by auto

lemma sfrngpE: "sfrngp f r \<Longrightarrow> (\<And>x y. sfd f x y r \<Longrightarrow> P) \<Longrightarrow> P"
  using sfrngp_def by auto

lemma sfrngI: "sfd f x y r \<Longrightarrow> r \<in> sfrng f"
  using sfrng_def sfrngp_def by auto

lemma sfrngE: "r \<in> sfrng f \<Longrightarrow> (\<And>x y. sfd f x y r \<Longrightarrow> P) \<Longrightarrow> P"
  using sfrng_def sfrngp_def by auto


subsection "Step function composition"

lemma sfcompI1: "sflock h1 x y = 0 \<Longrightarrow> sfcomp g h1 h2 x y = 0"
  by (unfold sfcomp_def, simp)
lemma sfcompI2: "sflock h2 x y = 0 \<Longrightarrow> sfcomp g h1 h2 x y = 0"
  by (unfold sfcomp_def, cases "h1 x y", auto)

lemma sfcomp_primrec: "n2pr g \<Longrightarrow> n2pr h1 \<Longrightarrow> n2pr h2 \<Longrightarrow> n2pr (sfcomp g h1 h2)"
  by (unfold sfcomp_def, auto)

lemma sfcomp_sfdI: "sfd h1 x s1 r1 \<Longrightarrow> sfd h2 x s2 r2 \<Longrightarrow> sfd (sfcomp g h1 h2) x (max s1 s2) (g r1 r2)"
proof (elim sfdE)
  assume r1: "h1 x s1 = Suc r1" and z1: "\<forall>z<s1. h1 x z = 0" and
         r2: "h2 x s2 = Suc r2" and z2: "\<forall>z<s2. h2 x z = 0"
  let ?f = "sfcomp g h1 h2"
  let ?s = "max s1 s2"
  let ?r = "g r1 r2"
  have eq1: "sflock h1 x ?s = Suc r1"
    by (metis le_add_diff_inverse max_def r1 sflock_delta sflock_pred0 z1)
  have eq2: "sflock h2 x ?s = Suc r2"
    by (metis max.cobounded2 r2 sflock_mono sflock_pred0 z2)
  have rf: "?f x ?s = Suc ?r"
    by (simp add: eq1 eq2 sfcomp_def)
  have zf: "\<forall>z<?s. ?f x z = 0"
    by (simp add: less_max_iff_disj sfcompI1 sfcompI2 sflock_pred0 z1 z2)
  from rf zf show "sfd ?f x ?s ?r" by (intro sfdI)
qed


subsection "PR step functions functions representing a HOL natural-number function"

lemma spnfI: "n2pr sf \<Longrightarrow> \<forall>x. sfde sf x (nf x) \<Longrightarrow> spnf sf nf"
  by (unfold spnf_def, simp)

lemma spnfE: "spnf sf nf \<Longrightarrow> (n2pr sf \<Longrightarrow> \<forall>x. sfde sf x (nf x) \<Longrightarrow> P) \<Longrightarrow> P"
  by (unfold spnf_def, simp)

lemma spnf_sfdI: "n2pr sf \<Longrightarrow> \<forall>x. \<exists>y. sfd sf x y (nf x) \<Longrightarrow> spnf sf nf"
  by (simp add: sfde_def spnf_def)

lemma spnf_sfdE: "spnf sf nf \<Longrightarrow> (n2pr sf \<Longrightarrow> \<forall>x. \<exists>y. sfd sf x y (nf x) \<Longrightarrow> P) \<Longrightarrow> P"
  by (simp add: sfde_def spnf_def)

lemma spnf_unique: "spnf sf f \<Longrightarrow> spnf sf f' \<Longrightarrow> f = f'"
proof -
  assume f: "spnf sf f" and f': "spnf sf f'"
  have "\<And>x. f x = f' x"
    by (meson f f' sfdeE sfde_sflock sflocked_lock sflocked_unique spnf_def)
  then show "f = f'"
    by auto
qed

lemma spnf_sfde:  "spnf sf nf \<Longrightarrow> sfde sf x (nf x)"
  by (simp add: sfde_def spnf_def)


subsection "PR step functions functions representing a HOL natural-number predicate"

lemma spnpI: "n2pr sf \<Longrightarrow> \<forall>x. sfde sf x \<lbrace>np x\<rbrace> \<Longrightarrow> spnp sf np"
  by (unfold spnp_def, simp)

lemma spnpE: "spnp sf np \<Longrightarrow> (n2pr sf \<Longrightarrow> \<forall>x. sfde sf x \<lbrace>np x\<rbrace> \<Longrightarrow> P) \<Longrightarrow> P"
  by (unfold spnp_def, simp)


subsection "Recursiveness of HOL functions via spnf"

(* intro/elim rules based on n2pr and sfd *)
lemma recfI: "n2pr sf \<Longrightarrow> \<forall>x. sfde sf x (f x) \<Longrightarrow> recf f"
  using recf_def spnfI by blast

(* the elimination rule always yields a locked step function for convenience *)
lemma recfE: "recf f \<Longrightarrow> (\<And>sf. n2pr sf \<Longrightarrow> sflocked sf \<Longrightarrow> \<forall>x. sfde sf x (f x) \<Longrightarrow> P) \<Longrightarrow> P"
proof -
  assume "recf f" and h: "\<And>sf. n2pr sf \<Longrightarrow> sflocked sf \<Longrightarrow> \<forall>x. sfde sf x (f x) \<Longrightarrow> P"
  then obtain sf where prsf: "n2pr sf" and sfdsf: "\<forall>x. sfde sf x (f x)"
    using recf_def spnf_def by auto
  define lf where "lf \<equiv> sflock sf"
  have prlf: "n2pr lf"
    by (simp add: prsf lf_def sflock_primrec)
  have lclf: "sflocked lf"
    by (simp add: lf_def sflocked_lock)
  have sfdlf: "\<forall>x. sfde lf x (f x)"
    by (simp add: lf_def sfde_sflock sfdsf)
  from prlf and lclf and sfdlf show "P" by (rule h)
qed

lemma recf_sfdI: "n2pr sf \<Longrightarrow> \<forall>x. \<exists>y. sfd sf x y (f x) \<Longrightarrow> recf f"
  using recf_def spnf_sfdI by blast

lemma recf_sfdE: "recf f \<Longrightarrow> (\<And>sf. n2pr sf \<Longrightarrow> sflocked sf \<Longrightarrow> \<forall>x. \<exists>y. sfd sf x y (f x) \<Longrightarrow> P) \<Longrightarrow> P"
  by (meson recfE sfde_def)

lemma recf_id: "recf id"
  by (metis id_apply less_nat_zero_code n2pr_iff_pr2fi pr2fi.simps(1) recf_def rif_rifidx_S sfdeI
      spnfI)

lemma recf_const: "recf (\<lambda>x. c)"
  by (metis n2pr_const recfI sfdeI zero_order(3))

(* use a primitive-recursive function to compose two general-recursive functions *)
lemma recf_compI: "n2pr h \<Longrightarrow> recf F \<Longrightarrow> recf G \<Longrightarrow> recf (\<lambda>n. h (F n) (G n))"
proof -
  assume prh: "n2pr h" and rf: "recf F" and rg: "recf G"
  obtain nn :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" and nna :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" and 
         nnb :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" and nnc :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
    f4: "\<forall>f. \<not> recf f \<or> n2pr (nna f) \<and> (\<forall>n. sfd (nna f) n (nn f n) (f n))"
    using recf_sfdE by moura
  then have f5: "\<forall>n. sfd (nna G) n (nn G n) (G n)"
    using rg by blast
  have f6: "\<forall>n. sfd (nna F) n (nn F n) (F n)"
    using f4 rf by blast
  then have "n2pr (sfcomp h (nna F) (nna G))"
    using f4 prh rf rg sfcomp_primrec by presburger
  then show ?thesis
    using f6 f5 prh by (meson recf_sfdI sfcomp_sfdI)
qed

(* any primitive-recursive function may be used to create a 1-argument recursive function *)
lemma recf_primrec1: "n2pr (\<lambda>x y. f x) \<Longrightarrow> recf f"
proof -
  let ?h = "(\<lambda>x y. f x)"
  assume pr: "n2pr ?h"
  then have "recf (\<lambda>n. ?h n n)"
    using recf_compI recf_id by fastforce
  then show "recf f"
    by simp
qed

(* Cantor pairing *)
lemma recf_cpx: "recf cpx" by (simp add: n2pr_cpxI recf_primrec1)
lemma recf_cpy: "recf cpy" by (simp add: n2pr_cpyI recf_primrec1)

(* use a 2-argument primitive-recursive function to create a recursive function taking a pair *)
lemma recf_primrec2: "n2pr (\<lambda>x y. f \<langle>x,y\<rangle>) \<Longrightarrow> recf f"
proof -
  let ?h = "(\<lambda>x y. f \<langle>x,y\<rangle>)"
  assume pr: "n2pr ?h"
  with recf_cpx recf_cpy have "recf (\<lambda>n. ?h (cpx n) (cpy n))"
    by (elim recf_compI)
  then show "recf f"
    by simp
qed

(* TODO:
lemma n2gr_recf: "n2gr (\<lambda>x y. f \<langle>x,y\<rangle>) \<Longrightarrow> recf f"
lemma n2gr_recf: "recf f \<Longrightarrow> n2gr (\<lambda>x y. f \<langle>x,y\<rangle>)"
lemma recf_n2gr: "recf f = n2gr (\<lambda>x y. f \<langle>x,y\<rangle>)"
*)


subsection "Equivalence of n2gr and recf formulations of general recursion"

(* any recf recursive function taking a pair corresponds to an n2gr recursive function *)
lemma recf_n2gr: "recf f \<Longrightarrow> n2gr (\<lambda>x y. f \<langle>x,y\<rangle>)"
proof (elim recf_sfdE)
  fix g
  assume pr: "n2pr g" and sfd: "\<forall>xy. \<exists>s. sfd g xy s (f xy)"
  then have gr: "n2gr g" by (simp add: n2grPr)
  define f' where "f' \<equiv> \<lambda>x y. g \<langle>x,y\<rangle> (n2comp_mu g \<langle>x,y\<rangle> 0 - 1) - 1"
  have eq: "\<And>x y. f \<langle>x,y\<rangle> = f' x y"
  proof -
    fix x y
    obtain s where "g \<langle>x,y\<rangle> s = Suc (f \<langle>x,y\<rangle>)" and "\<forall>z<s. g \<langle>x,y\<rangle> z = 0"
      by (metis sfd sfd_def)
    then have "n2comp_mu g \<langle>x,y\<rangle> 0 - 1 = s"
      by (metis Zero_not_Suc add_diff_cancel_left' n2comp_mu_eqSucI plus_1_eq_Suc)
    then have "f' x y = g \<langle>x,y\<rangle> s - 1"
      by (simp add: f'_def)
    then show "f \<langle>x,y\<rangle> = f' x y"
      by (simp add: \<open>g \<langle>x,y\<rangle> s = Suc (f \<langle>x,y\<rangle>)\<close>)
  qed
  define g' where "g' \<equiv> \<lambda>x y. g \<langle>x,y\<rangle> 0"
  have "n2pr g'"
    using g'_def n2pr_comp_subI n2pr_const n2pr_cpair pr by blast
  have "\<forall>x y. \<exists>s. g \<langle>x,y\<rangle> s \<noteq> 0"
    by (metis Zero_not_Suc sfd sfdE)
  then have "\<forall>xy. \<exists>s. g xy s \<noteq> 0"
    by (metis cpair_surj)
  then have "n2gr (n2comp_mu g)"
    using n2grPr pr by blast
  then have grmu: "n2gr (\<lambda>x y. n2comp_mu g \<langle>x,y\<rangle> 0 - Suc 0)"
    using n2gr_comp_subI n2gr_cpair by fastforce
  from gr and n2gr_cpair and grmu have "n2gr f'"
    by (unfold f'_def, auto)
  then show "n2gr (\<lambda>x y. f \<langle>x,y\<rangle>)"
    by (simp add: eq)
qed

(* recf functions are closed under function substitution *)
lemma recf_comp_subs: "recf g \<Longrightarrow> recf h1 \<Longrightarrow> recf h2 \<Longrightarrow> recf (\<lambda>xy. g \<langle>h1 xy,h2 xy\<rangle>)"
proof (elim recf_sfdE)
  fix sfg sfh1 sfh2
  assume prg: "n2pr sfg" and sfdg: "\<forall>xy. \<exists>s. sfd sfg xy s (g xy)" and
         prh1: "n2pr sfh1" and sfdh1: "\<forall>xy. \<exists>s. sfd sfh1 xy s (h1 xy)" and
         prh2: "n2pr sfh2" and sfdh2: "\<forall>xy. \<exists>s. sfd sfh2 xy s (h2 xy)"
  define sf where sf: "sf \<equiv> \<lambda>xy s. if sflock sfh1 xy s \<noteq> 0 \<and> sflock sfh2 xy s \<noteq> 0
                                    then sflock sfg \<langle>sflock sfh1 xy s - 1, sflock sfh2 xy s - 1\<rangle> s
                                    else 0"
  have pr: "n2pr sf"
    by (unfold sf, auto intro: prg prh1 prh2)
  have sfd: "\<forall>xy. \<exists>s. sfd sf xy s (g \<langle>h1 xy,h2 xy\<rangle>)"
  proof (intro allI)
    fix xy
    obtain sh1 where dh1: "sfd sfh1 xy sh1 (h1 xy)" using sfdh1 by blast
    obtain sh2 where dh2: "sfd sfh2 xy sh2 (h2 xy)" using sfdh2 by blast
    define sh where "sh \<equiv> max sh1 sh2"
    have lsh1: "\<forall>z<sh1. sflock sfh1 xy z = 0" using dh1 sfd_def sflock_pred0 by auto
    have lsh2: "\<forall>z<sh2. sflock sfh2 xy z = 0" using dh2 sfd_def sflock_pred0 by auto
    have lsh: "\<forall>z<sh. sf xy z = 0" by (simp add: less_max_iff_disj lsh1 lsh2 sf sh_def)

    define xyg where xyg: "xyg \<equiv> \<langle>h1 xy,h2 xy\<rangle>"
    obtain sg where dg: "sfd sfg xyg sg (g xyg)" using sfdg by blast
    define s where "s \<equiv> max sg sh"
    have lsg: "\<forall>z<sg. sflock sfg xyg z = 0" using dg sfd_def sflock_pred0 by auto
    have eqg: "sflock sfg xyg s = Suc (g xyg)" using dg s_def sfd_mono_sfr sfr_def by force

    have eqh1: "sflock sfh1 xy s - 1 = h1 xy" using dh1 s_def sfd_mono_sfr sfr_def sh_def by force
    have eqh2: "sflock sfh2 xy s - 1 = h2 xy" using dh2 s_def sfd_mono_sfr sfr_def sh_def by force
    have "sflock sfh1 xy s \<noteq> 0 \<and> sflock sfh2 xy s \<noteq> 0"
      using dh1 dh2 s_def sfd_mono_sfr sfr_def sh_def by force
    then have "sf xy s = sflock sfg \<langle>h1 xy, h2 xy\<rangle> s"
      using sf eqh1 eqh2 by auto
    then have "sf xy s = Suc (g xyg)"
      using eqg xyg by auto
    have ls: "\<forall>z<s. sf xy z = 0"
      by (smt (verit, ccfv_threshold) dh1 dh2 diff_Suc_1 less_max_iff_disj linorder_not_le lsg lsh s_def
          sf sfd_mono_sfr sfr_def sh_def xyg)
    show "\<exists>s. sfd sf xy s (g \<langle>h1 xy,h2 xy\<rangle>)"
      using \<open>n2pr sf\<close> \<open>sf xy s = Suc (g xyg)\<close> ls sfdI xyg by blast
  qed
  show "recf (\<lambda>xy. g \<langle>h1 xy,h2 xy\<rangle>)"
    using pr recf_sfdI sfd by auto
qed

(* recf functions are closed under primitive-recursive function composition *)
lemma recf_primrec:
  assumes "f = n2comp_rec (\<lambda>x y. g \<langle>x,y\<rangle>) (\<lambda>x y. h \<langle>x,y\<rangle>) (\<lambda>x y. h' \<langle>x,y\<rangle>)" and
          rg: "recf g" and rh: "recf h" and rh': "recf h'"
  shows "recf (\<lambda>xy. f (cpx xy) (cpy xy))"
proof -
  from rg obtain sfg where prg: "n2pr sfg" and lg: "sflocked sfg" and sfdg: "\<forall>xy. \<exists>s. sfd sfg xy s (g xy)"
    by (metis recf_sfdE)
  from rh obtain sfh where prh: "n2pr sfh" and lh: "sflocked sfh" and sfdh: "\<forall>xy. \<exists>s. sfd sfh xy s (h xy)" 
    by (metis recf_sfdE)
  from rh' obtain sfh' where prh': "n2pr sfh'" and lh': "sflocked sfh'" and sfdh': "\<forall>xy. \<exists>s. sfd sfh' xy s (h' xy)" 
    by (metis recf_sfdE)

  (* primitive recursive: bound b is sufficient to verify using the g,h,h' functions
     that list L contains all the correct results of h' x y' for all y' up through y, and
     that list R contains all the correct results of f x y' for all y' up through y *)
  define bs where "bs \<equiv> \<lambda>x y b L R. y \<le> length L \<and> y < length R \<and> sfg \<langle>x,0\<rangle> b = Suc (nthu R 0) \<and>
                                    (\<forall>y'<y. sfh' \<langle>x,y'\<rangle> b = Suc (nthu L y') \<and>
                                            sfh \<langle>nthu L y',nthu R y'\<rangle> b = Suc (nthu R (Suc y')))"
  define sft where "sft \<equiv> \<lambda>x y b L R. if bs x y b L R then Suc (nthu R y) else 0"
  define sf where "sf \<equiv> \<lambda>xy bLR. sft (cpx xy) (cpy xy) (cpx bLR)
                                      (decode (cpx (cpy bLR))) (decode (cpy (cpy bLR)))"

  (* these functions are primitive recursive *)
  have [intro!]: "\<And>f g. n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (\<lambda>x y. sfh (f x y) (g x y))"
    by (simp add: n2pr_comp_subI prh)
  have [intro!]: "\<And>l n. n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. nthu (l x y) (n x y))"
    using n2pr_nthu by fastforce  (* special case for lists of natural numbers *)
  have prsf: "n2pr sf" by (auto simp: sf_def sft_def bs_def encode_decode_bij prg prh prh')

  (* if bs ever says yeah, then sft on the same arguments returns the correct result *)
  have safe: "\<And>x y b L R. bs x y b L R \<Longrightarrow> sft x y b L R = Suc (f x y)"
  proof -
    fix x y b L R
    assume bs: "bs x y b L R"
    have L: "\<forall>y'<y. L!y' = h' \<langle>x,y'\<rangle>"
    proof (auto)
      fix y'
      assume lty: "y' < y"
      then have sfh': "sfh' \<langle>x,y'\<rangle> b = Suc (nthu L y')" using bs bs_def by blast
      obtain s where "sfd sfh' \<langle>x,y'\<rangle> s (h' \<langle>x,y'\<rangle>)" using sfdh' by auto
      then have "sfh' \<langle>x,y'\<rangle> b = Suc (h' \<langle>x,y'\<rangle>)"
        by (metis sfh' lh' linorder_not_le nat.simps(3) sfd_def sflocked_def)
      then have "nthu L y' = h' \<langle>x,y'\<rangle>"
        by (simp add: sfh')
      then show "L ! y' = h' \<langle>x,y'\<rangle>"
        by (metis bs bs_def dual_order.strict_trans1 lty nthu_eq_nth_def)
    qed
    have R: "\<forall>y'\<le>y. R!y' = f x y'"
    proof (auto)
      fix y'
      show "y' \<le> y \<Longrightarrow> R ! y' = f x y'"
      proof (induction y')
        have sfg: "sfg \<langle>x,0\<rangle> b = Suc (nthu R 0)" using bs bs_def by blast
        obtain s where "sfd sfg \<langle>x,0\<rangle> s (g \<langle>x,0\<rangle>)" using sfdg by auto
        then have "sfg \<langle>x,0\<rangle> b = Suc (g \<langle>x,0\<rangle>)"
          by (metis cpair_xle cpair_yle lg sfd_def sfg sflocked_def)
        then have "nthu R 0 = g \<langle>x,0\<rangle>"
          by (simp add: sfg)
        then show "R ! 0 = f x 0"
          by (metis assms(1) bot_nat_0.extremum_strict bot_nat_0.not_eq_extremum bs bs_def n2comp_rec.simps(1)
              nthu_eq_nth_def)
      next
        fix y'
        assume "y' \<le> y \<Longrightarrow> R ! y' = f x y'" and ley: "Suc y' \<le> y"
        then have ih: "R ! y' = f x y'" by (simp)
        define xy' where "xy' = \<langle>nthu L y',nthu R y'\<rangle>"
        have sfh: "sfh xy' b = Suc (nthu R (Suc y'))"
          using bs bs_def less_eq_Suc_le ley xy'_def by blast
        obtain s where "sfd sfh xy' s (h xy')" using sfdh by auto
        then have "sfh xy' s = Suc (h xy')"  by (simp add: sfd_def)
        then have "sfh xy' b = Suc (h xy')"
          by (metis le_eq_less_or_eq lh linorder_not_le sfh sflocked_def)
        then have "nthu R (Suc y') = h xy'"
          by (simp add: sfh)
        then show "R ! Suc y' = f x (Suc y')"
          by (smt (verit) L Suc_leD Suc_le_eq assms(1) bs bs_def ih ley linorder_not_le n2comp_rec.simps(2) nthu_eq_nth_def
              order.strict_trans2 xy'_def)
      qed
    qed
    then show "bs x y b L R \<Longrightarrow> sft x y b L R = Suc (f x y)"
      by (metis bs_def le_refl nthu_eq_nth_def sft_def)
  qed

  (* for any x,y, there is a b,L,R for which bs says yeah *)
  have live: "\<And>x y. \<exists>b L R. bs x y b L R \<and> length L = y \<and> length R = Suc y"
  proof -
    fix x y
    show "\<exists>b L R. bs x y b L R \<and> length L = y \<and> length R = Suc y"
    proof (induction y)
      obtain s where sfd: "sfd sfg \<langle>x,0\<rangle> s (g \<langle>x,0\<rangle>)" using sfdg by auto
      then have "bs x 0 s [] [g \<langle>x,0\<rangle>]"
        by (metis (no_types, lifting) bot_nat_0.extremum_strict bs_def le_eq_less_or_eq
            length_greater_0_conv list.distinct(1) list.size(3) nth_Cons_0 nthu_eq_nth_def sfd_def)
      then show "\<exists>b L R. bs x 0 b L R \<and> length L = 0 \<and> length R = Suc 0"
        by fastforce
    next
      fix y
      assume "\<exists>b L R. bs x y b L R \<and> length L = y \<and> length R = Suc y"
      then obtain b L R where bs: "bs x y b L R" and L: "length L = y" and R: "length R = Suc y"
        by auto

      obtain sh' where sfdh': "sfd sfh' \<langle>x,y\<rangle> sh' (h' \<langle>x,y\<rangle>)" using sfdh' by blast
      define L' where "L' = L @ [h' \<langle>x,y\<rangle>]"
      then have "L' ! y = h' \<langle>x,y\<rangle>" using L by fastforce
      then have "nthu L' y = h' \<langle>x,y\<rangle>"
        by (simp add: L L'_def nthu_eq_nth_def)
      then have sfh': "sfh' \<langle>x,y\<rangle> sh' = Suc (nthu L' y)"
        using sfdh' sfd_def by auto

      obtain sh where sfdh: "sfd sfh \<langle>nthu L' y,nthu R y\<rangle> sh (h \<langle>nthu L' y,nthu R y\<rangle>)" 
        using sfdh by blast
      define R' where "R' = R @ [h \<langle>nthu L' y,nthu R y\<rangle>]"
      have eqRR': "nthu R' y = nthu R y"
        by (simp add: R R'_def nth_append_left nthu_eq_nth_def)
      then have "nthu R' (Suc y) = h \<langle>nthu L' y,nthu R' y\<rangle>"
        by (metis R R'_def length_append_singleton lessI nth_append_length nthu_eq_nth_def)
      then have sfh: "sfh \<langle>nthu L' y,nthu R' y\<rangle> sh = Suc (nthu R' (Suc y))"
        using eqRR' sfd_def sfdh by auto

      define b' where "b' = max b (max sh sh')"
      have "sfg \<langle>x,0\<rangle> b = Suc (nthu R 0)" using bs bs_def by blast
      then have gb': "sfg \<langle>x,0\<rangle> b' = Suc (nthu R' 0)"
        by (metis R R'_def b'_def length_append_singleton lg max.cobounded1 nth_append_left nthu_eq_nth_def sflocked_def
            zero_less_Suc)
      have "\<forall>y'<y. sfh' \<langle>x,y'\<rangle> b = Suc (nthu L y')" using bs bs_def by blast
      then have "\<forall>y'<y. sfh' \<langle>x,y'\<rangle> b' = Suc (nthu L' y')"
        by (metis L L'_def b'_def length_append_singleton less_Suc_eq lh' max_def nth_append_left nthu_eq_nth_def
            sflocked_def)
      then have h'b': "\<forall>y'<Suc y. sfh' \<langle>x,y'\<rangle> b' = Suc (nthu L' y')"
        by (metis b'_def less_Suc_eq lh' max.cobounded2 sfh' sflocked_def)
      have "\<forall>y'<y. sfh \<langle>nthu L y',nthu R y'\<rangle> b = Suc (nthu R (Suc y'))" using bs bs_def by blast
      then have "\<forall>y'<y. sfh \<langle>nthu L y',nthu R y'\<rangle> b' = Suc (nthu R (Suc y'))"
        by (metis b'_def lh max.cobounded1 sflocked_def)
      then have "\<forall>y'<y. sfh \<langle>nthu L' y',nthu R' y'\<rangle> b' = Suc (nthu R' (Suc y'))"
        by (metis L L'_def R R'_def eqRR' length_append_singleton less_Suc_eq not_less_eq nth_append_left
            nthu_eq_nth_def)
      then have hb': "\<forall>y'<Suc y. sfh \<langle>nthu L' y',nthu R' y'\<rangle> b' = Suc (nthu R' (Suc y'))"
        by (metis sfh b'_def less_SucE lh max.cobounded1 max.cobounded2 sflockedE)

      have "bs x (Suc y) b' L' R'"
        using L L'_def R R'_def bs_def gb' h'b' hb' by auto
      then show "\<exists>b L R. bs x (Suc y) b L R \<and> length L = Suc y \<and> length R = Suc (Suc y)"
        by (metis L L'_def R R'_def length_append_singleton)
    qed
  qed

  have "\<forall>xy. \<exists>s. sfd sf xy s (f (cpx xy) (cpy xy))"
  proof (intro allI)
    fix xy
    obtain b L R where "bs (cpx xy) (cpy xy) b L R"
      using live by blast
    then have "sft (cpx xy) (cpy xy) b L R = Suc (f (cpx xy) (cpy xy))"
      using safe by auto
    then have "sf xy \<langle>b,\<langle>\<lbrace>L\<rbrace>,\<lbrace>R\<rbrace>\<rangle>\<rangle> = Suc (f (cpx xy) (cpy xy))"
      by (metis cpair_cpx_simp cpair_cpy_simp encode_eqE2 sf_def)
    then obtain s r where s: "s = (LEAST s. sf xy s \<noteq> 0)" and "sf xy s = Suc r"
      by (metis list_decode.cases n2comp_mu_eqSucE n2comp_mu_eq_least)
    then have "sf xy s = Suc (f (cpx xy) (cpy xy))"
      by (metis Zero_not_Suc safe sf_def sft_def)
    then show "\<exists>s. sfd sf xy s (f (cpx xy) (cpy xy))"
      by (metis (mono_tags, lifting) s not_less_Least sfdI)
  qed
  then show "recf (\<lambda>xy. f (cpx xy) (cpy xy))"
    using prsf recf_sfdI by auto
qed

(* recf functions are closed under mu-operator composition *)
lemma recf_mu:
  assumes f: "f = n2comp_mu (\<lambda>x y. g \<langle>x,y\<rangle>)" and ne0: "\<forall>x. \<exists>y. g \<langle>x,y\<rangle> \<noteq> 0" and rg: "recf g"
  shows "recf (\<lambda>x. f x x)"
proof -
  define g2 where "g2 \<equiv> \<lambda>x y. g \<langle>x,y\<rangle>"
  obtain sfg where prg: "n2pr sfg" and lg: "sflocked sfg" and nzo: "\<forall>x. \<exists>s. sfd sfg x s (g x)"
    using rg recf_sfdE by blast
  have [intro!]: "\<And>X Y. n2pr X \<Longrightarrow> n2pr Y \<Longrightarrow> n2pr (\<lambda>x y. sfg (X x y) (Y x y))"
    using prg by blast

  (* primitive recursive: bound b is sufficient to compute all g values
     up through the least y such that g \<langle>x,y\<rangle> \<noteq> 0 *)
  define bs where "bs \<equiv> \<lambda>x y b. sfg \<langle>x,y\<rangle> b > 1 \<and> (\<forall>y'<y. sfg \<langle>x,y'\<rangle> b = 1)"
  define sf where "sf \<equiv> \<lambda>x yb. if bs x (cpx yb) (cpy yb) then Suc (Suc (cpx yb)) else 0"

  (* these functions are primitive recursive *)
  have prsf: "n2pr sf" by (auto simp: sf_def bs_def)

  (* sf is a step function that yields the results of mu if it ever terminates *)
  have fxx: "\<And>x y b. bs x y b \<Longrightarrow> sf x \<langle>y,b\<rangle> = Suc (f x x)"
  proof -
    fix x y b
    assume bs: "bs x y b"

    (* because b is a sufficient step bound, all y' values up through y compute g correctly *)
    have "\<forall>y'\<le>y. sfg \<langle>x, y'\<rangle> b \<noteq> 0"
      using bs bs_def le_eq_less_or_eq by force
    then have sfg: "\<forall>y'\<le>y. sfg \<langle>x, y'\<rangle> b = Suc (g \<langle>x,y'\<rangle>)"
      by (metis lg linorder_not_le nzo sfd_def sflocked_def)

    have eqy: "g \<langle>x,y\<rangle> \<noteq> 0"
      using bs bs_def sfg by force
    have lty: "\<forall>y'<y. g \<langle>x,y'\<rangle> = 0"
      using bs bs_def sfg by auto
    have "y = (LEAST y. g \<langle>x,y\<rangle> \<noteq> 0)"
      by (meson LeastI eqy linorder_neqE_nat lty not_less_Least)

    have "\<forall>y'<y. sfg \<langle>x,y'\<rangle> b = Suc 0"
      using bs bs_def by auto
    then have "\<forall>y'<y. g \<langle>x,y'\<rangle> = 0"
      by (simp add: sfg)
    then have "n2comp_mu g2 x x = Suc y"
      using eqy g2_def n2comp_mu_eqSucI by presburger
    then have "sf x \<langle>y,b\<rangle> = Suc (Suc y)"
      by (simp add: bs sf_def)
    then show "sf x \<langle>y,b\<rangle> = Suc (f x x)"
      using eqy f lty n2comp_mu_eqSucI by presburger
  qed

  (* for any fixed x there is a y and a sufficient bound b such that bs x y b says yeah *)
  have exyb: "\<And>x. \<exists>y b. bs x y b"
  proof -
    fix x
    define y where "y \<equiv> LEAST y. g \<langle>x,y\<rangle> \<noteq> 0"
    have gy: "g \<langle>x,y\<rangle> \<noteq> 0"
      by (metis (mono_tags, lifting) LeastI ne0 y_def)
    have gz: "\<forall>z<y. g \<langle>x,z\<rangle> = 0"
      using not_less_Least y_def by blast
    have sfdz: "\<exists>s. \<forall>z\<le>y. \<exists>s'<s. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r"
    proof (induction y)
      show "\<exists>s. \<forall>z\<le>0. \<exists>s'<s. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r"
        using nzo by fastforce
    next
      fix y
      assume "\<exists>s. \<forall>z\<le>y. \<exists>s'<s. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r"
      then obtain sp where sp: "\<forall>z\<le>y. \<exists>s'<sp. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r" by (elim exE)
      obtain sy where sy: "\<exists>r. sfd sfg \<langle>x,Suc y\<rangle> sy r" using nzo by blast
      define s where "s \<equiv> Suc (max sp sy)"
      have "\<forall>z\<le>y. \<exists>s'<s. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r"
        by (metis sp less_Suc_eq less_max_iff_disj s_def)
      then have "\<forall>z\<le>Suc y. \<exists>s'<s. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r"
        using le_Suc_eq s_def sy by fastforce
      then show "\<exists>s. \<forall>z\<le>Suc y. \<exists>s'<s. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r"
        by blast
    qed
    then obtain s where sfd: "\<forall>z\<le>y. \<exists>s'<s. \<exists>r. sfd sfg \<langle>x,z\<rangle> s' r"
      by blast
    then have "\<forall>z\<le>y. \<exists>r. g \<langle>x,z\<rangle> = r"
      by auto

    have yr: "\<exists>s'<s. \<exists>r. sfd sfg \<langle>x,y\<rangle> s' (Suc r)"
    proof -
      obtain s' r where lt: "s' < s" and sfdy: "sfd sfg \<langle>x,y\<rangle> s' r"
        using sfd by blast
      have "g \<langle>x,y\<rangle> = r"
        by (metis Zero_not_Suc sfdy diff_Suc_1 linorder_neqE_nat nzo sfd_def)
      then have "r \<noteq> 0"
        using gy by blast
      then show "\<exists>s'<s. \<exists>r. sfd sfg \<langle>x,y\<rangle> s' (Suc r)"
        using lt not0_implies_Suc sfdy by blast
    qed
    have z0: "\<forall>z<y. \<exists>s'<s. sfd sfg \<langle>x,z\<rangle> s' 0"
    proof (auto)
      fix z
      assume z: "z < y"
      obtain s' r where lt: "s' < s" and sfdy: "sfd sfg \<langle>x,z\<rangle> s' r"
        by (metis le_eq_less_or_eq sfd z)
      have "g \<langle>x,z\<rangle> = 0"
        by (simp add: gz z)
      then show "\<exists>s'<s. sfd sfg \<langle>x,z\<rangle> s' 0"
        by (metis Zero_not_Suc linorder_neqE_nat lt nzo sfd_def sfdy)
    qed

    have "bs x y s"
      using bs_def le_eq_less_or_eq lg sfd_def sflockedE yr z0 by fastforce
    then show "\<exists>y s. bs x y s"
      by auto
  qed

  have "\<forall>x. \<exists>p. sfd sf x p (f x x)"
  proof (intro allI)
    fix x
    obtain p y b where p: "p = \<langle>y,b\<rangle>" and bs: "bs x y b" and "p = (LEAST p. bs x (cpx p) (cpy p))"
      by (metis (no_types, lifting) LeastI exyb cpair_cpx_simp cpair_cpy_simp cpair_inv)
    then have ltp: "\<forall>p'<p. sf x p' = 0"
      by (metis not_less_Least sf_def)
    have eqp: "sf x p = Suc (Suc y)"
      by (simp add: bs p sf_def)
    then have "Suc y = f x x"
      by (simp add: bs fxx p)
    then have "sfd sf x p (f x x)"
      by (simp add: eqp ltp prsf sfd_def)
    then show "\<exists>p. sfd sf x p (f x x)"
      by blast
  qed
  then show "recf (\<lambda>x. f x x)"
    using prsf recf_sfdI by auto
qed

lemma recf_fxx_fcxcx: "recf (\<lambda>x. f x x) \<Longrightarrow> recf (\<lambda>x. f (cpx x) (cpx x))"
proof (elim recf_sfdE)
  fix sf
  assume pr: "n2pr sf" and "sflocked sf" and sfd: "\<forall>x. \<exists>s. sfd sf x s (f x x)"
  define sf' where "sf' \<equiv> \<lambda>x s. sf (cpx x) s"
  have pr': "n2pr sf'"
    using sf'_def pr n2pr_comp_subI n2pr_cpxI by fastforce
  have sfd': "\<forall>x. \<exists>s. sfd sf' x s (f (cpx x) (cpx x))"
    using sfd pr' sf'_def sfd_def by force
  show "recf (\<lambda>x. f (cpx x) (cpx x))"
    using pr' recf_sfdI sfd' by auto
qed

(* any n2gr function composition may be converted into a recf function *)
lemma n2gr_recf: "n2gr (\<lambda>x y. fp \<langle>x,y\<rangle>) \<Longrightarrow> recf fp"
proof -
  assume gr: "n2gr (\<lambda>x y. fp \<langle>x,y\<rangle>)"
  define f' where "f' \<equiv> \<lambda>x y. fp \<langle>x,y\<rangle>"
  have "n2gr f' \<Longrightarrow> recf (\<lambda>xy. f' (cpx xy) (cpy xy))"
  proof (induction rule: n2gr.induct)
    fix f
    show "n2pr f \<Longrightarrow> recf (\<lambda>xy. f (cpx xy) (cpy xy))"
      by (simp add: recf_compI recf_cpx recf_cpy)
  next
    fix f g h1 h2
    assume f: "f = n2comp_sub g h1 h2" and 
           rg: "recf (\<lambda>xy. g (cpx xy) (cpy xy))" and
           grh1: "n2gr h1" and rh1: "recf (\<lambda>xy. h1 (cpx xy) (cpy xy))" and
           grh2: "n2gr h2" and rh2: "recf (\<lambda>xy. h2 (cpx xy) (cpy xy))"
    define hp where "hp \<equiv> \<lambda>xy. \<langle>h1 (cpx xy) (cpy xy),h2 (cpx xy) (cpy xy)\<rangle>"
    from rg and rh1 and rh2 have "recf (\<lambda>xy. g (cpx (hp xy)) (cpy (hp xy)))"
      by (unfold hp_def, rule recf_comp_subs)
    then have "recf (\<lambda>xy. g (h1 (cpx xy) (cpy xy)) (h2 (cpx xy) (cpy xy)))"
      by (simp add: hp_def)
    then show "recf (\<lambda>xy. f (cpx xy) (cpy xy))"
      by (simp add: f)
  next
    fix f2 g2
    assume f2: "f2 = n2comp_mu g2" and grg: "n2gr g2" and rg2: "recf (\<lambda>xy. g2 (cpx xy) (cpy xy))" and
           ne0: "\<forall>xy. \<exists>s. g2 xy s \<noteq> 0"
    define g1 where "g1 \<equiv> \<lambda>xy. g2 (cpx xy) (cpy xy)"
    have rg1: "recf g1" by (simp add: g1_def rg2)
    have mu: "f2 = n2comp_mu (\<lambda>x y. g1 \<langle>x,y\<rangle>)" by (simp add: f2 g1_def)
    have indepy: "\<forall>x y. f2 x x = f2 x y" using f2 n2comp_mu_def by auto
    have "recf (\<lambda>x. f2 x x)"
      by (metis mu cpair_cpx_simp cpair_cpy_simp g1_def ne0 recf_mu rg1)
    then have "recf (\<lambda>x. f2 (cpx x) (cpx x))"
      by (rule recf_fxx_fcxcx)
    then show "recf (\<lambda>xy. f2 (cpx xy) (cpy xy))"
      by (metis (no_types, lifting) ext indepy)
  qed
  then show "recf fp"
    by (simp add: f'_def gr)
qed

(* the n2gr and recf formulations of general recursion are equivalent in both directions *)
lemma n2gr_eq_recf: "n2gr (\<lambda>x y. fp \<langle>x,y\<rangle>) = recf fp"
  using n2gr_recf recf_n2gr by blast

(* any n2grt function composition may be converted into a recf function *)
lemma n2grt_recf: "n2grt (\<lambda>x y. fp \<langle>x,y\<rangle>) \<Longrightarrow> recf fp"
proof -
  assume gr: "n2grt (\<lambda>x y. fp \<langle>x,y\<rangle>)"
  define f' where "f' \<equiv> \<lambda>x y. fp \<langle>x,y\<rangle>"
  have "n2grt f' \<Longrightarrow> recf (\<lambda>xy. f' (cpx xy) (cpy xy))"
  proof (induction rule: n2grt.induct)
    fix f
    show "n2init f \<Longrightarrow> recf (\<lambda>xy. f (cpx xy) (cpy xy))"
      by (simp add: n2prIni recf_compI recf_cpx recf_cpy)
  next
    (* composition by function substitution *)
    fix f g h1 h2
    assume f: "f = n2comp_sub g h1 h2" and 
           rg: "recf (\<lambda>xy. g (cpx xy) (cpy xy))" and
           rh1: "recf (\<lambda>xy. h1 (cpx xy) (cpy xy))" and
           rh2: "recf (\<lambda>xy. h2 (cpx xy) (cpy xy))"
    define hp where "hp \<equiv> \<lambda>xy. \<langle>h1 (cpx xy) (cpy xy),h2 (cpx xy) (cpy xy)\<rangle>"
    from rg and rh1 and rh2 have "recf (\<lambda>xy. g (cpx (hp xy)) (cpy (hp xy)))"
      by (unfold hp_def, rule recf_comp_subs)
    then have "recf (\<lambda>xy. g (h1 (cpx xy) (cpy xy)) (h2 (cpx xy) (cpy xy)))"
      by (simp add: hp_def)
    then show "recf (\<lambda>xy. f (cpx xy) (cpy xy))"
      by (simp add: f)
  next
    (* composition by primitive recursion *)
    fix f g h h'
    assume f: "f = n2comp_rec g h h'" and g: "recf (\<lambda>xy. g (cpx xy) (cpy xy))" and
           h: "recf (\<lambda>xy. h (cpx xy) (cpy xy))" and h': "recf (\<lambda>xy. h' (cpx xy) (cpy xy))"
    define g1 where "g1 \<equiv> \<lambda>xy. g (cpx xy) (cpy xy)"
    define h1 where "h1 \<equiv> \<lambda>xy. h (cpx xy) (cpy xy)"
    define h'1 where "h'1 \<equiv> \<lambda>xy. h' (cpx xy) (cpy xy)"
    have f': "f = n2comp_rec (\<lambda>x y. g1 \<langle>x,y\<rangle>) (\<lambda>x y. h1 \<langle>x,y\<rangle>) (\<lambda>x y. h'1 \<langle>x,y\<rangle>)"
      by (simp add: f g1_def h'1_def h1_def)
    have rg1: "recf g1" by (simp add: g g1_def)
    have rh1: "recf h1" by (simp add: h h1_def)
    have rh'1: "recf h'1" by (simp add: h' h'1_def)
    show "recf (\<lambda>xy. f (cpx xy) (cpy xy))"
      by (simp add: f' recf_primrec rg1 rh'1 rh1)
  next
    (* composition by the minimization operator *)
    fix f2 g2
    assume f2: "f2 = n2comp_mu g2" and rg2: "recf (\<lambda>xy. g2 (cpx xy) (cpy xy))" and
           ne0: "\<forall>xy. \<exists>s. g2 xy s \<noteq> 0"
    define g1 where "g1 \<equiv> \<lambda>xy. g2 (cpx xy) (cpy xy)"
    have rg1: "recf g1" by (simp add: g1_def rg2)
    have mu: "f2 = n2comp_mu (\<lambda>x y. g1 \<langle>x,y\<rangle>)" by (simp add: f2 g1_def)
    have indepy: "\<forall>x y. f2 x x = f2 x y" using f2 n2comp_mu_def by auto
    have "recf (\<lambda>x. f2 x x)"
      by (metis mu cpair_cpx_simp cpair_cpy_simp g1_def ne0 recf_mu rg1)
    then have "recf (\<lambda>x. f2 (cpx x) (cpx x))"
      by (rule recf_fxx_fcxcx)
    then show "recf (\<lambda>xy. f2 (cpx xy) (cpy xy))"
      by (metis (no_types, lifting) ext indepy)
  qed
  then show "recf fp"
    by (simp add: f'_def gr)
qed

(* the n2grt and recf formulations of general recursion are equivalent in both directions *)
lemma n2grt_eq_recf: "n2grt (\<lambda>x y. fp \<langle>x,y\<rangle>) = recf fp"
proof (intro iffI)
  show "n2grt (\<lambda>x y. fp \<langle>x,y\<rangle>) \<Longrightarrow> recf fp"
    by (rule n2grt_recf)
next
  assume "recf fp"
  then have "n2gr (\<lambda>x y. fp \<langle>x,y\<rangle>)"
    by (rule recf_n2gr)
  then show "n2grt (\<lambda>x y. fp \<langle>x,y\<rangle>)"
    by (rule n2gr_n2grt)
qed


subsection "Natural-number codes for general-recursive functions"

lemma recfcodeI: "spnf (pr2fi i) f \<Longrightarrow> n = \<lbrace>i\<rbrace> \<Longrightarrow> recfcode n f"
  using recfcode_def by auto

lemma recfcodeE: "recfcode n f \<Longrightarrow> (\<And>i. spnf (pr2fi i) f \<Longrightarrow> n = \<lbrace>i\<rbrace> \<Longrightarrow> P) \<Longrightarrow> P"
  using recfcode_def by auto

lemma recfcode_recf: "recfcode n f \<Longrightarrow> recf f"
  using recf_def recfcode_def by auto

(* every general-recursive function has a numeric code (though codes aren't unique) *)
lemma recfcode_ex: "recf f \<Longrightarrow> \<exists>n. recfcode n f"
  using n2pr_iff_pr2fi recf_def recfcode_def spnf_def by auto

(* any given recfcode represents a unique general-recursive function *)
lemma "recfcode n f \<Longrightarrow> recfcode n f' \<Longrightarrow> f = f'"
proof -
  assume rcf: "recfcode n f" and rcf': "recfcode n f'"
  obtain sfi where sf: "spnf (pr2fi sfi) f" and nsfi: "n = \<lbrace>sfi\<rbrace>" using rcf recfcode_def by blast
  obtain sfi' where sf': "spnf (pr2fi sfi') f'" and nsfi': "n = \<lbrace>sfi'\<rbrace>" using rcf' recfcode_def by blast
  have "sfi = sfi'" using nsfi nsfi' by blast
  then show "f = f'" using sf sf' spnf_unique by blast
qed


subsection "Recursiveness of HOL predicates via spnp"

(* intro/elim rules based on n2pr and sfd *)
lemma recpI: "n2pr sf \<Longrightarrow> \<forall>x. sfde sf x \<lbrace>p x\<rbrace> \<Longrightarrow> recp p"
  using spnpI by blast

lemma recpE: "recp p \<Longrightarrow> (\<And>sf. n2pr sf \<Longrightarrow> \<forall>x. sfde sf x \<lbrace>p x\<rbrace> \<Longrightarrow> P) \<Longrightarrow> P"
  using spnp_def by auto

lemma recp_sfdI: "n2pr sf \<Longrightarrow> \<forall>x. \<exists>y. sfd sf x y \<lbrace>p x\<rbrace> \<Longrightarrow> recp p"
  using sfde_def spnp_def by auto

lemma recp_sfdE: "recp p \<Longrightarrow> (\<And>sf. n2pr sf \<Longrightarrow> \<forall>x. \<exists>y. sfd sf x y \<lbrace>p x\<rbrace> \<Longrightarrow> P) \<Longrightarrow> P"
  using sfde_def spnp_def by auto

lemma recp_const: "recp (\<lambda>x. c)"
  by (metis recfE recf_const spnpI)

lemma recp_recf: "recp p = recf (\<lambda>x. \<lbrace>p x\<rbrace>)"
  by (meson recfE recfI spnp_def)

(* compose a recursive predicate via a primitive-recursive function and two recursive functions *)
lemma recp_compI: "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>) \<Longrightarrow> recf F \<Longrightarrow> recf G \<Longrightarrow> recp (\<lambda>n. p (F n) (G n))"
proof -
  assume "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>)" and "recf F" and "recf G"
  then have "recf (\<lambda>n. \<lbrace>p (F n) (G n)\<rbrace>)" by (rule recf_compI)
  then show "recp (\<lambda>n. p (F n) (G n))" by (meson recfE recpI)
qed

(* true but trivial
lemma recp_compI: "n2pr (\<lambda>x y. \<lbrace>p x y\<rbrace>) \<Longrightarrow> recf (\<lambda>x. \<lbrace>q x\<rbrace>) \<Longrightarrow> recf (\<lambda>x. \<lbrace>r x\<rbrace>) \<Longrightarrow> recp (\<lambda>n. p (q n) (r n))"
  by (simp add: recp_comp_recfI)
*)


subsection "Constraining a step function to a particular result: sfonly"

lemma sfonly_ne0_eqr: "sfonly p r x y \<noteq> 0 \<Longrightarrow> sfonly p r x y = Suc r"
  by (meson sfonly_def)

lemma sfonly_sfdI: assumes sfd: "sfd p x y r" shows "sfd (sfonly p r) x y r"
proof -
  have plt: "\<forall>z<y. p x z = 0" using sfd sfd_def by blast
  then have lt: "\<forall>z<y. sfonly p r x z = 0" using sfonly_def sflock_pred0 by auto
  have "p x y = Suc r" using sfd sfdE by blast
  then have "sfonly p r x y = Suc r" by (simp add: plt sfonly_def sflock_pred0)
  then show "sfd (sfonly p r) x y r" by (simp add: lt sfdI)
qed

lemma sfonly_sfdeI: "sfde p x r \<Longrightarrow> sfde (sfonly p r) x r"
  using sfonly_sfdI sfde_def by blast

lemma sfonly_sfntI: "sfnt p x \<Longrightarrow> sfnt (sfonly p r) x"
  by (metis sfonly_def sfde_sflock sfnt_def sfnt_nex_sfde)

lemma sfonly_sfde_ne_sfntI: "sfde p x r' \<Longrightarrow> r' \<noteq> r \<Longrightarrow> sfnt (sfonly p r) x"
  by (metis sfonly_def sfdE sfd_sflock sfde_def sflocked_lock sflocked_unique sfnt_def)

lemma sfonly_sfdeE: "sfde (sfonly p r) x r \<Longrightarrow> sfde p x r"
  by (metis sfnt_nex_sfde sfonly_sfde_ne_sfntI sfonly_sfntI)

lemma sfonly_or: "sfde (sfonly p r) x r \<or> sfnt (sfonly p r) x"
  by (meson sfonly_def sfonly_sfdeI sfdomE sfdom_sfnt sfr_def sfr_sfde)

lemma sflocked_sfonly: "sflocked (sfonly p r)"
  using sfonly_def sflocked_def sflocked_lock by auto

lemma n2pr_sfonlyI [intro!]: "n2pr f \<Longrightarrow> n2pr (sfonly f r)"
  by (unfold sfonly_def, auto)

lemma sfonly_sfpd: "sfpd (sfonly p r) x r"
  by (simp add: sfonly_or sfpd_def)


subsection "Jointly result-constraining a pair of step functions: sfonly2"

lemma sfonly2_ne0_eqr: "sfonly2 p q r x y \<noteq> 0 \<Longrightarrow> sfonly2 p q r x y = Suc r"
  by (meson sfonly2_def)

lemma sfonly2_sfdI:
  assumes dp: "sfd p x yp r" and dq: "sfd q x yq r"
  shows "sfd (sfonly2 p q r) x (max yp yq) r"
proof -
  define y2 where "y2 \<equiv> max yp yq"
  have ltp0: "\<forall>z<yp. p x z = 0" using dp sfd_def by blast
  have eqpr: "p x yp = Suc r" using dp sfdE by blast
  have ltq0: "\<forall>z<yq. q x z = 0" using dq sfd_def by blast
  have eqqr: "q x yq = Suc r" using dq sfdE by blast
  have lt2: "\<forall>z<y2. sfonly2 p q r x z = 0"
  proof (auto)
    fix z
    assume "z < y2"
    then have "sflock p x z \<noteq> Suc r \<or> sflock q x z \<noteq> Suc r"
      by (metis add_is_0 dp dq less_max_iff_disj plus_1_eq_Suc sfd_def sfd_sflock y2_def
          zero_neq_one)
    then show "sfonly2 p q r x z = 0" using sfonly2_def by presburger
  qed
  have "sfonly2 p q r x y2 = Suc r"
    by (metis ltp0 ltq0 eqpr eqqr max.cobounded1 max.cobounded2 sfonly2_def sflock_mono 
        sflock_pred0 y2_def)
  then show "sfd (sfonly2 p q r) x (max yp yq) r"
    using lt2 sfd_def y2_def by blast
qed

lemma sfonly2_sfdeI: "sfde p x r \<Longrightarrow> sfde q x r \<Longrightarrow> sfde (sfonly2 p q r) x r"
  by (meson sfonly2_sfdI sfde_def)

(* if either input function is nonterminating, then the composition is nonterminating *)
lemma sfonly2_sfntI1: "sfnt p x \<Longrightarrow> sfnt (sfonly2 p q r) x"
  by (simp add: sfonly2_def sflock_pred0 sfnt_def)
lemma sfonly2_sfntI2: "sfnt q x \<Longrightarrow> sfnt (sfonly2 p q r) x"
  by (simp add: sfonly2_def sflock_pred0 sfnt_def)

(* if either input function yields the wrong result, then the composition is nonterminating *)
lemma sfonly2_sfde_ne_sfntI1: "sfde p x r' \<Longrightarrow> r' \<noteq> r \<Longrightarrow> sfnt (sfonly2 p q r) x"
  by (metis sfonly2_def sfdeE sfde_sflock sflocked_lock sflocked_unique sfnt_def)
lemma sfonly2_sfde_ne_sfntI2: "sfde q x r' \<Longrightarrow> r' \<noteq> r \<Longrightarrow> sfnt (sfonly2 p q r) x"
  by (metis sfonly2_def sfdeE sfde_sflock sflocked_lock sflocked_unique sfnt_def)

lemma sfonly2_or: "sfde (sfonly2 p q r) x r \<or> sfnt (sfonly2 p q r) x"
  by (metis sfonly2_def sfonly2_sfdeI sfnt_def sfr_def sfr_sfde)

lemma sflocked_sfonly2: "sflocked (sfonly2 p q r)"
  using sfonly2_def sflocked_def sflocked_lock by force

lemma n2pr_sfonly2I [intro!]: "n2pr f \<Longrightarrow> n2pr g \<Longrightarrow> n2pr (sfonly2 f g r)"
  by (unfold sfonly2_def, auto)

lemma sfonly2_sfde_iff: "sfde (sfonly2 p q r) x r \<longleftrightarrow> sfde p x r \<and> sfde q x r"
  by (metis sfnt_nex_sfde sfonly2_sfdeI sfonly2_sfde_ne_sfntI1 sfonly2_sfde_ne_sfntI2 sfonly2_sfntI1
      sfonly2_sfntI2)

lemma sfonly2_sfpd: "sfpd (sfonly2 p q r) x r"
  by (simp add: sfonly2_or sfpd_def)


subsection "Parallel composition of step functions"

lemma sflocked_sfpar: "sflocked (sfpar g h)"
  by (simp add: sflocked_lock sfpar_def)

lemma n2pr_sfparI [intro!]: "n2pr g \<Longrightarrow> n2pr h \<Longrightarrow> n2pr (sfpar g h)"
  by (unfold sfpar_def, auto)

lemma sfpar_0I: "\<forall>z\<le>y. g x z = 0 \<Longrightarrow> \<forall>z\<le>y. h x z = 0 \<Longrightarrow> sfpar g h x y = 0"
  by (simp add: sflock_pred0 sfpar_def)

lemma sfpar_gI: "g x y \<noteq> 0 \<Longrightarrow> \<forall>z<y. g x z = 0 \<Longrightarrow> \<forall>z<y. h x z = 0 \<Longrightarrow> sfpar g h x y = g x y"
  using sflock_pred0 sfpar_def by presburger

lemma sfpar_hI: "\<forall>z\<le>y. g x z = 0 \<Longrightarrow> \<forall>z<y. h x z = 0 \<Longrightarrow> sfpar g h x y = h x y"
  using le_eq_less_or_eq sflock_pred0 sfpar_def by presburger

lemma sfpar_sfdE: assumes r: "sfpar g h x y = Suc r" shows "\<exists>z\<le>y. sfd g x z r \<or> sfd h x z r"
proof -
  obtain z where le: "z \<le> y" and sfd: "sfd (sfpar g h) x z r"
    using r sflocked_sfd_exE sflocked_sfpar by blast
  have "sfd g x z r \<or> sfd h x z r"
  proof (cases "g x z \<noteq> 0")
    case True
    then show ?thesis
      using sfd sfd_def sfd_sflock sfpar_def by auto
  next
    case False
    then show ?thesis
      by (smt (verit, del_insts) sfd sfdE sfdI sfd_sflock sfpar_def)
  qed
  then show ?thesis using le by auto
qed

lemma sfpar_sflockE:
  assumes r: "sfpar g h x y = Suc r" 
  shows "sflock g x y = Suc r \<or> sflock h x y = Suc r"
  by (meson r sfd_mono_sfr sfpar_sfdE sfr_def)

lemma sfpar_sfdeE: assumes "sfpar g h x y = Suc r" shows "sfde g x r \<or> sfde h x r"
  using assms sfd_sfde sfpar_sfdE by blast

lemma sfpar_sfde_or: assumes "sfde (sfpar g h) x r" shows "sfde g x r \<or> sfde h x r"
  by (meson assms sfdeE sfpar_sfdeE)

lemma sfpar_g0E: assumes p: "sfpar g h x y = 0" and z: "z \<le> y" shows "g x z = 0 \<and> h x z = 0"
proof (cases "g x z = 0 \<and> h x z = 0", simp)
  assume "\<not> (g x z = 0 \<and> h x z = 0)"
  then have "g x z \<noteq> 0 \<or> h x z \<noteq> 0" by simp
  then show ?thesis
  proof (elim disjE)
    assume "g x z \<noteq> 0"
    then obtain s r where s: "s \<le> z" and r: "sfd g x s r"
      by (metis bot_nat_0.extremum gr0_conv_Suc le_eq_less_or_eq sflock_ne0 sfr_def sfr_ex_sfd)
    then show ?thesis
      by (smt (z3) p sflock_ne0 sflocked0E sflocked_sfpar sfpar_def z)
  next
    assume "h x z \<noteq> 0"
    then obtain s r where s: "s \<le> z" and r: "sfd h x s r"
      by (metis bot_nat_0.extremum gr0_conv_Suc le_eq_less_or_eq sflock_ne0 sfr_def sfr_ex_sfd)
    then show ?thesis
      by (smt (z3) p sflock_ne0 sflocked0E sflocked_sfpar sfpar_def z)
  qed
qed

lemma sfpar_0_lty: "sfpar g h x y = 0 \<Longrightarrow> \<forall>z\<le>y. g x z = 0 \<and> h x y = 0"
  by (metis order_refl sfpar_g0E)

(* key property: if either input function is nonterminating on parameter x,
   the parallel composition behaves like the other input function. *)
lemma sfpar_sfnt_sfdI1: "sfnt g x \<Longrightarrow> sfd (sfpar g h) x y r \<longleftrightarrow> sfd h x y r"
  using sfd_def sfd_sflock sfnt_def sfpar_def by force
lemma sfpar_sfnt_sfdI2: "sfnt h x \<Longrightarrow> sfd (sfpar g h) x y r \<longleftrightarrow> sfd g x y r"
  using sfd_def sfd_sflock sfnt_def sfpar_def by auto

lemma sfpar_sfnt_sfdeI1: "sfnt g x \<Longrightarrow> sfde (sfpar g h) x r \<longleftrightarrow> sfde h x r"
  by (simp add: sfde_def sfpar_sfnt_sfdI1)
lemma sfpar_sfnt_sfdeI2: "sfnt h x \<Longrightarrow> sfde (sfpar g h) x r \<longleftrightarrow> sfde g x r"
  by (simp add: sfde_def sfpar_sfnt_sfdI2)

(* if either of the input functions produce a result for parameter x at step y,
   then the parallel composition similarly yields some result on x at step y. *)
lemma sfpar_any_result: "sflock g x y \<noteq> 0 \<or> sflock h x y \<noteq> 0 \<Longrightarrow> sfpar g h x y \<noteq> 0"
  by (metis less_or_eq_imp_le sflock_pred0 sfpar_g0E)

(* if the input functions have only one possible result for a given parameter x,
   then the parallel composition can similarly have only that possible output for x *)
lemma sfpar_sfpdI: "sfpd g x r \<Longrightarrow> sfpd h x r \<Longrightarrow> sfpd (sfpar g h) x r"
  by (meson sfdE sfpar_sfdE sfpd_sfdE sfpd_sfdI)

lemma sfpar_sole_result:
  assumes g: "sflock g x y \<noteq> 0 \<Longrightarrow> sflock g x y = Suc r" and
          h: "sflock h x y \<noteq> 0 \<Longrightarrow> sflock h x y = Suc r"
        shows "sfpar g h x y \<noteq> 0 \<Longrightarrow> sfpar g h x y = Suc r"
  using g gr0_conv_Suc h sfpar_sflockE by fastforce

(* if one function returns a result and the other function at most agrees with it... *)
lemma sfpar_sfde_sfpdI1: "sfde g x r \<Longrightarrow> sfpd h x r \<Longrightarrow> sfde (sfpar g h) x r"
  by (metis Zero_not_Suc sfdeE sfde_sflock sfnt_def sfpar_any_result sfpar_sfpdI sfpd_def)
lemma sfpar_sfde_sfpdI2: "sfpd g x r \<Longrightarrow> sfde h x r \<Longrightarrow> sfde (sfpar g h) x r"
  using sfpar_sfde_sfpdI1 sfpar_sfnt_sfdeI1 sfpd_def by blast


subsection "Bottom: the standard always-nonterminating step function"

lemma sfd_sfBot: "sfd sfBot x y r = False" by (simp add: sfBot_def sfd_def)
lemma sfde_sfBot: "sfde sfBot x r = False" by (simp add: sfd_sfBot sfde_def)
lemma sfnt_sfBot: "sfnt sfBot x" by (simp add: sfBot_def sfnt_def)

(* conveniently, the Gödel code for the standard bottom step function is zero *)
lemma encode_sfiBot: "\<lbrace>sfiBot\<rbrace> = 0"
  by (auto simp: sfiBot_def encode_pridx_def encode_grifc_def cpair_zero)


end