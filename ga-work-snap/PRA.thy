section "Skolem's Primitive Recursive Arithmetic (PRA) deduction system"

theory PRA
  imports Indexed_Recursion Arithmetic
begin


subsection "Target-logic syntax for 2-argument application of primitive-recursive functions"

locale pra_app = fixes trmApp :: "pridx \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("_\<^bold>[_,_\<^bold>]" [196,0,0] 195)


subsection "Inference rules for primitive-recursive functions"

(* initial functions for primitive recursion *)
locale pra_initf = entails + pra_app + trm_eq + trm_nat_cons +
  assumes ir_init0: "\<Gamma> \<turnstile> prInit rInit0\<^bold>[x,y\<^bold>] \<^bold>= \<^bold>0"
    and   ir_initS: "\<Gamma> \<turnstile> prInit rInitS\<^bold>[x,y\<^bold>] \<^bold>= \<^bold>S(x)"
    and   ir_initL: "\<Gamma> \<turnstile> prInit rInitL\<^bold>[x,y\<^bold>] \<^bold>= x"
    and   ir_initR: "\<Gamma> \<turnstile> prInit rInitR\<^bold>[x,y\<^bold>] \<^bold>= y"

(* function composition by substitution *)
locale pra_sub = entails + pra_app + trm_eq +
  assumes ir_sub: "\<Gamma> \<turnstile> prSub g h1 h2\<^bold>[x,y\<^bold>] \<^bold>= g\<^bold>[h1\<^bold>[x,y\<^bold>],h2\<^bold>[x,y\<^bold>]\<^bold>]"

(* function composition by primitive recursion *)
locale pra_rec = entails + pra_app + trm_eq + trm_nat_cons +
  assumes ir_rec0: "\<Gamma> \<turnstile> prRec g h1 h2\<^bold>[x,\<^bold>0\<^bold>] \<^bold>= g\<^bold>[x,\<^bold>0\<^bold>]"  (* base case *)
    and   ir_recS: "\<Gamma> \<turnstile> prRec g h1 h2\<^bold>[x,\<^bold>S(y)\<^bold>] \<^bold>= h\<^bold>[h'\<^bold>[x,y\<^bold>],prRec g h1 h2\<^bold>[x,y\<^bold>]\<^bold>]" (* suc *)

(* wrap up all of the inference rules comprising PRA *)
locale pra_rules = ca_nat_cons + ca_nat_ind + pra_initf + pra_sub + pra_rec


subsection "Positive development of PRA based on classical propositional logic"

(* develop properties of PRA and extensions to it *)
locale pra_nat = cl_preq + trm_nat_cons_subm + pra_rules
begin

abbreviation trm_fun :: "pridx \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where
  "trm_fun i x y \<equiv> trmOpr \<lbrace>i::pridx\<rbrace> 0 [x,y]"

(* prove the correspondence between primitive-recursive functions in PRA and in HOL *)
lemma "(pr2fi i) x y = z \<Longrightarrow> \<Gamma> \<turnstile> i\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
proof (induction i arbitrary: x y z)
  (* the initial functions *)
  fix i x y z
  assume z: "pr2fi (prInit i::pridx) x y = z"
  show "\<Gamma> \<turnstile> prInit i\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
  proof (cases i)
    assume i: "i = rInit0"
    from i and z have z': "z = 0" by (simp)
    then show "\<Gamma> \<turnstile> prInit i\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" by (simp add: i ir_init0 z')
  next
    assume i: "i = rInitS"
    from i and z have z': "z = Suc x" by (simp)
    then show "\<Gamma> \<turnstile> prInit i\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" by (simp add: i ir_initS z')
  next
    assume i: "i = rInitL"
    from i and z have z': "z = x" by (simp)
    then show "\<Gamma> \<turnstile> prInit i\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" by (simp add: i ir_initL z')
  next
    assume i: "i = rInitR"
    from i and z have z': "z = y" by (simp)
    then show "\<Gamma> \<turnstile> prInit i\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" by (simp add: i ir_initR z')
  qed
next
  (* function substitution *)
  fix g h1 h2 x y z
  assume g: "\<And>x y z. pr2fi g x y = z \<Longrightarrow> \<Gamma> \<turnstile> g\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         h1: "\<And>x y z. pr2fi h1 x y = z \<Longrightarrow> \<Gamma> \<turnstile> h1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         h2: "\<And>x y z. pr2fi h2 x y = z \<Longrightarrow> \<Gamma> \<turnstile> h2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         z: "pr2fi (prSub g h1 h2) x y = z"
  from z have z': "pr2fi g (pr2fi h1 x y) (pr2fi h2 x y) = z" by (simp)

  (* get the g, h1, h2 instances of the induction hypotheses that we'll need *)
  from h1 have h1': "\<Gamma> \<turnstile> h1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(pr2fi h1 x y)" by (simp)
  from h2 have h2': "\<Gamma> \<turnstile> h2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(pr2fi h2 x y)" by (simp)
  from g have g': "\<Gamma> \<turnstile> g\<^bold>[\<^bold>n(pr2fi h1 x y), \<^bold>n(pr2fi h2 x y)\<^bold>] \<^bold>= 
                       \<^bold>n(pr2fi g (pr2fi h1 x y) (pr2fi h2 x y))" by (simp)

  (* rewrite the function substitution rule *)
  then have "\<Gamma> \<turnstile> (prSub g h1 h2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= g\<^bold>[h1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],h2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]\<^bold>])"
    by (simp add: ir_sub)
  then have "\<Gamma> \<turnstile> (prSub g h1 h2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= g\<^bold>[\<^bold>n(pr2fi h1 x y),\<^bold>n(pr2fi h2 x y)\<^bold>])"
    by (metis ir_eq_sym ir_eq_trans ir_init0 ir_initL ir_recS)
  then have "\<Gamma> \<turnstile> (prSub g h1 h2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(pr2fi g (pr2fi h1 x y) (pr2fi h2 x y)))"
    using g' ir_eq_trans by blast
  then show "\<Gamma> \<turnstile> (prSub g h1 h2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(z))"
    by (simp add: z')
next
  (* primitive recursion *)
  fix g h h' x y z
  assume g: "\<And>x y z. pr2fi g x y = z \<Longrightarrow> \<Gamma> \<turnstile> g\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         h: "\<And>x y z. pr2fi h x y = z \<Longrightarrow> \<Gamma> \<turnstile> h\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         h': "\<And>x y z. pr2fi h' x y = z \<Longrightarrow> \<Gamma> \<turnstile> h'\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
  show "pr2fi (prRec g h h') x y = z \<Longrightarrow> \<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
  proof (induction y arbitrary: x z)
    (* base case y=0 *)
    fix x z
    assume "pr2fi (prRec g h h') x 0 = z"
    then have "pr2fi g x 0 = z" by (simp)
    then have z: "\<Gamma> \<turnstile> g\<^bold>[\<^bold>nx,\<^bold>n0\<^bold>] \<^bold>= \<^bold>nz" by (rule g)

    (* instantiate the base-case recursion rule appropriately *)
    have "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>n0\<^bold>] \<^bold>= g\<^bold>[\<^bold>nx,\<^bold>n0\<^bold>]"
      by (simp add: ir_rec0)

    (* substitute equals for equals using z *)
    then show "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>n0\<^bold>] \<^bold>= \<^bold>nz"
      using ir_eq_trans z by blast
  next
    (* inductive step case Suc(y) *)
    fix x y z
    assume ih: "\<And>x z. pr2fi (prRec g h h') x y = z \<Longrightarrow> \<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
           z: "pr2fi (prRec g h h') x (Suc y) = z"
    from z have z': "z = pr2fi h (pr2fi h' x y) (pr2fi (prRec g h h') x y)" by (simp)

    (* get the instances of the induction hypotheses that we'll need *)
    from h' have hh': "\<Gamma> \<turnstile> h'\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(pr2fi h' x y)" by (simp)
    from ih have ih': "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(pr2fi (prRec g h h') x y)" by (simp)
    from h have hh: "\<Gamma> \<turnstile> h\<^bold>[\<^bold>n(pr2fi h' x y), \<^bold>n(pr2fi (prRec g h h') x y)\<^bold>] \<^bold>= 
                          \<^bold>n(pr2fi h (pr2fi h' x y) (pr2fi (prRec g h h') x y))" by (simp)

    (* instantiate the step-case recursion rule appropriately *)
    have "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>S \<^bold>ny\<^bold>] \<^bold>= h\<^bold>[h'\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],prRec g h h'\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]\<^bold>]"
      by (simp add: ir_recS)

    (* substitute h' *)
    then have "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>S \<^bold>ny\<^bold>] \<^bold>= h\<^bold>[\<^bold>n(pr2fi h' x y),prRec g h h'\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]\<^bold>]"
      by (metis ir_eq_sym ir_eq_trans ir_init0 ir_initL ir_recS)

    (* substitute using the induction hypothesis *)
    then have "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>S \<^bold>ny\<^bold>] \<^bold>= h\<^bold>[\<^bold>n(pr2fi h' x y),\<^bold>n(pr2fi (prRec g h h') x y)\<^bold>]"
      by (metis ir_eq_sym ir_eq_trans ir_init0 ir_initL ir_recS)

    (* substitute h *)
    then have "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>S \<^bold>ny\<^bold>] \<^bold>= \<^bold>n(pr2fi h (pr2fi h' x y) (pr2fi (prRec g h h') x y))"
      using hh ir_eq_trans by blast
    then show "\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>nx,\<^bold>n(Suc y)\<^bold>] \<^bold>= \<^bold>nz"
      by (simp add: z')
  qed
qed

(* XXX interpretation trm_pr2_eq *)

(* prove that all theorems of PRA are true with respect to semantics in HOL
   (will have to do that below in concrete PRA *)

end


subsection "Proof derivation rules for primitive-recursive functions"


(* helper locale to define the bodies of the initial functions in PRA *)
(* XXX deprecate *)
locale pra_initf_rifbody = trm_nat_cons
begin

(* translate a 2-argument recursive initial-function index into a function body in PRA syntax *)
fun rifbody :: "rifidx \<Rightarrow> trm" where
    rifbody_0: "rifbody (rInit0) = \<^bold>0"
  | rifbody_S: "rifbody (rInitS) = \<^bold>S \<^bold>v\<^sub>0"
  | rifbody_L: "rifbody (rInitL) = \<^bold>v\<^sub>0"
  | rifbody_R: "rifbody (rInitR) = \<^bold>v\<^sub>1"

end

(* XXX formulate these all as axioms schemes (since they already are anyway)
   and rename them all ax_? *)
locale pra_prf_initf = prf_derives + trm_eq + pra_initf_rifbody +
  assumes pr_initf: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmOpr \<lbrace>prInit i\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>v\<^sub>1] \<^bold>= rifbody i\<rbrakk>"
locale pra_prf_sub = prf_derives + trm_eq +
  assumes pr_sub: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmOpr \<lbrace>prSub g h1 h2::pridx\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>v\<^sub>1] \<^bold>= 
                       trmOpr \<lbrace>g\<rbrace> 0 [trmOpr \<lbrace>h1\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>v\<^sub>1], trmOpr \<lbrace>h2\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>v\<^sub>1]]\<rbrakk>"
locale pra_prf_rec = prf_derives + trm_eq + trm_nat_cons +
  assumes pr_rec0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmOpr \<lbrace>prRec g h h'::pridx\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>0] \<^bold>= trmOpr \<lbrace>g\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>0]\<rbrakk>"
    and   pr_recS: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmOpr \<lbrace>prRec g h h'\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>S \<^bold>v\<^sub>1] \<^bold>=
                        trmOpr \<lbrace>h\<rbrace> 0 [trmOpr \<lbrace>h'\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>v\<^sub>1],trmOpr \<lbrace>prRec g h h'\<rbrace> 0 [\<^bold>v\<^sub>0,\<^bold>v\<^sub>1]]\<rbrakk>"
locale pra_prf_rules = prf_ca_nat_cons + prf_ca_nat_ind + pra_prf_initf + pra_prf_sub + pra_prf_rec


subsection "Proof derivation rules for primitive-recursive functions"

(* our formulation of PRA assumes an injection from primitive-recursive function indices
   to natural-number operator codes. *)
(* XXX could probably have a "safe inference rules" extension too if formulated right *)
locale prf_propr =
  fixes oprApp :: "pridx \<Rightarrow> opr"   (* operator to apply a given function index *)
  assumes opr_inj: "inj oprApp"
begin

(* construct a term to apply 2-argument function index i to argument subterms x and y.
   using boldfaced parentheses for the target-logic syntax doesn't appear to work. *)
abbreviation trmApp :: "pridx \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("_\<^bold>[_, _\<^bold>]" [196,0,0] 195) where
  "trmApp i x y \<equiv> trmOpr (oprApp i) 0 [x,y]"

end

(* initial functions for primitive recursion *)
locale prf_n2f_init = prf_propr + prf_derives + trm_eq + pra_initf_rifbody +
  assumes pr_initf: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prInit i\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>] \<^bold>= rifbody i\<rbrakk>"

(* function composition by substitution *)
locale prf_n2f_sub = prf_propr + prf_derives + trm_eq +
  assumes ax_sub: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prSub g h1 h2\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>] \<^bold>= g\<^bold>[h1\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>], h2\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>]\<^bold>]\<rbrakk>"

(* function composition by primitive recursion *)
locale prf_n2f_rec = prf_propr + prf_derives + trm_eq + trm_nat_cons +
  assumes ax_rec0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>v\<^sub>0,\<^bold>0\<^bold>] \<^bold>= g\<^bold>[\<^bold>v\<^sub>0,\<^bold>0\<^bold>]\<rbrakk>"
    and   ax_recS: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prRec g h h'\<^bold>[\<^bold>v\<^sub>0,\<^bold>S\<^bold>v\<^sub>1\<^bold>] \<^bold>= h\<^bold>[h'\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>], prRec g h h'\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>]\<^bold>]\<rbrakk>"

locale prf_n2f_rules = prf_n2f_init + prf_n2f_sub + prf_n2f_rec

(* wrap-up: all of the proof derivation rules characterizing PRA including the underlying logic *)
locale prf_pra_rules = prf_ca_nat_rules + prf_cl_preq_rules + prf_n2f_rules


(* how to derive the PRA inference rules as entailments from the proof derivation rules *)
locale prf_pra = prf_pra_rules
begin

(* XXX *)

(* whether PR function f is ever actually used in PRA proof P 
definition fi_used :: "pridx \<Rightarrow> prf_proof \<Rightarrow> bool" where
  "fi_used f P \<equiv> \<exists>\<Gamma> x y z. P \<C>\<lbrakk>\<Gamma> \<turnstile> f\<^bold>[x,y\<^bold>] \<^bold>= z\<rbrakk>"
*)
(*
lemma fi_used_finite: "finite {f. fi_used f P}"
*)

end


subsection "Primitive recursive arithmetic (PRA)"


(* minimalist formulation of PRA in which all operators are primitive-recursive function codes,
   and all function applications take exactly two arguments *)
(* XXX when finished, this should replace the old formulation of concrete PRA later *)
locale pra_minimal
begin

definition opr0   :: opr where "opr0 \<equiv> \<lbrace>priof (\<lambda>x y. 0)\<rbrace>"
definition oprSuc :: opr where "oprSuc \<equiv> \<lbrace>priof (\<lambda>x y. Suc x)\<rbrace>"
definition oprEq  :: opr where "oprEq \<equiv> \<lbrace>priof (\<lambda>x y. \<lbrace>x = y\<rbrace>)\<rbrace>"
definition oprNe  :: opr where "oprNe \<equiv> \<lbrace>priof (\<lambda>x y. \<lbrace>x \<noteq> y\<rbrace>)\<rbrace>"
definition oprNeg :: opr where "oprNeg \<equiv> \<lbrace>priof (\<lambda>x y. \<lbrace>x = 0\<rbrace>)\<rbrace>"
definition oprOr  :: opr where "oprOr \<equiv> \<lbrace>priof (\<lambda>x y. \<lbrace>x \<noteq> 0 \<or> y \<noteq> 0\<rbrace>)\<rbrace>"

abbreviation trm0 :: "trm" ("\<^bold>0") where "\<^bold>0 \<equiv> trmOpr opr0 0 []"
abbreviation trmSuc :: "trm \<Rightarrow> trm" ("\<^bold>S _" [191] 190) where "\<^bold>S a \<equiv> trmOpr oprSuc 0 [a,\<^bold>0]"
abbreviation trmEq :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infix "\<^bold>=" 150) where "a \<^bold>= b \<equiv> trmOpr oprEq 0 [a,b]"
abbreviation trmNe :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infix "\<^bold>\<noteq>" 150) where "a \<^bold>\<noteq> b \<equiv> trmOpr oprNe 0 [a,b]"
abbreviation trmNeg :: "trm \<Rightarrow> trm" ("\<^bold>\<not>_" [140] 140) where "trmNeg a \<equiv> trmOpr oprNeg 0 [a,\<^bold>0]"
abbreviation trmOr :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<or>" 130) where "a \<^bold>\<or> b \<equiv> trmOpr oprOr 0 [a,b]"
abbreviation trmApp :: "pridx \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("_\<^bold>[_,_\<^bold>]" [196,0,0] 195) where
  "i\<^bold>[x,y\<^bold>] \<equiv> trmOpr \<lbrace>i\<rbrace> 0 [x,y]"

sublocale trm_nat_cons trm0 trmSuc .
sublocale trm_eq_istc trmEq by (unfold_locales, simp)
sublocale trm_neg_istc trmNeg
proof (unfold_locales)
  show "istc1 (\<lambda>a. trmOpr oprNeg 0 [a, trmOpr opr0 0 []])"
    by (simp add: inj_def istc1_def subm_dist1_def)
qed
sublocale trm_or_istc trmOr by (unfold_locales, simp)
sublocale pra_app trmApp .

(* import a derives predicate for classical logic with equality to build on *)
interpretation cl: prf_cl_preq_derives trmNeg trmOr trmEq 
  by (unfold_locales)

sublocale pra_initf_rifbody trm0 trmSuc .

(* define the derives predicate for primitive-recursive arithmetic *)
inductive derives :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<D>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    pr_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>M\<downharpoonright>\<Gamma> \<turnstile> M\<downharpoonright>c\<rbrakk>"
  | pr_hyp: "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> a\<rbrakk>"
  | pr_wk1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"
  | pr_negI:  "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>"
  | pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>"
  | pr_disjI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_eq_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]c\<rbrakk>"
  | pr_eq_refl: "P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>"
  | pr_eq_sym:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
  | pr_eq_trans: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>"
  | pr_suc_ne0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>"
  | pr_suc_eqE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>Sa \<^bold>= \<^bold>Sb\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  | pr_nat_ind: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>0]c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> [i\<Zpinj>\<^bold>S(\<^bold>vi)]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_initf: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prInit i \<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>] \<^bold>= rifbody i\<rbrakk>"
  | pr_sub: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prSub g h1 h2 \<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>] \<^bold>= g\<^bold>[h1\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>], h2\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>]\<^bold>]\<rbrakk>"
  | pr_rec0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prRec g h h' \<^bold>[\<^bold>v\<^sub>0,\<^bold>0\<^bold>] \<^bold>= g\<^bold>[\<^bold>v\<^sub>0,\<^bold>0\<^bold>]\<rbrakk>"
  | pr_recS: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prRec g h h' \<^bold>[\<^bold>v\<^sub>0,\<^bold>S\<^bold>v\<^sub>1\<^bold>] \<^bold>= h\<^bold>[h'\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>], prRec g h h' \<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>]\<^bold>]\<rbrakk>"

(* prove that proof derivation is monotonic (judgments may be added to proofs), as required *)
sublocale prf_derives_mono derives
proof (unfold_locales)
  fix P P' H c
  show "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> set P \<subseteq> set P' \<Longrightarrow> P' \<D>\<lbrakk>H \<turnstile> c\<rbrakk>"
    by (cases rule: derives.cases, auto intro: derives.intros)
qed

(* all terms and formulas are well-formed in this formulation of PRA *)
definition wff :: "trm \<Rightarrow> bool" where "wff t \<equiv> True"
definition wft :: "trm \<Rightarrow> bool" where "wft t \<equiv> True"

sublocale prf_derives_wff wff derives
  by (unfold_locales, simp add: wff_def)

(* import the full propositional logic with equality *)
sublocale prf_cl_prop_minimal derives trmNeg trmOr
  by (unfold_locales, auto intro: derives.intros)
sublocale prf_cl_preq_minimal wft wff derives trmNeg trmOr trmEq
  by (unfold_locales, auto intro: derives.intros simp: wff_def wft_def)

(* import all our strictly-positive reasoning about PRA *)
print_locale prf_pra
sublocale prf_pra derives trm0 trmSuc trmEq trmNe trmNeg trmOr oprApp
  oops (* need to bridge IR formulation to axiom schema formulation *)

end



(* Now we develop a closed set of inference rules defining both what's in and what's not in PRA,
   allowing us to reason not only about what's provable but also what's not provable.
   We use a type-class to parameterize this formulation with a function-code generator,
   which still gives us some extension power without messing with the inference ruleset . *)
locale pra_derivs = prf_propr
begin

(* Generate function indices representing particular HOL functions. *)
abbreviation idx_f0 :: "('b::coding) \<Rightarrow> pridx" where
  "idx_f0 c \<equiv> SOME i. \<forall>x. pr2fi i x x = \<lbrace>c\<rbrace>"
abbreviation idx_f1 :: "('b::coding \<Rightarrow> 'c::coding) \<Rightarrow> pridx" where
  "idx_f1 f \<equiv> SOME i. \<forall>x. pr2fi i \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>"
abbreviation idx_f2 :: "('b::coding \<Rightarrow> 'c::coding \<Rightarrow> 'd::coding) \<Rightarrow> pridx" where
  "idx_f2 f \<equiv> SOME i. \<forall>x y. pr2fi i \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"

(* These functions generate operator codes for PRA to represent particular HOL functions. *)
definition opr_f0 :: "('b::coding) \<Rightarrow> opr" where
  "opr_f0 c \<equiv> oprApp (idx_f0 c)"
definition opr_f1 :: "('b::coding \<Rightarrow> 'c::coding) \<Rightarrow> opr" where
  "opr_f1 f \<equiv> oprApp (idx_f1 f)"
definition opr_f2 :: "('b::coding \<Rightarrow> 'c::coding \<Rightarrow> 'd::coding) \<Rightarrow> opr" where
  "opr_f2 f \<equiv> oprApp (idx_f2 f)"

(* The operators in our PRA syntax are just codes of primitive-recursive functions.
   Since the primitive operators we need are all primitive recursive, this can include those. *)
definition oprNeg :: opr where "oprNeg \<equiv> opr_f1 (\<lambda>x. \<not>x)"
definition oprOr :: opr where "oprOr \<equiv> opr_f2 (\<or>)"
definition oprEq :: opr where "oprEq \<equiv> opr_f2 ((=)::nat \<Rightarrow> nat \<Rightarrow> bool)"
definition opr0 :: opr where "opr0 \<equiv> opr_f0 (0::nat)"
definition oprSuc :: opr where "oprSuc \<equiv> opr_f1 (Suc)"
definition oprAdd :: opr where "oprAdd \<equiv> opr_f2 ((+)::n2f)"
definition oprMul :: opr where "oprMul \<equiv> opr_f2 ((*)::n2f)"

abbreviation trmNegOpr :: "trm \<Rightarrow> trm" where "trmNegOpr a \<equiv> trmOpr oprNeg 0 [a]"

(* term constructors for the primitive operators *)
sublocale trm_neg_prim oprNeg.
sublocale trm_or_prim oprOr .
sublocale trm_eq_prim oprEq .
sublocale trm_nat_zero_prim opr0 .
sublocale trm_nat_suc_prim oprSuc .

abbreviation trmNeg' :: "trm \<Rightarrow> trm" ("\<^bold>\<not>_" [140] 140) where "\<^bold>\<not>a \<equiv> trmNeg a"
abbreviation trmOr' :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<or>" 130) where "a \<^bold>\<or> b \<equiv> trmOr a b"
abbreviation trmEq'  :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infix "\<^bold>=" 150) where "a \<^bold>= b \<equiv> trmEq a b"
abbreviation trm0' :: "trm" ("\<^bold>0") where "\<^bold>0 \<equiv> trm0"
abbreviation trmSuc' :: "trm \<Rightarrow> trm" ("\<^bold>S _" [191] 190) where "\<^bold>S a \<equiv> trmSuc a"

(* non-primitive operators that we'll want to have available in defining PRA *)
sublocale trm_and_def trmNeg trmOr .
sublocale trm_imp_def trmNeg trmOr .
sublocale trm_iff_def trmAnd trmImp .
sublocale trm_ne_def trmNeg trmEq .
sublocale trm_nat_cons trm0 trmSuc .

(* retrieve lost syntax *)
abbreviation trmAnd_pra :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<and>" 135) where "a \<^bold>\<and> b \<equiv> trmAnd a b"
abbreviation trmImp_pra :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<longrightarrow>" 125) where "a \<^bold>\<longrightarrow> b \<equiv> trmImp a b"
abbreviation trmIff_pra :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infixr "\<^bold>\<longleftrightarrow>" 125) where "a \<^bold>\<longleftrightarrow> b \<equiv> trmIff a b"
abbreviation trmNe_pra :: "trm \<Rightarrow> trm \<Rightarrow> trm" (infix "\<^bold>\<noteq>" 150) where "a \<^bold>\<noteq> b \<equiv> trmNe a b"
abbreviation trm_num_pra :: "nat \<Rightarrow> trm" ("\<^bold>n_" [191] 190) where "\<^bold>ni \<equiv> trm_num i"

sublocale pra_initf_rifbody trm0 trmSuc .

(* Now the inductive predicate defining all inference rules for PRA together *)
inductive derives :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<D>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    pr_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>M\<downharpoonright>\<Gamma> \<turnstile> M\<downharpoonright>c\<rbrakk>"
  | pr_hyp: "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> a\<rbrakk>"
  | pr_wk1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"
  | pr_negI:  "P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>"
  | pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>"
  | pr_disjI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_eq_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]c\<rbrakk>"
  | pr_eq_refl: "P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>"
  | pr_eq_sym:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
  | pr_eq_trans: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>"
  | pr_suc_ne0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>"
  | pr_suc_eqE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>Sa \<^bold>= \<^bold>Sb\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  | pr_nat_ind: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>0]c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> [i\<Zpinj>\<^bold>S(\<^bold>vi)]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_initf: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prInit i \<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>] \<^bold>= rifbody i\<rbrakk>"
  | pr_sub: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prSub g h1 h2 \<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>] \<^bold>= g\<^bold>[h1\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>], h2\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>]\<^bold>]\<rbrakk>"
  | pr_rec0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prRec g h h' \<^bold>[\<^bold>v\<^sub>0,\<^bold>0\<^bold>] \<^bold>= g\<^bold>[\<^bold>v\<^sub>0,\<^bold>0\<^bold>]\<rbrakk>"
  | pr_recS: "P \<D>\<lbrakk>\<Gamma> \<turnstile> prRec g h h' \<^bold>[\<^bold>v\<^sub>0,\<^bold>S\<^bold>v\<^sub>1\<^bold>] \<^bold>= h\<^bold>[h'\<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>], prRec g h h' \<^bold>[\<^bold>v\<^sub>0,\<^bold>v\<^sub>1\<^bold>]\<^bold>]\<rbrakk>"

(* prove that proof derivation is monotonic (judgments may be added to proofs), as required *)
interpretation ip: prf_derives_mono derives
proof (unfold_locales)
  fix P P' H c
  show "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> set P \<subseteq> set P' \<Longrightarrow> P' \<D>\<lbrakk>H \<turnstile> c\<rbrakk>"
    by (cases rule: derives.cases, auto intro: derives.intros)
qed

(* pull some key definitions out of the interpretation *)
abbreviation valid :: "prf_proof \<Rightarrow> bool" where 
  "valid P \<equiv> ip.valid P"
abbreviation proves :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<P>\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
  "P \<P>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<equiv> ip.proves P \<Gamma> c"

(* all terms and formulas are well-formed in this formulation of PRA *)
definition wff :: "trm \<Rightarrow> bool" where "wff t \<equiv> True"
definition wft :: "trm \<Rightarrow> bool" where "wft t \<equiv> True"

sublocale prf_derives_wff wff derives
  by (unfold_locales, simp add: wff_def)

(* import a full propositional logic with equality into interpretation ip *)
sublocale prf_cl_prop_minimal derives trmNeg trmOr
  by (unfold_locales, auto intro: derives.intros)
sublocale prf_cl_preq_minimal wft wff derives trmNeg trmOr trmEq
  by (unfold_locales, auto intro: derives.intros simp: wff_def wft_def)

(* import all our strictly-positive reasoning about PRA *)
sublocale prf_pra derives trm0 trmSuc trmEq trmNe trmNeg trmOr oprApp
  by (unfold_locales, auto intro: derives.intros)

(* inductively assign a semantic value to every term in the syntax,
   parameterized by a map assigning values to terms *)
inductive tmval :: "(var \<rightharpoonup> nat) \<Rightarrow> trm \<Rightarrow> nat \<Rightarrow> bool" where
    "tmval A (trmVar vr) n" if "A vr = Some n"
  | "tmval A (trmOpr (oprApp i) 0 [ta,tb]) n" 
      if "tmval A ta na" and "tmval A tb nb" and "n = pr2fi i na nb"

(* prove that the semantic relation is single-valued, i.e., consistent *)
lemma tmval_consistent: "single_valuedp (tmval A)"
proof (intro single_valuedpI)
  fix t n1 n2
  show "tmval A t n1 \<Longrightarrow> (\<And>n2. tmval A t n2 \<Longrightarrow> n1 = n2)"
  proof (induction rule: tmval.induct)
    fix A x n1 n2
    show "tmval A (\<^bold>vx) n2 \<Longrightarrow> A x = Some n1 \<Longrightarrow> n1 = n2"
      by (cases rule: tmval.cases, auto)
  next
    fix A ta na tb nb op n i n2
    assume ta: "tmval A ta na" and hna: "\<And>na2. tmval A ta na2 \<Longrightarrow> na = na2" and
           tb: "tmval A tb nb" and hnb: "\<And>nb2. tmval A tb nb2 \<Longrightarrow> nb = nb2" and
           n: "n = pr2fi i na nb" and
           n2: "tmval A (trmOpr (oprApp i) 0 [ta, tb]) n2"
    from n2 show "n = n2"
    proof (cases rule: tmval.cases, simp)
      fix na2 nb2 i2
      assume op2: "oprApp i = oprApp i2" and n2: "n2 = pr2fi i2 na2 nb2" and
             ta2: "tmval A ta na2" and tb2: "tmval A tb nb2" and
             tm2: "tmval A (trmOpr (oprApp i2) 0 [ta, tb]) (pr2fi i2 na2 nb2)"
      from opr_inj and op2 have i2: "i = i2" by (rule injD)
      from ta2 have na2: "na = na2" by (rule hna)
      from tb2 have nb2: "nb = nb2" by (rule hnb)
      from n show "n = pr2fi i2 na2 nb2" by (simp add: i2 na2 nb2)
    qed
  qed
qed


(* satisfaction of hypotheses, conclusions, and judgments *)
abbreviation tsat :: "(var \<rightharpoonup> nat) \<Rightarrow> trm \<Rightarrow> bool" where
  "tsat A t \<equiv> tmval A t \<lbrace>True\<rbrace>"

(* assignment A satisfies all hypotheses in a finite set H *)
abbreviation hsat :: "(var \<rightharpoonup> nat) \<Rightarrow> trm fset \<Rightarrow> bool" where
  "hsat A H \<equiv> \<forall>h |\<in>| H. tsat A h"

(* judgment 'H \<turnstile> c' preserves truth over all assignments:
   if A satisfies all hypotheses H then it also satisfies conclusion c. *)
(* XXX quantify over all A already here? *)
definition jsat :: "trm fset \<Rightarrow> trm \<Rightarrow> bool" where
  "jsat H c \<equiv> \<forall>A. hsat A H \<longrightarrow> tsat A c"

(* all judgments in proof P preserve truth under assignment M. *)
definition Psat :: "prf_proof \<Rightarrow> bool" where
  "Psat P \<equiv> \<forall>H c. P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<longrightarrow> jsat H c"

lemma jsatI: "(\<And>A. (\<And>h. h |\<in>| H \<Longrightarrow> tsat A h) \<Longrightarrow> tsat A c) \<Longrightarrow> jsat H c"
  unfolding jsat_def by (auto)


(* truth preservation lemmas for individual inference rules:

lemma jsat_subs: "Psat P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> jsat (M\<downharpoonright>\<Gamma>) (M\<downharpoonright>c)"
proof -
qed

lemma jsat_hyp: "Psat P \<Longrightarrow> jsat (a \<triangleright> \<Gamma>) a"
proof -
qed

lemma jsat_wk1: "Psat P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> jsat (a \<triangleright> \<Gamma>) c"
proof -
qed

lemma jsat_negI: "Psat P \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> jsat \<Gamma> (\<^bold>\<not>a)"
proof -
qed
*)

(*
  | pr_disjI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>"
  | pr_disjE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_eq_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<emptyset>\<^sub>m(\<^bold>vi\<mapsto>a)\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<emptyset>\<^sub>m(\<^bold>vi\<mapsto>b)\<downharpoonright>c\<rbrakk>"
  | pr_eq_refl: "P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk>"
  | pr_eq_sym:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>"
  | pr_eq_trans: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>"
  | pr_suc_ne0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(\<^bold>S a \<^bold>= \<^bold>0)\<rbrakk>"
  | pr_suc_eqE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  | pr_nat_ind: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vi\<mapsto>\<^bold>0]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> [\<^bold>vi\<mapsto>S(\<^bold>vi)]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | pr_initf: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmApp (prInit i) \<^bold>v\<^sub>0 \<^bold>v\<^sub>1 \<^bold>= rifbody i\<rbrakk>"
  | pr_sub: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmApp (prSub g h1 h2) \<^bold>v\<^sub>0 \<^bold>v\<^sub>1 \<^bold>= 
                     trmApp g (trmApp h1 \<^bold>v\<^sub>0 \<^bold>v\<^sub>1) (trmApp h2 \<^bold>v\<^sub>0 \<^bold>v\<^sub>1)\<rbrakk>"
  | pr_rec0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmApp (prRec g h h') \<^bold>v\<^sub>0 (\<^bold>0) \<^bold>= trmApp g \<^bold>v\<^sub>0 \<^bold>0\<rbrakk>"
  | pr_recS: "P \<D>\<lbrakk>\<Gamma> \<turnstile> trmApp (prRec g h h') \<^bold>v\<^sub>0 (\<^bold>S \<^bold>v\<^sub>1) \<^bold>=
                      trmApp h (trmApp h' \<^bold>v\<^sub>0 \<^bold>v\<^sub>1) (trmApp (prRec g h h') \<^bold>v\<^sub>0 \<^bold>v\<^sub>1)\<rbrakk>"
*)


(* prove inductively that valid PRA proofs preserve truth, i.e., satisfy all judgments
lemma "valid P \<Longrightarrow> Psat P"
proof (induction P)
  ...
qed

old formulation:
lemma valid_jsat: "valid P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jsat M H c"
proof (induction P arbitrary: M H c, simp)
  fix P M H c j
  assume ih: "\<And>M H c. valid P \<Longrightarrow> P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jsat M H c" and
         v: "valid (j # P)" and C: "j # P \<C>\<lbrakk>H \<turnstile> c\<rbrakk>"
  from v have vP: "valid P" by (elim ip.valid_consE)
  then have ih': "\<And>M H c. P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jsat M H c" by (rule ih)
  from C show "jsat M H c"
  proof (elim ip.contains_consE)
    from vP show "P \<C>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jsat M H c" by (rule ih)
  next
    assume j: "j = (H, c)"
    from v show "jsat M H c"
    proof (elim ip.valid_consE)
      fix H' c'
      assume j': "j = (H', c')" and D': "P \<D>\<lbrakk>H' \<turnstile> c'\<rbrakk>"
      from j and j' have H': "H = H'"  by (simp)
      from j and j' have c': "c = c'"  by (simp)
      from D' have D: "P \<D>\<lbrakk>H \<turnstile> c\<rbrakk>" by (auto simp: H' c')
      then show "jsat M H c"
      proof (induction rule: derives.induct)
        ...and now the long slog...
      qed
    qed
  qed
qed

lemma proves_jsat: "P \<P>\<lbrakk>H \<turnstile> c\<rbrakk> \<Longrightarrow> jsat M H c"
proof -
qed
*)

(* prove semantics, consistency *)


(* wrap-up: export key conclusions from this locale *)

end


end