section "Representation of recursive computations in grounded arithmetic"

theory GA_RecDef (* XXX better GA_RecFun? *)
  imports Grounded_Logic Arithmetic Step_Enumerable Step_Universal
begin


section "Representation of recursive functions in GA"

(* XXX this is probably a bigger bundle than it needs to be; untangle it *)
locale ga_recdef = trm_dfns + trm_nat_cons + trm_nat_pred + trm_ifz + trm_eq + trm_app2
begin

(* GA definition patterns for 2-argument recursive function composition *)
(* XXX rename dfn_sub? *)
definition comp_def_sub :: "dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_sub g h1 h2 \<equiv> g\<^bold>[h1\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>], h2\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>]\<^bold>]"

(* XXX rename dfn_rec? *)
definition comp_def_rec :: "dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_rec f g h h' \<equiv> \<^bold>v\<^sub>1 \<^bold>\<zero>\<^bold>? g\<^bold>[\<^bold>v\<^sub>0, \<^bold>0\<^bold>] \<^bold>: h\<^bold>[h'\<^bold>[\<^bold>v\<^sub>0, \<^bold>P \<^bold>v\<^sub>1\<^bold>], f\<^bold>[\<^bold>v\<^sub>0, \<^bold>P \<^bold>v\<^sub>1\<^bold>]\<^bold>]"

(* Kleene's minimization operator \<mu> *)
(* XXX generalize to take a tc2 instead of a dfn? *)
definition comp_def_mu :: "dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_mu f g \<equiv> g\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>] \<^bold>\<zero>\<^bold>? f\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>] \<^bold>: \<^bold>S \<^bold>v\<^sub>1"

(* evaluation of a step function to its result, assuming it terminates *)
(* XXX generalize to take a tc2 instead of a dfn? *)
definition comp_def_sf :: "dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_sf f g \<equiv> g\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>] \<^bold>\<zero>\<^bold>? f\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>] \<^bold>: \<^bold>P g\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>]"

(* parallel evaluation of two step functions until either terminates, preferring the first
definition comp_def_par :: "dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_par f g h \<equiv> g\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>] \<^bold>\<zero>\<^bold>? (h\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>] \<^bold>\<zero>\<^bold>? f\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>] \<^bold>: \<^bold>P h\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>]) \<^bold>: \<^bold>P g\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>]"
definition comp_def_par :: "dfn \<Rightarrow> tc2 \<Rightarrow> tc2 \<Rightarrow> trm" where
  "comp_def_par f g h \<equiv> g (\<^bold>v\<^sub>0) (\<^bold>v\<^sub>1) \<^bold>\<zero>\<^bold>? (h (\<^bold>v\<^sub>0) (\<^bold>v\<^sub>1) \<^bold>\<zero>\<^bold>? f\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>] \<^bold>: \<^bold>P h (\<^bold>v\<^sub>0) (\<^bold>v\<^sub>1)) \<^bold>: \<^bold>P g (\<^bold>v\<^sub>0) (\<^bold>v\<^sub>1)"
*)

(* GA representation of the four standard 2-argument initial functions *)
inductive initf_rep :: "dfn \<Rightarrow> n2f \<Rightarrow> bool" where
    "initf_rep d (\<lambda>x y. 0)"     if "dfn_is d 2 (\<^bold>0)"
  | "initf_rep d (\<lambda>x y. Suc x)" if "dfn_is d 2 (\<^bold>S (\<^bold>v0))"
  | "initf_rep d (\<lambda>x y. x)"     if "dfn_is d 2 (\<^bold>v0)"
  | "initf_rep d (\<lambda>x y. y)"     if "dfn_is d 2 (\<^bold>v1)"

(* GA representation of recursive functions as an inductive predicate 
inductive grf_rep :: "dfn \<Rightarrow> n2f \<Rightarrow> bool" where
    "grf_rep d f" if "initf_rep d f"
  | "grf_rep d f" if "f = n2comp_sub g h1 h2" and "dfn_is d (comp_def_sub dg dh1 dh2)" and
                      "grf_rep dg g" and "grf_rep dh1 h1" and "grf_rep dh2 h2"
  | "grf_rep d f" if "f = n2comp_rec g h h'" and "dfn_is d (comp_def_rec d dg dh dh')" and
                      "grf_rep dg g" and "grf_rep dh h" and "grf_rep dh' h'"
  | "grf_rep d f" if "f = n2comp_mu g" and "dfn_is d (comp_def_mu d dg)" and "grf_rep dg g"
*)

(*
abbreviation pri_rep :: "pridx \<Rightarrow> dfn \<Rightarrow> bool" where
  "pri_rep i d \<equiv> grf_rep (pr2fi i) d"
abbreviation gri_rep :: "gridx \<Rightarrow> dfn \<Rightarrow> bool" where
  "gri_rep i d \<equiv> grf_rep (gr2fi i) d"
*)

(* GA representation of the four standard 2-argument initial functions,
   which simply test whether definition d is exactly a fixed pattern *)
fun rif_rep :: "dfn \<Rightarrow> rifidx \<Rightarrow> bool" where
    "rif_rep d (rInit0) = dfn_is d 2 (\<^bold>0)"
  | "rif_rep d (rInitS) = dfn_is d 2 (\<^bold>S (\<^bold>v0))"
  | "rif_rep d (rInitL) = dfn_is d 2 (\<^bold>v0)"
  | "rif_rep d (rInitR) = dfn_is d 2 (\<^bold>v1)"

(* GA representation of primitive-recursive function indices as an inductive predicate *)
(* XXX rename rep_pri? *)
inductive pri_rep :: "dfn \<Rightarrow> pridx \<Rightarrow> bool" where
    "pri_rep d (prInit i)" if "rif_rep d i"
  | "pri_rep d (prSub g h1 h2)" if "dfn_is d 2 (comp_def_sub dg dh1 dh2)" and
                      "pri_rep dg g" and "pri_rep dh1 h1" and "pri_rep dh2 h2"
  | "pri_rep d (prRec g h h')" if "dfn_is d 2 (comp_def_rec d dg dh dh')" and
                      "pri_rep dg g" and "pri_rep dh h" and "pri_rep dh' h'"

(* definition df represents a general-recursive step function built on
   an underlying primitive-recursive step function with definition dg *)
(* XXX dfn_rep_sfde? *)
definition dfn_rep_sf :: "dfn \<Rightarrow> dfn \<Rightarrow> pridx \<Rightarrow> bool" where
  "dfn_rep_sf df dg gi \<equiv> dfn_is df 2 (comp_def_sf df dg) \<and> pri_rep dg gi"

(* GA representation of the general-recursive partial function
   produced by a primitive-recursive step function *)
(* XXX maybe obsolete *)
inductive gri_rep :: "dfn \<Rightarrow> pridx \<Rightarrow> bool" where
    "gri_rep d g" if "dfn_is d 2 (comp_def_sf d dg)" and "pri_rep dg g"

(* GA representation of the general-recursive partial function
   produced by evaluating two primitive-recursive step functions in parallel *)
inductive gri_par_rep :: "dfn \<Rightarrow> pridx \<Rightarrow> pridx \<Rightarrow> bool" where
    "gri_par_rep d g h" if "dfn_is d 2 (comp_def_par d dg dh)" and "pri_rep dg g" and "pri_rep dg h"


lemma pri_rep_initE: "pri_rep d (prInit i) \<Longrightarrow> rif_rep d i"
  using pri_rep.simps by blast

lemma pri_rep_subE:
  assumes r: "pri_rep d (prSub g h1 h2)"
  and h: "\<And>dg dh1 dh2. dfn_is d 2 (comp_def_sub dg dh1 dh2) \<Longrightarrow>
                        pri_rep dg g \<Longrightarrow> pri_rep dh1 h1 \<Longrightarrow> pri_rep dh2 h2 \<Longrightarrow> P"
  shows "P"
proof -
  have "\<And>f. pri_rep d f \<Longrightarrow> f = prSub g h1 h2 \<Longrightarrow>
             (\<And>dg dh1 dh2. dfn_is d 2 (comp_def_sub dg dh1 dh2) \<Longrightarrow>
                            pri_rep dg g \<Longrightarrow> pri_rep dh1 h1 \<Longrightarrow> pri_rep dh2 h2 \<Longrightarrow> P) \<Longrightarrow> P"
  proof -
    fix f
    show "pri_rep d f \<Longrightarrow> f = prSub g h1 h2 \<Longrightarrow>
          (\<And>dg dh1 dh2. dfn_is d 2 (comp_def_sub dg dh1 dh2) \<Longrightarrow>
                         pri_rep dg g \<Longrightarrow> pri_rep dh1 h1 \<Longrightarrow> pri_rep dh2 h2 \<Longrightarrow> P) \<Longrightarrow> P"
      by (induction rule: pri_rep.induct, auto)
  qed
  then show ?thesis using h r by blast
qed

lemma pri_rep_recE:
  assumes r: "pri_rep d (prRec g h h')"
  and h: "\<And>dg dh dh'. dfn_is d 2 (comp_def_rec d dg dh dh') \<Longrightarrow>
                       pri_rep dg g \<Longrightarrow> pri_rep dh h \<Longrightarrow> pri_rep dh' h' \<Longrightarrow> P"
  shows "P"
proof -
  have "\<And>f. pri_rep d f \<Longrightarrow> f = prRec g h h' \<Longrightarrow>
             (\<And>dg dh dh'. dfn_is d 2 (comp_def_rec d dg dh dh') \<Longrightarrow>
                            pri_rep dg g \<Longrightarrow> pri_rep dh h \<Longrightarrow> pri_rep dh' h' \<Longrightarrow> P) \<Longrightarrow> P"
  proof -
    fix f
    show "pri_rep d f \<Longrightarrow> f = prRec g h h' \<Longrightarrow>
          (\<And>dg dh dh'. dfn_is d 2 (comp_def_rec d dg dh dh') \<Longrightarrow>
                        pri_rep dg g \<Longrightarrow> pri_rep dh h \<Longrightarrow> pri_rep dh' h' \<Longrightarrow> P) \<Longrightarrow> P"
      by (induction rule: pri_rep.induct, auto)
  qed
  then show ?thesis using h r by blast
qed

lemma pri_rep_d_length_dfns: "pri_rep d f \<Longrightarrow> d < length dfns"
proof (cases rule: pri_rep.cases)
  fix i
  show "pri_rep d f \<Longrightarrow> f = prInit i \<Longrightarrow> rif_rep d i \<Longrightarrow> d < length dfns"
    by (meson rif_rep.elims(2) trm_dfns.dfn_is_def)
next
  fix dg dh1 dh2 g h1 h2
  show "dfn_is d 2 (comp_def_sub dg dh1 dh2) \<Longrightarrow> d < length dfns"
    using dfn_isE by blast
next
  fix dg dh dh' g h h'
  show "dfn_is d 2 (comp_def_rec d dg dh dh') \<Longrightarrow> d < length dfns"
    using dfn_isE by blast
qed

(* any definition structurally represents at most one primitive-recursive function index,
   although many definitions might represent the same primitive-recursive function *)
lemma "single_valuedp pri_rep"
proof (intro single_valuedpI)
  fix x y z
  show "pri_rep x y \<Longrightarrow> pri_rep x z \<Longrightarrow> y = z"
  proof (induction arbitrary: z rule: pri_rep.induct)
    fix d i z
    show "rif_rep d i \<Longrightarrow> pri_rep d z \<Longrightarrow> prInit i = z"
    proof (cases z)
      fix x1
      show "rif_rep d i \<Longrightarrow> pri_rep d z \<Longrightarrow> z = prInit x1 \<Longrightarrow> prInit i = z"
        oops (* probably true with primitive operators but need stronger assumptions
                than this locale provides to prove *)


lemma gri_repE: "gri_rep d g \<Longrightarrow> (\<And>dg. dfn_is d 2 (comp_def_sf d dg) \<Longrightarrow> pri_rep dg g \<Longrightarrow> P) \<Longrightarrow> P"
  by (meson gri_rep.cases)

end


(* a GA instance that can represent recursive enumeration via step functions *)
locale ga_rep_sfe = trm_dfns + trm_nat_cons + trm_eq + trm_if + trm_app2 + rep_cpx_cpy +
                    ga_recdef (* XXX need only pri_rep *)
begin

(* definition body for a function taking pair \<langle>x,r\<rangle> and step count y,
   search upware for any y for which g(x,y) = r, yielding 1 if found,
   and otherwise never terminating *)
definition comp_def_sfe :: "dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_sfe f g \<equiv> g\<^bold>[tcCpx \<^bold>v\<^sub>0 \<^bold>0, \<^bold>v\<^sub>1\<^bold>] \<^bold>= \<^bold>S tcCpy \<^bold>v\<^sub>0 \<^bold>0 \<^bold>? \<^bold>1 \<^bold>: f\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]"

(* definition df represents an enumeration search function built on
   an underlying primitive-recursive step function with definition dg *)
definition dfn_rep_sfe :: "dfn \<Rightarrow> dfn \<Rightarrow> pridx \<Rightarrow> bool" where
  "dfn_rep_sfe df dg gi \<equiv> dfn_is df 2 (comp_def_sfe df dg) \<and> pri_rep dg gi"

end


subsection "Proving in GA the evaluation of primitive-recursive functions"


(* this locale represents only the syntax and inference parameters required
   for GA to prove the evaluation of primitive- and general-recursive functions,
   without fixing a particular list of recursive definitions *)
locale ga_trm_receval = entails + trm_nat_cons + trm_nat_pred + trm_type_nat +
                        trm_ifz + trm_app2 + trm_eq + trm_ne + rec_fun_rep

(* This locale depends on a minimalistic set of grounded inference rules
   needed only to prove the results of specific computations
   in which all arguments are already concrete natural numbers,
   specifically not in general - in particular no induction. *)
locale ga_receval = ga_trm_receval + ga_recdef + ga_minimal +
                    ga_ifz_eqI1 + ga_ifz_eqI2 + ga_app2I +
                    entails_wff + entails_eq +
                    trm_nat_cons_istc + trm_ifz_istc + trm_app2_istc +
                    trm_nat_cons_wft + trm_nat_pred_wft + trm_app2_wft
begin

(* if primitive-recursive function f is represented by definition d,
   then we can prove in GA that it evaluates inputs x,y to correct result z *)
lemma pri_rep_eqE: "pri_rep d f \<Longrightarrow> pr2fi f x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
proof (induction f arbitrary: d x y z)

  (* initial functions *)
  fix i d x y z
  assume r: "pri_rep d (prInit i)" and f: "pr2fi (prInit i) x y = z"
  show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
  proof (cases i)
    assume i: "i = rInit0"
    have z: "z = 0" using i f by auto
    have d: "dfn_is d 2 \<^bold>0" using i pri_rep_initE r rif_rep.simps(1) by blast
    then have ds: "dfn_sub2p d (\<^bold>nx) (\<^bold>ny) \<^bold>0"
    proof (intro dfn_sub2pI)
      show "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> \<^bold>0 = \<^bold>0" by simp
    qed
    then have "\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>0](\<^bold>v0 \<^bold>= \<^bold>0) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v0 \<^bold>= \<^bold>0)"
      by (simp add: ir_app2_eqI ir_numTI)
    then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
      by (simp add: z ir_0_refl)
  next
    assume i: "i = rInitS"
    have z: "z = Suc x" using f i by auto
    have d: "dfn_is d 2 (\<^bold>S (\<^bold>v0))" using i pri_rep_initE r rif_rep.simps(2) by blast
    then have ds: "dfn_sub2p d (\<^bold>nx) (\<^bold>ny) (\<^bold>nz)"
    proof (intro dfn_sub2pI)
      show "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> (\<^bold>S \<^bold>v\<^sub>0) = \<^bold>nz" by (simp add: z)
    qed
    then have "\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>nz](\<^bold>v0 \<^bold>= \<^bold>nz) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v0 \<^bold>= \<^bold>nz)"
      by (simp add: ir_app2_eqI ir_numTI)
    then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
      by (simp add: ir_nat_eq_refl ir_numTI)
  next
    assume i: "i = rInitL"
    have d: "dfn_is d 2 (\<^bold>v0)" using i pri_rep_initE r rif_rep.simps(3) by blast
    then have ds: "dfn_sub2p d (\<^bold>nx) (\<^bold>ny) (\<^bold>nz)"
    proof (intro dfn_sub2pI)
      show "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> (\<^bold>v\<^sub>0) = \<^bold>nz" using f i by simp
    qed
    then have "\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>nz](\<^bold>v0 \<^bold>= \<^bold>nz) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v0 \<^bold>= \<^bold>nz)"
      by (simp add: ir_app2_eqI ir_numTI)
    then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
      by (simp add: ir_nat_eq_refl ir_numTI)
  next
    assume i: "i = rInitR"
    have d: "dfn_is d 2 (\<^bold>v1)" using i pri_rep_initE r rif_rep.simps(4) by blast
    then have ds: "dfn_sub2p d (\<^bold>nx) (\<^bold>ny) (\<^bold>nz)"
    proof (intro dfn_sub2pI)
      show "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> (\<^bold>v1) = \<^bold>nz" using f i by simp
    qed
    then have "\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>nz](\<^bold>v0 \<^bold>= \<^bold>nz) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v0 \<^bold>= \<^bold>nz)"
      by (simp add: ir_app2_eqI ir_numTI)
    then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
      by (simp add: ir_nat_eq_refl ir_numTI)
  qed
next

  (* function composition by substitution *)
  fix g h1 h2 d x y z
  assume ig: "\<And>d x y z. pri_rep d g \<Longrightarrow> pr2fi g x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         ih1: "\<And>d x y z. pri_rep d h1 \<Longrightarrow> pr2fi h1 x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         ih2: "\<And>d x y z. pri_rep d h2 \<Longrightarrow> pr2fi h2 x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         r: "pri_rep d (prSub g h1 h2)" and ps: "pr2fi (prSub g h1 h2) x y = z"
  obtain dg dh1 dh2 where d: "dfn_is d 2 (comp_def_sub dg dh1 dh2)" and
                          rg: "pri_rep dg g" and rh1: "pri_rep dh1 h1" and rh2: "pri_rep dh2 h2"
    using pri_rep_subE r by blast

  (* x',y' are the intermediate values produced by h1,h2 and consumed by g *)
  define x' where "x' = pr2fi h1 x y"
  define y' where "y' = pr2fi h2 x y"
  have z: "z = pr2fi g x' y'" using ps x'_def y'_def by auto

  (* instantiate the induction hypotheses *)
  have ig': "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx',\<^bold>ny'\<^bold>] \<^bold>= \<^bold>nz" by (simp add: ig rg z)
  have ih1': "\<Gamma> \<turnstile> dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nx'" by (simp add: ih1 rh1 x'_def)
  have ih2': "\<Gamma> \<turnstile> dh2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>ny'" by (simp add: ih2 rh2 y'_def)

  (* substitute x' *)
  from ih1' have "\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>nx'](dg\<^bold>[\<^bold>v\<^sub>0,\<^bold>ny'\<^bold>] \<^bold>= \<^bold>nz) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](dg\<^bold>[\<^bold>v\<^sub>0,\<^bold>ny'\<^bold>] \<^bold>= \<^bold>nz)"
    using ir_eq_subsym wff_trmEq wft_num wft_trmApp2 wft_var by blast
  then have igx': "\<Gamma> \<turnstile> dg\<^bold>[dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],\<^bold>ny'\<^bold>] \<^bold>= \<^bold>nz"
    by (simp add: ig')

  (* substitute y' *)
  from ih2' have "\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>ny'](dg\<^bold>[dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],\<^bold>v\<^sub>0\<^bold>] \<^bold>= \<^bold>nz) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>dh2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](dg\<^bold>[dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],\<^bold>v\<^sub>0\<^bold>] \<^bold>= \<^bold>nz)"
    using ir_eq_subsym wff_trmEq wft_num wft_trmApp2 wft_var by presburger
  then have igy': "\<Gamma> \<turnstile> dg\<^bold>[dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],dh2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]\<^bold>] \<^bold>= \<^bold>nz"
    by (simp add: igx')

  (* apply (beta-reduce) the definition to prove how it evaluates *)
  from d have ds: "dfn_sub2p d (\<^bold>nx) (\<^bold>ny) (dg\<^bold>[dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],dh2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]\<^bold>])"
  proof (rule dfn_sub2pI)
    show "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> comp_def_sub dg dh1 dh2 = dg\<^bold>[dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],dh2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]\<^bold>]"
      by (simp add: comp_def_sub_def)
  qed
  then have "\<Gamma> \<turnstile> [0\<Zpinj>dg\<^bold>[dh1\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>],dh2\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]\<^bold>]](\<^bold>v\<^sub>0 \<^bold>= \<^bold>nz) \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v\<^sub>0 \<^bold>= \<^bold>nz)"
    by (simp add: ir_app2_eqI ir_numTI)
  then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
    by (simp add: igy')
next

  (* function composition by primitive recursion *)
  fix g h h' d x y z
  assume ig: "\<And>d x y z. pri_rep d g \<Longrightarrow> pr2fi g x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         ih1: "\<And>d x y z. pri_rep d h \<Longrightarrow> pr2fi h x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         ih2: "\<And>d x y z. pri_rep d h' \<Longrightarrow> pr2fi h' x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
         r: "pri_rep d (prRec g h h')" (*and ps: "pr2fi (prRec g h h') x y = z"*)
  obtain dg dh dh' where d: "dfn_is d 2 (comp_def_rec d dg dh dh')" and
                          rg: "pri_rep dg g" and rh: "pri_rep dh h" and rh': "pri_rep dh' h'"
    using pri_rep_recE r by blast

  (* keep the definition expansion reasoning generalized over y and z for now *)
  have de: "\<And>y z. \<Gamma> \<turnstile> (\<^bold>ny \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>]\<^bold>]) \<^bold>= \<^bold>nz 
                 \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
  proof -
    fix y z
    assume h: "\<Gamma> \<turnstile> (\<^bold>ny \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>]\<^bold>]) \<^bold>= \<^bold>nz"
    from d have ds: "dfn_sub2p d (\<^bold>nx) (\<^bold>ny) (\<^bold>ny \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>]\<^bold>])"
    proof (rule dfn_sub2pI)
      show "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> comp_def_rec d dg dh dh' =
             \<^bold>ny \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>]\<^bold>]"
        by (simp add: comp_def_rec_def)
    qed
    then have "\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>ny \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>]\<^bold>]](\<^bold>v\<^sub>0 \<^bold>= \<^bold>nz)
               \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v\<^sub>0 \<^bold>= \<^bold>nz)"
      using ir_app2I ir_numTI wff_trmEq wft_num wft_var by blast
    then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
      by (simp add: h)
  qed

  (* now we need to handle each y' \<le> y by induction *)
  show "pr2fi (prRec g h h') x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
  proof (induction y arbitrary: z)

    (* primitive recursion base case y=0 *)
    fix z
    assume ps: "pr2fi (prRec g h h') x 0 = z"
    then have z: "z = pr2fi g x 0" by simp

    (* instantiate the induction hypothesis for g *)
    have ig': "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>n0\<^bold>] \<^bold>= \<^bold>nz" using ig rg z by blast
    then have ig'0: "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>0\<^bold>] \<^bold>= \<^bold>nz" by simp
    then have dgnat: "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>n0\<^bold>] \<^bold>N" by (simp add: ir_eq_any_nat1)

    (* prove in GA how the conditional evaluation resolves *)
    have "\<Gamma> \<turnstile> (\<^bold>n0 \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>]\<^bold>]) \<^bold>= dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>]"
      using dgnat ir_nat_ifz_eqI1 ir_n0_eq_0 by auto
    then have "\<Gamma> \<turnstile> (\<^bold>n0 \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>ny)\<^bold>]\<^bold>]) \<^bold>= \<^bold>nz"
      using ig'0 ir_eq_trans by blast
    then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>n0\<^bold>] \<^bold>= \<^bold>nz"
      by (meson de ig'0 ir_eq_any_nat1 ir_eq_trans ir_n0_eq_0 ir_nat_ifz_eqI1 wft_num wft_trmApp2
          wft_trmPred)
  next

    (* primitive recursion inductive step y>0 *)
    fix y z
    assume iy: "\<And>z. pr2fi (prRec g h h') x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" and
           psy: "pr2fi (prRec g h h') x (Suc y) = z"

    (* x',y' are the intermediate values consumed by function h *)
    define x' where "x' = pr2fi h' x y"
    define y' where "y' = pr2fi (prRec g h h') x y"
    have z: "z = pr2fi h x' y'" using psy x'_def y'_def by auto

    (* instantiate the induction hypotheses *)
    have i'h': "\<Gamma> \<turnstile> dh'\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nx'" by (simp add: ih2 rh' x'_def)
    have iy': "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>ny'" by (simp add: iy y'_def)
    have i'h: "\<Gamma> \<turnstile> dh\<^bold>[\<^bold>nx',\<^bold>ny'\<^bold>] \<^bold>= \<^bold>nz" by (simp add: ih1 rh z)

    have ne0: "\<Gamma> \<turnstile> \<^bold>S(\<^bold>ny) \<^bold>\<noteq> \<^bold>0" by (simp add: ir_numTI ir_suc_ne0)

    (* substitute x' *)
    have pseqy: "\<Gamma> \<turnstile> \<^bold>P(\<^bold>n(Suc y)) \<^bold>= \<^bold>ny" using ir_num_pred_eq by auto
    from pseqy and i'h' have eqnx': "\<Gamma> \<turnstile> dh'\<^bold>[\<^bold>nx,\<^bold>P(\<^bold>n(Suc y))\<^bold>] \<^bold>= \<^bold>nx'"
      by (rule ir_eq_subsymE, auto simp: sub1_dist1_def wfp1_def)
    from eqnx' and i'h have i''h: "\<Gamma> \<turnstile> dh\<^bold>[dh'\<^bold>[\<^bold>nx,\<^bold>P(\<^bold>n(Suc y))\<^bold>],\<^bold>ny'\<^bold>] \<^bold>= \<^bold>nz"
      by (rule ir_eq_subsymE, auto simp: sub1_dist1_def wfp1_def)

    (* substitute y' *)
    from pseqy and iy' have iy'': "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>n(Suc y))\<^bold>] \<^bold>= \<^bold>ny'"
      by (rule ir_eq_subsymE, auto simp: sub1_dist1_def wfp1_def)
    from iy'' and i''h have i'''h: "\<Gamma> \<turnstile> dh\<^bold>[dh'\<^bold>[\<^bold>nx,\<^bold>P(\<^bold>n(Suc y))\<^bold>],d\<^bold>[\<^bold>nx,\<^bold>P(\<^bold>n(Suc y))\<^bold>]\<^bold>] \<^bold>= \<^bold>nz"
      by (rule ir_eq_subsymE, auto simp: sub1_dist1_def wfp1_def)
    then have i'''N: "\<Gamma> \<turnstile> dh\<^bold>[dh'\<^bold>[\<^bold>nx,\<^bold>P(\<^bold>n(Suc y))\<^bold>],d\<^bold>[\<^bold>nx,\<^bold>P(\<^bold>n(Suc y))\<^bold>]\<^bold>] \<^bold>N"
      using ir_eq_any_nat1 by blast

    (* apply the definition to prove how it evaluates *)
    have "\<Gamma> \<turnstile> (\<^bold>n(Suc y) \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>n(Suc y))\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>n(Suc y))\<^bold>]\<^bold>]) \<^bold>= 
              dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>n(Suc y))\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>n(Suc y))\<^bold>]\<^bold>]"
      using ne0 i'''N ir_nat_ifz_eqI2 by auto
    then have "\<Gamma> \<turnstile> (\<^bold>n(Suc y) \<^bold>\<zero>\<^bold>? dg\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>: dh\<^bold>[dh'\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>n(Suc y))\<^bold>], d\<^bold>[\<^bold>nx, \<^bold>P(\<^bold>n(Suc y))\<^bold>]\<^bold>]) \<^bold>= \<^bold>nz"
      using i'''h ir_eq_trans by blast
    then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>n(Suc y)\<^bold>] \<^bold>= \<^bold>nz"
      using de by blast
  qed
qed

(* GA can similarly prove the inequality of an incorrect result *)
lemma pri_rep_neE: "pri_rep d f \<Longrightarrow> pr2fi f x y \<noteq> z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>nz"
  by (meson ir_eq_sym ir_ne_eq_ne1 ir_ne_num_neI pri_rep_eqE)

(* when the assumptions are consistent, we get a bidirectional equivalence *)
lemma pri_rep_iff_eq: "consistent_eq \<Gamma> \<Longrightarrow> pri_rep d f \<Longrightarrow> pr2fi f x y = z \<longleftrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
proof (intro iffI)
  show "pri_rep d f \<Longrightarrow> pr2fi f x y = z \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nz" using pri_rep_eqE by blast
next
  show "consistent_eq \<Gamma> \<Longrightarrow> pri_rep d f \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nz \<Longrightarrow> pr2fi f x y = z"
    using consistent_eq_def pri_rep_neE by blast
qed

lemma pri_rep_prf_rep: "pri_rep d fi \<Longrightarrow> f = pr2fi fi \<Longrightarrow> pr2_rep f (trmApp2 d)"
  by (simp add: pr2fi_n2pr pr2_rep_def pri_rep_eqE rec_fun_rep.n2f_rep_def trmApp2_istc)

lemma pri_rep_pr2fi: "pri_rep d i \<Longrightarrow> pr2_rep (pr2fi i) (trmApp2 d)"
  by (simp add: pri_rep_prf_rep)


(* useful lemma for reasoning about general recursive representation *)
lemma gri_rep_dfn_eq:
  assumes d: "dfn_is d 2 (comp_def_sf d dg)" and
          h: "\<Gamma> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>ny)\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]) \<^bold>= \<^bold>nr"
  shows "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nr"
proof -
  from d have ds: "dfn_sub2p d (\<^bold>nx) (\<^bold>ny) (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>ny)\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>])"
  proof (rule dfn_sub2pI)
    show "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> comp_def_sf d dg = dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S \<^bold>ny\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>]"
      by (simp add: comp_def_sf_def)
  qed
  then have "\<Gamma> \<turnstile> [0\<Zpinj>dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>ny)\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v\<^sub>0 \<^bold>= \<^bold>nr)
             \<Longrightarrow> \<Gamma> \<turnstile> [0\<Zpinj>d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]](\<^bold>v\<^sub>0 \<^bold>= \<^bold>nr)"
    by (simp add: ir_app2_eqI ir_numTI)
  then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nr"
    by (simp add: h)
qed

(* if a partial general-recursive function terminates on parameter x at step y with result r,
   then GA can prove that general-recursive evaluation result. *)
lemma gri_rep_eqE: assumes rf: "gri_rep d g" and sfd: "sfdi g x y r" shows "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>0\<^bold>] \<^bold>= \<^bold>nr"
proof -
  from rf obtain dg where d: "dfn_is d 2 (comp_def_sf d dg)" and rg: "pri_rep dg g"
    by (meson gri_rep.cases)
  have de: "\<And>y r. \<Gamma> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>ny)\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]) \<^bold>= \<^bold>nr \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nr"
    using d gri_rep_dfn_eq by auto
  have "\<And>i. i \<le> y \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>n(y-i)\<^bold>] \<^bold>= \<^bold>nr"
  proof -
    fix i
    show "i \<le> y \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>n(y-i)\<^bold>] \<^bold>= \<^bold>nr"
    proof (induction i)
      have "pr2fi g x y = Suc r" using sfd sfd_def by auto
      then have "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>n(Suc r)" using pri_rep_eqE rg by blast
      then have eqs: "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>S(\<^bold>nr)" by simp
      then have ne0: "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>0" by (simp add: ir_eq_suc_ne0)

      have peq: "\<Gamma> \<turnstile> \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nr" using eq_suc_pred_eq eqs by auto
      then have "\<Gamma> \<turnstile> \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>N" using ir_eq_any_nat1 by blast
      then have "\<Gamma> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>ny)\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]) \<^bold>= \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]"
        by (simp add: ne0 ir_nat_ifz_eqI2)
      then have "\<Gamma> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>ny)\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]) \<^bold>= \<^bold>nr"
        using ir_eq_trans peq by blast
      then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>n(y - 0)\<^bold>] \<^bold>= \<^bold>nr" by (simp add: de)
    next
      fix i
      assume "i \<le> y \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>n(y - i)\<^bold>] \<^bold>= \<^bold>nr" and le: "Suc i \<le> y"
      then have ih: "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>n(y - i)\<^bold>] \<^bold>= \<^bold>nr" using Suc_leD by blast

      have "y-Suc i < y" using le by fastforce
      then have "pr2fi g x (y-Suc i) = 0" using sfd sfd_def by blast
      then have "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx, \<^bold>n(y-Suc i)\<^bold>] \<^bold>= \<^bold>n0" using pri_rep_eqE rg by blast
      then have eq0: "\<Gamma> \<turnstile> dg\<^bold>[\<^bold>nx, \<^bold>n(y-Suc i)\<^bold>] \<^bold>= \<^bold>0" by simp

      have "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>n(y-Suc i))\<^bold>] \<^bold>N"
        by (metis Suc_diff_Suc Suc_le_eq ih ir_eq_any_nat1 le local.trm_num_suc)
      then have "\<Gamma> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>n(y-Suc i)\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>n(y-Suc i))\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>n(y-Suc i)\<^bold>]) \<^bold>=
                 d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>n(y-Suc i))\<^bold>]"
        using eq0 ir_nat_ifz_eqI1 wft_num wft_trmApp2 wft_trmPred by presburger
      then have "\<Gamma> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>n(y-Suc i)\<^bold>] \<^bold>\<zero>\<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>n(y-Suc i))\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>n(y-Suc i)\<^bold>]) \<^bold>= \<^bold>nr"
        by (smt (verit, ccfv_SIG) Suc_diff_Suc Suc_le_eq ih ir_eq_trans le local.trm_num_suc)
      then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>n(y - Suc i)\<^bold>] \<^bold>= \<^bold>nr" by (simp add: de)
    qed
  qed
  then show "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>0\<^bold>] \<^bold>= \<^bold>nr" by fastforce
qed

(* if g terminates and the hypotheses are consistent then we get no proofs of wrong results *)
lemma gri_rep_iff_eq: "consistent_eq \<Gamma> \<Longrightarrow> gri_rep d g \<Longrightarrow> sfdi g x y r \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>0\<^bold>] \<^bold>= \<^bold>nz \<longleftrightarrow> z = r"
proof (intro iffI)
  show "gri_rep d g \<Longrightarrow> sfdi g x y r \<Longrightarrow> z = r \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nz" by (simp add: gri_rep_eqE)
next
  show "consistent_eq \<Gamma> \<Longrightarrow> gri_rep d g \<Longrightarrow> sfdi g x y r \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nz \<Longrightarrow> z = r"
    by (meson consistent_eq_def gri_rep_eqE ir_eq_any_refl2 ir_eq_sym ir_ne_eq_ne
        ir_ne_num_neI)
qed

(* if g never terminates and the assumptions are consistent then d never terminates 
   XXX we probably need semantics or stronger provability-elimination rules for this
lemma
  assumes con: "consistent \<Gamma>" and rep: "gri_rep d g" and nt: "sfnt (pr2fi g) x"
  shows "\<not>\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
proof (cases "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz", simp)
  assume "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nz"
qed
  have "\<And>y. \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nz \<Longrightarrow> \<exists>yp<y. \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>nyp\<^bold>] \<^bold>= \<^bold>nz"
  proof -
    fix y
  qed
qed
*)

(* if a partial general-recursive function never terminates on parameter x,
   and the assumptions are consistent, then GA proves no result. *)
(* XXX we'll need the app2E elimination rule to prove this based on syntactic consistency,
   so maybe we should actually just prove the result semantically instead in another locale...
lemma gri_rep_nt_eqE:
  assumes con: "consistent \<Gamma>" and rf: "gri_rep d g" and sfd: "x \<notin> sfdom (pr2fi g)"
  shows "\<not> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nr"
proof -
  from rf obtain dg where d: "dfn_is d (comp_def_sf d dg)" and rg: "pri_rep dg g"
    by (meson gri_rep.cases)
  have de: "\<And>y r. \<Gamma> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>0 \<^bold>? d\<^bold>[\<^bold>nx, \<^bold>S(\<^bold>ny)\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>]) \<^bold>= \<^bold>nr \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>nr"
    using d gri_rep_dfn_eq by auto

  have "\<And>y. \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nr \<Longrightarrow> \<exists>yp. y = Suc yp \<and> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>nyp\<^bold>] \<^bold>= \<^bold>nr"
  proof -
    fix y
    assume "\<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nr"
  qed

  show "\<not> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>nr"
  proof (induction y)
    show "\<not> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>n0\<^bold>] \<^bold>= \<^bold>nr" sledgehamme
  qed
qed
*)

(* inequality is similarly provable for incorrect results *)
lemma gri_rep_neE: "gri_rep d g \<Longrightarrow> sfdi g x y r \<Longrightarrow> z \<noteq> r \<Longrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>\<noteq> \<^bold>nz"
  by (metis gri_rep_eqE ir_eq_sym ir_ne_eq_ne1 ir_ne_num_neI)

lemma gri_rep_recf_rep:
  assumes gri: "gri_rep d fi" and spnf: "spnf (pr2fi fi) f"
  shows "recf_rep f (\<lambda>t. d\<^bold>[t,\<^bold>0\<^bold>])"
proof (intro recf_repI)
  show "recf f" using recf_def spnf by blast
next
  show "istc1 (\<lambda>t. d\<^bold>[t,\<^bold>0\<^bold>])"
  proof (unfold istc1_def, intro conjI)
    show "inj (\<lambda>t. d\<^bold>[t, \<^bold>0\<^bold>])" using inj_def istc2_injE(1) trmApp2_istc by fastforce
    show "subm_dist1 (\<lambda>t. d\<^bold>[t, \<^bold>0\<^bold>])" by (simp add: subm_dist1_def)
  qed
next
  fix x
  show "\<emptyset> \<turnstile> d\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nf x"
    by (meson gri gri_rep_eqE sfde_def spnf spnfE)
qed

lemma gri_rep_eq: "consistent \<Gamma> \<Longrightarrow> gri_rep d g \<Longrightarrow> sfdi g x y r \<longleftrightarrow> \<Gamma> \<turnstile> d\<^bold>[\<^bold>nx,\<^bold>0\<^bold>] \<^bold>= \<^bold>nr"
  oops (* less sure about this one *)


lemma dfn_rep_sf_pr2_rep: "dfn_rep_sf df dg gi \<Longrightarrow> pr2_rep (pr2fi gi) (trmApp2 dg)"
  by (simp add: dfn_rep_sf_def pri_rep_pr2fi)

(*
lemma dfn_rep_sf_istc: assumes dfn: "dfn_rep_sf df dg gi" shows "istc2 (\<lambda>x r. df\<^bold>[x, \<^bold>0\<^bold>] \<^bold>= r)"
proof -
  show "istc2 (\<lambda>x r. df\<^bold>[x, \<^bold>0\<^bold>] \<^bold>= \<^bold>1)"
  proof (intro istc2I)
    fix x y x' y'
    show "df\<^bold>[tcCpair x y, \<^bold>0\<^bold>] \<^bold>= \<^bold>1 = df\<^bold>[tcCpair x' y', \<^bold>0\<^bold>] \<^bold>= \<^bold>1 \<Longrightarrow> x = x' \<and> y = y'"
      by (meson istc2_injE(1,2) istc2_tcCpair trmApp2_istc trmEq_istc)
  next
    fix M x y
    show "M \<downharpoonright> (df\<^bold>[tcCpair x y, \<^bold>0\<^bold>] \<^bold>= \<^bold>1) = df\<^bold>[tcCpair (M \<downharpoonright> x) (M \<downharpoonright> y), \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
      by (simp add: trm1_def)
  qed
qed
*)

lemma dfn_rep_sf_sfde_eqr:
  assumes dfn: "dfn_rep_sf df dg gi" and sfe: "sfde (pr2fi gi) x r"
  shows "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nr"
proof -
  define db where "db \<equiv> comp_def_sf df dg"
  have df: "dfn_is df 2 db"
    using dfn dfn_rep_sf_def db_def by blast
  have dg: "pr2_rep (pr2fi gi) (trmApp2 dg)"
    using dfn dfn_rep_sf_pr2_rep by auto

  define y where "y \<equiv> (LEAST y. pr2fi gi x y \<noteq> 0)"
  have lty: "\<forall>z<y. pr2fi gi x z = 0" using not_less_Least y_def by blast
  have yex: "\<exists>y. pr2fi gi x y \<noteq> 0" by (metis Zero_not_Suc sfdeE sfe)
  then have "pr2fi gi x y \<noteq> 0" using LeastI y_def by force
  then have eqy: "pr2fi gi x y = Suc r"
    by (metis Zero_not_Suc linorder_neqE_nat lty sfdeE sfe)

  (* prove by induction downward from y that searches from lower step counts succeed *)
  have "\<And>d. d \<le> y \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>n(y-d)\<^bold>] \<^bold>= \<^bold>nr"
  proof -
    fix d
    show "d \<le> y \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>n(y-d)\<^bold>] \<^bold>= \<^bold>nr"
    proof (induction d)

      (* base case: y-0 *)
      from eqy have dgr: "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(Suc r)"
        using dfn dfn_rep_sf_def pri_rep_eqE by blast
      then have dgr': "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>S \<^bold>nr" by simp
      then have ne0: "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>0"
        by (simp add: ir_eq_suc_ne0)

      have eqr: "\<emptyset> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>ny\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>]) \<^bold>= \<^bold>nr"
        by (metis dgr' eq_suc_pred_eq gd_eq_minimal.ir_eq_trans gd_eq_minimal_axioms ir_eq_any_nat1
            ir_nat_ifz_eqI2 ne0 wft_num wft_trmApp2 wft_trmSuc)

      have db': "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> db = (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>ny\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>])"
        by (simp add: comp_def_sf_def db_def trm1_def)
      then have ds: "dfn_sub2p df (\<^bold>nx) (\<^bold>ny) (dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>ny\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>])"
        using db_def dfn dfn_rep_sf_def trm_dfns.dfn_sub2pI by blast

      have "\<emptyset> \<turnstile> [0\<Zpinj>dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>ny\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>]] \<^bold>v\<^sub>0 \<^bold>= \<^bold>nr"
        using eqr by auto
      then have "\<emptyset> \<turnstile> [0\<Zpinj>df\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>]] \<^bold>v\<^sub>0 \<^bold>= \<^bold>nr"
        using ds ir_app2_eqI ir_numTI by auto
      then show "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>n(y - 0)\<^bold>] \<^bold>= \<^bold>nr" by simp
    next

      (* inductive step: y-Suc d *)
      fix d
      assume "d \<le> y \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>n(y - d)\<^bold>] \<^bold>= \<^bold>nr" and lty: "Suc d \<le> y"
      then have ih: "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>n(y - d)\<^bold>] \<^bold>= \<^bold>nr" using Suc_leD by presburger

      define z where "z \<equiv> y - Suc d"
      have "z < y" using lty z_def by auto
      then have "pr2fi gi x z = 0" using not_less_Least y_def by blast
      then have eq0: "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>] \<^bold>= \<^bold>0"
        by (metis dfn dfn_rep_sf_def ga_receval.pri_rep_eqE ga_receval_axioms local.trm_num_0)

      have "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>nz\<^bold>] \<^bold>N"
        by (metis Suc_diff_Suc Suc_le_eq ih ir_eq_any_nat1 local.trm_num_suc lty z_def)
      then have eqdf: "\<emptyset> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>nz\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>]) \<^bold>= df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>nz\<^bold>]"
        using eq0 ir_nat_ifz_eqI1 by force
      then have eqr: "\<emptyset> \<turnstile> (dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>nz\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>]) \<^bold>= \<^bold>nr"
        by (metis Suc_diff_Suc Suc_le_eq ih ir_eq_trans local.trm_num_suc lty z_def)

      have db': "[0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>nz] \<downharpoonright> db = (dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>nz\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>])"
        by (simp add: comp_def_sf_def db_def trm1_def)
      then have ds: "dfn_sub2p df (\<^bold>nx) (\<^bold>nz) (dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>] \<^bold>\<zero>\<^bold>? df\<^bold>[\<^bold>nx, \<^bold>S \<^bold>nz\<^bold>] \<^bold>: \<^bold>P dg\<^bold>[\<^bold>nx, \<^bold>nz\<^bold>])"
        using db_def dfn dfn_rep_sf_def trm_dfns.dfn_sub2pI by blast
      then show "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>n(y - Suc d)\<^bold>] \<^bold>= \<^bold>nr"
        using eqr ir_app2_eqI ir_numTI z_def by blast
    qed
  qed
  then have "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>n(y-y)\<^bold>] \<^bold>= \<^bold>nr" by blast
  then show "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nr" by simp
qed

end

locale ga_receval_consistent = ga_receval + consistent_eq_logic +
                               model_nat_cons + model_eq_nat + model_nat_subm +
                               model_cmpin_ifz + model_cmpin_app2
begin

lemma dfn_rep_sf_eqr_sfde:
  assumes dfn: "dfn_rep_sf df dg gi" and eqr: "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nr"
  shows "sfde (pr2fi gi) x r"
proof -
  define db where "db \<equiv> comp_def_sf df dg"
  have df: "dfn_is df 2 db"
    using dfn dfn_rep_sf_def db_def by blast
  have dg: "pr2_rep (pr2fi gi) (trmApp2 dg)"
    using dfn dfn_rep_sf_pr2_rep by auto

  show ?thesis
  proof (cases "sfnt (pr2fi gi) x")
    assume "\<not> sfnt (pr2fi gi) x"    (* the step function terminates with some result *)
    then obtain r' where r': "sfde (pr2fi gi) x r'" using sfde_or_sfnt by auto
    show ?thesis
    proof (cases "r = r'")
      show "r = r' \<Longrightarrow> sfde (pr2fi gi) x r" by (simp add: r')
    next
      assume ne: "r \<noteq> r'"
      then have eqr': "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nr'"
        using dfn dfn_rep_sf_sfde_eqr r' by auto
      then show ?thesis
        by (metis ne consistent_eq_empty entails_eq.consistent_eq_def eqr ir_ne_num_neI
            ir_ne_trans)
    qed
  next
    assume nt: "sfnt (pr2fi gi) x"  (* nontermination case *)

    have "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>N"
      using eqr ir_eq_any_nat1 by blast
    then have nat: "tnat A\<^sub>0 (df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>])"
      by (metis entails_tsat_asn0 eqr rangeI tsat_eq val_num vboolI1 vnat_def)

    (* prove that the main loop never terminates *)
    have "\<And>y s. \<not>tcmpin (asn2 (natv x) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s \<and>
                 \<not>tcmpin (asn2 (natv x) (natv y)) db s"
    proof -
      fix y s
      show "\<not>tcmpin (asn2 (natv x) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s \<and>
            \<not>tcmpin (asn2 (natv x) (natv y)) db s"
      proof (induction s arbitrary: y)
        (* base case s=0 is trivial because nothing evaluates in step 0 *)
        fix y
        show "\<not> tcmpin (asn2 (natv x) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) 0 \<and>
              \<not> tcmpin (asn2 (natv x) (natv y)) db 0"
          by (simp add: tcmpin_0)
      next
        fix s y
        assume ih: "\<And>y. \<not> tcmpin (asn2 (natv x) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s \<and>
                        \<not> tcmpin (asn2 (natv x) (natv y)) db s"
        define A where "A \<equiv> asn2 (natv x) (natv y)"
        have A_eq: "A = asn2 (val A (\<^bold>nx)) (val A (\<^bold>ny))" by (simp add: A_def val_num)
        have "\<not> tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s) \<and> \<not> tcmpin A db (Suc s)"
        proof (intro conjI)
          show "\<not> tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s)"
          proof (intro notI)
            assume ef: "tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s)"
            have ep: "tcmpin A \<^bold>v\<^sub>0 s" using ef df tcmpin_app2 by blast
            have ey: "tcmpin A (\<^bold>S \<^bold>v\<^sub>1) s" using ef df tcmpin_app2 by blast
            have eb: "tcmpin A db s"
              by (metis (no_types, opaque_lifting) A_def asn2_0_eq asn2_1_eq df ef ih tcmpin_app2_r val_suc
                  val_var)
            then show "False" using A_def ih by auto
          qed
        next
          show "\<not> tcmpin A db (Suc s)"
          proof (intro notI)
            assume eif: "tcmpin A db (Suc s)"
            then have ec: "tcmpin A (dg\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>]) s"
              by (metis comp_def_sf_def db_def tcmpin_ifz)

            (* show that the if condition always comes out zero *)
            from nt have "pr2fi gi x y = 0" by (simp add: sfnt_def)
            then have "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>0"
              using consistent_eq_empty dfn ga_recdef.dfn_rep_sf_def pri_rep_iff_eq by auto
            then have "\<emptyset> \<turnstile> [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> dg\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>] \<^bold>= \<^bold>0" by simp
            then have "tsat A (dg\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>] \<^bold>= \<^bold>0)"
              by (simp add: A_def asn_subm_asn2_eq entails_asn_subm_tsat)
            then have "val A (dg\<^bold>[\<^bold>v\<^sub>0, \<^bold>v\<^sub>1\<^bold>]) = natv 0" by (metis tsat_eqE val_0)
            then have "tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s"
              by (metis comp_def_sf_def db_def eif tcmpin_ifz)
            then show "False"
              by (simp add: A_def ih)
          qed
        qed
        then show "\<not> tcmpin (asn2 (natv x) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s) \<and>
                   \<not> tcmpin (asn2 (natv x) (natv y)) db (Suc s)"
          using A_def by force
      qed
    qed
    then have "\<And>A y s. \<not>tcmpin A (df\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>]) s"
      by (metis df tcmpin_app2_ex val_num)
    then have "\<And>A y. \<not>tcmp A (df\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>])"
      using tcmpin_ex by auto
    then have "\<not>tcmp A\<^sub>0 (df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>])"
      by (metis trm_num_0)
    then have "\<not>tnat A\<^sub>0 (df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>])"  (* contradicts nat *)
      using vnat_vcmp by blast
    then show "sfde (pr2fi gi) x r"
      using nat by fastforce
  qed
qed

lemma dfn_rep_sfde:
  assumes dfn: "dfn_rep_sf df dg gi"
  shows "rep_sfde (pr2fi gi) (\<lambda>x. df\<^bold>[x, \<^bold>0\<^bold>])"
proof (unfold rep_sfde_def, intro conjI allI iffI)
  show "istc1 (\<lambda>x. df\<^bold>[x, \<^bold>0\<^bold>])"
  proof (intro istc1I)
    show "inj (\<lambda>x. df\<^bold>[x, \<^bold>0\<^bold>])"
      using inj_def istc2_injE(1) trmApp2_istc by fastforce
  next
    show "subm_dist1 (\<lambda>x. df\<^bold>[x, \<^bold>0\<^bold>])"
      by (simp add: subm_dist1I)
  qed
next
  fix x r
  show "sfde (pr2fi gi) x r \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nr"
    using dfn dfn_rep_sf_sfde_eqr by blast
next
  fix x r
  show "\<emptyset> \<turnstile> df\<^bold>[\<^bold>nx, \<^bold>0\<^bold>] \<^bold>= \<^bold>nr \<Longrightarrow> sfde (pr2fi gi) x r"
    using dfn dfn_rep_sf_eqr_sfde by auto
qed

end

locale ga_receval_sfe = ga_receval + ga_rep_sfe + rep_cantor_pairing + 
                        gd_neE + ga_if_eqI1 + ga_if_eqI2 +
                        trm_if_istc
begin

lemma dfn_rep_sfe_pr2_rep: "dfn_rep_sfe df dg gi \<Longrightarrow> pr2_rep (pr2fi gi) (trmApp2 dg)"
  by (simp add: dfn_rep_sfe_def pri_rep_pr2fi)

lemma dfn_rep_sfe_istc: assumes dfn: "dfn_rep_sfe df dg gi" shows "istc2 (\<lambda>x r. df\<^bold>[tcCpair x r,\<^bold>0\<^bold>] \<^bold>= \<^bold>1)"
proof -
  show "istc2 (\<lambda>x r. df\<^bold>[tcCpair x r,\<^bold>0\<^bold>] \<^bold>= \<^bold>1)"
  proof (intro istc2I)
    fix x y x' y'
    show "df\<^bold>[tcCpair x y, \<^bold>0\<^bold>] \<^bold>= \<^bold>1 = df\<^bold>[tcCpair x' y', \<^bold>0\<^bold>] \<^bold>= \<^bold>1 \<Longrightarrow> x = x' \<and> y = y'"
      by (meson istc2_injE(1,2) istc2_tcCpair trmApp2_istc trmEq_istc)
  next
    fix M x y
    show "M \<downharpoonright> (df\<^bold>[tcCpair x y, \<^bold>0\<^bold>] \<^bold>= \<^bold>1) = df\<^bold>[tcCpair (M \<downharpoonright> x) (M \<downharpoonright> y), \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
      by (simp add: trm1_def)
  qed
qed

lemma dfn_rep_sfe_eq1:
  assumes dfn: "dfn_rep_sfe df dg gi" and sfe: "sfe (pr2fi gi) x r"
  shows "\<emptyset> \<turnstile> df\<^bold>[tcCpair (\<^bold>nx) (\<^bold>nr), \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
proof -

  define db where "db \<equiv> comp_def_sfe df dg"
  have df: "dfn_is df 2 db"
    using dfn dfn_rep_sfe_def db_def by blast
  have dg: "pr2_rep (pr2fi gi) (trmApp2 dg)"
    using dfn dfn_rep_sfe_pr2_rep by auto

  have nat1: "\<emptyset> \<turnstile> \<^bold>1 \<^bold>N" by (simp add: ir_0 ir_sucTI trm_nat_cons.trm1_def)
  have natxr: "\<emptyset> \<turnstile> \<^bold>n\<langle>x,r\<rangle> \<^bold>N" by (simp add: ir_numTI)
  have xeq: "\<emptyset> \<turnstile> \<^bold>nx \<^bold>= tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0"
    by (metis cpair_cpx_simp ir_eq_sym local.trm_num_0 tcCpx_eq)
  have req: "\<emptyset> \<turnstile> \<^bold>nr \<^bold>= tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0"
    by (metis cpair_cpy_simp ir_eq_sym local.trm_num_0 tcCpy_eq)
  have peq: "\<emptyset> \<turnstile> \<^bold>n\<langle>x,r\<rangle> \<^bold>= tcCpair (\<^bold>nx) (\<^bold>nr)"
    using ax_tcCpair_eq ir_eq_sym by blast
  have wcpx: "wft (tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)" using entails_wff wff_trmEq xeq by blast

  have yex: "\<exists>y. pr2fi gi x y = Suc r" by (meson sfe sfeE)
  then obtain y where ylst: "y = (LEAST y. pr2fi gi x y = Suc r)" by auto
  then have eqy: "pr2fi gi x y = Suc r" by (meson LeastI yex)
  have lty: "\<forall>z<y. pr2fi gi x z \<noteq> Suc r" using not_less_Least ylst by blast

  (* prove by induction downward from y that searches from lower step counts succeed *)
  have "\<And>d. d \<le> y \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>n(y-d)\<^bold>] \<^bold>= \<^bold>1"
  proof -
    fix d
    show "d \<le> y \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>n(y-d)\<^bold>] \<^bold>= \<^bold>1"
    proof (induction d)

      (* base case: y-0 *)
      from eqy have dgr: "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(Suc r)"
        using dfn dfn_rep_sfe_def pri_rep_eqE by blast
      from xeq and dgr have "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0,\<^bold>ny\<^bold>] \<^bold>= \<^bold>n(Suc r)"
        by (rule ir_eq_subsE, auto simp: sub1_dist1_def wfp1_def)
      then have dgr': "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0,\<^bold>ny\<^bold>] \<^bold>= \<^bold>S \<^bold>nr" by simp
      from req and dgr' have dgr'': "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>ny\<^bold>] \<^bold>= \<^bold>S tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0"
        by (rule ir_eq_subsE, auto simp: sub1_dist1_def wfp1_def wcpx)

      have eq1: "\<emptyset> \<turnstile> ((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>ny\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>ny\<^bold>])
                          \<^bold>= \<^bold>1"
        using dgr'' ir_nat_if_eqI1 nat1 by blast

      have db': "[0 \<mapsto> \<^bold>n\<langle>x,r\<rangle>, 1 \<mapsto> \<^bold>ny] \<downharpoonright> db = 
                 ((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>ny\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>ny\<^bold>])"
        by (simp add: comp_def_sfe_def db_def trm1_def)
      then have ds: "dfn_sub2p df (\<^bold>n\<langle>x,r\<rangle>) (\<^bold>ny)
                               ((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>ny\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>ny\<^bold>])"
        using db_def dfn dfn_rep_sfe_def trm_dfns.dfn_sub2pI by blast

      have "\<emptyset> \<turnstile> [0\<Zpinj>((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>ny\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>ny\<^bold>])] \<^bold>v\<^sub>0 \<^bold>= \<^bold>1"
        using eq1 by auto
      then have "\<emptyset> \<turnstile> [0\<Zpinj>df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>ny\<^bold>]] \<^bold>v\<^sub>0 \<^bold>= \<^bold>1"
        using ds ir_app2_eqI ir_numTI by auto
      then show "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>n(y - 0)\<^bold>] \<^bold>= \<^bold>1" by simp
    next

      (* inductive step: y-Suc d *)
      fix d
      assume "d \<le> y \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>n(y - d)\<^bold>] \<^bold>= \<^bold>1" and lty: "Suc d \<le> y"
      then have ih: "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>n(y - d)\<^bold>] \<^bold>= \<^bold>1" using Suc_leD by presburger

      define z where "z \<equiv> y - Suc d"
      have "z < y" using lty z_def by auto
      then have "pr2fi gi x z \<noteq> Suc r" using not_less_Least ylst by blast
      then have dgr: "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>nz\<^bold>] \<^bold>\<noteq> \<^bold>n(Suc r)"
        using dfn dfn_rep_sfe_def pri_rep_neE by blast
      from xeq and dgr have "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0,\<^bold>nz\<^bold>] \<^bold>\<noteq> \<^bold>n(Suc r)"
        by (rule ir_eq_subsE, auto simp: sub1_dist1_def wfp1_def)
      then have dgr': "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0,\<^bold>nz\<^bold>] \<^bold>\<noteq> \<^bold>S \<^bold>nr" by simp
      from req and dgr' have "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>nz\<^bold>] \<^bold>\<noteq> \<^bold>S tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0"
        by (rule ir_eq_subsE, auto simp: sub1_dist1_def wfp1_def wcpx)
      then have dgr'': "\<emptyset> \<turnstile> \<^bold>\<not> (dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>nz\<^bold>] \<^bold>= \<^bold>S tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)"
        using ir_neE by blast

      have eqs: "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>] \<^bold>= \<^bold>1"
        by (metis Suc_diff_le diff_Suc_Suc ih local.trm_num_suc lty z_def)
      then have nats: "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>] \<^bold>N"
        by (simp add: ir_eq_any_nat1)
      have eqzs: "\<emptyset> \<turnstile> ((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>nz\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>])
                          \<^bold>= df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>]"
        using dgr'' ir_nat_if_eqI2 nats by blast

      have db': "[0 \<mapsto> \<^bold>n\<langle>x,r\<rangle>, 1 \<mapsto> \<^bold>nz] \<downharpoonright> db = 
                 ((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>nz\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>])"
        by (simp add: comp_def_sfe_def db_def trm1_def)
      then have ds: "dfn_sub2p df (\<^bold>n\<langle>x,r\<rangle>) (\<^bold>nz)
                               ((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>nz\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>])"
        using db_def dfn dfn_rep_sfe_def trm_dfns.dfn_sub2pI by blast

      have "\<emptyset> \<turnstile> [0\<Zpinj>((dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>nz\<^bold>] \<^bold>= \<^bold>S (tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)) \<^bold>? \<^bold>1 \<^bold>: df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>])]
                    \<^bold>v\<^sub>0 \<^bold>= df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>]"
        using eqzs by fastforce
      then have "\<emptyset> \<turnstile> [0\<Zpinj>df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>nz\<^bold>]] \<^bold>v\<^sub>0 \<^bold>= df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>S \<^bold>nz\<^bold>]"
        using ds ir_app2_eqI ir_numTI by auto
      then show "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>n(y - Suc d)\<^bold>] \<^bold>= \<^bold>1"
        by (metis eqs ir_eq_trans sub1_trm_var_eq z_def)
    qed
  qed
  then have "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>n(y-y)\<^bold>] \<^bold>= \<^bold>1" by blast
  then have eq1: "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>0\<^bold>] \<^bold>= \<^bold>1" by simp
  from peq and eq1 show "\<emptyset> \<turnstile> df\<^bold>[tcCpair (\<^bold>nx) (\<^bold>nr), \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
    by (rule ir_eq_subsE, auto simp: sub1_dist1_def trm1_def wfp1_def)
qed

end

locale ga_receval_sfe_model = ga_receval_sfe + trm_neg_istc +
                              model_neg + model_nat_subm + model_eq_nat + model_type_nat +
                              model_cmpin_if + model_cmpin_app2
begin

lemma dfn_rep_sfe:
  assumes dfn: "dfn_rep_sfe df dg gi"
  shows "rep_sfe (pr2fi gi) (\<lambda>x r. df\<^bold>[tcCpair x r,\<^bold>0\<^bold>] \<^bold>= \<^bold>1)"
proof (intro rep_sfeI)
  show "istc2 (\<lambda>x r. df\<^bold>[tcCpair x r,\<^bold>0\<^bold>] \<^bold>= \<^bold>1)"
    using dfn dfn_rep_sfe_istc by auto
next
  fix x r

  define db where "db \<equiv> comp_def_sfe df dg"
  have df: "dfn_is df 2 db"
    using dfn dfn_rep_sfe_def db_def by blast
  have dg: "pr2_rep (pr2fi gi) (trmApp2 dg)"
    using dfn dfn_rep_sfe_pr2_rep by auto

  have nat1: "\<emptyset> \<turnstile> \<^bold>1 \<^bold>N" by (simp add: ir_0 ir_sucTI trm_nat_cons.trm1_def)
  have natxr: "\<emptyset> \<turnstile> \<^bold>n\<langle>x,r\<rangle> \<^bold>N" by (simp add: ir_numTI)
  have xeq: "\<emptyset> \<turnstile> \<^bold>nx \<^bold>= tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0"
    by (metis cpair_cpx_simp ir_eq_sym local.trm_num_0 tcCpx_eq)
  have req: "\<emptyset> \<turnstile> \<^bold>nr \<^bold>= tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0"
    by (metis cpair_cpy_simp ir_eq_sym local.trm_num_0 tcCpy_eq)
  have peq: "\<emptyset> \<turnstile> \<^bold>n\<langle>x,r\<rangle> \<^bold>= tcCpair (\<^bold>nx) (\<^bold>nr)"
    using ax_tcCpair_eq ir_eq_sym by blast
  have wcpx: "wft (tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)" using entails_wff wff_trmEq xeq by blast

  show "sfe (pr2fi gi) x r \<longleftrightarrow> \<emptyset> \<turnstile> df\<^bold>[tcCpair (\<^bold>nx) (\<^bold>nr), \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
  proof (intro iffI)
    show "sfe (pr2fi gi) x r \<Longrightarrow> \<emptyset> \<turnstile> df\<^bold>[tcCpair (\<^bold>nx) (\<^bold>nr), \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
      using dfn dfn_rep_sfe_eq1 by force
  next
    assume eq1: "\<emptyset> \<turnstile> df\<^bold>[tcCpair (\<^bold>nx) (\<^bold>nr), \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
    from peq and eq1 have eq1: "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>0\<^bold>] \<^bold>= \<^bold>1"
      by (rule ir_eq_subsymE, auto simp: sub1_dist1_def trm1_def wfp1_def)

    have "\<exists>y. pr2fi gi x y = Suc r"
    proof (cases "\<exists>y. pr2fi gi x y = Suc r")
      assume "\<nexists>y. pr2fi gi x y = Suc r"
      then have y: "\<And>y. pr2fi gi x y \<noteq> Suc r" by auto
      then have "\<And>y. \<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>n(Suc r)"
        using dfn dfn_rep_sfe_def pri_rep_neE by blast
      then have ndg: "\<And>y. \<emptyset> \<turnstile> \<^bold>\<not>(dg\<^bold>[\<^bold>nx, \<^bold>ny\<^bold>] \<^bold>= \<^bold>n(Suc r))"
        using ir_neE by blast

      (* prove that the main searching loop never terminates *)
      define tx where "tx \<equiv> tcCpx \<^bold>v\<^sub>0 \<^bold>0"
      define tr where "tr \<equiv> tcCpy \<^bold>v\<^sub>0 \<^bold>0"
      have "\<And>y s. \<not>tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s \<and>
                   \<not>tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) db s"
      proof -
        fix y s
        show "\<not>tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s \<and>
              \<not>tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) db s"
        proof (induction s arbitrary: y)
          (* base case s=0 is trivial because nothing evaluates in step 0 *)
          fix y
          show "\<not> tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) 0 \<and>
                \<not> tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) db 0"
            by (simp add: tcmpin_0)
        next
          fix s y
          assume ih: "\<And>y. \<not> tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s \<and>
                          \<not> tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) db s"
          define A where "A \<equiv> asn2 (natv \<langle>x,r\<rangle>) (natv y)"
          have A_eq: "A = asn2 (val A (\<^bold>n\<langle>x,r\<rangle>)) (val A (\<^bold>ny))" by (simp add: A_def val_num)
          have "\<not> tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s) \<and> \<not> tcmpin A db (Suc s)"
          proof (intro conjI)
            show "\<not> tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s)"
            proof (intro notI)
              assume ef: "tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s)"
              have ep: "tcmpin A \<^bold>v\<^sub>0 s" using ef df tcmpin_app2 by blast
              have ey: "tcmpin A (\<^bold>S \<^bold>v\<^sub>1) s" using ef df tcmpin_app2 by blast
              have eb: "tcmpin A db s"
                by (metis A_def asn2_0_eq asn2_1_eq df ef ih tcmpin_app2 val_suc val_var)
              then show "False" using A_def ih by auto
            qed
          next
            show "\<not> tcmpin A db (Suc s)"
            proof (intro notI)
              assume eif: "tcmpin A db (Suc s)"
              then have ec: "tboolin A (dg\<^bold>[tx, \<^bold>v\<^sub>1\<^bold>] \<^bold>= \<^bold>S tr) s"
                by (metis comp_def_sfe_def db_def tcmpin_if tr_def tx_def)

              (* show that the if condition is never satisfied *)
              have "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>n(Suc r)"
                using dfn dfn_rep_sfe_def pri_rep_neE y by blast
              then have dgr: "\<emptyset> \<turnstile> dg\<^bold>[\<^bold>nx,\<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>n(Suc r)"
                using dfn dfn_rep_sfe_def pri_rep_neE by blast
              from xeq and dgr have "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0,\<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>n(Suc r)"
                by (rule ir_eq_subsE, auto simp: sub1_dist1_def trm1_def wfp1_def)
              then have dgr': "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0,\<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>S \<^bold>nr" by simp
              from req and dgr' have "\<emptyset> \<turnstile> dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>ny\<^bold>] \<^bold>\<noteq> \<^bold>S tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0"
                by (rule ir_eq_subsE, auto simp: sub1_dist1_def trm1_def wfp1_def wcpx)
              then have "\<emptyset> \<turnstile> \<^bold>\<not> (dg\<^bold>[tcCpx (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0, \<^bold>ny\<^bold>] \<^bold>= \<^bold>S tcCpy (\<^bold>n\<langle>x,r\<rangle>) \<^bold>0)"
                using ir_neE by blast
              then have "\<emptyset> \<turnstile> [0 \<mapsto> \<^bold>n\<langle>x,r\<rangle>, 1 \<mapsto> \<^bold>ny] \<downharpoonright> (\<^bold>\<not> (dg\<^bold>[tx, \<^bold>v\<^sub>1\<^bold>] \<^bold>= \<^bold>S tr))"
                by (simp add: tx_def tr_def)
              then have "tsat A (\<^bold>\<not> (dg\<^bold>[tx, \<^bold>v\<^sub>1\<^bold>] \<^bold>= \<^bold>S tr))"
                using A_def asn_subm_asn2_eq entails_asn_subm_tsat by presburger
              then have "\<not> tsat A (dg\<^bold>[tx, \<^bold>v\<^sub>1\<^bold>] \<^bold>= \<^bold>S tr)"
                using tsat_negE by blast
              then have "tcmpin A (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) s"
                by (metis comp_def_sfe_def db_def eif tcmpin_if tr_def tx_def)
              then show "False"
                by (simp add: A_def ih)
            qed
          qed
          then show "\<not> tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) (df\<^bold>[\<^bold>v\<^sub>0, \<^bold>S \<^bold>v\<^sub>1\<^bold>]) (Suc s) \<and>
                     \<not> tcmpin (asn2 (natv \<langle>x,r\<rangle>) (natv y)) db (Suc s)"
            using A_def by force
        qed
      qed
      then have "\<And>A y s. \<not>tcmpin A (df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>ny\<^bold>]) s"
        by (metis df tcmpin_app2_ex val_num)
      then have "\<And>A y. \<not>tcmp A (df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>ny\<^bold>])"
        using tcmpin_ex by auto
      then have "\<not>tcmp A\<^sub>0 (df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>0\<^bold>])"
        by (metis trm_num_0)
      then have "\<not>tnat A\<^sub>0 (df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>0\<^bold>])"
        using vnat_vcmp by blast
      then have nnat: "\<not> \<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>0\<^bold>] \<^bold>N"
        by (smt (verit, ccfv_SIG) \<open>\<not> tcmp A\<^sub>0 (df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>0\<^bold>])\<close> entails_asn_subm_tsat eq1
            istc2_subm_distE model_eq.tbool_eq model_eq.tsat_eqE model_eq_nat_axioms model_eq_nat_def
            trm0_subm trm1_def trmApp2_subm_dist trmEq_istc trmSuc_subm trm_nat_cons_istc.trm_num_subm
            trm_nat_cons_istc_axioms)

      (* draw a contradiction *)
      have "\<emptyset> \<turnstile> df\<^bold>[\<^bold>n\<langle>x,r\<rangle>, \<^bold>0\<^bold>] \<^bold>N"
        using eq1 ir_eq_any_nat1 by auto
      then show "\<exists>y. pr2fi gi x y = Suc r"
        using nnat by blast
    qed
    then obtain y where y: "pr2fi gi x y = Suc r" by auto
    then show "sfe (pr2fi gi) x r"
      using sfe_def by auto
  qed
qed

end


(* a GA instance with definitions representing the universal metacircular evaluator *)
locale ga_universal_dfns = ga_receval +
  fixes dfnApp :: dfn
  assumes gri_rep_sfiApp: "gri_rep dfnApp sfiApp"
begin

(* if step function f with parameter x eventually evaluates to result r,
   then GA can prove that the metacircular eventually evaluates f(x) to r. *)
lemma assumes sfde: "sfde (pr2fi f) x r" shows "\<Gamma> \<turnstile> dfnApp\<^bold>[\<^bold>n\<langle>\<lbrace>f\<rbrace>,x\<rangle>,\<^bold>0\<^bold>] \<^bold>= \<^bold>nr"
proof -
  from sfde have "sfde sfApp \<langle>\<lbrace>f\<rbrace>,x\<rangle> r" by (simp add: sfApp_sfdeI)
  then obtain s where "sfdi sfiApp \<langle>\<lbrace>f\<rbrace>,x\<rangle> s r" using pr2fi_sfiApp_eq sfApp_def sfde_def by auto
  then show "\<Gamma> \<turnstile> dfnApp\<^bold>[\<^bold>n\<langle>\<lbrace>f\<rbrace>,x\<rangle>,\<^bold>0\<^bold>] \<^bold>= \<^bold>nr" using gri_rep_eqE gri_rep_sfiApp by blast
qed

lemma spnf_recf_rep: assumes spnf: "spnf (pr2fi fi) f" shows "recf_rep f (\<lambda>t. d\<^bold>[t,\<^bold>0\<^bold>])"
proof (intro recf_repI)
  show "recf f" using recf_def spnf by blast
next
  oops
(*  show "istc1 (\<lambda>t. dfnApp\<^bold>[\<^bold>n\<langle>\<lbrace>f\<rbrace>,t\<rangle>,\<^bold>0\<^bold>])" - would need t to be a natural number *)

end


(* a GA instance that's computable and universal, regardless of how that happens *)
locale ga_receval_compuniv = ga_receval + rec_fun_rep_computable + rec_fun_rep_universal





end