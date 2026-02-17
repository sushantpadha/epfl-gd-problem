theory Full_GA
  imports Grounded_Arithmetic
begin

locale ga_to_bga = comp_ex
begin

subsubsection "Define the term language"

(* define formula language *)
datatype arg =
  var var   (* x,y,z *)
  | num nat (* natural-number numeral *)

(* quantifier free formulae *)
datatype qfree =
  atomic pridx arg arg pridx arg arg (* f(a,b) = g(c,d) *)
  | conj qfree qfree
  | disj qfree qfree
  | neg qfree

(* full formulae *)
datatype ff =
  qf qfree
  | exists var ff
  | forall var ff

fun num_binders :: "ff \<Rightarrow> nat" where
  "num_binders (qf _) = 0" |
  "num_binders (exists _ f) = Suc (num_binders f)" |
  "num_binders (forall _ f) = Suc (num_binders f)"

fun arg_to_bga :: "arg \<Rightarrow> trm" where
  "arg_to_bga (var x) = \<^bold>vx" |
  "arg_to_bga (num n) = \<^bold>nn"

fun qfree_to_bga :: "qfree \<Rightarrow> trm" where
  (* "qfree_to_bga (atomic f a b g c d) = [\<^bold>v\<^sub>0 \<mapsto> arg_to_bga a, \<^bold>v\<^sub>1 \<mapsto> arg_to_bga b]\<downharpoonright>(def_trmPR2 f) \<^bold>= [\<^bold>v\<^sub>0 \<mapsto> arg_to_bga c, \<^bold>v\<^sub>1 \<mapsto> arg_to_bga d]\<downharpoonright>(def_trmPR2 g)" | *)
  "qfree_to_bga (atomic f a b g c d) = trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b] \<^bold>= trmApp \<lbrace>g\<rbrace> [arg_to_bga c, arg_to_bga d]" |
  "qfree_to_bga (conj a b) = qfree_to_bga a \<^bold>\<and> qfree_to_bga b" |
  "qfree_to_bga (disj a b) = qfree_to_bga a \<^bold>\<or> qfree_to_bga b" |
  "qfree_to_bga (neg a) = \<^bold>\<not>qfree_to_bga a"

definition try_ex :: "trm \<Rightarrow> nat \<Rightarrow> n2f" where
  "try_ex t z \<equiv> \<lambda>x y. if \<lbrace>step_ex t z y\<rbrace> = \<lbrace>None::bool option\<rbrace> then 0 else \<lbrace>step_ex t z y\<rbrace>"

definition try_all :: "trm \<Rightarrow> nat \<Rightarrow> n2f" where
  "try_all t z \<equiv> \<lambda>x y. if \<lbrace>step_all t z y\<rbrace> = \<lbrace>None::bool option\<rbrace> then 0 else \<lbrace>step_all t z y\<rbrace>"

lemma n2pr_try_ex: "n2pr (try_ex t z)"
  unfolding try_ex_def
  by (intro n2pr_if, auto simp add: n2pr_step_ex)

lemma n2pr_try_all: "n2pr (try_all t z)"
  unfolding try_all_def
  by (intro n2pr_if, auto simp add: n2pr_step_all)

inductive ff_to_bga :: "ff \<Rightarrow> trm \<Rightarrow> bool" where
  qf: "ff_to_bga (qf q) t" if "qfree_to_bga q = t" |
  ex: "ff_to_bga (exists z p) t" if "ff_to_bga p t'" and "pr2fi (i::pridx) = try_ex t' z" and "tstep = def_trmGR2 (mu_pridx i)"
                                and "t = tstep \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> tstep]\<downharpoonright>def_trmPR2 i" |
  all: "ff_to_bga (forall z p) t" if "ff_to_bga p t'" and "pr2fi (i::pridx) = try_all t' z" and "tstep = def_trmGR2 (mu_pridx i)"
                                and "t = tstep \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> tstep]\<downharpoonright>def_trmPR2 i"

lemma ff_to_bga_exE [elim]: "ff_to_bga (exists z f) t \<Longrightarrow> (\<And>t' i tstep. ff_to_bga f t' \<Longrightarrow> pr2fi i = try_ex t' z \<Longrightarrow>
                                                    tstep = def_trmGR2 (mu_pridx i) \<Longrightarrow> t = tstep \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> tstep]\<downharpoonright>def_trmPR2 i \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: ff_to_bga.cases, auto)

lemma ff_to_bga_allE [elim]: "ff_to_bga (forall z f) t \<Longrightarrow> (\<And>t' i tstep. ff_to_bga f t' \<Longrightarrow> pr2fi i = try_all t' z \<Longrightarrow>
                                                    tstep = def_trmGR2 (mu_pridx i) \<Longrightarrow> t = tstep \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> tstep]\<downharpoonright>def_trmPR2 i \<Longrightarrow> P) \<Longrightarrow> P"
  by (cases rule: ff_to_bga.cases, auto)

lemma ff_to_bga_exists: "\<exists>t. ff_to_bga f t"
proof (induction f)
  case (qf x)
  then have "ff_to_bga (qf x) (qfree_to_bga x)" by (simp add: ff_to_bga.qf)
  then show ?case by blast
next
  case (exists z f)
  then obtain t' where "ff_to_bga f t'" by blast
  then obtain i :: pridx where "pr2fi i = try_ex t' z" using n2pr_pr2fi n2pr_try_ex by presburger
  let ?tstep = "def_trmGR2 (mu_pridx i)"
  have "ff_to_bga (exists z f) (?tstep \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> ?tstep]\<downharpoonright>def_trmPR2 i)"
    using \<open>ff_to_bga f t'\<close> \<open>pr2fi i = try_ex t' z\<close> ex by blast
  then show ?case by blast
next
  case (forall z f)
  then obtain t' where "ff_to_bga f t'" by blast
  then obtain i :: pridx where "pr2fi i = try_all t' z" using n2pr_pr2fi n2pr_try_all by presburger
  let ?tstep = "def_trmGR2 (mu_pridx i)"
  have "ff_to_bga (forall z f) (?tstep \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> ?tstep]\<downharpoonright>def_trmPR2 i)"
    using \<open>ff_to_bga f t'\<close> \<open>pr2fi i = try_all t' z\<close> all by blast
  then show ?case by blast
qed

(* False *)
(* lemma ff_to_bga_unique: "ff_to_bga f t1 \<Longrightarrow> ff_to_bga f t2 \<Longrightarrow> t1 = t2"
 * proof (induction f arbitrary: t1 t2)
 *   case (qf x)
 *   from qf have t1: "t1 = qfree_to_bga x" using ga_to_bga.ff_to_bga.cases by blast
 *   from qf have t2: "t2 = qfree_to_bga x" using ga_to_bga.ff_to_bga.cases by blast
 *   show ?case using t1 t2 by auto
 * next
 *   case (exists z f)
 *   obtain t1' where "ff_to_bga f t1'" using ff_to_bga_exists by blast
 *   then show ?case sorry
 * next
 *   case (forall x1a x2)
 *   then show ?case sorry
 * qed *)

(* lemma ff_to_bga_wf: "ff_to_bga f t \<Longrightarrow> wf t gaBool"
 * proof (induction f arbitrary: t)
 *   case (qf q)
 *   then show ?case
 *   proof (induction q arbitrary: t)
 *     case (atomic f a b g c d)
 *     then show ?case sorry
 *   next
 *     case (conj q1 q2)
 *     let ?t1 = "qfree_to_bga q1"
 *     let ?t2 = "qfree_to_bga q2"
 *     from conj have "wf ?t1 gaBool" using ga_to_bga.qf by blast
 *     then have t1: "wf (\<^bold>\<not>?t1) gaBool" using wf_notI by auto
 *     from conj have "wf ?t2 gaBool" using ga_to_bga.qf by blast
 *     then have t2: "wf (\<^bold>\<not>?t2) gaBool" using wf_notI by auto
 *     from conj have "t = qfree_to_bga (conj q1 q2)" by (smt (verit, ccfv_SIG) ff.simps(1,4,6) ff_to_bga.simps)
 *     then have "t = ?t1 \<^bold>\<and> ?t2" by simp
 *     then have "t = \<^bold>\<not>(\<^bold>\<not>?t1 \<^bold>\<or> \<^bold>\<not>?t2)" by (simp add: trm_and_def.trmAnd_def)
 *     then show ?case using t1 t2 wf_notI wf_orI by blast
 *   next
 *     case (disj q1 q2)
 *     let ?t1 = "qfree_to_bga q1"
 *     let ?t2 = "qfree_to_bga q2"
 *     from disj have t1: "wf ?t1 gaBool" using ga_to_bga.qf by blast
 *     from disj have t2: "wf ?t2 gaBool" using ga_to_bga.qf by blast
 *     from disj have "t = qfree_to_bga (disj q1 q2)" by (smt (verit, ccfv_SIG) ff.simps(1,4,6) ff_to_bga.simps)
 *     then have "t = ?t1 \<^bold>\<or> ?t2" by simp
 *     then show ?case using t1 t2 wf_orI by blast
 *   next
 *     case (neg q)
 *     let ?t' = "qfree_to_bga q"
 *     from neg have "t = qfree_to_bga (neg q)"
 *       by (smt (verit, best) ff.distinct(2,4) ff_to_bga.simps ga_to_bga.ff.inject(1))
 *     then have "t = \<^bold>\<not>?t'" by simp
 *     then show ?case using ga_to_bga.qf neg.IH wf_notI by blast
 *   qed
 * next
 *   case (exists x1a f)
 *   then show ?case sorry
 * next
 *   case (forall x1a f)
 *   then show ?case sorry
 * qed *)

subsection "Operational Semantics"

fun arg_reflect :: "(nat \<Rightarrow> nat) \<Rightarrow> arg \<Rightarrow> nat" where
  "arg_reflect A (var x) = A x" |
  "arg_reflect A (num n) = Suc n"

fun qfree_reflect :: "(nat \<Rightarrow> nat) \<Rightarrow> qfree \<Rightarrow> bool" where
  "qfree_reflect A (atomic f a b g c d) = ((pr2fi f) (arg_reflect A a - 1) (arg_reflect A b - 1) = (pr2fi g) (arg_reflect A c - 1) (arg_reflect A d - 1))" |
  "qfree_reflect A (conj a b) = (qfree_reflect A a \<and> qfree_reflect A b)" |
  "qfree_reflect A (disj a b) = (qfree_reflect A a \<or> qfree_reflect A b)" |
  "qfree_reflect A (neg a) = (\<not>qfree_reflect A a)"

fun ff_reflect :: "(nat \<Rightarrow> nat) \<Rightarrow> ff \<Rightarrow> bool" where
  "ff_reflect A (qf q) = qfree_reflect A q" |
  "ff_reflect A (exists x f) = (\<exists>n. ff_reflect (\<lambda>y. if y = x then n else A y) f)" |
  "ff_reflect A (forall x f) = (\<forall>n. ff_reflect (\<lambda>y. if y = x then n else A y) f)"

(* (\<lambda>x y. 0) 0 0 = (\<lambda>x y. x) 0 0 *)
lemma "ff_reflect (\<lambda>_. 1) (qf (atomic (prInit rInit0) (num 0) (num 0) (prInit rInitL) (num 0) (num 0)))" by simp
(* \<exists>x. (\<lambda>x y. 0) 0 0 = (\<lambda>x y. x) x 0 *)
lemma "ff_reflect (\<lambda>_. 1) (exists 0 (qf (atomic (prInit rInit0) (num 0) (num 0) (prInit rInitL) (var 0) (num 0))))" by auto
(* \<exists>x. (\<lambda>x y. 0) 0 0 \<noteq> (\<lambda>x y. x) x 0 *)
lemma "ff_reflect (\<lambda>_. 1) (exists 0 (qf (neg (atomic (prInit rInit0) (num 0) (num 0) (prInit rInitL) (var 0) (num 0)))))" by auto

definition ff_valid :: "ff \<Rightarrow> bool" where
  "ff_valid f \<equiv> \<forall>A. ff_reflect A f"

(* trm_refl t P if t\<langle>n,..\<rangle> evaluates to true iff P(n) is true *)
definition trm_refl :: "trm \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "trm_refl t P \<equiv> \<forall>n. vtrue (val (\<lambda>x. if x = 0 then n else 0) t) \<longleftrightarrow> P n"

definition asn_empty where "asn_empty i \<equiv> 0"

lemma arg_reflect_val: "arg_reflect A a = val A (arg_to_bga a)"
proof (cases a)
  case (var x)
  then show ?thesis by (simp add: val_var)
next
  case (num n)
  then show ?thesis
    by (induction n, auto simp: val_num)
qed

lemma val_arga: "trm_free_vars (qfree_to_bga (atomic f a b g c d)) \<subseteq> X \<Longrightarrow> (\<forall>x. x \<notin> X \<longleftrightarrow> A x = 0) \<Longrightarrow> val A (arg_to_bga a) > 0"
proof (induction a)
  case (var x)
  then show ?case
  proof (cases "x \<in> X")
    case True
    then show ?thesis using val_var var.prems(2) by auto
  next
    case False
    then have "x \<in> trm_free_vars (arg_to_bga (var x))" by (simp add: trm_free_vars_def)
    then have "x \<in> trm_free_vars (qfree_to_bga (atomic f (var x) b g c d))"
      unfolding qfree_to_bga.simps trmApp_def using fv_opr0 by (simp add: trmEq_def)
    then show ?thesis using False var.prems(1) by auto
  qed
next
  case (num x)
  have "arg_to_bga (num x) = \<^bold>nx" by simp
  then show ?case using val_num by simp
qed
lemma val_argb: "trm_free_vars (qfree_to_bga (atomic f a b g c d)) \<subseteq> X \<Longrightarrow> (\<forall>x. x \<notin> X \<longleftrightarrow> A x = 0) \<Longrightarrow> val A (arg_to_bga b) > 0"
proof (induction b)
  case (var x)
  then show ?case
  proof (cases "x \<in> X")
    case True
    then show ?thesis using val_var var.prems(2) by auto
  next
    case False
    then have "x \<in> trm_free_vars (arg_to_bga (var x))" by (simp add: trm_free_vars_def)
    then have "x \<in> trm_free_vars (qfree_to_bga (atomic f a (var x) g c d))"
      unfolding qfree_to_bga.simps trmApp_def using fv_opr0 by (simp add: trmEq_def)
    then show ?thesis using False var.prems(1) by auto
  qed
next
  case (num x)
  have "arg_to_bga (num x) = \<^bold>nx" by simp
  then show ?case using val_num by simp
qed
lemma val_argc: "trm_free_vars (qfree_to_bga (atomic f a b g c d)) \<subseteq> X \<Longrightarrow> (\<forall>x. x \<notin> X \<longleftrightarrow> A x = 0) \<Longrightarrow> val A (arg_to_bga c) > 0"
proof (induction c)
  case (var x)
  then show ?case
  proof (cases "x \<in> X")
    case True
    then show ?thesis using val_var var.prems(2) by auto
  next
    case False
    then have "x \<in> trm_free_vars (arg_to_bga (var x))" by (simp add: trm_free_vars_def)
    then have "x \<in> trm_free_vars (qfree_to_bga (atomic f a b g (var x) d))"
      unfolding qfree_to_bga.simps trmApp_def using fv_opr0 by (simp add: trmEq_def)
    then show ?thesis using False var.prems(1) by auto
  qed
next
  case (num x)
  have "arg_to_bga (num x) = \<^bold>nx" by simp
  then show ?case using val_num by simp
qed
lemma val_argd: "trm_free_vars (qfree_to_bga (atomic f a b g c d)) \<subseteq> X \<Longrightarrow> (\<forall>x. x \<notin> X \<longleftrightarrow> A x = 0) \<Longrightarrow> val A (arg_to_bga d) > 0"
proof (induction d)
  case (var x)
  then show ?case
  proof (cases "x \<in> X")
    case True
    then show ?thesis using val_var var.prems(2) by auto
  next
    case False
    then have "x \<in> trm_free_vars (arg_to_bga (var x))" by (simp add: trm_free_vars_def)
    then have "x \<in> trm_free_vars (qfree_to_bga (atomic f a b g c (var x)))"
      unfolding qfree_to_bga.simps trmApp_def using fv_opr0 by (simp add: trmEq_def)
    then show ?thesis using False var.prems(1) by auto
  qed
next
  case (num x)
  have "arg_to_bga (num x) = \<^bold>nx" by simp
  then show ?case using val_num by simp
qed

lemma qfree_os_refl: "trm_free_vars (qfree_to_bga q) \<subseteq> {0,1} \<Longrightarrow> (\<forall>x. x \<notin> {0,1} \<longleftrightarrow> A x = 0) \<Longrightarrow> (val A (qfree_to_bga q) = Suc \<lbrace>qfree_reflect A q\<rbrace>)"
proof -
  assume trm_free_vars: "trm_free_vars (qfree_to_bga q) \<subseteq> {0,1}" and adom: "\<forall>x. x \<notin> {0,1} \<longleftrightarrow> A x = 0"
  from trm_free_vars show ?thesis
  proof (induction q)
    case (atomic f a b g c d)
    let ?t = "qfree_to_bga (atomic f a b g c d)"
    have teq: "?t = trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b] \<^bold>= trmApp \<lbrace>g\<rbrace> [arg_to_bga c, arg_to_bga d]" by auto

    have a: "val A (arg_to_bga a) > 0" using adom atomic val_arga by presburger
    have b: "val A (arg_to_bga b) > 0" using adom atomic val_argb by presburger
    have fasn: "subm_asn' [\<^bold>v0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b] A = asn_val (val A (arg_to_bga a) - 1) (val A (arg_to_bga b) - 1)"
      unfolding Model.model.subm_asn_def asn_val_def
    proof
      fix i
      show "(case [\<^bold>v⇩0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b] (\<^bold>vi) of None \<Rightarrow> A i | Some x \<Rightarrow> val A x) =
        (if i = 0 then Suc (val A (arg_to_bga a) - 1) else if i = 1 then Suc (val A (arg_to_bga b) - 1) else 0)"
      proof (cases "i \<in> {0,1}")
        case True
        then show ?thesis using a b by fastforce
      next
        case False
        then show ?thesis using adom by auto
      qed
    qed

    have fsub: "trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b] = [\<^bold>v0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b]\<downharpoonright>trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]" by auto
    have "pr2_ga_defined f" sorry (* needs to be an assumption in the locale *)
    then have "pr2_ga_expressible f" using pr2_to_ga by auto
    then have "val (asn_val (val A (arg_to_bga a) - 1) (val A (arg_to_bga b) - 1)) (trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]) = Suc (pr2fi f (val A (arg_to_bga a) - 1) (val A (arg_to_bga b) - 1))"
      using \<open>pr2_ga_defined f\<close> ga.def_expr_trm_app val_eq_nzI by blast
    then have "val A ([\<^bold>v0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b]\<downharpoonright>trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]) = Suc (pr2fi f (val A (arg_to_bga a) - 1) (val A (arg_to_bga b) - 1))"
      by (metis fasn ga.subm_val_eq)
    then have va: "val A (trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b]) = Suc (pr2fi f (val A (arg_to_bga a) - 1) (val A (arg_to_bga b) - 1))"
      using fsub by argo

    have c: "val A (arg_to_bga c) > 0" using adom atomic val_argc by presburger
    have d: "val A (arg_to_bga d) > 0" using adom atomic val_argd by presburger
    have gasn: "subm_asn' [\<^bold>v0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d] A = asn_val (val A (arg_to_bga c) - 1) (val A (arg_to_bga d) - 1)"
      unfolding Model.model.subm_asn_def asn_val_def
    proof
      fix i
      show "(case [\<^bold>v⇩0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d] (\<^bold>vi) of None \<Rightarrow> A i | Some x \<Rightarrow> val A x) =
        (if i = 0 then Suc (val A (arg_to_bga c) - 1) else if i = 1 then Suc (val A (arg_to_bga d) - 1) else 0)"
      proof (cases "i \<in> {0,1}")
        case True
        then show ?thesis using c d by fastforce
      next
        case False
        then show ?thesis using adom by auto
      qed
    qed

    have gsub: "trmApp \<lbrace>g\<rbrace> [arg_to_bga c, arg_to_bga d] = [\<^bold>v0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d]\<downharpoonright>trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]" by auto
    have "pr2_ga_defined g" sorry (* needs to be an assumption in the locale *)
    then have "pr2_ga_expressible g" using pr2_to_ga by auto
    then have "val (asn_val (val A (arg_to_bga c) - 1) (val A (arg_to_bga d) - 1)) (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]) = Suc (pr2fi g (val A (arg_to_bga c) - 1) (val A (arg_to_bga d) - 1))"
      using \<open>pr2_ga_defined g\<close> ga.def_expr_trm_app ga.val_eq_nzI by blast
    then have "val A ([\<^bold>v0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d]\<downharpoonright>trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]) = Suc (pr2fi g (val A (arg_to_bga c) - 1) (val A (arg_to_bga d) - 1))"
      by (metis gasn ga.subm_val_eq)
    then have vb: "val A (trmApp \<lbrace>g\<rbrace> [arg_to_bga c, arg_to_bga d]) = Suc (pr2fi g (val A (arg_to_bga c) - 1) (val A (arg_to_bga d) - 1))"
      using gsub by argo

    have "qfree_reflect A (atomic f a b g c d) = (((pr2fi f) (arg_reflect A a - 1) (arg_reflect A b - 1) = (pr2fi g) (arg_reflect A c - 1) (arg_reflect A d - 1)))"
      by auto
    then show ?case using va vb val_eq arg_reflect_val teq by presburger
  next
    case (conj q1 q2)
    let ?t = "qfree_to_bga (conj q1 q2)"
    let ?t1 = "qfree_to_bga q1"
    let ?t2 = "qfree_to_bga q2"
    have teq: "?t = ?t1 \<^bold>\<and> ?t2" by simp

    have "trm_free_vars (\<^bold>\<not>?t1) \<subseteq> {0,1}" using teq trm_defs fv_opr0 conj by (simp add: trmAnd_def)
    then have "trm_free_vars ?t1 \<subseteq> {0,1}" unfolding trmNeg_def using fv_opr0 by simp
    then have v1: "val A ?t1 = Suc \<lbrace>qfree_reflect A q1\<rbrace>" using conj.IH(1) by blast
    have "trm_free_vars (\<^bold>\<not>?t2) \<subseteq> {0,1}" using teq trm_defs fv_opr0 conj by (simp add: trmAnd_def)
    then have "trm_free_vars ?t2 \<subseteq> {0,1}" unfolding trmNeg_def using fv_opr0 by simp
    then have v2: "val A ?t2 = Suc \<lbrace>qfree_reflect A q2\<rbrace>" using conj.IH(2) by blast

    show ?case
    proof (cases "qfree_reflect A (conj q1 q2)")
      case True
      then have "qfree_reflect A (q1) \<and> qfree_reflect A (q2)" by force
      then show ?thesis using v1 v2 by (simp add: trmAnd_def val_neg val_or_false)
    next
      case False
      then have "\<not>qfree_reflect A (q1) \<or> \<not>qfree_reflect A (q2)" by force
      then have "vfalse (val A ?t1) \<or> vfalse (val A ?t2)" using v1 v2 by (metis encode_bool_false ga.os.intros(2) ga.tfalse_os ga.val_0)
      then have "vtrue (val A (\<^bold>\<not>?t1)) \<or> vtrue (val A (\<^bold>\<not>?t2))" using tfalse_os tsat_neg_os by auto
      then show ?thesis
      proof (elim disjE)
        assume "vtrue (val A (\<^bold>\<not>?t1))"
        then show ?thesis using False os.intros(7,8) trmAnd_def tsat_os val_eq_nzI by fastforce
      next
        assume "vtrue (val A (\<^bold>\<not>?t2))"
        then show ?thesis using False os.intros(7,9) trmAnd_def tsat_os val_eq_nzI by fastforce
      qed
    qed
  next
    case (disj q1 q2)
    let ?t = "qfree_to_bga (disj q1 q2)"
    let ?t1 = "qfree_to_bga q1"
    let ?t2 = "qfree_to_bga q2"
    have teq: "?t = ?t1 \<^bold>\<or> ?t2" by simp

    have "trm_free_vars ?t1 \<subseteq> {0,1}" using fv_opr0 disj trmOr_def by simp
    then have v1: "val A ?t1 = Suc \<lbrace>qfree_reflect A q1\<rbrace>" using disj.IH(1) by blast
    have "trm_free_vars ?t2 \<subseteq> {0,1}" using fv_opr0 disj trmOr_def by simp
    then have v2: "val A ?t2 = Suc \<lbrace>qfree_reflect A q2\<rbrace>" using disj.IH(2) by blast

    show ?case
    proof (cases "qfree_reflect A (disj q1 q2)")
      case True
      then have "qfree_reflect A (q1) \<or> qfree_reflect A (q2)" by force
      then show ?thesis by (metis (full_types) True v1 v2 ga_to_bga.qfree_to_bga.simps(3) os.intros(8,9) val_eq_nzE val_eq_nzI)
    next
      case False
      then have "\<not>qfree_reflect A (q1) \<and> \<not>qfree_reflect A (q2)" by force
      then show ?thesis by (simp add: v1 v2 ga.val_or_false)
    qed
  next
    case (neg q)
    let ?t = "qfree_to_bga (neg q)"
    let ?t' = "qfree_to_bga q"
    have teq: "?t = \<^bold>\<not>?t'" by simp
    have "trm_free_vars ?t' \<subseteq> {0,1}" using fv_opr0 trmNeg_def neg by force
    then show ?case by (simp add: ga.val_neg neg.IH)
  qed
qed

lemma ff_os_refl_pos: "ff_to_bga f t \<Longrightarrow> (\<forall>x. x \<notin> trm_free_vars t \<longleftrightarrow> A x = 0) \<Longrightarrow> ff_reflect A f \<Longrightarrow> vtrue (val A t)"
proof (induction f arbitrary: t)
  case (qf x)
  then show ?case sorry
next
  case (exists x1a f)
  then show ?case sorry
next
  case (forall x1a f)
  then show ?case sorry
qed

(* lemma ff_os_refl: "ff_to_bga f t \<Longrightarrow> trm_closed t \<Longrightarrow> (\<forall>x. (x \<notin> {0, 1}) = (A x = 0)) \<Longrightarrow> (val A t = Suc \<lbrace>ff_reflect A f\<rbrace>)"
 * proof (induction f arbitrary: t)
 *   case (qf x)
 *   then have trm_free_vars: "trm_free_vars t \<subseteq> {0,1}" using trm_closed_fv by simp
 *   then show ?case by (smt (verit, best) ff.distinct(2,4) ff_to_bga.simps ga_to_bga.ff_reflect.simps(1) qf.prems(1,3) qfree_os_refl)
 * next
 *   case (exists z f)
 *   (\* obtain t' where "ff_to_bga f t'" using ff_to_bga_exists by blast
 *    * have "n2pr (\<lambda>x y. \<lbrace>step_ex t' z y\<rbrace>)" using n2pr_step_ex by auto
 *    * then have "n2pr (\<lambda>x y. if \<lbrace>step_ex t' z y\<rbrace> = \<lbrace>None\<rbrace> then 0 else \<lbrace>step_ex t' z y\<rbrace>)"
 *    *   using n2pr_if n2pr_eqI by auto
 *    * then obtain i :: pridx where "pr2fi i = (\<lambda>x y. if \<lbrace>step_ex t' z y\<rbrace> = \<lbrace>None\<rbrace> then 0 else \<lbrace>step_ex t' z y\<rbrace>)
 *    *                     \<and> t = (def_trmGR2 (mu_pridx i)) \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> \<^bold>P (def_trmGR2 (mu_pridx i))] \<downharpoonright> def_trmPR2 i"
 *    *   using n2pr_pr2fi sorry
 *    * let ?tstep = "def_trmGR2 (mu_pridx i)"
 *    * have "t = ?tstep \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> \<^bold>P ?tstep] \<downharpoonright> def_trmPR2 i" sorry
 *    * (\\* let ?t' = "?t \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> \<^bold>P ?t] \<downharpoonright> def_trmPR2 i" *\\) *\)
 *
 *   then show ?case
 *   proof (elim ff_to_bga_exE)
 *     fix t' i tstep
 *     assume ih: "\<And>t. ff_to_bga f t \<Longrightarrow> trm_closed t \<Longrightarrow> val A t = Suc \<lbrace>ff_reflect A f\<rbrace>"
 *       and "trm_closed t" and "ff_to_bga f t'" and "pr2fi i = try_ex t' z" and "tstep = def_trmGR2 (mu_pridx i)"
 *       and "t = tstep \<^bold>= \<^bold>0\<^bold>? trm_nat_cons.trm_num \<^bold>0 trmSuc 42 \<^bold>: [\<^bold>v1 \<mapsto> tstep] \<downharpoonright> def_trmPR2 i"
 *     then have "trm_closed tstep" using trmEq_def trmIf_def trm_closed_opr0 by force
 *     then have "trm_free_vars t' \<subseteq> {0,1}" sorry
 *     then have "val A t' = Suc \<lbrace>ff_reflect A f\<rbrace>" sorry
 *       (\* by (simp add: \<open>ff_to_bga f t'\<close> exists.IH) *\)
 *     then show ?thesis sorry
 *   qed
 * next
 *   case (forall x f)
 *   then show ?case sorry
 * qed *)

subsection "Consistency"
(* TODO *)

subsection "Completeness"


(* lemma "os asn_empty s (qfree_to_bga (atomic f a b g c d)) r \<Longrightarrow> Suc (val asn_empty (arg_to_bga a) - 1) = val asn_empty (arg_to_bga a)" *)

(* lemma derives_SeqE: "P \<P>\<lbrakk>{||} \<turnstile> a \<^bold>= \<^bold>n(Suc r)\<rbrakk> \<Longrightarrow> \<exists>a'. P \<C>\<lbrakk>{||} \<turnstile> a \<^bold>= \<^bold>nr\<rbrakk>"
 * proof -
 *   assume "P \<P>\<lbrakk>{||} \<turnstile> a \<^bold>= \<^bold>n(Suc r)\<rbrakk>"
 *   then obtain P' where "P' \<D>\<lbrakk>{||} \<turnstile> a \<^bold>= \<^bold>n(Suc r)\<rbrakk> \<and> P = ({||}, a \<^bold>= \<^bold>n(Suc r))#P'" by (meson prf_derives.provesE)
 *   then show ?thesis sorry
 * qed *)

(* lemma nwf_eq_nat: "\<not>wf (t1 \<^bold>= t2) gaNat"
 *   by (rule ccontr, cases rule: wf.cases, auto simp: trmEq_def trm0_def trmSuc_def trmPred_def trmIf_def trmApp_def)
 * lemma nwf_or_nat: "\<not>wf (t1 \<^bold>\<or> t2) gaNat"
 *   by (rule ccontr, cases rule: wf.cases, auto simp: trm0_def trmSuc_def trmPred_def trmIf_def trmApp_def trmOr_def)
 * lemma nwf_not_nat: "\<not>wf (\<^bold>\<not>t) gaNat"
 *   by (rule ccontr, cases rule: wf.cases, auto simp: trm0_def trmSuc_def trmPred_def trmIf_def trmApp_def trmNeg_def) *)

(* lemma "wf t gaNat \<Longrightarrow> (\<And>s r. os asn_empty s t r \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t \<^bold>= \<^bold>nr\<rbrakk>)"
 * proof -
 *   assume wf: "wf t gaNat"
 *   from wf have "(\<And>t1 t2. t \<noteq> (t1 \<^bold>= t2) \<and> t \<noteq> (t1 \<^bold>\<or> t2) \<and> t \<noteq> (\<^bold>\<not>t1)) \<Longrightarrow> (\<And>s r. os asn_empty s t r \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t \<^bold>= \<^bold>nr\<rbrakk>)"
 *   proof (induct rule: wf.induct)
 *     case (wf_varI i)
 *     then show ?case
 *       by (metis asn_empty_def ga.os_varE nat.discI)
 *   next
 *     case wf_0I
 *     then show ?case
 *       by (metis Arithmetic.trm_nat_cons.trm_num_0 num_nat os_0E prf_derives.entails_provesE)
 *   next
 *     case (wf_sucI a)
 *     then obtain s' r' where "os asn_empty s' a r' \<and> r = Suc r'" by (elim os_sucE, auto)
 *     then obtain P where "P \<P>\<lbrakk>{||} \<turnstile> a \<^bold>= \<^bold>nr'\<rbrakk>" using nwf_eq_nat nwf_or_nat nwf_not_nat wf_sucI.hyps(1,2) by blast
 *       (\* using wf_sucI.hyps(1,2) by blast *\)
 *     then have "valid (({||}, \<^bold>S a \<^bold>= \<^bold>S (\<^bold>nr')) # P)"
 *       by (metis ga.derives.pr_suc_eqI prf_derives.proves_contains prf_derives.proves_validE prf_derives.valid.simps(2))
 *     then show ?case
 *       by (metis Arithmetic.trm_nat_cons.trm_num_suc \<open>os asn_empty s' a r' \<and> r = Suc r'\<close> prf_derives.proves.intros)
 *   next
 *     case (wf_predI a)
 *     then show ?case
 *     proof (cases "r = 0")
 *       case True
 *       then show ?thesis sorry
 *     next
 *       case False
 *       then obtain s' r' where "os asn_empty s' a r' \<and> Suc r = r'" by (meson os_predE wf_predI.prems)
 *       then obtain P where "P \<P>\<lbrakk>{||} \<turnstile> a \<^bold>= \<^bold>nr'\<rbrakk>" using nwf_eq_nat nwf_or_nat nwf_not_nat wf_predI.hyps(1,2) by blast
 *         (\* using wf_predI.hyps(1,2) by blast *\)
 *       then obtain a' where "P \<C>\<lbrakk>{||} \<turnstile> a' \<^bold>= \<^bold>nr\<rbrakk>" using derives_SeqE \<open>os asn_empty s' a r' \<and> Suc r = r'\<close> by auto
 *       then show ?thesis sorry (\* somehow we show that a = S a and a N and then we use P (S a) = a *\)
 *     qed
 *   next
 *     case (wf_eqI a b)
 *     then show ?case by blast
 *   next
 *     case (wf_notI a)
 *     then show ?case by blast
 *   next
 *     case (wf_orI a b)
 *     then show ?case by blast
 *   next
 *     case (wf_ifI c a t b)
 *     then have "os asn_empty s (c \<^bold>? a \<^bold>: b) r" by simp
 *     then show ?case sorry (\* now we need the corresponding lemma for booleans which will need this lemms *\)
 *       (\* proof (elim os_ifE)
 *       *   fix sp
 *       *   assume "s = Suc sp" and "os asn_empty sp c \<lbrace>True\<rbrace>" and "os asn_empty sp a r" *\)
 *   next
 *     case (wf_appI d T t)
 *     then show ?case sorry
 *   qed
 *   then show "\<And>s r. os asn_empty s t r \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t \<^bold>= \<^bold>nr\<rbrakk>"
 *     using ga_to_bga.nwf_eq_nat ga_to_bga.nwf_not_nat local.wf nwf_or_nat by blast
 * qed *)

(* TODO: is there a way to eliminate the well-formedness condition? can we prove
 * some weaker version of well-formedness for def_gaPR2 where the condition for
 * trmApp is just that it is well-formed after substitution? *)
(* TODO: prove some lemmas about universal closure so that the closed condition
 * is not too limiting *)
lemma ff_provable: "ff_to_bga f t \<Longrightarrow> wf t gaBool \<Longrightarrow> vtrue (val asn_empty t) \<Longrightarrow> \<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>"
proof (induction f arbitrary: t)
  case (qf q)
  have "ff_to_bga (qf q) t \<Longrightarrow> wf t gaBool \<Longrightarrow> (vtrue (val asn_empty t) \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>)) \<and> (vfalse (val asn_empty t) \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>t\<rbrakk>))"
  proof (induction q arbitrary: t)
    case (atomic f a b g c d)
    then have "t = qfree_to_bga (atomic f a b g c d)" by (smt (verit, best) ff.simps(1,4,6) ff_to_bga.simps)
    then have teq: "t = trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b] \<^bold>= trmApp \<lbrace>g\<rbrace> [arg_to_bga c, arg_to_bga d]" by auto
    show ?case
    proof (intro impI conjI)
      assume "vtrue (val asn_empty t)"
      then obtain s where "os asn_empty s t \<lbrace>True\<rbrace>" using ga.tsat_os by blast
      then obtain sp n where red: "os asn_empty sp (trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b]) n \<and>
        os asn_empty sp (trmApp \<lbrace>g\<rbrace> [arg_to_bga c, arg_to_bga d]) n"
        using teq os_eqE by (smt (verit, best) encode_eqE)
      have wff: "wf (trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b]) gaNat" using atomic.prems(2) teq wf_eqE1 by blast
      then have "\<exists>s r. os asn_empty s (trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b]) r \<longrightarrow> (\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> (trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b]) \<^bold>= \<^bold>n(n)\<rbrakk>)"
        using os_step0 by blast
      (* have "\<exists>s r. os asn_empty s (trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b]) r" using red by blast *)
      then obtain P1 where "P1 \<P>\<lbrakk>{||} \<turnstile> (trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b]) \<^bold>= \<^bold>n(n)\<rbrakk>"
        sorry

      have a: "Suc (val asn_empty (arg_to_bga a) - 1) = val asn_empty (arg_to_bga a)"
        by (metis (no_types, lifting) ext One_nat_def add.commute diff_Suc_Suc diff_zero le_add2 le_imp_less_Suc list.size(3,4) nth_Cons_0 os_appE plus_1_eq_Suc red val_eq_nzI)
      have b: "Suc (val asn_empty (arg_to_bga b) - 1) = val asn_empty (arg_to_bga b)"
        by (metis (no_types, lifting) ext One_nat_def add.commute diff_Suc_Suc diff_zero lessI list.size(3,4) nth_Cons_0 nth_Cons_Suc os_appE plus_1_eq_Suc red val_eq_nzI)
      have "subm_asn' [\<^bold>v0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b] asn_empty = asn_val (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1)"
        unfolding Model.model.subm_asn_def asn_val_def
        using a b asn_empty_def by fastforce

      have "trmApp \<lbrace>f\<rbrace> [arg_to_bga a, arg_to_bga b] = [\<^bold>v0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b]\<downharpoonright>trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]"
        by auto
      then have "os (subm_asn' [\<^bold>v0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b] asn_empty) sp (trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]) n"
        using red subm_trm_asn by force
      then have "os (asn_val (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1)) sp (trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]) n"
        using \<open>subm_asn' [\<^bold>v⇩0 \<mapsto> arg_to_bga a, \<^bold>v1 \<mapsto> arg_to_bga b] asn_empty = asn_val (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1)\<close> by argo
      have "pr2_ga_defined f" sorry (* needs to be an assumption in the locale *)
      then have "pr2_ga_expressible f" using pr2_to_ga by auto
      then obtain sp' where "os (asn_val (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1)) (Suc sp') (trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]) (pr2fi f (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1))"
        using \<open>pr2_ga_defined f\<close> ga.def_expr_trm_app by blast
      then have na: "n = pr2fi f (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1)"
        using os_single_valued by (metis \<open>os (asn_val (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1)) sp (trmApp \<lbrace>f\<rbrace> [\<^bold>v⇩0, \<^bold>v1]) n\<close> nat.inject val_eq_nzI)

      have c: "Suc (val asn_empty (arg_to_bga c) - 1) = val asn_empty (arg_to_bga c)"
        by (metis (no_types, lifting) ext One_nat_def add.commute diff_Suc_Suc diff_zero le_add2 le_imp_less_Suc list.size(3,4) nth_Cons_0 os_appE plus_1_eq_Suc red val_eq_nzI)
      have d: "Suc (val asn_empty (arg_to_bga d) - 1) = val asn_empty (arg_to_bga d)"
        by (metis (no_types, lifting) ext One_nat_def add.commute diff_Suc_Suc diff_zero lessI list.size(3,4) nth_Cons_0 nth_Cons_Suc os_appE plus_1_eq_Suc red val_eq_nzI)
      have "subm_asn' [\<^bold>v0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d] asn_empty = asn_val (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1)"
        unfolding Model.model.subm_asn_def asn_val_def
        using c d asn_empty_def by fastforce

      have "trmApp \<lbrace>g\<rbrace> [arg_to_bga c, arg_to_bga d] = [\<^bold>v0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d]\<downharpoonright>trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]"
        by auto
      then have "os (subm_asn' [\<^bold>v0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d] asn_empty) sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]) n"
        using red subm_trm_asn by force
      then have "os (asn_val (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1)) sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]) n"
        using \<open>subm_asn' [\<^bold>v⇩0 \<mapsto> arg_to_bga c, \<^bold>v1 \<mapsto> arg_to_bga d] asn_empty = asn_val (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1)\<close> by argo
      have "pr2_ga_defined g" sorry (* needs to be an assumption in the locale *)
      then have "pr2_ga_expressible g" using pr2_to_ga by auto
      then obtain sp' where "os (asn_val (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1)) (Suc sp') (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]) (pr2fi g (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1))"
        using \<open>pr2_ga_defined g\<close> ga.def_expr_trm_app by blast
      then have nb: "n = pr2fi g (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1)"
        using os_single_valued by (metis \<open>os (asn_val (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1)) sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v⇩0, \<^bold>v1]) n\<close> old.nat.inject val_eq_nzI)

      have "pr2fi f (val asn_empty (arg_to_bga a) - 1) (val asn_empty (arg_to_bga b) - 1) = pr2fi g (val asn_empty (arg_to_bga c) - 1) (val asn_empty (arg_to_bga d) - 1)"
        using na nb red by force
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>" sorry
    next
      assume "vfalse (val asn_empty t)"
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>t\<rbrakk>" sorry
    qed
  next
    case (conj q1 q2)
    let ?t1 = "qfree_to_bga q1"
    let ?t2 = "qfree_to_bga q2"
    from conj have "t = qfree_to_bga (conj q1 q2)" by (smt (verit, ccfv_SIG) ff.simps(1,4,6) ff_to_bga.simps)
    then have teq: "t = ?t1 \<^bold>\<and> ?t2" by simp
    show ?case
    proof (intro conjI impI)
      assume "vtrue (val asn_empty t)"
      then have vt: "vtrue (val asn_empty ?t1) \<and> vtrue (val asn_empty ?t2)" using teq val_and_trueE by blast
      from conj vt obtain P1 where P1: "P1 \<P>\<lbrakk>{||} \<turnstile> ?t1\<rbrakk>" using ff_to_bga.qf by blast
      from conj vt obtain P2 where P2: "P2 \<P>\<lbrakk>{||} \<turnstile> ?t2\<rbrakk>" using ff_to_bga.qf by blast
      have "valid (P1 @ P2)" using valid_appendI P1 P2 prf_derives.proves_valid by blast
      then have "valid (({||}, \<^bold>\<not>\<^bold>\<not>?t1) # P1 @ P2)"
        using P1 ga.derives.pr_dnegI prf_derives.proves_contains prf_derives.valid.simps(2) by auto
      then have "valid (({||}, \<^bold>\<not>\<^bold>\<not>?t2) # ({||}, \<^bold>\<not>\<^bold>\<not>?t1) # P1 @ P2)"
        using P2 ga.derives.pr_dnegI prf_derives.proves_contains prf_derives.valid.simps(2) by auto
      then have "valid (({||}, ?t1 \<^bold>\<and> ?t2) # ({||}, \<^bold>\<not>\<^bold>\<not>?t2) # ({||}, \<^bold>\<not>\<^bold>\<not>?t1) # P1 @ P2)"
        by (simp add: ga.derives.pr_disjI3 prf_derives.valid.simps(2) trmAnd_def)
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>" using teq prf_derives.proves.intros by blast
    next
      assume "vfalse (val asn_empty t)"
      then have "vtrue (val asn_empty (\<^bold>\<not>?t1 \<^bold>\<or> \<^bold>\<not>?t2))"
        by (metis teq tfalse_os trmAnd_def tsat_neg_os val_and_trueE val_eq_nzI val_or_false)
      then have "vtrue (val asn_empty (\<^bold>\<not>?t1)) \<or> vtrue (val asn_empty (\<^bold>\<not>?t2))" by (meson ga.os_or_trueE ga.tsat_os)
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>t\<rbrakk>"
      proof (elim disjE)
        assume "vtrue (val asn_empty (\<^bold>\<not>?t1))"
        then obtain P where "P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>?t1\<rbrakk>" by (meson conj.IH(1) ga_to_bga.qf tfalse_os tsat_neg_os)
        then have "valid (({||}, \<^bold>\<not>?t1 \<^bold>\<or> \<^bold>\<not>?t2) # P)"
          by (metis ga.derives.pr_disjI1 prf_derives.proves_containsE prf_derives.proves_valid prf_derives.valid.simps(2))
        then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>t\<rbrakk>"
          by (metis \<open>t = qfree_to_bga (qfree.conj q1 q2)\<close> ga.derives.pr_dnegI ga_to_bga.qfree_to_bga.simps(2) list.set_intros(1) prf_derives.entails_derivesI prf_derives.entails_provesE trmAnd_def)
      next
        assume "vtrue (val asn_empty (\<^bold>\<not>?t2))"
        then obtain P where "P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>?t2\<rbrakk>" by (meson conj.IH(2) ga_to_bga.qf tfalse_os tsat_neg_os)
        then have "valid (({||}, \<^bold>\<not>?t1 \<^bold>\<or> \<^bold>\<not>?t2) # P)"
          by (metis ga.derives.pr_disjI2 prf_derives.proves_containsE prf_derives.proves_valid prf_derives.valid.simps(2))
        then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>t\<rbrakk>"
          by (metis \<open>t = qfree_to_bga (qfree.conj q1 q2)\<close> ga.derives.pr_dnegI ga_to_bga.qfree_to_bga.simps(2) list.set_intros(1) prf_derives.entails_derivesI prf_derives.entails_provesE trmAnd_def)
      qed
    qed
  next
    case (disj q1 q2)
    let ?t1 = "qfree_to_bga q1"
    let ?t2 = "qfree_to_bga q2"
    from disj have "t = qfree_to_bga (disj q1 q2)" by (smt (verit, ccfv_SIG) ff.simps(1,4,6) ff_to_bga.simps)
    then have teq: "t = ?t1 \<^bold>\<or> ?t2" by simp
    show ?case
    proof (intro conjI impI)
      assume "vtrue (val asn_empty t)"
      then have "vtrue (val asn_empty ?t1) \<or> vtrue (val asn_empty ?t2)" by (metis ga.tsat_os os_or_trueE teq)
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>"
      proof (elim disjE)
        assume "vtrue (val asn_empty ?t1)"
        then obtain P where "P \<P>\<lbrakk>{||} \<turnstile> ?t1\<rbrakk>" using disj.IH(1) ff_to_bga.qf by blast
        then have "valid (({||}, ?t1 \<^bold>\<or> ?t2) # P)"
          by (simp add: ga.derives.pr_disjI1 prf_derives.proves_contains prf_derives.proves_valid prf_derives.valid.simps(2))
        then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>" using \<open>t = ?t1 \<^bold>\<or> ?t2\<close> prf_derives.proves.intros by blast
      next
        assume "vtrue (val asn_empty ?t2)"
        (* then obtain P where "P \<P>\<lbrakk>{||} \<turnstile> ?t2\<rbrakk>" using disj.IH(2) ff_to_bga.qf by blast *)
        then have "valid (({||}, ?t1 \<^bold>\<or> ?t2) # P)"
          by (simp add: ga.derives.pr_disjI2 prf_derives.proves_contains prf_derives.proves_valid prf_derives.valid.simps(2))
        then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>"  using \<open>t = ?t1 \<^bold>\<or> ?t2\<close> prf_derives.proves.intros by blast
      qed
    next
      assume "vfalse (val asn_empty t)"
      then have vt: "vtrue (val asn_empty (\<^bold>\<not>?t1)) \<and> vtrue (val asn_empty (\<^bold>\<not>?t2))" by (metis os_or_falseE teq tfalse_os tsat_neg_os)
      from disj vt obtain P1 where P1: "P1 \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>?t1\<rbrakk>" using ff_to_bga.qf by (meson tfalse_os tsat_neg_os)
      from disj vt obtain P2 where P2: "P2 \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>?t2\<rbrakk>" using ff_to_bga.qf by (meson tfalse_os tsat_neg_os)
      have "valid (P1 @ P2)" using valid_appendI P1 P2 prf_derives.proves_valid by blast
      then have "valid (({||}, \<^bold>\<not>(?t1 \<^bold>\<or> ?t2)) # P1 @ P2)"
        using P1 P2 ga.derives.pr_disjI3 prf_derives.proves_contains prf_derives.valid.simps(2) by auto
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>t\<rbrakk>" using teq prf_derives.proves.intros by blast
    qed
  next
    case (neg q)
    let ?t' = "qfree_to_bga q"
    from neg have "t = qfree_to_bga (neg q)"
      by (smt (verit, best) ff.distinct(2,4) ff_to_bga.simps ga_to_bga.ff.inject(1))
    then have teq: "t = \<^bold>\<not>?t'" by simp
    show ?case
    proof (intro conjI impI)
      assume "vtrue (val asn_empty t)"
      then have "vfalse (val asn_empty ?t')" by (simp add: teq tfalse_os tsat_neg_os)
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> t\<rbrakk>" using teq ga_to_bga.qf neg.IH by blast
    next
      assume "vfalse (val asn_empty t)"
      then have "vtrue (val asn_empty ?t')" by (metis os_negE teq tfalse_os tsat_os)
      then obtain P where "P \<P>\<lbrakk>{||} \<turnstile> ?t'\<rbrakk>" using ga_to_bga.qf neg.IH by blast
      then show "\<exists>P. P \<P>\<lbrakk>{||} \<turnstile> \<^bold>\<not>t\<rbrakk>"
        by (metis ga.derives.pr_dnegI prf_derives.provesI prf_derives.proves_containsE prf_derives.proves_valid teq)
    qed
  qed
  then show ?case using qf.prems(1,2) by fastforce
next
  case (exists x1a x2)
  then show ?case sorry
next
  case (forall x1a x2)
  then show ?case sorry
qed

lemma exists_bga_ex: "trm_refl t P \<Longrightarrow> \<exists>t'. vtrue (val A v') \<longleftrightarrow> (\<exists>n. P n)"
  oops

(* Every formula in our language has an equivalent GA term that always terminates and
 * is true iff the formula is true *)
lemma ff_expressible_bga: "\<exists>t. \<forall>A. vbool' (val A t) \<and> (vtrue (val A t) \<longleftrightarrow> ff_reflect A f)"
proof (induction f)
  case (qf q)
  then show ?case
  proof (induction q)
    case (atomic f a b g c d)
    let ?gf = "def_trmPR2 f"
    let ?gg = "def_trmPR2 g"
    let ?t = "[\<^bold>v\<^sub>0 \<mapsto> arg_to_bga a, \<^bold>v\<^sub>1 \<mapsto> arg_to_bga b]\<downharpoonright>?gf \<^bold>= [\<^bold>v\<^sub>0 \<mapsto> arg_to_bga c, \<^bold>v\<^sub>1 \<mapsto> arg_to_bga d]\<downharpoonright>?gg"
    have "\<forall>A. vtrue (val A ?t) \<longleftrightarrow> ff_reflect A (qf (atomic f a b g c d))"
    proof (intro allI iffI)
      fix A
      assume "vtrue (val A ?t)"
      then obtain s r where "os A s ([\<^bold>v\<^sub>0 \<mapsto> arg_to_bga a, \<^bold>v\<^sub>1 \<mapsto> arg_to_bga b]\<downharpoonright>?gf) r
                              \<and> os A s ([\<^bold>v\<^sub>0 \<mapsto> arg_to_bga c, \<^bold>v\<^sub>1 \<mapsto> arg_to_bga d]\<downharpoonright>?gg) r"
        by (smt (verit, best) encode_bool_false encode_bool_true os_eqE tsat_os zero_neq_one)
      then show "ff_reflect A (qf (atomic f a b g c d))" sorry
    next
      fix A
      assume "ff_reflect A (qf (atomic f a b g c d))"
      then show "vtrue (val A ?t)" sorry
    qed
    then show ?case sorry
  next
    case (conj q1 q2)
    from conj obtain t1 where t1: "\<forall>A. vbool' (val A t1) \<and> (vtrue (val A t1) \<longleftrightarrow> ff_reflect A (qf q1))" by blast
    from conj obtain t2 where t2: "\<forall>A. vbool' (val A t2) \<and> (vtrue (val A t2) \<longleftrightarrow> ff_reflect A (qf q2))" by blast
    have vbool: "\<forall>A. vbool' (val A (t1 \<^bold>\<and> t2))"
    proof
      fix A
      have "vbool' (val A t1)" using t1 by auto
      then have nt1: "vbool' (val A (\<^bold>\<not>t1))" using ga.tbool_os os.intros(7) by blast
      have "vbool' (val A t2)" using t2 by auto
      then have nt2: "vbool' (val A (\<^bold>\<not>t2))" using ga.tbool_os os.intros(7) by blast
      have "vbool' (val A (\<^bold>\<not>t1 \<^bold>\<or> \<^bold>\<not>t2))"
        using nt1 nt2 by (metis (full_types) ga.os.intros(8,9) ga.val_eq_nzI ga.val_or_false tbool_os)
      then show "vbool' (val A (t1 \<^bold>\<and> t2))" by (metis ga.os.intros(7) ga.tbool_os trm_and_def.trmAnd_def)
    qed
    have "\<forall>A. vtrue (val A (t1 \<^bold>\<and> t2)) \<longleftrightarrow> ff_reflect A (qf (conj q1 q2))"
    proof (intro allI iffI)
      fix A
      assume "vtrue (val A (t1 \<^bold>\<and> t2))"
      then have "vfalse (val A (\<^bold>\<not>t1 \<^bold>\<or> \<^bold>\<not>t2))" by (simp add: tfalse_os trmAnd_def tsat_neg_os)
      then obtain s where "os A s (\<^bold>\<not>t1 \<^bold>\<or> \<^bold>\<not>t2) \<lbrace>False\<rbrace>" using tfalse_os by blast
      then show "ff_reflect A (qf (conj q1 q2))"
      proof (elim os_or_falseE)
        fix sp
        assume nt1: "os A sp (\<^bold>\<not>t1) \<lbrace>False\<rbrace>" and nt2: "os A sp (\<^bold>\<not>t2) \<lbrace>False\<rbrace>"
        from nt1 have tt1: "os A sp t1 \<lbrace>True\<rbrace>" by (metis (full_types) ga.os_mono_Suc os_negE)
        from nt2 have tt2: "os A sp t2 \<lbrace>True\<rbrace>" by (metis (full_types) ga.os_mono_Suc os_negE)
        from t1 t2 tt1 tt2 show "ff_reflect A (qf (conj q1 q2))" using ff_reflect.simps(1) ga.tsat_os qfree_reflect.simps(2) by blast
      qed
    next
      fix A
      assume "ff_reflect A (qf (conj q1 q2))"
      then have "ff_reflect A (qf q1) \<and> ff_reflect A (qf q2)" by simp
      then show "vtrue (val A (t1 \<^bold>\<and> t2))"
        by (smt (verit, del_insts) t1 t2 trmAnd_def tsat_osE val_eq_nzI val_neg val_or_false)
    qed
    then show ?case using vbool by blast
  next
    case (disj q1 q2)
    from disj obtain t1 where t1: "\<forall>A. vbool' (val A t1) \<and> (vtrue (val A t1) \<longleftrightarrow> ff_reflect A (qf q1))" by blast
    from disj obtain t2 where t2: "\<forall>A. vbool' (val A t2) \<and> (vtrue (val A t2) \<longleftrightarrow> ff_reflect A (qf q2))" by blast
    have vbool: "\<forall>A. vbool' (val A (t1 \<^bold>\<or> t2))"
      by (metis (full_types) ga.os.intros(8,9) ga.tbool_os t1 t2 val_eq_nzI val_or_false)
    have "\<forall>A. vtrue (val A (t1 \<^bold>\<or> t2)) \<longleftrightarrow> ff_reflect A (qf (disj q1 q2))"
    proof (intro allI iffI)
      fix A
      assume "vtrue (val A (t1 \<^bold>\<or> t2))"
      then obtain s where "os A s (t1 \<^bold>\<or> t2) \<lbrace>True\<rbrace>" using ga.tsat_os by blast
      then show "ff_reflect A (qf (disj q1 q2))"
      proof (elim os_or_trueE)
        fix sp
        show "os A sp t1 \<lbrace>True\<rbrace> \<Longrightarrow> ff_reflect A (qf (disj q1 q2))" using ga.tsat_os t1 by auto
        show "os A sp t2 \<lbrace>True\<rbrace> \<Longrightarrow> ff_reflect A (qf (disj q1 q2))" using ga.tsat_os t2 by auto
      qed
    next
      fix A
      assume "ff_reflect A (qf (disj q1 q2))"
      then have "ff_reflect A (qf q1) \<or> ff_reflect A (qf q2)" by simp
      then show "vtrue (val A (t1 \<^bold>\<or> t2))"
      proof (elim disjE)
        show "ff_reflect A (qf q1) \<Longrightarrow> vtrue (val A (t1 \<^bold>\<or> t2))" using ga.tsat_os os.intros(8) t1 by blast
        show "ff_reflect A (qf q2) \<Longrightarrow> vtrue (val A (t1 \<^bold>\<or> t2))" using ga.tsat_os os.intros(9) t2 by blast
      qed
    qed
    then show ?case using vbool by blast
  next
    case (neg q)
    then obtain t where t: "\<forall>A. vbool' (val A t) \<and> (vtrue (val A t) \<longleftrightarrow> ff_reflect A (qf q))" by blast
    then have vbool: "\<forall>A. vbool' (val A (\<^bold>\<not>t))" by (meson ga.tbool_os ga.val_eq_nzI val_eq_nzE val_neg)
    have "\<forall>A. vtrue (val A (\<^bold>\<not>t)) \<longleftrightarrow> ff_reflect A (qf (neg q))"
    proof (intro allI iffI)
      fix A
      assume "vtrue (val A (\<^bold>\<not>t))"
      then have "\<not>vtrue (val A t)"
        by (metis encode_bool_ne0 ga.val_eq_nzI nat.inject tsat_neg_osE tsat_osE)
      then have "\<not>ff_reflect A (qf q)" using t by auto
      then show "ff_reflect A (qf (neg q))" by simp
    next
      fix A
      assume "ff_reflect A (qf (neg q))"
      then have "\<not>ff_reflect A (qf q)" by simp
      then have nt: "\<not>vtrue (val A t)" using t by auto
      then have "vfalse (val A t)" by (metis ga.tbool_os ga.tsat_os t tfalse_os)
      then show "vtrue (val A (\<^bold>\<not>t))" by (simp add: ga.tfalse_os ga.tsat_neg_os)
    qed
    then show ?case using vbool by blast
  qed
next
  case (exists z f)
  then obtain t where "\<forall>A. vbool' (val A t) \<and> (vtrue (val A t) \<longleftrightarrow> ff_reflect A f)" by blast
  have "n2pr (\<lambda>x y. \<lbrace>step_ex t z y\<rbrace>)" using n2pr_step_ex by auto
  then have "n2pr (\<lambda>x y. if \<lbrace>step_ex t z y\<rbrace> = \<lbrace>None\<rbrace> then 0 else \<lbrace>step_ex t z y\<rbrace>)"
    using n2pr_if n2pr_eqI by auto
  then obtain i :: pridx where "pr2fi i = (\<lambda>x y. if \<lbrace>step_ex t z y\<rbrace> = \<lbrace>None\<rbrace> then 0 else \<lbrace>step_ex t z y\<rbrace>)"
    using n2pr_pr2fi by blast
  let ?t = "def_trmGR2 (mu_pridx i)"
  let ?t' = "?t \<^bold>= \<^bold>0 \<^bold>? \<^bold>n42 \<^bold>: [\<^bold>v1 \<mapsto> \<^bold>P ?t] \<downharpoonright> def_trmPR2 i"
  show ?case sorry
next
  case (forall x f)
  then show ?case sorry
qed

fun qf_fv :: "qfree \<Rightarrow> var fset" where
  "qf_fv (atomic _ a b _ c d) = fset_of_list (map (\<lambda>x. case x of var x' \<Rightarrow> x')
                                             (filter (\<lambda>x. case x of var _ \<Rightarrow> True) [a,b,c,d]))" |
  "qf_fv (conj a b) = qf_fv a |\<union>| qf_fv b" |
  "qf_fv (disj a b) = qf_fv a |\<union>| qf_fv b" |
  "qf_fv (neg a) = qf_fv a"

fun ff_fv :: "ff \<Rightarrow> var fset" where
  "ff_fv (qf q) = qf_fv q" |
  "ff_fv (exists x f) = ff_fv f |-| {|x|}" |
  "ff_fv (forall x f) = ff_fv f |-| {|x|}"

definition closed :: "ff \<Rightarrow> bool" where
  "closed f \<equiv> ff_fv f = {||}"

fun univ_closure :: "ff \<Rightarrow> ff" where
  "univ_closure f = fold forall (sorted_list_of_fset (ff_fv f)) f"

lemma close_closed: "closed f \<Longrightarrow> univ_closure f = f"
  unfolding closed_def by (simp add: sorted_list_of_fset.rep_eq)

lemma valid_iff_closure: "ff_valid f \<longleftrightarrow> ff_reflect (\<lambda>_. 0) (univ_closure f)"
proof
  assume "ff_valid f"
    oops

lemma permute_forall: "closed (fold forall (H@x#T) f) \<Longrightarrow> closed (fold forall (x#H@T) f)"
proof (induction H, simp)
  fix a H
    assume ih: "closed (fold forall (H@x#T) f) \<Longrightarrow> closed (fold forall (x#H@T) f)" and "closed (fold forall ((a#H)@x#T) f)"
      oops

(* lemma "sorted_list_of_set s = [] \<Longrightarrow> s = {}"  *)

(* lemma fset_of_list_Cons: "x |\<notin>| set xs \<Longrightarrow> fset_of_list (x#xs) |-| {|x|} = fset_of_list xs" *)

lemma univ_closure_closed: "closed (univ_closure f)"
proof (induction "ff_fv f" arbitrary: f)
  case empty
  then show ?case using close_closed local.closed_def by presburger
next
  case (insert x xs)
  then have "ff_fv (forall x f) = xs" by auto
  then have "closed (univ_closure (forall x f))" using insert.hyps(2) by blast
  then show ?case sorry
qed

(* proof (induction "sorted_list_of_fset (ff_fv f)" arbitrary: f)
 *   case Nil
 *   then show ?case
 *     by (metis fold_simps(1) fset_of_list_simps(1) local.closed_def sorted_list_of_fset_simps(2) univ_closure.simps)
 * next
 *   case (Cons x xs)
 *   then have "ff_fv f = fset_of_list (x#xs)" by simp
 *   then have "ff_fv (forall x f) = fset_of_list (x#xs) |-| {|x|}" using ff_fv.simps(3) by presburger
 *   then have "ff_fv (forall x f) = fset_of_list xs" sorry
 *   then have "sorted_list_of_fset (ff_fv (forall x f)) = xs"
 *   (\* then have "univ_closure f = forall x (univ_closure )" *\)
 *   then show ?case sorry
 * qed
 * (\*   case Nil
 *  *   then have "ff_fv f = {}" sorry
 *  *   then have "closed f" unfolding closed_def
 *  *   then have "univ_closure f = f" by simp
 *  *   then show ?case
 *  * next
 *  *   case (Cons a x)
 *  *   then show ?case sorry
 *  * qed *\) *)
end (* locale *)

end
