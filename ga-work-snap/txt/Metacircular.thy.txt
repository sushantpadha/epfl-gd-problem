section "Metacircular evaluation of primitive-recursive functions"

theory Metacircular
  imports Indexed_Recursion List_Recursion
begin

locale pr_eval
begin

(* step count for iteration *)
type_synonym step = nat

(* evaluation tree *)
datatype etree =
    Get "etree list"
  | Got any

(* evaluation step function *)
fun ev :: "pridx \<Rightarrow> any \<Rightarrow> any \<Rightarrow> etree \<Rightarrow> etree" where
    "ev f x y (Got r) = Got r"
  | "ev (prInit i) x y (Get E) = Got (rif i x y)"
  | "ev (prSub g h1 h2) x y (Get [Got r1, Got r2, Got r]) = Got r"
  | "ev (prSub g h1 h2) x y (Get [Got r1, Got r2, eg]) = 
      Get [Got r1, Got r2, ev g r1 r2 eg]"
  | "ev (prSub g h1 h2) x y (Get [e1, e2, eg]) = 
      Get [ev h1 x y e1, ev h2 x y e2, eg]"
  | "ev (prSub g h1 h2) x y (Get []) = Get [Get [], Get [], Get []]"
  | "ev (prRec g h h') x (0) (Get [Got r]) = Got r"
  | "ev (prRec g h h') x (0) (Get [eg]) = Get [ev g x 0 eg]"
  | "ev (prRec g h h') x (0) (Get []) = Get [Get []]"
  | "ev (prRec g h h') x (Suc y) (Get [Got r1, Got r2, Got r]) = Got r"
  | "ev (prRec g h h') x (Suc y) (Get [Got r1, Got r2, eh]) = 
      Get [Got r1, Got r2, ev h r1 r2 eh]"
  | "ev (prRec g h h') x (Suc y) (Get [e1, e2, eh]) = 
      Get [ev h' x y e1, ev (prRec g h h') x y e2, eh]"
  | "ev (prRec g h h') x (Suc y) (Get []) = Get [Get [], Get [], Get []]"
  | "ev f x y e = undefined"

(* iterate evaluation over s steps *)
fun ei :: "pridx \<Rightarrow> any \<Rightarrow> any \<Rightarrow> step \<Rightarrow> etree" where
    "ei f x y (0) = Get []"
  | "ei f x y (Suc s) = ev f x y (ei f x y s)"

(* predicate: evaluation of (f,x,y) has terminated by step s *)
definition et :: "pridx \<Rightarrow> any \<Rightarrow> any \<Rightarrow> step \<Rightarrow> bool" where
  "et f x y s \<equiv> \<exists>r. ei f x y s = Got r"

(* the result of evaluating (f,x,y) provided it has terminated by step s *)
definition er :: "pridx \<Rightarrow> any \<Rightarrow> any \<Rightarrow> step \<Rightarrow> any" where
  "er f x y s \<equiv> if et f x y s then SOME r. ei f x y s = Got r else undefined"

(* evaluation of (f,x,y) terminates exactly at step s with the correct result *)
definition ec :: "pridx \<Rightarrow> any \<Rightarrow> any \<Rightarrow> step \<Rightarrow> bool" where
  "ec f x y s \<equiv> ei f x y s = Got (pr2fi f x y) \<and> (\<forall>s' < s. \<not> et f x y s')"

(* we don't get any results before iterating at least once *)
lemma ei_0 [elim]: "ei h1 x y 0 = Got r1 \<Longrightarrow> P"
  by (simp)

lemma et_0 [simp]: "et f x y 0 = False"
  unfolding et_def by (simp)

(* stability or monotonicity of fully-evaluated results *)
lemma ei_mono_delta: "ei f x y s = Got r \<Longrightarrow> ei f x y (s+d) = Got r"
  by (induction d, auto)

lemma ei_mono [elim]: "ei f x y s = Got r \<Longrightarrow> s \<le> s' \<Longrightarrow> ei f x y s' = Got r"
proof -
  assume s: "ei f x y s = Got r" and le: "s \<le> s'"
  from s have "ei f x y (s+(s'-s)) = Got r" by (rule ei_mono_delta)
  with le show "ei f x y s' = Got r" by (simp)
qed


subsection "et: execution termination by step s"

lemma etI: "ei f x y s = Got r \<Longrightarrow> et f x y s"
  unfolding et_def by (simp)

lemma etE: "et f x y s \<Longrightarrow> (\<And>r. ei f x y s = Got r \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding et_def by (auto)

lemma et_mono [elim]: "et f x y s \<Longrightarrow> s \<le> s' \<Longrightarrow> et f x y s'"
  unfolding et_def by (auto)


subsection "er: execution result if terminated by step s"

lemma er_eq_res: "ei f x y s = Got r \<Longrightarrow> er f x y s = r"
  by (simp add: er_def et_def)

lemma er_eq_und: "ei f x y s = Get e \<Longrightarrow> er f x y s = undefined"
  by (simp add: er_def et_def)


subsection "ec: execution terminates exactly at step s with the correct result"

lemma ecI: "ei f x y s = Got (pr2fi f x y) \<Longrightarrow> (\<And>s' P. s' < s \<Longrightarrow> et f x y s' \<Longrightarrow> P)
            \<Longrightarrow> ec f x y s"
  unfolding ec_def by (auto)

lemma ecE: "ec f x y s \<Longrightarrow> 
            (ei f x y s = Got (pr2fi f x y) \<Longrightarrow> (\<And>s' P. s' < s \<Longrightarrow> et f x y s' \<Longrightarrow> P) \<Longrightarrow> P)
            \<Longrightarrow> P"
  unfolding ec_def by (auto)

lemma ec_0 [simp]: "ec f x y 0 = False"
  unfolding ec_def by (simp)

lemma ec_ge_ei: "ec f x y s \<Longrightarrow> s \<le> s' \<Longrightarrow> ei f x y s' = Got (pr2fi f x y)"
  by (meson ecE ei_mono)

(* introduction rule with a weaker premise only about the immediately-prior step *)
lemma ecI2: "ei f x y s = Get E \<Longrightarrow> ei f x y (Suc s) = Got (pr2fi f x y)
             \<Longrightarrow> ec f x y (Suc s)"
proof -
  assume ep: "ei f x y s = Get E" and er: "ei f x y (Suc s) = Got (pr2fi f x y)"
  have ap: "\<And>s' P. s' < Suc s \<Longrightarrow> et f x y s' \<Longrightarrow> P"
  proof -
    fix s' P
    show "s' < Suc s \<Longrightarrow> et f x y s' \<Longrightarrow> P"
      by (metis ei_mono ep etE less_Suc_eq_le pr_eval.etree.distinct(1))
  qed
  from er and ap show "ec f x y (Suc s)" by (intro ecI)
qed

(* jointly prove safety and liveness of primitive-recursive function evaluation,
   meaning that evaluation terminates at some step s with the correct result *)
lemma eval_safe_live: "\<exists>s. ec f x y s"
proof (induction f arbitrary: x y)
  (* initial functions *)
  fix i x y
  have "ei (prInit i) x y 1 = Got (rif i x y)" by (simp)
  then have "ec (prInit i) x y 1" by (intro ecI, auto)
  then show "\<exists>s. ec (prInit i) x y s" by (intro exI)
next
  (* function composition by substitution *)
  fix g h1 h2 x y
  assume gih: "\<And>x y. \<exists>s. ec g x y s" and
         h1ih: "\<And>x y. \<exists>s. ec h1 x y s" and
         h2ih: "\<And>x y. \<exists>s. ec h2 x y s"
  let ?f = "prSub g h1 h2"
  have h1: "\<exists>s. ec h1 x y s" by (rule h1ih)
  have h2: "\<exists>s. ec h2 x y s" by (rule h2ih)
  from h1 and h2 show "\<exists>s. ec ?f x y s"
  proof (elim exE)
    fix s1 s2
    assume c1: "ec h1 x y s1" and c2: "ec h2 x y s2"
    let ?s = "max s1 s2"
    let ?r1 = "pr2fi h1 x y"
    let ?r2 = "pr2fi h2 x y"
    from c1 have r1: "ei h1 x y ?s = Got ?r1" by (rule ec_ge_ei, simp)
    from c2 have r2: "ei h2 x y ?s = Got ?r2" by (rule ec_ge_ei, simp)

    (* first we need to show that ei ?f x y (Suc s) fully evaluates
       ei h1 x y s and ei h2 x y s in exactly ?s steps *)
    have "\<And>s. s \<le> ?s \<Longrightarrow> ei ?f x y (Suc s) = Get [ei h1 x y s, ei h2 x y s, Get []]"
    proof -
      fix s
      show "s \<le> ?s \<Longrightarrow> ei ?f x y (Suc s) = Get [ei h1 x y s, ei h2 x y s, Get []]"
      proof (induction s)
        show "ei ?f x y (Suc 0) = Get [ei h1 x y 0, ei h2 x y 0, Get []]" by (simp)
      next
        fix s
        assume "s \<le> ?s \<Longrightarrow> 
                ei ?f x y (Suc s) = Get [ei h1 x y s, ei h2 x y s, Get []]" and
               le: "Suc s \<le> max s1 s2"
        then have ih: "ei ?f x y (Suc s) = Get [ei h1 x y s, ei h2 x y s, Get []]"
          by (simp)

        have "s1 = ?s \<or> s2 = ?s" by (auto)
        then have "ev ?f x y (Get [ei h1 x y s, ei h2 x y s, Get []]) = 
                   Get [ev h1 x y (ei h1 x y s), ev h2 x y (ei h2 x y s), Get []]"
        proof (elim disjE, auto)
          assume "s1 = max s1 s2"
          with le have lt: "s < s1" by (simp)
          show "ev ?f x y (Get [ei h1 x y s, ei h2 x y s, Get []]) = 
                Get [ev h1 x y (ei h1 x y s), ev h2 x y (ei h2 x y s), Get []]"
          proof (cases "ei h1 x y s")
            fix e1
            assume "ei h1 x y s = Get e1"
            then show "ev ?f x y (Get [ei h1 x y s, ei h2 x y s, Get []]) = 
                       Get [ev h1 x y (ei h1 x y s), ev h2 x y (ei h2 x y s), Get []]"
              by (simp)
          next
            fix r1
            assume "ei h1 x y s = Got r1"
            with lt show "ev ?f x y (Get [ei h1 x y s, ei h2 x y s, Get []]) = 
                       Get [ev h1 x y (ei h1 x y s), ev h2 x y (ei h2 x y s), Get []]"
              by (meson ecE etI c1)
          qed
        next
          assume "s2 = max s1 s2"
          with le have lt: "s < s2" by (simp)
          show "ev ?f x y (Get [ei h1 x y s, ei h2 x y s, Get []]) = 
                Get [ev h1 x y (ei h1 x y s), ev h2 x y (ei h2 x y s), Get []]"
          proof (cases "ei h2 x y s")
            fix e2
            assume "ei h2 x y s = Get e2"
            then show "ev ?f x y (Get [ei h1 x y s, ei h2 x y s, Get []]) = 
                       Get [ev h1 x y (ei h1 x y s), ev h2 x y (ei h2 x y s), Get []]"
              by (simp)
          next
            fix r2
            assume "ei h2 x y s = Got r2"
            with lt show "ev ?f x y (Get [ei h1 x y s, ei h2 x y s, Get []]) = 
                       Get [ev h1 x y (ei h1 x y s), ev h2 x y (ei h2 x y s), Get []]"
              by (meson ecE etI c2)
          qed
        qed
        then have "ev ?f x y (ei ?f x y (Suc s)) = 
                   Get [ei h1 x y (Suc s), ei h2 x y (Suc s), Get []]"
          using ih by fastforce
        then show "ei ?f x y (Suc (Suc s)) = Get [ei h1 x y (Suc s), ei h2 x y (Suc s), Get []]"
          by (simp)
      qed
    qed
    then have "ei ?f x y (Suc ?s) = Get [ei h1 x y ?s, ei h2 x y ?s, Get []]"
      by (simp)
    then have s1sr: "ei ?f x y (Suc ?s) = Get [Got ?r1, Got ?r2, Get []]"
      by (simp add: r1 r2)

    (* now the evaluation of function g on arguments ?r1 and ?r2 *)
    have "\<exists>s. ec g ?r1 ?r2 s" by (rule gih)
    then show "\<exists>s. ec ?f x y s"
    proof (elim exE)
      fix sg
      let ?rf = "pr2fi ?f x y"
      let ?rg = "pr2fi g ?r1 ?r2"
      assume sg: "ec g ?r1 ?r2 sg"
      then have rg: "ei g ?r1 ?r2 sg = Got ?rg" by (rule ec_ge_ei, simp)

      (* now we need to show that ei ?f x y (?s+1) evaluates ei g r1 r2
         to its result in exactly sg steps *)
      have "\<And>s. s \<le> sg \<Longrightarrow> ei ?f x y (1+?s+s) = Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 s]"
      proof -
        fix s
        show "s \<le> sg \<Longrightarrow> ei ?f x y (1+?s+s) = Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 s]"
        proof (induction s)
          from s1sr show "ei (prSub g h1 h2) x y (1+?s+0) = 
                          Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 0]"
            by (simp)
        next
          fix s
          assume "s \<le> sg \<Longrightarrow>
                  ei ?f x y (1+?s+s) = Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 s]" and
                 le: "Suc s \<le> sg"
          then have ih: "ei ?f x y (1+?s+s) =
                         Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 s]" by (simp)
          from le have lt: "s < sg" by (simp)
          have "ev ?f x y (Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 s]) = 
                Get [Got ?r1, Got ?r2, ev g ?r1 ?r2 (ei g ?r1 ?r2 s)]"
          proof (cases "ei g ?r1 ?r2 s")
            fix eg
            assume "ei g ?r1 ?r2 s = Get eg"
            then show "ev ?f x y (Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 s]) = 
                       Get [Got ?r1, Got ?r2, ev g ?r1 ?r2 (ei g ?r1 ?r2 s)]"
              by (simp)
          next
            fix rg
            assume "ei g ?r1 ?r2 s = Got rg"
            then show "ev ?f x y (Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 s]) = 
                       Get [Got ?r1, Got ?r2, ev g ?r1 ?r2 (ei g ?r1 ?r2 s)]"
              by (meson ecE etI lt sg)
          qed
          then have "ev ?f x y (ei ?f x y (1+?s+s)) = 
                     Get [Got ?r1, Got ?r2, ev g ?r1 ?r2 (ei g ?r1 ?r2 s)]"
            using ih by presburger
          then show "ei ?f x y (1+?s+Suc s) = 
                     Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 (Suc s)]"
            by (simp)
        qed
      qed
      then have "ei ?f x y (1+?s+sg) = Get [Got ?r1, Got ?r2, ei g ?r1 ?r2 sg]"
        by (simp)
      then have rp: "ei ?f x y (1+?s+sg) = Get [Got ?r1, Got ?r2, Got ?rg]"
        by (simp add: rg)
      then have "ei ?f x y (Suc (1+?s+sg)) = Got ?rg" by (simp)
      then have rg: "ei ?f x y (Suc (1+?s+sg)) = Got ?rf" by (simp)
      from rp and rg have "ec ?f x y (Suc (1+?s+sg))" by (intro ecI2)
      then show "\<exists>s. ec ?f x y s" by (intro exI)
    qed
  qed
next
  (* function composition by primitive recursion *)
  fix g h h' x y
  assume gih: "\<And>x y. \<exists>s. ec g x y s" and
         hih: "\<And>x y. \<exists>s. ec h x y s" and
         h'ih: "\<And>x y. \<exists>s. ec h' x y s"
  let ?f = "prRec g h h'"
  show "\<exists>s. ec ?f x y s"
  proof (induction y)
    (* primitive recursion base case y=0 *)
    have "\<exists>s. ec g x 0 s" by (rule gih)
    then show "\<exists>s. ec ?f x 0 s"
    proof (elim exE)
      fix sg
      let ?rg = "pr2fi g x 0"
      let ?rf = "pr2fi ?f x 0"
      assume sg: "ec g x 0 sg"
      then have rg: "ei g x 0 sg = Got ?rg" by (rule ec_ge_ei, simp)
      have "\<And>s. s \<le> sg \<Longrightarrow> ei ?f x 0 (Suc s) = Get [ei g x 0 s]"
      proof -
        fix s
        show "s \<le> sg \<Longrightarrow> ei ?f x 0 (Suc s) = Get [ei g x 0 s]"
        proof (induction s)
          show "ei ?f x 0 (Suc 0) = Get [ei g x 0 0]" by (simp)
        next
          fix s
          assume "s \<le> sg \<Longrightarrow> ei ?f x 0 (Suc s) = Get [ei g x 0 s]" and
                 le: "Suc s \<le> sg"
          then have sih: "ei ?f x 0 (Suc s) = Get [ei g x 0 s]" by (simp)
          from le have lt: "s < sg" by (simp)
          have "ev ?f x 0 (Get [ei g x 0 s]) = Get [ev g x 0 (ei g x 0 s)]"
          proof (cases "ei g x 0 s")
            fix eg
            assume "ei g x 0 s = Get eg"
            then show "ev ?f x 0 (Get [ei g x 0 s]) = Get [ev g x 0 (ei g x 0 s)]"
              by (simp)
          next
            fix rg
            assume "ei g x 0 s = Got rg"
            with lt show "ev ?f x 0 (Get [ei g x 0 s]) = Get [ev g x 0 (ei g x 0 s)]"
              using ec_def et_def sg by auto
          qed
          then have "ev ?f x 0 (ei ?f x 0 (Suc s)) = Get [ev g x 0 (ei g x 0 s)]"
            using sih by presburger
          then show "ei ?f x 0 (Suc (Suc s)) = Get [ei g x 0 (Suc s)]"
            by (simp)
        qed
      qed
      then have "ei ?f x 0 (Suc sg) = Get [ei g x 0 sg]" by (simp)
      then have sp: "ei ?f x 0 (Suc sg) = Get [Got ?rg]" by (simp add: rg)
      then have sr: "ei ?f x 0 (Suc (Suc sg)) = Got ?rg" by (simp)
      then have sr: "ei ?f x 0 (Suc (Suc sg)) = Got ?rf" by (simp)
      from sp and sr have "ec ?f x 0 (Suc (Suc sg))" by (intro ecI2)
      then show "\<exists>s. ec ?f x 0 s" by (intro exI)
    qed
  next
    (* primitive recursion induction step *)
    fix y
    assume yih: "\<exists>s. ec ?f x y s"
    have h1: "\<exists>s. ec h' x y s" by (rule h'ih)
    have h2: "\<exists>s. ec ?f x y s" by (rule yih)
    from h1 and h2 show "\<exists>s. ec ?f x (Suc y) s"
    proof (elim exE)
      fix s1 s2
      assume s1: "ec h' x y s1" and s2: "ec ?f x y s2"
      let ?s = "max s1 s2"
      let ?r1 = "pr2fi h' x y"
      let ?r2 = "pr2fi ?f x y"
      from s1 have r1: "ei h' x y ?s = Got ?r1" by (rule ec_ge_ei, simp)
      from s2 have r2: "ei ?f x y ?s = Got ?r2" by (rule ec_ge_ei, simp)

      (* show execution correspondence while evaluating r1 and r2 *)
      have "\<And>s. s \<le> ?s \<Longrightarrow> ei ?f x (Suc y) (Suc s) = 
                            Get [ei h' x y s, ei ?f x y s, Get []]"
      proof -
        fix s
        show "s \<le> ?s \<Longrightarrow> ei ?f x (Suc y) (Suc s) = 
                          Get [ei h' x y s, ei ?f x y s, Get []]"
        proof (induction s)
          show "ei ?f x (Suc y) (Suc 0) = Get [ei h' x y 0, ei ?f x y 0, Get []]" 
            by (simp)
      next
        fix s
        assume "s \<le> ?s \<Longrightarrow> 
                ei ?f x (Suc y) (Suc s) = 
                Get [ei h' x y s, ei ?f x y s, Get []]" and
               le: "Suc s \<le> ?s"
        then have sih: "ei ?f x (Suc y) (Suc s) = 
                        Get [ei h' x y s, ei ?f x y s, Get []]"
          by (simp)
        have "s1 = ?s \<or> s2 = ?s" by (auto)
        then have "ev ?f x (Suc y) (ei ?f x (Suc y) (Suc s)) = 
                   Get [ev h' x y (ei h' x y s), ev ?f x y (ei ?f x y s), Get []]"
        proof (elim disjE)
          assume "s1 = ?s"
          with le have lt: "s < s1" by (simp)
          show "ev ?f x (Suc y) (ei ?f x (Suc y) (Suc s)) = 
                Get [ev h' x y (ei h' x y s), ev ?f x y (ei ?f x y s), Get []]"
          proof (cases "ei h' x y s")
            fix e1
            assume "ei h' x y s = Get e1"
            then show "ev ?f x (Suc y) (ei ?f x (Suc y) (Suc s)) = 
                       Get [ev h' x y (ei h' x y s), ev ?f x y (ei ?f x y s), Get []]"
              using sih by auto
          next
            fix r1
            assume "ei h' x y s = Got r1"
            then show "ev ?f x (Suc y) (ei ?f x (Suc y) (Suc s)) = 
                       Get [ev h' x y (ei h' x y s), ev ?f x y (ei ?f x y s), Get []]"
              by (meson ec_def etI lt s1)
          qed
        next
          assume "s2 = ?s"
          with le have lt: "s < s2" by (simp)
          show "ev ?f x (Suc y) (ei ?f x (Suc y) (Suc s)) = 
                Get [ev h' x y (ei h' x y s), ev ?f x y (ei ?f x y s), Get []]"
          proof (cases "ei ?f x y s")
            fix e2
            assume "ei ?f x y s = Get e2"
            then show "ev ?f x (Suc y) (ei ?f x (Suc y) (Suc s)) = 
                       Get [ev h' x y (ei h' x y s), ev ?f x y (ei ?f x y s), Get []]"
              using sih by auto
          next
            fix r2
            assume "ei ?f x y s = Got r2"
            then show "ev ?f x (Suc y) (ei ?f x (Suc y) (Suc s)) = 
                       Get [ev h' x y (ei h' x y s), ev ?f x y (ei ?f x y s), Get []]"
              by (meson ec_def etI lt s2)
          qed
        qed
        then show "ei ?f x (Suc y) (Suc (Suc s)) = 
                   Get [ei h' x y (Suc s), ei ?f x y (Suc s), Get []]"
          by simp
      qed
    qed
    then have "ei ?f x (Suc y) (Suc ?s) = Get [ei h' x y ?s, ei ?f x y ?s, Get []]"
      by (simp)
    then have s1r: "ei ?f x (Suc y) (Suc ?s) = Get [Got ?r1, Got ?r2, Get []]"
      by (simp add: r1 r2)

    (* now evaluate function h to produce the induction-step result *)
    have "\<exists>s. ec h ?r1 ?r2 s" by (rule hih)
    then show "\<exists>s. ec ?f x (Suc y) s"
    proof (elim exE)
      fix sh
      let ?rf = "pr2fi ?f x (Suc y)"
      let ?rh = "pr2fi h ?r1 ?r2"
      assume sh: "ec h ?r1 ?r2 sh"
      then have rh: "ei h ?r1 ?r2 sh = Got ?rh" by (rule ec_ge_ei, simp)

      (* show execution correspondence while evaluating rh *)
      have "\<And>s. s \<le> sh \<Longrightarrow> ei ?f x (Suc y) (1+?s+s) = 
                            Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 s]"
      proof -
        fix s
        show "s \<le> sh \<Longrightarrow> ei ?f x (Suc y) (1+?s+s) = 
                          Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 s]"
        proof (induction s)
          show "ei ?f x (Suc y) (1+?s+0) = 
                Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 0]"
            using s1r by force
        next
          fix s
          assume "s \<le> sh \<Longrightarrow>
                  ei ?f x (Suc y) (1 + ?s + s) =
                  Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 s]" and
                 le: "Suc s \<le> sh"
          then have ih: "ei ?f x (Suc y) (1 + ?s + s) =
                         Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 s]" by (simp)
          from le have lt: "s < sh" by (simp)
          show "ei ?f x (Suc y) (1+?s+Suc s) =
                Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 (Suc s)]"
          proof (cases "ei h ?r1 ?r2 s")
            fix eh
            assume "ei h ?r1 ?r2 s = Get eh"
            with ih show "ei ?f x (Suc y) (1+?s+Suc s) =
                          Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 (Suc s)]"
              by (simp)
          next
            fix rh
            assume "ei h ?r1 ?r2 s = Got rh"
            with lt show "ei ?f x (Suc y) (1+?s+Suc s) =
                          Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 (Suc s)]"
              by (meson ec_def etI sh)
            qed
          qed
        qed
        then have "ei ?f x (Suc y) (1+?s+sh) = 
                   Get [Got ?r1, Got ?r2, ei h ?r1 ?r2 sh]" by (simp)
        then have sp: "ei ?f x (Suc y) (1+?s+sh) = Get [Got ?r1, Got ?r2, Got ?rh]"
          using rh by presburger
        then have "ei ?f x (Suc y) (Suc (1+?s+sh)) = Got ?rh" by (simp)
        then have sr: "ei ?f x (Suc y) (Suc (1+?s+sh)) = Got ?rf" by (simp)
        from sp and sr have "ec ?f x (Suc y) (Suc (1+?s+sh))" by (intro ecI2)
        then show "\<exists>s. ec ?f x (Suc y) s" by (intro exI)
      qed
    qed
  qed
qed

lemma et_live: "\<exists>s. et f x y s"
  by (meson ecE etI eval_safe_live)

lemma er_safe: "et f x y s \<Longrightarrow> er f x y s = pr2fi f x y"
  by (meson ec_def ec_ge_ei er_eq_res eval_safe_live not_le_imp_less)

lemma er_safe_mono: "et f x y s \<Longrightarrow> s \<le> s' \<Longrightarrow> er f x y s' = pr2fi f x y"
  using er_safe et_mono by blast


end


subsection "coding for evaluation trees"

context pr_eval
begin

fun enc :: "etree \<Rightarrow> any" where
    "enc (Get E) = \<langle>0, \<lbrace>map enc E\<rbrace>\<rangle>"
  | "enc (Got r) = \<langle>1, r\<rangle>"

lemma enc_inj: "inj enc"
proof (intro injI)
  fix ex ey
  show "enc ex = enc ey \<Longrightarrow> ex = ey"
  proof (induction ex arbitrary: ey, simp)
    fix xE ey
    assume ih1: "\<And>ex ey. ex \<in> set xE \<Longrightarrow> enc ex = enc ey \<Longrightarrow> ex = ey"
    show "\<langle>0,\<lbrace>map enc xE\<rbrace>\<rangle> = enc ey \<Longrightarrow> Get xE = ey"
    proof (cases ey, simp)
      fix yE
      assume "\<langle>0,\<lbrace>map enc xE\<rbrace>\<rangle> = \<langle>0,\<lbrace>map enc yE\<rbrace>\<rangle>"
      then have "\<lbrace>map enc xE\<rbrace> = \<lbrace>map enc yE\<rbrace>" by (auto)
      then have eqE: "map enc xE = map enc yE" by (auto)
      from ih1 and eqE show "xE = yE"
      proof (induction xE arbitrary: yE, simp)
        fix xe xE yE'
        assume ih1: "\<And>yE. (\<And>ex ey. ex \<in> set xE \<Longrightarrow> enc ex = enc ey \<Longrightarrow> ex = ey) \<Longrightarrow>
                     map enc xE = map enc yE \<Longrightarrow> xE = yE" and
               ih2: "\<And>ex ey. ex \<in> set (xe # xE) \<Longrightarrow> enc ex = enc ey \<Longrightarrow> ex = ey" and
               eqm: "map enc (xe # xE) = map enc yE'"
        then show "xe # xE = yE'"
        proof (cases yE', simp)
          fix ye yE
          assume yE': "yE' = ye # yE"
          from ih2 have ih2': "\<And>ex ey. ex \<in> set xE \<Longrightarrow> enc ex = enc ey \<Longrightarrow> ex = ey"
            by (auto)
          with ih1 have ih1': "\<And>yE. map enc xE = map enc yE \<Longrightarrow> xE = yE" 
            by (auto)
          from eqm have "map enc (xe # xE) = map enc (ye # yE)" by (simp add: yE')
          then have eqcons: "enc xe # map enc xE = enc ye # map enc yE" by (simp)
          have xeset: "xe \<in> set (xe # xE)" by (simp)
          from eqcons have eqe: "enc xe = enc ye" by (simp)
          from xeset and eqe have eqxe: "xe = ye" by (rule ih2)
          from eqcons have "map enc xE = map enc yE" by (simp)
          then have eqxE: "xE = yE" by (rule ih1')
          then show "xe # xE = yE'" by (simp add: yE' eqxe eqxE)
        qed
      qed
    next
      fix ry
      show "\<langle>0,\<lbrace>map enc xE\<rbrace>\<rangle> = enc ey \<Longrightarrow> ey = Got ry \<Longrightarrow> Get xE = ey" by (auto)
    qed
  next
    fix rx ey
    show "enc (Got rx) = enc ey \<Longrightarrow> Got rx = ey"
      by (cases ey, auto)
  qed
qed

end

instantiation pr_eval.etree :: coding
begin

definition
  encode_etree_def: "\<lbrace>e\<rbrace> \<equiv> pr_eval.enc e"

lemma encode_etree_inj: "inj (encode::pr_eval.etree \<Rightarrow> any)"
  unfolding encode_etree_def by (rule pr_eval.enc_inj)

instance proof qed (rule encode_etree_inj)
end

context pr_eval
begin

lemma enc_lt_Get: "e \<in> set E \<Longrightarrow> \<lbrace>e\<rbrace> < \<lbrace>Get E\<rbrace>"
proof -
  assume "e \<in> set E"
  then have "enc e \<in> set (map enc E)" by (simp)
  then have lt: "\<lbrace>enc e\<rbrace> < \<lbrace>map enc E\<rbrace>" by (rule encode_list_lt)
  have le: "\<lbrace>map enc E\<rbrace> \<le> \<langle>0, \<lbrace>map enc E\<rbrace>\<rangle>" by (simp)
  from lt and le have "\<lbrace>enc e\<rbrace> < \<langle>0, \<lbrace>map enc E\<rbrace>\<rangle>" by (rule order_less_le_trans)
  then show "\<lbrace>e\<rbrace> < \<lbrace>Get E\<rbrace>" unfolding encode_etree_def by (simp)
qed

lemma enc_lt_Got: "\<lbrace>r\<rbrace> < \<lbrace>Got r\<rbrace>"
  unfolding encode_etree_def
proof (simp)
  have "r \<le> \<langle>0,r\<rangle>" by (simp)
  then show "r < \<langle>Suc 0,r\<rangle>"
    using cpair_x_mono order.strict_trans1 by blast
qed

end


subsection "Primitive recursiveness of the metacircular evaluator"

context pr_eval
begin

(*
most of the functions defined here have the following three parts:
  definition func     -- the function definition
  lemma func_correct  -- proof that the function behavior is meaningful
  lemma n2pr_func     -- proof that the function is primitive-recursive
*)

(* extract code from a quadruple *)
definition cqx :: "any \<Rightarrow> any" where
  "cqx c \<equiv> cpx c"
lemma cqx_correct: "cqx \<lbrace>(a, b, c, d)\<rbrace> = \<lbrace>a\<rbrace>"
  unfolding cqx_def by (simp add: encode_prod_def)
lemma n2pr_cqx: "n2pr (\<lambda>x y. cqx x)"
  unfolding cqx_def using n2pr_cpxI by simp

definition cqy :: "any \<Rightarrow> any" where
  "cqy c \<equiv> cpx (cpy c)"
lemma cqy_correct: "cqy \<lbrace>(a, b, c, d)\<rbrace> = \<lbrace>b\<rbrace>"
  unfolding cqy_def by (simp add: encode_prod_def)
lemma n2pr_cqy: "n2pr (\<lambda>x y. cqy x)"
  unfolding cqy_def using n2pr_cpxI n2pr_cpyI by simp

definition cqz :: "any \<Rightarrow> any" where
  "cqz c \<equiv> cpx (cpy (cpy c))"
lemma cqz_correct: "cqz \<lbrace>(a, b, c, d)\<rbrace> = \<lbrace>c\<rbrace>"
  unfolding cqz_def by (simp add: encode_prod_def)
lemma n2pr_cqz: "n2pr (\<lambda>x y. cqz x)"
  unfolding cqz_def using n2pr_cpxI n2pr_cpyI by simp

definition cqw :: "any \<Rightarrow> any" where
  "cqw c \<equiv> cpy (cpy (cpy c))"
lemma cqw_correct: "cqw \<lbrace>(a, b, c, d)\<rbrace> = \<lbrace>d\<rbrace>"
  unfolding cqw_def by (simp add: encode_prod_def)
lemma n2pr_cqw: "n2pr (\<lambda>x y. cqw x)"
  unfolding cqw_def using n2pr_cpxI n2pr_cpyI by simp

(* extract the elements from a quadruple of the form \<lbrace>(f, x, y, e)\<rbrace> *)
definition f_code :: "any \<Rightarrow> any" where
  "f_code c \<equiv> cqx c"
lemma n2pr_f_code: "n2pr (\<lambda>x y. f_code x)"
  unfolding f_code_def using n2pr_cqx by simp

definition x_code :: "any \<Rightarrow> any" where
  "x_code c \<equiv> cqy c"
lemma n2pr_x_code: "n2pr (\<lambda>x y. x_code x)"
  unfolding x_code_def using n2pr_cqy by simp

definition y_code :: "any \<Rightarrow> any" where
  "y_code c \<equiv> cqz c"
lemma n2pr_y_code: "n2pr (\<lambda>x y. y_code x)"
  unfolding y_code_def using n2pr_cqz by simp

definition e_code :: "any \<Rightarrow> any" where
  "e_code c \<equiv> cqw c"
lemma n2pr_e_code: "n2pr (\<lambda>x y. e_code x)"
  unfolding e_code_def using n2pr_cqw by simp

(* check the type of the function *)
definition is_prInit :: "any \<Rightarrow> bool" where
  "is_prInit c \<equiv> cpx (f_code c) = 0"
lemma is_prInit_correct: "is_prInit \<lbrace>(prInit i, x, y, e)\<rbrace>"
proof -
  have "cqx \<lbrace>(prInit i, x, y, e)\<rbrace> = \<lbrace>prInit i\<rbrace>"
    using cqx_correct by auto
  moreover have "cpx \<lbrace>prInit i\<rbrace> = 0"
    using encode_pridx_def pric.simps(1)
    by (metis cpair_cpx_simp encode_nat_def)
  ultimately show ?thesis
    by (simp add: f_code_def is_prInit_def)
qed
lemma n2pr_is_prInit: "n2pr (\<lambda>x y. \<lbrace>is_prInit x\<rbrace>)"
  unfolding is_prInit_def
  using n2pr_cpxI n2pr_f_code n2pr_subI n2pr_eqI
  by simp

definition is_prSub :: "any \<Rightarrow> bool" where
  "is_prSub c \<equiv> cpx (f_code c) = 1"
lemma is_prSub_correct: "is_prSub \<lbrace>(prSub g h1 h2, x, y, e)\<rbrace>"
proof -
  have "cqx \<lbrace>(prSub g h1 h2, x, y, e)\<rbrace> = \<lbrace>prSub g h1 h2\<rbrace>"
    using cqx_correct by auto
  moreover have "cpx \<lbrace>prSub g h1 h2\<rbrace> = 1"
    using encode_pridx_def pric.simps(2)
    by (metis One_nat_def cpair_cpx_simp encode_nat_def)
  ultimately show ?thesis
    by (simp add: f_code_def is_prSub_def)
qed
lemma n2pr_is_prSub: "n2pr (\<lambda>x y. \<lbrace>is_prSub x\<rbrace>)"
  unfolding is_prSub_def
  using n2pr_cpxI n2pr_f_code n2pr_subI n2pr_eqI
  by simp

definition is_prRec :: "any \<Rightarrow> bool" where
  "is_prRec c \<equiv> cpx (f_code c) = 2"
lemma is_prRec_correct: "is_prRec \<lbrace>(prRec g h h', x, y, e)\<rbrace>"
proof -
  have "cqx \<lbrace>(prRec g h h', x, y, e)\<rbrace> = \<lbrace>prRec g h h'\<rbrace>"
    using cqx_correct by auto
  moreover have "cpx \<lbrace>prRec g h h'\<rbrace> = 2"
    using encode_pridx_def pric.simps(3)
    by (metis One_nat_def Suc_1 cpair_cpx_simp encode_nat_def)
  ultimately show ?thesis
    by (simp add: f_code_def is_prRec_def)
qed
lemma n2pr_is_prRec: "n2pr (\<lambda>x y. \<lbrace>is_prRec x\<rbrace>)"
  unfolding is_prRec_def
  using n2pr_cpxI n2pr_f_code n2pr_subI n2pr_eqI
  by simp

(* extract element from the code of a list *)
definition ext_ind :: "any \<Rightarrow> nat \<Rightarrow> any" where
  "ext_ind code i \<equiv> opt_nth_enc code i - 1"
lemma ext_ind_correct: "i < length l \<Longrightarrow> ext_ind \<lbrace>l\<rbrace> i = \<lbrace>l ! i\<rbrace>"
  unfolding ext_ind_def by (metis opt_nth_enc_correct encode_option_unwrap opt_nth_Some)
lemma n2pr_ext_ind: "n2pr ext_ind"
  unfolding ext_ind_def using n2pr_opt_nth_enc by auto

definition code_got :: "any \<Rightarrow> bool" where
  "code_got c \<equiv> cpx c = 1"
lemma code_got_correct: "code_got c \<longleftrightarrow> (\<exists>r. c = \<lbrace>Got r\<rbrace>)"
proof
  show "code_got c \<Longrightarrow> \<exists>r. c = \<lbrace>Got r\<rbrace>"
  proof -
    assume got_c: "code_got c"
    obtain x y where xy_prop:"c = \<langle>x, y\<rangle>"
      using cpair_surj by presburger
    then show ?thesis
      using code_got_def encode_etree_def got_c by auto
  qed
next
  show "\<exists>r. c = \<lbrace>Got r\<rbrace> \<Longrightarrow> code_got c"
    unfolding code_got_def using encode_etree_def by auto
qed
lemma n2pr_code_got: "n2pr (\<lambda>x y. \<lbrace>code_got x\<rbrace>)"
  unfolding code_got_def using n2pr_cpxI n2pr_eqI by simp

definition code_get :: "any \<Rightarrow> bool" where
  "code_get c \<equiv> cpx c = 0"
lemma code_get_correct: "code_get \<lbrace>Get E\<rbrace>"
  unfolding code_get_def using encode_etree_def by simp
lemma n2pr_code_get: "n2pr (\<lambda>x y. \<lbrace>code_get x\<rbrace>)"
  unfolding code_get_def using n2pr_cpxI n2pr_eqI by simp

definition is_got :: "any \<Rightarrow> bool" where
  "is_got c \<equiv> code_got (e_code c)"
lemma is_got_correct: "is_got \<lbrace>(f, x, y, Got r)\<rbrace>"
  unfolding is_got_def code_got_def
  by (simp add: cqw_correct e_code_def encode_etree_def)
lemma n2pr_is_got: "n2pr (\<lambda>x y. \<lbrace>is_got x\<rbrace>)"
  unfolding is_got_def
  using n2pr_code_got n2pr_e_code n2pr_comp_subI
  by auto

definition is_get :: "any \<Rightarrow> bool" where
  "is_get c \<equiv> code_get (e_code c)"
lemma is_get_correct: "is_get \<lbrace>(f, x, y, Get E)\<rbrace>"
  unfolding is_get_def code_get_def
  by (simp add: cqw_correct e_code_def encode_etree_def)
lemma n2pr_is_get: "n2pr (\<lambda>x y. \<lbrace>is_get x\<rbrace>)"
  unfolding is_get_def
  using n2pr_code_get n2pr_e_code n2pr_comp_subI
  by auto

definition is_get_empty :: "any \<Rightarrow> bool" where
  "is_get_empty c \<equiv> is_get c \<and> length_enc (cpy (e_code c)) = 0"
lemma is_get_empty_correct: "is_get_empty \<lbrace>(f, x, y, Get E)\<rbrace> \<longleftrightarrow> E = []"
proof
  show "is_get_empty \<lbrace>(f, x, y, Get E)\<rbrace> \<Longrightarrow> E = []"
  proof -
    assume c_prop: "is_get_empty \<lbrace>(f, x, y, Get E)\<rbrace>"
    have "cpy (e_code \<lbrace>(f, x, y, Get E)\<rbrace>) = \<lbrace>E\<rbrace>"
      unfolding e_code_def
      using cqw_correct encode_etree_def
      by (metis cpair_cpy_simp encode_list_nat map_eq_conv pr_eval.enc.simps(1))
    then have "length E = 0"
      using c_prop length_enc_correct
      unfolding is_get_empty_def
      by metis
    then show ?thesis by simp
  qed
next
  show "E = [] \<Longrightarrow> is_get_empty \<lbrace>(f, x, y, Get E)\<rbrace>"
  proof -
    assume E_prop: "E = []"
    have "is_get \<lbrace>(f, x, y, Get [])\<rbrace>"
      using is_get_correct by auto
    have "e_code \<lbrace>(f, x, y, Get [])\<rbrace> = \<lbrace>Get []\<rbrace>"
      unfolding e_code_def using cqw_correct by auto
    then have "cpy (e_code \<lbrace>(f, x, y, Get [])\<rbrace>) = \<lbrace>[]\<rbrace>"
      using encode_etree_def by simp
    then have "length_enc (cpy (e_code \<lbrace>(f, x, y, Get [])\<rbrace>)) = 0"
      using length_enc_correct by (metis list.size(3))
    then show ?thesis
      using is_get_correct is_get_empty_def E_prop by simp
  qed
qed
lemma n2pr_is_get_empty: "n2pr (\<lambda>x y. \<lbrace>is_get_empty x\<rbrace>)"
  unfolding is_get_empty_def
  using n2pr_is_get n2pr_length_enc n2pr_cpyI n2pr_e_code n2pr_and n2pr_eqI
  by simp

definition is_get_one :: "any \<Rightarrow> bool" where
  "is_get_one c \<equiv> is_get c \<and> length_enc (cpy (e_code c)) = 1"
lemma is_get_one_correct: "is_get_one \<lbrace>(f, x, y, Get E)\<rbrace> \<longleftrightarrow> (\<exists>eg. E = [eg])"
proof
  show "is_get_one \<lbrace>(f, x, y, Get E)\<rbrace> \<Longrightarrow> \<exists>eg. E = [eg]"
  proof -
    assume c_prop: "is_get_one \<lbrace>(f, x, y, Get E)\<rbrace>"
    have "cpy (e_code \<lbrace>(f, x, y, Get E)\<rbrace>) = \<lbrace>E\<rbrace>"
      unfolding e_code_def
      using cqw_correct encode_etree_def
      by (metis cpair_cpy_simp encode_list_nat map_eq_conv pr_eval.enc.simps(1))
    then have "length E = 1"
      using c_prop is_get_one_def length_enc_correct
      by metis
    then show ?thesis by (simp add: length_Suc_conv)
  qed
next
  show "\<exists>eg. E = [eg] \<Longrightarrow> is_get_one \<lbrace>(f, x, y, Get E)\<rbrace>"
  proof -
    assume "\<exists>eg. E = [eg]"
    then obtain eg where E_prop: "E = [eg]" by auto
    have "is_get \<lbrace>(f, x, y, Get [eg])\<rbrace>"
      using is_get_correct by auto
    have "e_code \<lbrace>(f, x, y, Get [eg])\<rbrace> = \<lbrace>Get [eg]\<rbrace>"
      unfolding e_code_def using cqw_correct by auto
    then have "cpy (e_code \<lbrace>(f, x, y, Get [eg])\<rbrace>) = \<lbrace>[eg]\<rbrace>"
      using encode_etree_def by simp
    then have "length_enc (cpy (e_code \<lbrace>(f, x, y, Get [eg])\<rbrace>)) = 1"
      using length_enc_correct
      by (metis One_nat_def length_Cons list.size(3))
    then show ?thesis
      using is_get_correct is_get_one_def E_prop by simp
  qed
qed
lemma n2pr_is_get_one: "n2pr (\<lambda>x y. \<lbrace>is_get_one x\<rbrace>)"
  unfolding is_get_one_def
  using n2pr_is_get n2pr_length_enc n2pr_cpyI n2pr_e_code n2pr_and n2pr_eqI
  by simp

definition is_get_three :: "any \<Rightarrow> bool" where
  "is_get_three c \<equiv> is_get c \<and> length_enc (cpy (e_code c)) = 3"
lemma is_get_three_correct: "is_get_three \<lbrace>(f, x, y, Get E)\<rbrace> \<longleftrightarrow> (\<exists>e1 e2 e. E = [e1, e2, e])"
proof
  show "is_get_three \<lbrace>(f, x, y, Get E)\<rbrace> \<Longrightarrow> \<exists>e1 e2 e. E = [e1, e2, e]"
  proof -
    assume c_prop: "is_get_three \<lbrace>(f, x, y, Get E)\<rbrace>"
    have "cpy (e_code \<lbrace>(f, x, y, Get E)\<rbrace>) = \<lbrace>E\<rbrace>"
      unfolding e_code_def
      using cqw_correct encode_etree_def
      by (metis cpair_cpy_simp encode_list_nat map_eq_conv pr_eval.enc.simps(1))
    then have "length E = 3"
      using c_prop is_get_three_def length_enc_correct
      by metis
    then show "\<exists>e1 e2 e. E = [e1, e2, e]"
      by (metis (no_types, lifting) ext length_0_conv length_Suc_conv numeral_3_eq_3)
  qed
next
  show "\<exists>e1 e2 e. E = [e1, e2, e] \<Longrightarrow> is_get_three \<lbrace>(f, x, y, Get E)\<rbrace>"
  proof -
    assume "\<exists>e1 e2 e. E = [e1, e2, e]"
    then obtain e1 e2 e where E_prop: "E = [e1, e2, e]" by auto
    have "e_code \<lbrace>(f, x, y, Get [e1, e2, e])\<rbrace> = \<lbrace>Get [e1, e2, e]\<rbrace>"  
      unfolding e_code_def using cqw_correct by auto
    then have "cpy (e_code \<lbrace>(f, x, y, Get [e1, e2, e])\<rbrace>) = \<lbrace>[e1, e2, e]\<rbrace>"
      using encode_etree_def by simp
    then show ?thesis
      using is_get_three_def is_get_correct E_prop
      by (metis length_Cons length_enc_correct list.size(3) numeral_3_eq_3)
  qed
qed
lemma n2pr_is_get_three: "n2pr (\<lambda>x y. \<lbrace>is_get_three x\<rbrace>)"
  unfolding is_get_three_def
  using n2pr_is_get n2pr_length_enc n2pr_cpyI n2pr_e_code n2pr_and n2pr_eqI
  by simp

definition is_get_got :: "any \<Rightarrow> bool" where
  "is_get_got c \<equiv> is_get c \<and> length_enc (cpy (e_code c)) = 1 \<and> code_got (ext_ind (cpy (e_code c)) 0)"
lemma is_get_got_correct: "is_get_got \<lbrace>(f, x, y, Get E)\<rbrace> \<longleftrightarrow> (\<exists>r. E = [Got r])"
proof
  show "is_get_got \<lbrace>(f, x, y, Get E)\<rbrace> \<Longrightarrow> \<exists>r. E = [Got r]"
  proof -
    assume c_prop: "is_get_got \<lbrace>(f, x, y, Get E)\<rbrace>"
    have E_prop: "cpy (e_code \<lbrace>(f, x, y, Get E)\<rbrace>) = \<lbrace>E\<rbrace>"
      unfolding e_code_def
      using cqw_correct encode_etree_def
      by (metis cpair_cpy_simp encode_list_nat map_eq_conv pr_eval.enc.simps(1))
    then have "length E = 1"
      using c_prop is_get_got_def length_enc_correct by metis
    then obtain e where e_prop: "E = [e]"
      by (metis One_nat_def Suc_length_conv length_0_conv)
    have "ext_ind (cpy (e_code \<lbrace>(f, x, y, Get E)\<rbrace>)) 0 = \<lbrace>e\<rbrace>"
      using E_prop ext_ind_correct
      by (metis e_prop length_greater_0_conv list.distinct(1) nth_Cons_0)
    then have "\<exists>r. e = Got r"
      using code_got_correct c_prop is_get_got_def by fastforce
    then show ?thesis using e_prop by simp
  qed
next
  show "\<exists>r. E = [Got r] \<Longrightarrow> is_get_got \<lbrace>(f, x, y, Get E)\<rbrace>"
  proof -
    assume "\<exists>r. E = [Got r]"
    then obtain r where E_prop: "E = [Got r]" by auto
    have "e_code \<lbrace>(f, x, y, Get [Got r])\<rbrace> = \<lbrace>Get [Got r]\<rbrace>"
      unfolding e_code_def using cqw_correct by auto
    then have ext_got: "cpy (e_code \<lbrace>(f, x, y, Get [Got r])\<rbrace>) = \<lbrace>[Got r]\<rbrace>"
      using encode_etree_def by auto
    have "ext_ind (cpy (e_code \<lbrace>(f, x, y, Get [Got r])\<rbrace>)) 0 = \<lbrace>Got r\<rbrace>"
      using ext_got ext_ind_correct
      by (metis length_Cons nth_Cons_0 zero_less_Suc)
    moreover have "length_enc (cpy (e_code \<lbrace>(f, x, y, Get [Got r])\<rbrace>)) = 1"
      using is_get_one_correct is_get_one_def by blast
    ultimately show ?thesis
      unfolding is_get_got_def using code_got_correct is_get_correct E_prop by auto
  qed
qed
lemma n2pr_is_get_got: "n2pr (\<lambda>x y. \<lbrace>is_get_got x\<rbrace>)"
  unfolding is_get_got_def
  using n2pr_is_get n2pr_length_enc n2pr_cpyI n2pr_e_code n2pr_and n2pr_eqI
  by (simp add: code_got_def ext_ind_def n2pr_cpxI n2pr_opt_nth_enc n2pr_subI)

definition is_get_got_got :: "any \<Rightarrow> bool" where
  "is_get_got_got c \<equiv> is_get c \<and> length_enc (cpy (e_code c)) = 3
    \<and> code_got (ext_ind (cpy (e_code c)) 0)
    \<and> code_got (ext_ind (cpy (e_code c)) 1)"
lemma is_get_got_got_correct:
  "is_get_got_got \<lbrace>(f, x, y, Get E)\<rbrace> \<longleftrightarrow> (\<exists>r1 r2 e. E = [Got r1, Got r2, e])"
proof
  show "is_get_got_got \<lbrace>(f, x, y, Get E)\<rbrace> \<Longrightarrow> \<exists>r1 r2 e. E = [Got r1, Got r2, e]"
  proof -
    assume c_prop: "is_get_got_got \<lbrace>(f, x, y, Get E)\<rbrace>"
    have E_eq: "cpy (e_code \<lbrace>(f, x, y, Get E)\<rbrace>) = \<lbrace>E\<rbrace>"
      unfolding e_code_def
      using cqw_correct encode_etree_def
      by (metis cpair_cpy_simp encode_list_nat map_eq_conv pr_eval.enc.simps(1))
    then have E_len: "length E = 3"
      using c_prop is_get_got_got_def length_enc_correct by metis
    then obtain e1 e2 e where E_prop: "E = [e1, e2, e]"
      by (metis (lifting) ext length_0_conv length_Suc_conv numeral_3_eq_3)

    have "code_got \<lbrace>e1\<rbrace>"
      using E_prop c_prop unfolding is_get_got_got_def using E_eq ext_ind_correct
      by (metis length_Cons nth_Cons_0 zero_less_Suc)
    moreover have "code_got \<lbrace>e2\<rbrace>"
      using E_prop c_prop unfolding is_get_got_got_def using E_eq E_len ext_ind_correct
      by (metis One_nat_def nth_Cons_0 nth_Cons_Suc one_less_numeral_iff semiring_norm(77))
    ultimately show ?thesis using code_got_correct E_prop by auto
  qed
next
  show "\<exists>r1 r2 e. E = [Got r1, Got r2, e] \<Longrightarrow> is_get_got_got \<lbrace>(f, x, y, Get E)\<rbrace>"
  proof -
    assume "\<exists>r1 r2 e. E = [Got r1, Got r2, e]"
    then obtain r1 r2 e where E_prop: "E = [Got r1, Got r2, e]" by auto

    have "e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, e])\<rbrace> = \<lbrace>Get [Got r1, Got r2, e]\<rbrace>"
      unfolding e_code_def using cqw_correct by auto
    then have ext_got: "cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, e])\<rbrace>) = \<lbrace>[Got r1, Got r2, e]\<rbrace>"
      using encode_etree_def by auto
    have "ext_ind (cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, e])\<rbrace>)) 0 = \<lbrace>Got r1\<rbrace>"
      using ext_got ext_ind_correct
      by (metis length_Cons nth_Cons_0 zero_less_Suc)
    moreover have "ext_ind (cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, e])\<rbrace>)) 1 = \<lbrace>Got r2\<rbrace>"
      using ext_got ext_ind_correct
      by (metis One_nat_def length_Cons less_Suc_eq_0_disj nth_Cons_0 nth_Cons_Suc)
    moreover have "length_enc (cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, e])\<rbrace>)) = 3"
      using ext_got length_enc_correct
      by (metis length_Cons list.size(3) numeral_3_eq_3)
    ultimately show ?thesis
      unfolding is_get_got_got_def
      using code_got_correct is_get_correct E_prop
      by auto
  qed
qed
lemma n2pr_is_get_got_got: "n2pr (\<lambda>x y. \<lbrace>is_get_got_got x\<rbrace>)"
  unfolding is_get_got_got_def
  using n2pr_is_get n2pr_length_enc n2pr_cpyI n2pr_e_code n2pr_and n2pr_eqI
  by (simp add: code_got_def ext_ind_def n2pr_cpxI n2pr_opt_nth_enc n2pr_subI)

definition is_get_got_got_got :: "any \<Rightarrow> bool" where
  "is_get_got_got_got c \<equiv> is_get c \<and> length_enc (cpy (e_code c)) = 3
    \<and> code_got (ext_ind (cpy (e_code c)) 0)
    \<and> code_got (ext_ind (cpy (e_code c)) 1)
    \<and> code_got (ext_ind (cpy (e_code c)) 2)"
lemma is_get_got_got_got_correct:
  "is_get_got_got_got \<lbrace>(f, x, y, Get E)\<rbrace> \<longleftrightarrow> (\<exists>r1 r2 r. E = [Got r1, Got r2, Got r])"
proof
  show "is_get_got_got_got \<lbrace>(f, x, y, Get E)\<rbrace> \<Longrightarrow> \<exists>r1 r2 r. E = [Got r1, Got r2, Got r]"
  proof -
    assume c_prop: "is_get_got_got_got \<lbrace>(f, x, y, Get E)\<rbrace>"
    have E_eq: "cpy (e_code \<lbrace>(f, x, y, Get E)\<rbrace>) = \<lbrace>E\<rbrace>"
      unfolding e_code_def
      using cqw_correct encode_etree_def
      by (metis cpair_cpy_simp encode_list_nat map_eq_conv pr_eval.enc.simps(1))
    then have E_len: "length E = 3"
      using c_prop is_get_got_got_got_def length_enc_correct by metis
    then obtain e1 e2 e where E_prop: "E = [e1, e2, e]"
      by (metis (lifting) ext length_0_conv length_Suc_conv numeral_3_eq_3)

    have "code_got \<lbrace>e1\<rbrace>"
      using E_prop c_prop unfolding is_get_got_got_got_def using E_eq ext_ind_correct
      by (metis length_Cons nth_Cons_0 zero_less_Suc)
    moreover have "code_got \<lbrace>e2\<rbrace>"
      using E_prop c_prop unfolding is_get_got_got_got_def using E_eq E_len ext_ind_correct
      by (metis One_nat_def nth_Cons_0 nth_Cons_Suc one_less_numeral_iff semiring_norm(77))
    moreover have "code_got \<lbrace>e\<rbrace>"
      using E_prop c_prop unfolding is_get_got_got_got_def using E_eq E_len ext_ind_correct
      by (metis One_nat_def Suc_1 lessI nth_Cons_0 nth_Cons_Suc numeral_3_eq_3)
    ultimately show ?thesis using code_got_correct E_prop by auto
  qed
next
  show "\<exists>r1 r2 r. E = [Got r1, Got r2, Got r] \<Longrightarrow> is_get_got_got_got \<lbrace>(f, x, y, Get E)\<rbrace>"
  proof -
    assume "\<exists>r1 r2 r. E = [Got r1, Got r2, Got r]"
    then obtain r1 r2 r where E_prop: "E = [Got r1, Got r2, Got r]" by auto

    have "e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, Got r])\<rbrace> = \<lbrace>Get [Got r1, Got r2, Got r]\<rbrace>"
      unfolding e_code_def using cqw_correct by auto
    then have ext_got: "cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, Got r])\<rbrace>) = \<lbrace>[Got r1, Got r2, Got r]\<rbrace>"
      using encode_etree_def by auto
    have "ext_ind (cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, Got r])\<rbrace>)) 0 = \<lbrace>Got r1\<rbrace>"
      using ext_got ext_ind_correct
      by (metis length_Cons nth_Cons_0 zero_less_Suc)
    moreover have "ext_ind (cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, Got r])\<rbrace>)) 1 = \<lbrace>Got r2\<rbrace>"
      using ext_got ext_ind_correct
      by (metis One_nat_def length_Cons less_Suc_eq_0_disj nth_Cons_0 nth_Cons_Suc)
    moreover have "ext_ind (cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, Got r])\<rbrace>)) 2 = \<lbrace>Got r\<rbrace>"
      using ext_got ext_ind_correct
      by (metis One_nat_def Suc_1 length_Cons lessI list.size(3) nth_Cons_0 nth_Cons_Suc)
    moreover have "length_enc (cpy (e_code \<lbrace>(f, x, y, Get [Got r1, Got r2, Got r])\<rbrace>)) = 3"
      using ext_got length_enc_correct
      by (metis length_Cons list.size(3) numeral_3_eq_3)
    ultimately show ?thesis
      unfolding is_get_got_got_got_def
      using code_got_correct is_get_correct E_prop
      by auto
  qed
qed
lemma n2pr_is_get_got_got_got: "n2pr (\<lambda>x y. \<lbrace>is_get_got_got_got x\<rbrace>)"
  unfolding is_get_got_got_got_def
  using n2pr_is_get n2pr_length_enc n2pr_cpyI n2pr_e_code n2pr_and n2pr_eqI
  by (simp add: code_got_def ext_ind_def n2pr_cpxI n2pr_opt_nth_enc n2pr_subI)

(* helper functions for return values *)
definition prSub_g :: "any \<Rightarrow> any" where
  "prSub_g c \<equiv> ctx (cpy (f_code c))"
lemma prSub_g_correct: "prSub_g \<lbrace>(prSub g h1 h2, x, y, e)\<rbrace> = \<lbrace>g\<rbrace>"
  unfolding prSub_g_def f_code_def cqx_correct
proof -
  have "\<lbrace>prSub g h1 h2\<rbrace> = \<langle>Suc 0, pric g, pric h1, pric h2\<rangle>"
    using encode_pridx_def by fastforce
  then have "cpy \<lbrace>prSub g h1 h2\<rbrace> = \<langle>pric g, pric h1, pric h2\<rangle>"
    by (simp add: encode_prod_def)
  then have "ctx (cpy \<lbrace>prSub g h1 h2\<rbrace>) = \<lbrace>pric g\<rbrace>"
    by force
  then show "ctx (cpy \<lbrace>prSub g h1 h2\<rbrace>) = \<lbrace>g\<rbrace>"
    by (simp add: encode_pridx_def)
qed
lemma n2pr_prSub_g: "n2pr (\<lambda>x y. prSub_g x)"
  unfolding prSub_g_def ctx_def using n2pr_cpxI n2pr_cpyI n2pr_f_code by simp

definition prSub_h1 :: "any \<Rightarrow> any" where
  "prSub_h1 c \<equiv> cty (cpy (f_code c))"
lemma prSub_h1_correct: "prSub_h1 \<lbrace>(prSub g h1 h2, x, y, e)\<rbrace> = \<lbrace>h1\<rbrace>"
  unfolding prSub_h1_def f_code_def cqx_correct
proof -
  have "\<lbrace>prSub g h1 h2\<rbrace> = \<langle>Suc 0, pric g, pric h1, pric h2\<rangle>"
    by (simp add: encode_pridx_def)
  then have "cpy \<lbrace>prSub g h1 h2\<rbrace> = \<langle>pric g, pric h1, pric h2\<rangle>"
    by (simp add: encode_prod_def)
  then have "cty (cpy \<lbrace>prSub g h1 h2\<rbrace>) = \<lbrace>pric h1\<rbrace>"
    by force
  then show "cty (cpy \<lbrace>prSub g h1 h2\<rbrace>) = \<lbrace>h1\<rbrace>"
    by (simp add: encode_pridx_def)
qed
lemma n2pr_prSub_h1: "n2pr (\<lambda>x y. prSub_h1 x)"
  unfolding prSub_h1_def cty_def using n2pr_cpxI n2pr_cpyI n2pr_f_code by simp

definition prSub_h2 :: "any \<Rightarrow> any" where
  "prSub_h2 c \<equiv> ctz (cpy (f_code c))"
lemma prSub_h2_correct: "prSub_h2 \<lbrace>(prSub g h1 h2, x, y, e)\<rbrace> = \<lbrace>h2\<rbrace>"
  unfolding prSub_h2_def f_code_def cqx_correct
proof -
  have "\<lbrace>prSub g h1 h2\<rbrace> = \<langle>Suc 0, pric g, pric h1, pric h2\<rangle>"
    by (simp add: encode_pridx_def)
  then have "cpy \<lbrace>prSub g h1 h2\<rbrace> = \<langle>pric g, pric h1, pric h2\<rangle>"
    by (simp add: encode_prod_def)
  moreover have "ctz \<lbrace>(pric g, pric h1, pric h2)\<rbrace> = \<lbrace>pric h2\<rbrace>"
    using ctz_def encode_prod_def
    by (metis (no_types, opaque_lifting) cpair_cpy_simp cqw_correct prod.collapse)
  ultimately show "ctz (cpy \<lbrace>prSub g h1 h2\<rbrace>) = \<lbrace>h2\<rbrace>"
    by (simp add: encode_pridx_def)
qed
lemma n2pr_prSub_h2: "n2pr (\<lambda>x y. prSub_h2 x)"
  unfolding prSub_h2_def ctz_def using n2pr_cpxI n2pr_cpyI n2pr_f_code by simp

definition prRec_g :: "any \<Rightarrow> any" where
  "prRec_g c \<equiv> ctx (cpy (f_code c))"
lemma prRec_g_correct: "prRec_g \<lbrace>(prRec g h h', x, y, e)\<rbrace> = \<lbrace>g\<rbrace>"
  unfolding prRec_g_def f_code_def cqx_correct
proof -
  have "\<lbrace>prRec g h h'\<rbrace> = \<langle>Suc (Suc 0), pric g, pric h, pric h'\<rangle>"
    by (simp add: encode_pridx_def)
  then have "cpy \<lbrace>prRec g h h'\<rbrace> = \<langle>pric g, pric h, pric h'\<rangle>"
    by (simp add: encode_prod_def)
  then have "ctx (cpy \<lbrace>prRec g h h'\<rbrace>) = \<lbrace>pric g\<rbrace>"
    by simp
  then show "ctx (cpy \<lbrace>prRec g h h'\<rbrace>) = \<lbrace>g\<rbrace>"
    by (simp add: encode_pridx_def)
qed
lemma n2pr_prRec_g: "n2pr (\<lambda>x y. prRec_g x)"
  unfolding prRec_g_def ctx_def using n2pr_cpxI n2pr_cpyI n2pr_f_code by simp

definition prRec_h :: "any \<Rightarrow> any" where
  "prRec_h c \<equiv> cty (cpy (f_code c))"
lemma prRec_h_correct: "prRec_h \<lbrace>(prRec g h1 h2, x, y, e)\<rbrace> = \<lbrace>h1\<rbrace>"
  unfolding prRec_h_def f_code_def cqx_correct
proof -
  have "\<lbrace>prRec g h1 h2\<rbrace> = \<langle>Suc (Suc 0), pric g, pric h1, pric h2\<rangle>"
    by (simp add: encode_pridx_def)
  then have "cpy \<lbrace>prRec g h1 h2\<rbrace> = \<langle>pric g, pric h1, pric h2\<rangle>"
    by (simp add: encode_prod_def)
  then have "cty (cpy \<lbrace>prRec g h1 h2\<rbrace>) = \<lbrace>pric h1\<rbrace>"
    by simp
  then show "cty (cpy \<lbrace>prRec g h1 h2\<rbrace>) = \<lbrace>h1\<rbrace>"
    by (simp add: encode_pridx_def)
qed
lemma n2pr_prRec_h: "n2pr (\<lambda>x y. prRec_h x)"
  unfolding prRec_h_def cty_def using n2pr_cpxI n2pr_cpyI n2pr_f_code by simp

definition prRec_h' :: "any \<Rightarrow> any" where
  "prRec_h' c \<equiv> ctz (cpy (f_code c))"
lemma prRec_h'_correct: "prRec_h' \<lbrace>(prRec g h h', x, y, e)\<rbrace> = \<lbrace>h'\<rbrace>"
  unfolding prRec_h'_def f_code_def cqx_correct
proof -
  have "\<lbrace>prRec g h h'\<rbrace> = \<langle>Suc (Suc 0), pric g, pric h, pric h'\<rangle>"
    by (simp add: encode_pridx_def)
  then have "cpy \<lbrace>prRec g h h'\<rbrace> = \<langle>pric g, pric h, pric h'\<rangle>"
    by (simp add: encode_prod_def)
  moreover have "ctz \<lbrace>(pric g, pric h, pric h')\<rbrace> = \<lbrace>pric h'\<rbrace>"
    using ctz_def encode_prod_def
    by (metis (no_types, opaque_lifting) cpair_cpy_simp cqw_correct prod.collapse)
  ultimately show "ctz (cpy \<lbrace>prRec g h h'\<rbrace>) = \<lbrace>h'\<rbrace>"
    by (simp add: encode_pridx_def)
qed
lemma n2pr_prRec_h': "n2pr (\<lambda>x y. prRec_h' x)"
  unfolding prRec_h'_def ctz_def using n2pr_cpxI n2pr_cpyI n2pr_f_code by simp

definition etree_ind :: "any \<Rightarrow> nat \<Rightarrow> any" where
  "etree_ind c i \<equiv> ext_ind (cpy (e_code c)) i"
lemma etree_ind_correct: "i < length e \<Longrightarrow> etree_ind \<lbrace>(f, x, y, Get e)\<rbrace> i = \<lbrace>e ! i\<rbrace>"
  unfolding etree_ind_def e_code_def
  using cqw_correct ext_ind_correct
  by (metis cpair_cpy_simp encode_etree_def encode_list_nat map_eq_conv pr_eval.enc.simps(1))
lemma n2pr_etree_ind: "n2pr etree_ind"
  unfolding etree_ind_def
  using n2pr_ext_ind n2pr_cpyI n2pr_e_code n2pr_comp_subI
  by force

definition got_value :: "any \<Rightarrow> any" where
  "got_value e \<equiv> cpy e"
lemma got_value_correct: "got_value \<lbrace>Got r\<rbrace> = r"
  unfolding got_value_def by (simp add: encode_etree_def)
lemma n2pr_got_value: "n2pr (\<lambda>x y. got_value x)"
  unfolding got_value_def using n2pr_cpyI by simp

definition rif_enc :: "any \<Rightarrow> any \<Rightarrow> nat" where
  "rif_enc f c = (
    if f = 0 then 0
    else if f = 2 then Suc (cpx c)
    else if f = 5 then cpx c
    else if f = 9 then cpy c
    else undefined
  )"
lemma rif_enc_correct: "rif_enc \<lbrace>prInit (i::rifidx)\<rbrace> \<lbrace>(x, y)\<rbrace> = rif i x y"
proof (cases i)
  case i_zero: rInit0
  have code_zero: "\<lbrace>rInit0\<rbrace> = 0"
    by (simp add: encode_grifc_def)
  have "\<lbrace>prInit i\<rbrace> = 0"
    unfolding i_zero encode_pridx_def pric.simps(1) code_zero encode_prod_def cpair_def
    by simp
  then have "rif_enc \<lbrace>prInit i\<rbrace> \<lbrace>(x, y)\<rbrace> = 0"
    using rif_enc_def by simp
  then show ?thesis using i_zero by simp
next
  case i_suc: rInitS
  have code_suc: "\<lbrace>rInitS\<rbrace> = 1"
    by (simp add: encode_grifc_def)
  have "\<lbrace>prInit i\<rbrace> = 2"
    unfolding i_suc encode_pridx_def pric.simps(1) code_suc encode_prod_def cpair_def
    by simp
  then have "rif_enc \<lbrace>prInit i\<rbrace> \<lbrace>(x, y)\<rbrace> = Suc x"
    using rif_enc_def
    by (simp add: encode_prod_def)
  then show ?thesis using i_suc by simp
next
  case i_left: rInitL
  have code_left: "\<lbrace>rInitL\<rbrace> = 2"
    by (simp add: encode_grifc_def)
  have "\<lbrace>prInit i\<rbrace> = 5"
    unfolding i_left encode_pridx_def pric.simps(1) code_left encode_prod_def cpair_def
    by simp
  then have "rif_enc \<lbrace>prInit i\<rbrace> \<lbrace>(x, y)\<rbrace> = x"
    using rif_enc_def
    by (simp add: encode_prod_def)
  then show ?thesis using i_left by simp
next
  case i_right: rInitR
  have code_right: "\<lbrace>rInitR\<rbrace> = 3"
    by (simp add: encode_grifc_def)
  have "\<lbrace>prInit i\<rbrace> = 9"
    unfolding i_right encode_pridx_def pric.simps(1) code_right encode_prod_def cpair_def
    by simp
  then have "rif_enc \<lbrace>prInit i\<rbrace> \<lbrace>(x, y)\<rbrace> = y"
    using rif_enc_def
    by (simp add: encode_prod_def)
  then show ?thesis using i_right by simp
qed
lemma n2pr_rif_enc: "n2pr rif_enc"
  unfolding rif_enc_def using n2pr_Suc n2pr_cpxI n2pr_cpyI n2pr_if by auto

(* inequalities for showing that `ev_enc` is correctly defined *)
lemma c_code: "\<lbrace>(f_code c, x_code c, y_code c, e_code c)\<rbrace> = c"
  unfolding f_code_def x_code_def y_code_def e_code_def
  using cqx_def cqx_correct cqy_def cqy_correct cqz_def cqz_correct cqw_def cqw_correct
  using encode_prod_enc encode_nat_def
  by (smt (verit, ccfv_threshold) cpair_inv)

lemma prSub_g_lt: "is_prSub c \<Longrightarrow> prSub_g c < f_code c"
  unfolding is_prSub_def prSub_g_def f_code_def ctx_def cqx_def
  by (metis cpair_inv cpair_x_mono cpair_yle cpx_le dual_order.strict_trans2 less_one)

lemma prSub_h1_lt: "is_prSub c \<Longrightarrow> prSub_h1 c < f_code c"
  unfolding is_prSub_def prSub_h1_def f_code_def cty_def cqx_def
  by (metis cpair_inv cpair_x_mono cpair_yle cpx_le dual_order.strict_trans2 less_one)

lemma prSub_h2_lt: "is_prSub c \<Longrightarrow> prSub_h2 c < f_code c"
  unfolding is_prSub_def prSub_h2_def f_code_def ctz_def cqx_def
  by (metis cpair_inv cpair_x_mono cpair_yle dual_order.strict_trans2 less_one)

lemma prRec_g_lt: "is_prRec c \<Longrightarrow> prRec_g c < f_code c"
  unfolding is_prRec_def prRec_g_def f_code_def ctx_def cqx_def
  by (metis Suc_1 cpair_inv cpair_x_mono cpair_yle cpx_le dual_order.strict_trans2 lessI)

lemma prRec_h_lt: "is_prRec c \<Longrightarrow> prRec_h c < f_code c"
  unfolding is_prRec_def prRec_h_def f_code_def cty_def cqx_def
  by (metis Suc_1 cpair_inv cpair_x_mono cpair_yle cpx_le dual_order.strict_trans2 lessI)

lemma prRec_h'_lt: "is_prRec c \<Longrightarrow> prRec_h' c < f_code c"
  unfolding is_prRec_def prRec_h'_def f_code_def ctz_def cqx_def
  by (metis Suc_1 cpair_inv cpair_x_mono cpair_yle dual_order.strict_trans2 lessI)

lemma is_get_one_code:
  "is_get_one c \<Longrightarrow> e_code c = \<langle>0, \<lbrace>[etree_ind c 0]\<rbrace>\<rangle>"
proof -
  assume is_get_one_c: "is_get_one c"
  define e_list::"nat list" where e_list_prop: "e_list = decode (cpy (e_code c))"
  have "length e_list = 1"
    using is_get_one_c length_enc_correct
    unfolding is_get_one_def e_list_prop
    using encode_decode_bij
    by metis
  then obtain e where e_prop: "e_list = [e]"
    by (metis One_nat_def length_0_conv length_Suc_conv)
  then have "e_code c = \<langle>0, \<lbrace>[e]\<rbrace>\<rangle>"
    using is_get_one_c
    unfolding is_get_one_def is_get_def code_get_def
    using e_list_prop
    by (metis cpair_inv encode_decode_bij)
  moreover have "etree_ind c 0 = e"
    unfolding etree_ind_def
    using ext_ind_def ext_ind_correct e_list_prop e_prop
    by (metis encode_decode_bij encode_nat_def length_greater_0_conv list.distinct(1) nth_Cons_0)
  ultimately show ?thesis by simp
qed

lemma is_get_three_code:
  "is_get_three c \<Longrightarrow> e_code c = \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1, etree_ind c 2]\<rbrace>\<rangle>"
proof -
  assume is_get_three_c: "is_get_three c"

  define e_list::"nat list" where e_list_prop: "e_list = decode (cpy (e_code c))"
  have "length e_list = 3"
    using is_get_three_c length_enc_correct
    unfolding is_get_three_def e_list_prop
    using encode_decode_bij
    by metis
  then obtain e1 e2 e where e_prop: "e_list = [e1, e2, e]"
    by (metis (no_types, lifting) ext Suc_length_conv length_0_conv numeral_3_eq_3)
  then have "e_code c = \<langle>0, \<lbrace>[e1, e2, e]\<rbrace>\<rangle>"
    using is_get_three_c
    unfolding is_get_three_def is_get_def code_get_def
    using e_list_prop
    by (metis cpair_inv encode_decode_bij)
  moreover have "etree_ind c 0 = e1"
    unfolding etree_ind_def
    using ext_ind_def ext_ind_correct e_list_prop e_prop encode_nat_def
    by (metis encode_decode_bij length_greater_0_conv list.distinct(1) nth_Cons_0)
  moreover have "etree_ind c 1 = e2"
    unfolding etree_ind_def
    using ext_ind_def ext_ind_correct e_list_prop e_prop encode_nat_def
    by (metis One_nat_def encode_decode_bij length_Cons less_Suc_eq_0_disj nth_Cons_0 nth_Cons_Suc)
  moreover have "etree_ind c 2 = e"
    unfolding etree_ind_def
    using ext_ind_def ext_ind_correct e_list_prop e_prop encode_nat_def
    by (metis One_nat_def Suc_1 encode_decode_bij length_Cons lessI list.size(3) nth_Cons_0 nth_Cons_Suc)
  ultimately show ?thesis by simp
qed

lemma "code_got ce \<Longrightarrow> ce = \<lbrace>Got (cpy ce)\<rbrace>"
  unfolding code_got_def encode_etree_def enc.simps(2)
  using cpair_inv
  by metis

lemma is_get_got_got_code:
  "is_get_got_got c
    \<Longrightarrow> e_code c = \<langle>0, \<lbrace>[\<lbrace>Got (got_value (etree_ind c 0))\<rbrace>, \<lbrace>Got (got_value (etree_ind c 1))\<rbrace>, etree_ind c 2]\<rbrace>\<rangle>"
proof -
  assume is_get_got_got_c: "is_get_got_got c"
  then have "e_code c = \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1, etree_ind c 2]\<rbrace>\<rangle>"
    using is_get_three_code
    by (simp add: is_get_three_def is_get_got_got_def)
  moreover have "etree_ind c 0 = \<lbrace>Got (got_value (etree_ind c 0))\<rbrace>"
    using is_get_got_got_c
    unfolding is_get_got_got_def code_got_def got_value_def encode_etree_def enc.simps(2)
    by (metis cpair_inv etree_ind_def)
  moreover have "etree_ind c 1 = \<lbrace>Got (got_value (etree_ind c 1))\<rbrace>"
    using is_get_got_got_c
    unfolding is_get_got_got_def code_got_def got_value_def encode_etree_def enc.simps(2)
    by (metis cpair_inv etree_ind_def)
  ultimately show ?thesis by simp
qed

lemma sub_get_got_got_code:
  "is_prSub c \<Longrightarrow> is_get_got_got c
      \<Longrightarrow> \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace> < c"
proof -
  assume is_sub_c: "is_prSub c"
    and is_get_got_got_c: "is_get_got_got c"

  define g where "g \<equiv> prSub_g c"
  define r1 where "r1 \<equiv> got_value (etree_ind c 0)"
  define r2 where "r2 \<equiv> got_value (etree_ind c 1)"
  define eg where "eg \<equiv> etree_ind c 2"
  define f where "f \<equiv> f_code c"
  define x where "x \<equiv> x_code c"
  define y where "y \<equiv> y_code c"
  define e where "e \<equiv> e_code c"

  have "\<lbrace>(g, r1, r2, eg)\<rbrace> \<le> \<lbrace>(g, x, y, \<lbrace>(r1, r2, eg)\<rbrace>)\<rbrace>"
  proof -
    have "\<lbrace>(g, r1, r2, eg)\<rbrace> = \<lbrace>(g, \<lbrace>(r1, r2, eg)\<rbrace>)\<rbrace>"
      by (simp add: encode_prod_def)
    also have "... \<le> \<lbrace>(g, x, \<lbrace>(r1, r2, eg)\<rbrace>)\<rbrace>"
      by (simp add: cpair_y_le encode_prod_def)
    also have "... \<le> \<lbrace>(g, x, y, \<lbrace>(r1, r2, eg)\<rbrace>)\<rbrace>"
      by (simp add: cpair_y_le encode_prod_def)
    finally show ?thesis by simp
  qed
  moreover have "\<lbrace>(r1, r2, eg)\<rbrace> \<le> e"
  proof -
    have "\<lbrace>(r1, r2, eg)\<rbrace> \<le> \<lbrace>[r1, r2, eg]\<rbrace>"
      using encode_list.simps encode_prod_enc encode_nat_def
      by (simp add: cpair_y_le encode_prod_def le_Suc_eq)
    also have "... \<le> \<lbrace>[\<lbrace>Got r1\<rbrace>, r2, eg]\<rbrace>"
      unfolding encode_etree_def enc.simps(2)
      by (simp add: cpair_x_le encode_prod_def)
    also have "... \<le> \<lbrace>[\<lbrace>Got r1\<rbrace>, \<lbrace>Got r2\<rbrace>, eg]\<rbrace>"
      unfolding encode_etree_def enc.simps(2)
      by (simp add: cpair_x_le cpair_y_le encode_prod_def)
    also have "... \<le> \<langle>0, \<lbrace>[\<lbrace>Got r1\<rbrace>, \<lbrace>Got r2\<rbrace>, eg]\<rbrace>\<rangle>"
      by simp
    finally have "\<lbrace>(r1, r2, eg)\<rbrace> \<le> e"
      using is_get_got_got_c is_get_got_got_code r1_def r2_def eg_def e_def
      by simp
    then show ?thesis by simp
  qed
  ultimately have "\<lbrace>(g, r1, r2, eg)\<rbrace> \<le> \<lbrace>(g, x, y, e)\<rbrace>"
    unfolding cpair_y_le encode_prod_def
    using cpair_y_le encode_nat_def
    by (metis order_trans split_pairs)
  also have "... < \<lbrace>(f, x, y, e)\<rbrace>"
    unfolding g_def f_def
    using is_sub_c prSub_g_lt encode_prod_enc
    by (simp add: cpair_x_mono encode_prod_def)
  finally show ?thesis
    by (simp add: f_def g_def r1_def r2_def eg_def x_def y_def e_def c_code)
qed

lemma sub_get_three_code:
  "is_prSub c \<Longrightarrow> is_get_three c
    \<Longrightarrow> \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace> < c
        \<and> \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace> < c"
proof -
  assume is_sub_c: "is_prSub c"
    and is_get_three_c: "is_get_three c"

  define h1 where "h1 \<equiv> prSub_h1 c"
  define h2 where "h2 \<equiv> prSub_h2 c"
  define e1 where "e1 \<equiv> etree_ind c 0"
  define e2 where "e2 \<equiv> etree_ind c 1"
  define eg where "eg \<equiv> etree_ind c 2"
  define f where "f \<equiv> f_code c"
  define x where "x \<equiv> x_code c"
  define y where "y \<equiv> y_code c"
  define e where "e \<equiv> e_code c"

  have e_prop: "e = \<langle>0, \<lbrace>[e1, e2, eg]\<rbrace>\<rangle>"
    using is_get_three_c is_get_three_code
    by (simp add: e_def e1_def e2_def eg_def)
  then have "e1 \<le> e"
    by (metis (mono_tags, lifting) cpair_y_le_z encode_list.simps(2) encode_nat_def encode_prod_x_le
        le_trans linorder_le_cases not_less_eq_eq)
  then have "\<lbrace>(x, y, e1)\<rbrace> \<le> \<lbrace>(x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def)
  then have "\<lbrace>(h1, x, y, e1)\<rbrace> \<le> \<lbrace>(h1, x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def)
  also have "... = \<lbrace>(h1, \<lbrace>(x, y, e)\<rbrace>)\<rbrace>"
    by (simp add: encode_prod_def)
  also have "... < \<lbrace>(f, \<lbrace>(x, y, e)\<rbrace>)\<rbrace>"
    unfolding h1_def f_def
    using is_sub_c prSub_h1_lt cpair_x_mono
    by (simp add: encode_prod_def)
  finally have first_ineq: "\<lbrace>(h1, x, y, e1)\<rbrace> < \<lbrace>(f, x, y, e)\<rbrace>"
    by (simp add: encode_prod_def)

  have "e2 \<le> e"
    using e_prop
    by (smt (verit, best) cpair_y_le_z encode_list.simps(2) encode_nat_def encode_prod_def
        encode_prod_x_le le_trans linorder_le_cases not_less_eq_eq prod.sel(2))
  then have "\<lbrace>(x, y, e2)\<rbrace> \<le> \<lbrace>(x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def)
  then have "\<lbrace>(h2, x, y, e2)\<rbrace> \<le> \<lbrace>(h2, x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def)
  also have "... = \<lbrace>(h2, \<lbrace>(x, y, e)\<rbrace>)\<rbrace>"
    by (simp add: encode_prod_def)
  also have "... < \<lbrace>(f, \<lbrace>(x, y, e)\<rbrace>)\<rbrace>"
    unfolding h2_def f_def
    using is_sub_c prSub_h2_lt cpair_x_mono
    by (simp add: encode_prod_def)
  finally have second_ineq: "\<lbrace>(h2, x, y, e2)\<rbrace> < \<lbrace>(f, x, y, e)\<rbrace>"
    by (simp add: encode_prod_def)

  show ?thesis
    using first_ineq second_ineq c_code
    by (simp add: f_def x_def y_def e_def e1_def e2_def h1_def h2_def)
qed

lemma rec_get_one_code:
  "is_prRec c \<Longrightarrow> is_get_one c \<Longrightarrow> \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace> < c"
proof -
  assume is_rec_c: "is_prRec c"
    and is_get_one_c: "is_get_one c"

  define g where "g \<equiv> prRec_g c"
  define e1 where "e1 \<equiv> etree_ind c 0"
  define f where "f \<equiv> f_code c"
  define x where "x \<equiv> x_code c"
  define y where "y \<equiv> y_code c"
  define e where "e \<equiv> e_code c"

  have "e = \<langle>0, \<lbrace>[e1]\<rbrace>\<rangle>"
    using is_get_one_c is_get_one_code
    by (simp add: e_def e1_def)
  then have "e1 \<le> e"
    by (metis cpair_def encode_list.simps(2) encode_nat_def encode_prod_x_le le_Suc_eq trans_le_add2)
  then have "\<lbrace>(0::nat, e1)\<rbrace> \<le> \<lbrace>(y, e)\<rbrace>"
    using cpair_y_le encode_prod_def encode_nat_def
    by (metis cpair_x_le le0 le_trans split_pairs2)
  then have "\<lbrace>(x, 0::nat, e1)\<rbrace> \<le> \<lbrace>(x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def)
  then have "\<lbrace>(g, x, 0::nat, e1)\<rbrace> \<le> \<lbrace>(g, x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def)
  also have "... < \<lbrace>(f, x, y, e)\<rbrace>"
    unfolding g_def f_def
    using is_rec_c prRec_g_lt cpair_x_mono
    by (simp add: encode_prod_def)
  finally show ?thesis
    by (simp add: c_code g_def x_def y_def e_def e1_def f_def)
qed

lemma rec_get_got_got_code:
  "is_prRec c \<Longrightarrow> is_get_got_got c
    \<Longrightarrow> \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace> < c"
proof -
  assume is_rec_c: "is_prRec c"
    and is_get_got_got_c: "is_get_got_got c"

  define h where "h \<equiv> prRec_h c"
  define r1 where "r1 \<equiv> got_value (etree_ind c 0)"
  define r2 where "r2 \<equiv> got_value (etree_ind c 1)"
  define eh where "eh \<equiv> etree_ind c 2"
  define f where "f \<equiv> f_code c"
  define x where "x \<equiv> x_code c"
  define y where "y \<equiv> y_code c"
  define e where "e \<equiv> e_code c"

  have "\<lbrace>(h, r1, r2, eh)\<rbrace> \<le> \<lbrace>(h, x, y, \<lbrace>(r1, r2, eh)\<rbrace>)\<rbrace>"
  proof -
    have "\<lbrace>(h, r1, r2, eh)\<rbrace> = \<lbrace>(h, \<lbrace>(r1, r2, eh)\<rbrace>)\<rbrace>"
      by (simp add: encode_prod_def)
    also have "... \<le> \<lbrace>(h, x, \<lbrace>(r1, r2, eh)\<rbrace>)\<rbrace>"
      by (simp add: cpair_y_le encode_prod_def)
    also have "... \<le> \<lbrace>(h, x, y, \<lbrace>(r1, r2, eh)\<rbrace>)\<rbrace>"
      by (simp add: cpair_y_le encode_prod_def)
    finally show ?thesis by simp
  qed
  moreover have "\<lbrace>(r1, r2, eh)\<rbrace> \<le> e"
  proof -
    have "\<lbrace>(r1, r2, eh)\<rbrace> \<le> \<lbrace>[r1, r2, eh]\<rbrace>"
      using encode_list.simps encode_prod_enc encode_nat_def
      by (simp add: cpair_y_le encode_prod_def le_Suc_eq)
    also have "... \<le> \<lbrace>[\<lbrace>Got r1\<rbrace>, r2, eh]\<rbrace>"
      unfolding encode_etree_def enc.simps(2)
      by (simp add: cpair_x_le encode_prod_def)
    also have "... \<le> \<lbrace>[\<lbrace>Got r1\<rbrace>, \<lbrace>Got r2\<rbrace>, eh]\<rbrace>"
      unfolding encode_etree_def enc.simps(2)
      by (simp add: cpair_x_le cpair_y_le encode_prod_def)
    also have "... \<le> \<langle>0, \<lbrace>[\<lbrace>Got r1\<rbrace>, \<lbrace>Got r2\<rbrace>, eh]\<rbrace>\<rangle>"
      by simp
    finally have "\<lbrace>(r1, r2, eh)\<rbrace> \<le> e"
      using is_get_got_got_c is_get_got_got_code r1_def r2_def eh_def e_def
      by simp
    then show ?thesis by simp
  qed
  ultimately have "\<lbrace>(h, r1, r2, eh)\<rbrace> \<le> \<lbrace>(h, x, y, e)\<rbrace>"
    unfolding cpair_y_le encode_prod_def
    using cpair_y_le encode_nat_def
    by (metis order_trans split_pairs)
  also have "... < \<lbrace>(f, x, y, e)\<rbrace>"
    unfolding h_def f_def
    using is_rec_c prRec_h_lt encode_prod_enc
    by (simp add: cpair_x_mono encode_prod_def)
  finally show ?thesis
    by (simp add: f_def h_def r1_def r2_def eh_def x_def y_def e_def c_code)
qed

lemma rec_get_three_code:
  "is_prRec c \<Longrightarrow> y_code c > 0 \<Longrightarrow> is_get_three c
    \<Longrightarrow> \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace> < c
        \<and> \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace> < c"
proof -
  assume is_rec_c: "is_prRec c"
    and y_code_suc: "y_code c > 0"
    and is_get_three_c: "is_get_three c"

  define h' where "h' \<equiv> prRec_h' c"
  define e1 where "e1 \<equiv> etree_ind c 0"
  define e2 where "e2 \<equiv> etree_ind c 1"
  define eh where "eh \<equiv> etree_ind c 2"
  define f where "f \<equiv> f_code c"
  define x where "x \<equiv> x_code c"
  define y where "y \<equiv> y_code c"
  define e where "e \<equiv> e_code c"

  have e_prop: "e = \<langle>0, \<lbrace>[e1, e2, eh]\<rbrace>\<rangle>"
    using is_get_three_c is_get_three_code
    by (simp add: e_def e1_def e2_def eh_def)
  have e1_le_e: "e1 \<le> e"
    using e_prop
    by (metis (mono_tags, lifting) cpair_y_le_z encode_list.simps(2) encode_nat_def encode_prod_x_le
        le_trans linorder_le_cases not_less_eq_eq)
  have e2_le_e: "e2 \<le> e"
    using e_prop
    by (smt (verit, best) cpair_y_le_z encode_list.simps(2) encode_nat_def encode_prod_def
        encode_prod_x_le le_trans linorder_le_cases not_less_eq_eq prod.sel(2))

  have "\<lbrace>(h', x, y - 1, e1)\<rbrace> \<le> \<lbrace>(h', x, y, e1)\<rbrace>"
    by (simp add: cpair_x_le cpair_y_le encode_prod_def)
  also have "... \<le> \<lbrace>(h', x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def e1_le_e)
  also have "... < \<lbrace>(f, x, y, e)\<rbrace>"
    unfolding h'_def f_def
    using prRec_h'_lt is_rec_c
    by (simp add: cpair_x_mono encode_prod_def)
  finally have first_ineq: "\<lbrace>(h', x, y - 1, e1)\<rbrace> < \<lbrace>(f, x, y, e)\<rbrace>"
    by simp

  have "\<lbrace>(f, x, y - 1, e2)\<rbrace> = \<lbrace>(f, x, \<lbrace>(y - 1, e2)\<rbrace>)\<rbrace>"
    by (simp add: encode_prod_def)
  also have "... < \<lbrace>(f, x, \<lbrace>(y, e2)\<rbrace>)\<rbrace>"
    by (simp add: cpair_x_mono cpair_y_mono encode_prod_def y_def y_code_suc)
  also have "... \<le> \<lbrace>(f, x, y, e)\<rbrace>"
    by (simp add: cpair_y_le encode_prod_def e2_le_e)
  finally have second_ineq: "\<lbrace>(f, x, y - 1, e2)\<rbrace> < \<lbrace>(f, x, y, e)\<rbrace>"
    by simp

  show ?thesis
    using first_ineq second_ineq c_code
    by (simp add: f_def x_def y_def e_def e1_def e2_def h'_def)
qed

(* definition of `ev_enc` function -- an encoded version of `ev` function *)
function ev_enc :: "any \<Rightarrow> any" where
  "ev_enc c = (
    if is_got c then
      e_code c
    else if is_prInit c \<and> is_get c then
      \<langle>1 , (rif_enc (f_code c) \<lbrace>(x_code c, y_code c)\<rbrace>)\<rangle>
    else if is_prSub c \<and> is_get_got_got_got c then
      etree_ind c 2
    else if is_prSub c \<and> is_get_got_got c then
      \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
            ev_enc \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>
    else if is_prSub c \<and> is_get_three c then
      \<langle>0, \<lbrace>[
        ev_enc \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace>,
        ev_enc \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace>,
        etree_ind c 2
      ]\<rbrace>\<rangle>
    else if is_prSub c \<and> is_get_empty c then
      \<lbrace>Get [Get [], Get [], Get []]\<rbrace>
    else if is_prRec c \<and> y_code c = 0 \<and> is_get_got c then
      etree_ind c 0
    else if is_prRec c \<and> y_code c = 0  \<and> is_get_one c then
      \<langle>0, \<lbrace>[ev_enc \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace>]\<rbrace>\<rangle>
    else if is_prRec c \<and> y_code c = 0  \<and> is_get_empty c then
      \<lbrace>Get [Get []]\<rbrace>
    else if is_prRec c \<and> y_code c > 0 \<and> is_get_got_got_got c then
      etree_ind c 2
    else if is_prRec c \<and> y_code c > 0 \<and> is_get_got_got c then
      \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
            ev_enc \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>
    else if is_prRec c \<and> y_code c > 0 \<and> is_get_three c then
      \<langle>0, \<lbrace>[
        ev_enc \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace>,
        ev_enc \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace>,
        etree_ind c 2
      ]\<rbrace>\<rangle>
    else if is_prRec c \<and> is_get_empty c then
      \<lbrace>Get [Get [], Get [], Get []]\<rbrace>
    else \<lbrace>undefined::etree\<rbrace>
  )"
  using sub_get_got_got_code sub_get_three_code rec_get_one_code rec_get_got_got_code rec_get_three_code
   apply blast
  by simp
termination
  apply (relation "measure (\<lambda>c. c)")
         apply blast
  using sub_get_got_got_code apply auto[1]
        apply (simp add: cqx_correct f_code_def)
  using sub_get_three_code apply blast
     apply (simp add: cqx_correct f_code_def)
  using sub_get_three_code One_nat_def apply presburger
    apply (simp add: cqx_correct f_code_def)
  using rec_get_one_code apply presburger
   apply (simp add: cqx_correct f_code_def)
  using One_nat_def rec_get_got_got_code apply presburger
  apply (simp add: cqx_correct f_code_def)
  using One_nat_def rec_get_three_code apply presburger
  using rec_get_three_code by auto

lemma transfinite_ev_enc_correct:
  "\<forall>f' x' y' e'. \<lbrace>(f', x', y', e')\<rbrace> < \<lbrace>(f, x, y, e)\<rbrace> \<longrightarrow> ev_enc \<lbrace>(f', x', y', e')\<rbrace> = \<lbrace>ev f' x' y' e'\<rbrace>
    \<Longrightarrow> ev_enc \<lbrace>(f, x, y, e)\<rbrace> = \<lbrace>ev f x y e\<rbrace>"
proof -
  assume ih:
    "\<forall>f' x' y' e'. \<lbrace>(f', x', y', e')\<rbrace> < \<lbrace>(f, x, y, e)\<rbrace> \<longrightarrow> ev_enc \<lbrace>(f', x', y', e')\<rbrace> = \<lbrace>ev f' x' y' e'\<rbrace>"
  define c where "c \<equiv> \<lbrace>(f, x, y, e)\<rbrace>"

  show "ev_enc \<lbrace>(f, x, y, e)\<rbrace> = \<lbrace>ev f x y e\<rbrace>"
  proof (cases e)
    (* e = Got r *)
    case e_got: (Got r)
    have "is_got c"
      unfolding c_def e_got using is_got_correct by auto
    then have "ev_enc c = e_code c"
      unfolding c_def e_got by simp
    moreover have "ev f x y e = Got r"
      unfolding e_got by simp
    ultimately show ?thesis
      unfolding c_def e_got e_code_def using cqw_correct by simp
  next
    (* e = Get E *)
    case e_get: (Get E)
    then have not_is_got: "\<not> is_got c"
      unfolding c_def is_got_def code_got_def e_code_def
      using cqw_correct encode_etree_def
      by (metis cpair_cpx_simp not_one_less_zero pr_eval.enc.simps(1) zero_less_one)

    then show ?thesis
    proof (cases f)
      (* f = prInit i *)
      case f_init: (prInit i)
      then have is_init: "is_prInit c"
        unfolding c_def using is_prInit_correct by simp
      have "is_get c"
        unfolding c_def e_get using is_get_correct by blast
      then have "ev_enc c = \<langle>1 , (rif_enc (f_code c) \<lbrace>(x_code c, y_code c)\<rbrace>)\<rangle>"
        using not_is_got is_init by simp
      moreover have "ev f x y e = Got (rif i x y)"
        unfolding f_init e_get by simp
      moreover have "\<lbrace>Got (rif i x y)\<rbrace> = \<langle>1 , (rif_enc (f_code c) \<lbrace>(x_code c, y_code c)\<rbrace>)\<rangle>"
      proof -
        have "f_code c = \<lbrace>prInit i\<rbrace>"
          unfolding c_def f_code_def f_init using cqx_correct by auto
        moreover have "\<lbrace>(x_code c, y_code c)\<rbrace> = \<lbrace>(x, y)\<rbrace>"
          unfolding c_def x_code_def y_code_def
          using cqy_correct cqz_correct
          by (metis encode_nat_def)
        ultimately show ?thesis
          using rif_enc_correct encode_etree_def
          by (metis encode_etree_def pr_eval.enc.simps(2))
      qed
      ultimately show ?thesis using c_def by simp
    next
      (* f = prSub g h1 h2 *)
      case f_sub: (prSub g h1 h2)
      then have is_sub: "is_prSub c"
        unfolding c_def using is_prSub_correct by simp
      have pre_sub_cond: "c \<noteq> 0 \<and> \<not> is_prInit c \<and> \<not> is_prRec c"
        using c_def f_sub is_prInit_def is_prSub_def is_prRec_def is_sub
        by (metis Suc_1 cpx_le cqx_def f_code_def le_zero_eq n_not_Suc_n zero_neq_one)

      then show ?thesis
      proof (cases "\<exists>r1 r2 r. E = [Got r1, Got r2, Got r]")
        (* prSub \<and> E = [Got r1, Got e2, Got r] *)
        case True
        then obtain r1 r2 r where E_prop: "E = [Got r1, Got r2, Got r]" by auto
        then have "is_get_got_got_got c"
          unfolding c_def using is_get_got_got_got_correct e_get by blast

        then have "ev_enc c = etree_ind c 2"
          using is_sub not_is_got pre_sub_cond by simp
        moreover have "etree_ind c 2 = \<lbrace>Got r\<rbrace>"
          unfolding c_def using e_get E_prop etree_ind_correct[of "2" "E" "f" "x" "y"] by simp
        ultimately show ?thesis
          unfolding c_def using f_sub e_get E_prop by simp
      next
        case not_get_got_got_got: False
        then have not_is_get_got_got_got: "\<not> is_get_got_got_got c"
          using is_get_got_got_got_correct c_def e_get by blast
        then show ?thesis
        proof (cases "\<exists>r1 r2 eg. E = [Got r1, Got r2, eg]")
          (* prSub \<and> E = [Got r1, Got e2, eg] *)
          case True
          then obtain r1 r2 eg where E_prop: "E = [Got r1, Got r2, Get eg]"
            using not_get_got_got_got
            by (metis pr_eval.enc.cases)

          have is_get_got_got_c: "is_get_got_got c"
            unfolding c_def using E_prop e_get is_get_got_got_correct by blast
          then have "ev_enc c =
            \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
              ev_enc \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>"
            using is_sub not_is_got pre_sub_cond not_is_get_got_got_got
            by simp
          moreover have "ev f x y e = Get [Got r1, Got r2, ev g r1 r2 (Get eg)]"
            using e_get E_prop f_sub by simp
          moreover have "\<lbrace>Get [Got r1, Got r2, ev g r1 r2 (Get eg)]\<rbrace> =
            \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
              ev_enc \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>"
          proof -
            have got_r1: "etree_ind c 0 = \<lbrace>Got r1\<rbrace>"
              unfolding c_def e_get E_prop using etree_ind_correct by fastforce
            have  got_r2: "etree_ind c 1 = \<lbrace>Got r2\<rbrace>"
              unfolding c_def e_get E_prop
              using etree_ind_correct[of "1" "[Got r1, Got r2, Get eg]" "f" "x" "y"]
              by simp

            have "prSub_g c = \<lbrace>g\<rbrace>"
              unfolding c_def f_sub prSub_g_correct by simp
            moreover have "got_value (etree_ind c 0) = r1"
              using got_value_correct got_r1 by simp
            moreover have "got_value (etree_ind c 1) = r2"
              using got_value_correct got_r2 by simp
            moreover have "etree_ind c 2 = \<lbrace>Get eg\<rbrace>"
              unfolding c_def e_get E_prop
              using etree_ind_correct
              by (metis One_nat_def Suc_1 length_Cons lessI list.size(3) nth_Cons_0 nth_Cons_Suc)
            ultimately have "\<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>
                              = \<lbrace>(\<lbrace>g\<rbrace>, r1, r2, \<lbrace>Get eg\<rbrace>)\<rbrace>"
              by simp
            also have "... = \<lbrace>(g, r1, r2, \<lbrace>Get eg\<rbrace>)\<rbrace>"
              using encode_prod_def by (metis encode_nat_def split_pairs)
            finally have code_eq: "\<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>
                            = \<lbrace>(g, r1, r2, Get eg)\<rbrace>"
              by (metis (no_types, lifting) cqw_correct encode_prod_enc)
            then have "ev_enc \<lbrace>(g, r1, r2, Get eg)\<rbrace> = \<lbrace>ev g r1 r2 (Get eg)\<rbrace>"
              using sub_get_got_got_code ih is_get_got_got_c c_def is_sub by metis
            then have "ev_enc \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>
                        = \<lbrace>ev g r1 r2 (Get eg)\<rbrace>"
              using code_eq by simp
            then show ?thesis unfolding got_r1 got_r2 encode_etree_def by auto 
          qed
          ultimately show ?thesis using c_def by simp
        next
          case not_get_got_got: False
          then have not_is_get_got_got: "\<not> is_get_got_got c"
            using is_get_got_got_correct c_def e_get by blast

          then show ?thesis
          proof (cases "\<exists>e1 e2 eg. E = [e1, e2, eg]")
            (* prSub \<and> E = [e1, e2, eg] *)
            case True
            then obtain e1 e2 eg where E_prop: "E = [e1, e2, eg]" by auto
            then have exists_get:
              "(\<exists>e1'. e1 = Get e1') \<or> (\<exists>e2'. e2 = Get e2')
                \<or> (\<exists>e1' eg'. e1 = Get e1' \<and> eg = Get eg')
                \<or> (\<exists>e2' eg'. e2 = Get e2' \<and> eg = Get eg')"
              using not_get_got_got by (metis pr_eval.enc.cases)

            have is_get_three_c: "is_get_three c"
              unfolding c_def e_get E_prop using is_get_three_correct by blast
            then have "ev_enc c = 
                \<langle>0, \<lbrace>[
                  ev_enc \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace>,
                  ev_enc \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace>,
                  etree_ind c 2
                ]\<rbrace>\<rangle>"
              using c_def e_get E_prop
              using pre_sub_cond not_is_got not_is_get_got_got_got not_is_get_got_got is_sub
              by auto
            moreover have "ev f x y e = Get [ev h1 x y e1, ev h2 x y e2, eg]"
              unfolding e_get E_prop f_sub using ev.simps(5-8) exists_get by auto
            moreover have "\<lbrace>Get [ev h1 x y e1, ev h2 x y e2, eg]\<rbrace> =
                \<langle>0, \<lbrace>[
                  ev_enc \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace>,
                  ev_enc \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace>,
                  etree_ind c 2
                ]\<rbrace>\<rangle>"
            proof -
              have "\<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace> = \<lbrace>(\<lbrace>h1\<rbrace>, x, y, \<lbrace>e1\<rbrace>)\<rbrace>"
                unfolding c_def e_get E_prop x_code_def y_code_def
                using prSub_h1_correct cqy_correct cqz_correct etree_ind_correct
                by (metis encode_nat_def f_sub length_greater_0_conv neq_Nil_conv nth_Cons_0)
              also have "... = \<lbrace>(h1, x, y, \<lbrace>e1\<rbrace>)\<rbrace>"
                by (metis encode_nat_def encode_prod_enc)
              finally have "\<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace> = \<lbrace>(h1, x, y, e1)\<rbrace>"
                by (metis (no_types, lifting) cqw_correct encode_prod_enc)
              then have req_1: "ev_enc \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace> = \<lbrace>ev h1 x y e1\<rbrace>"
                using sub_get_three_code is_sub is_get_three_c ih c_def by metis

              have "etree_ind c 1 = \<lbrace>e2\<rbrace>"
                unfolding c_def e_get E_prop
                using etree_ind_correct[of "1" "[e1, e2, eg]" "f" "x" "y"]
                by simp
              then have "\<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace> = \<lbrace>(\<lbrace>h2\<rbrace>, x, y, \<lbrace>e2\<rbrace>)\<rbrace>"
                unfolding c_def e_get E_prop x_code_def y_code_def
                using prSub_h2_correct cqy_correct cqz_correct
                by (metis encode_nat_def f_sub)
              also have "... = \<lbrace>(h2, x, y, \<lbrace>e2\<rbrace>)\<rbrace>"
                by (metis encode_nat_def encode_prod_enc)
              finally have "\<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace> = \<lbrace>(h2, x, y, e2)\<rbrace>"
                by (metis (no_types, lifting) cqw_correct encode_prod_enc)
              then have req_2: "ev_enc \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace> = \<lbrace>ev h2 x y e2\<rbrace>"
                using sub_get_three_code is_sub is_get_three_c ih c_def by metis

              have req_3: "etree_ind c 2 = \<lbrace>eg\<rbrace>"
                unfolding c_def e_get E_prop
                using etree_ind_correct[of "2" "[e1, e2, eg]" "f" "x" "y"]
                by simp

              show ?thesis using req_1 req_2 req_3 encode_etree_def by simp
            qed
            ultimately show ?thesis using c_def by simp
          next
            case not_get_three: False
            then have not_is_get_three: "\<not> is_get_three c"
              unfolding c_def e_get using is_get_three_correct by blast

            then show ?thesis
            proof (cases "E = []")
              (* prSub \<and> E = [] *)
              case True
              then have "is_get_empty c"
                unfolding c_def e_get using is_get_empty_correct by blast
              then have "ev_enc c = \<lbrace>Get [Get [], Get [], Get []]\<rbrace>"
                using not_is_got pre_sub_cond not_is_get_got_got_got not_is_get_got_got not_is_get_three is_sub
                by simp
              moreover have "ev f x y e = Get [Get [], Get [], Get []]"
                unfolding e_get True f_sub by simp
              ultimately show ?thesis unfolding c_def by simp
            next
              (* prSub \<and> otherwise *)
              case not_get_empty: False

              then have exists_cases: "(\<exists>vd. E = [vd]) \<or> (\<exists>vd vf. E = [vd, vf])
                  \<or> (\<exists>vd vf vh vj vk. E = (vd # vf # vh # vj # vk))"
                using not_get_three
                by (metis remdups_adj.cases)

              then have not_is_get_empty: "\<not> is_get_empty c"
                unfolding c_def e_get using is_get_empty_correct by auto

              have "ev_enc c = \<lbrace>undefined::etree\<rbrace>"
                using not_is_got pre_sub_cond not_is_get_got_got_got not_is_get_got_got
                  not_is_get_three not_is_get_empty is_sub
                by simp
              moreover have "ev f x y e = undefined"
                unfolding f_sub e_get using exists_cases by auto
              ultimately show ?thesis using c_def by simp
            qed
          qed
        qed
      qed
    next
      (* f = prRec g h h' *)
      case f_rec: (prRec g h h')
      then have is_rec: "is_prRec c"
        unfolding c_def using is_prRec_correct by simp
      have pre_rec_cond: "c \<noteq> 0 \<and> \<not> is_prInit c \<and> \<not> is_prSub c"
        using c_def f_rec is_prInit_def is_prSub_def is_prRec_def is_rec
        by (metis Suc_1 cpx_le cqx_def f_code_def le_zero_eq less_nat_zero_code n_not_Suc_n zero_less_Suc)

      then show ?thesis
      proof (cases "y = 0")
        (* prRec \<and> y = 0 *)
        case y_zero: True
        then have y_code_zero: "y_code c = 0"
          unfolding c_def y_code_def using cqz_correct by (metis encode_nat_def)
        show ?thesis
        proof (cases "\<exists>r. E = [Got r]")  
          (* prRec \<and> y = 0 \<and> E = [Got r] *)
          case True
          then obtain r where E_prop: "E = [Got r]" by auto
          then have is_get_got_c: "is_get_got c"
            unfolding c_def e_get using is_get_got_correct by blast
  
          have "ev_enc c = etree_ind c 0"
            using not_is_got pre_rec_cond is_rec is_get_got_c y_code_zero by simp
          then have "ev_enc c = \<lbrace>Got r\<rbrace>"
            unfolding c_def e_get E_prop
            using etree_ind_correct
            by (metis length_greater_0_conv list.distinct(1) nth_Cons_0)
          moreover have "ev f x y e = Got r"
            unfolding f_rec e_get E_prop y_zero using ev.simps(10) by simp
          ultimately show ?thesis using c_def by simp
        next
          case not_get_got: False
          then have not_is_get_got: "\<not> is_get_got c"
            unfolding c_def e_get using is_get_got_correct by blast

          then show ?thesis
          proof (cases "\<exists>eg. E = [eg]")
            (* prRec \<and> y = 0 \<and> E = [eg] *)
            case True
            then obtain eg where E_prop: "E = [eg]" by auto
            then have exists_get: "\<exists>eg'. eg = Get eg'"
              using not_get_got by (metis pr_eval.enc.cases)

            have is_get_one_c: "is_get_one c"
              unfolding c_def e_get E_prop using is_get_one_correct by blast
            then have "ev_enc c = \<langle>0, \<lbrace>[ev_enc \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace>]\<rbrace>\<rangle>"
              using not_is_got pre_rec_cond not_is_get_got is_rec y_code_zero by simp
            moreover have "ev f x y e = Get [ev g x 0 eg]"
              unfolding f_rec e_get E_prop using exists_get y_zero by auto
            moreover have "\<lbrace>Get [ev g x 0 eg]\<rbrace> =
                \<langle>0, \<lbrace>[ev_enc \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace>]\<rbrace>\<rangle>"
            proof -
              have etree_c_0: "etree_ind c 0 = \<lbrace>eg\<rbrace>"
                unfolding c_def e_get E_prop
                using etree_ind_correct[of "0" "[eg]" "f" "x" "y"]
                by simp
              then have "\<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace> = \<lbrace>(\<lbrace>g\<rbrace>, x, 0::nat, \<lbrace>eg\<rbrace>)\<rbrace>"
                unfolding c_def e_get E_prop x_code_def f_rec y_zero
                using prRec_g_correct cqy_correct
                by (metis encode_nat_def)
              also have "... = \<lbrace>(g, x, 0::nat, \<lbrace>eg\<rbrace>)\<rbrace>"
                by (metis encode_nat_def encode_prod_enc)
              finally have "\<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace> = \<lbrace>(g, x, 0::nat, eg)\<rbrace>"
                by (metis (no_types, lifting) cqw_correct encode_prod_enc)
              then have "ev_enc \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace> = \<lbrace>ev g x 0 eg\<rbrace>"
                using rec_get_one_code is_rec is_get_one_c ih c_def by metis
              then show ?thesis using etree_c_0 encode_etree_def by simp
            qed
            ultimately show ?thesis using c_def by simp
          next
            case not_get_one: False
            then have not_is_get_one: "\<not> is_get_one c"
              unfolding c_def e_get using is_get_one_correct by blast

            then show ?thesis
            proof (cases "E = []")
              (* prRec \<and> y = 0 \<and> E = [] *)
              case True
              then have "is_get_empty c"
                unfolding c_def e_get using is_get_empty_correct by auto
              then have "ev_enc c = \<lbrace>Get [Get []]\<rbrace>"
                using not_is_got pre_rec_cond not_is_get_got not_is_get_one is_rec y_code_zero
                by simp
              moreover have "ev f x y e = Get [Get []]"
                unfolding f_rec y_zero e_get True by simp
              ultimately show ?thesis using c_def by simp
            next
              (* prRec \<and> y = 0 \<and> otherwise *)
              case not_get_empty: False
              then have exist_sub_etrees: "\<exists>vd vf vg. E = vd # vf # vg"
                using not_get_one by (meson remdups_adj.cases)

              have not_is_get_empty: "\<not> is_get_empty c"
                unfolding c_def e_get using not_get_empty is_get_empty_correct by auto
              then have "ev_enc c = \<lbrace>undefined::etree\<rbrace>"
                using not_is_got pre_rec_cond not_is_get_got not_is_get_one is_rec y_code_zero
                by simp
              moreover have "ev f x y e = undefined"
                unfolding f_rec y_zero e_get using exist_sub_etrees by auto
              ultimately show ?thesis using c_def by simp
            qed
          qed
        qed
      next
        (* prRec \<and> y > 0 *)
        case False
        then obtain y' where y_suc: "y = Suc y'" using old.nat.exhaust by auto
        have y_code_suc: "y_code c > 0"
          unfolding c_def y_code_def cqz_correct using False by simp

        then show ?thesis
        proof (cases "\<exists>r1 r2 r. E = [Got r1, Got r2, Got r]")
          (* prRec \<and> y > 0 \<and> E = [Got r1, Got r2, Got r] *)
          case True
          then obtain r1 r2 r where E_prop: "E = [Got r1, Got r2, Got r]" by auto
          then have is_get_got_got_got_c: "is_get_got_got_got c"
            unfolding c_def e_get using is_get_got_got_got_correct by blast
          then have "ev_enc c = etree_ind c 2"
            using not_is_got pre_rec_cond is_rec y_code_suc c_def e_get E_prop by simp
          then have "ev_enc c = \<lbrace>Got r\<rbrace>"
            unfolding c_def e_get E_prop
            using etree_ind_correct[of "2" "[Got r1, Got r2, Got r]" "f" "x" "y"]
            by simp
          moreover have "ev f x y e = Got r"
            unfolding f_rec e_get E_prop y_suc by simp
          ultimately show ?thesis using c_def by simp
        next
          case not_get_got_got_got: False
          then have not_is_get_got_got_got: "\<not> is_get_got_got_got c"
            unfolding c_def e_get using is_get_got_got_got_correct by blast

          then show ?thesis
          proof (cases "\<exists>r1 r2 eh. E = [Got r1, Got r2, eh]")
            (* prRec \<and> y > 0 \<and> E = [Got r1, Got r2, eh] *)
            case True
            then obtain r1 r2 eh where E_prop: "E = [Got r1, Got r2, eh]" by auto
            then obtain eh' where eh_prop: "eh = Get eh'"
              using not_get_got_got_got
              by (metis pr_eval.enc.cases)
  
            have is_get_got_got_c: "is_get_got_got c"
              unfolding c_def using E_prop e_get is_get_got_got_correct by blast
            then have "ev_enc c =
              \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
                ev_enc \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>"
              using not_is_got pre_rec_cond not_is_get_got_got_got is_rec y_code_suc
              by simp
            moreover have "ev f x y e = Get [Got r1, Got r2, ev h r1 r2 eh]"
              unfolding f_rec y_suc e_get E_prop eh_prop by simp
            moreover have "\<lbrace>Get [Got r1, Got r2, ev h r1 r2 eh]\<rbrace> =
              \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
                ev_enc \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>"
            proof -
              have got_r1: "etree_ind c 0 = \<lbrace>Got r1\<rbrace>"
                unfolding c_def e_get E_prop using etree_ind_correct by fastforce
              have  got_r2: "etree_ind c 1 = \<lbrace>Got r2\<rbrace>"
                unfolding c_def e_get E_prop
                using etree_ind_correct[of "1" "[Got r1, Got r2, eh]" "f" "x" "y"]
                by simp
  
              have "prRec_h c = \<lbrace>h\<rbrace>"
                unfolding c_def f_rec prRec_h_correct by simp
              moreover have "got_value (etree_ind c 0) = r1"
                using got_value_correct got_r1 by simp
              moreover have "got_value (etree_ind c 1) = r2"
                using got_value_correct got_r2 by simp
              moreover have "etree_ind c 2 = \<lbrace>eh\<rbrace>"
                unfolding c_def e_get E_prop
                using etree_ind_correct
                by (metis One_nat_def Suc_1 length_Cons lessI list.size(3) nth_Cons_0 nth_Cons_Suc)
              ultimately have "\<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>
                                = \<lbrace>(\<lbrace>h\<rbrace>, r1, r2, \<lbrace>eh\<rbrace>)\<rbrace>"
                by simp
              also have "... = \<lbrace>(h, r1, r2, \<lbrace>eh\<rbrace>)\<rbrace>"
                using encode_prod_def by (metis encode_nat_def split_pairs)
              finally have code_eq: "\<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>
                              = \<lbrace>(h, r1, r2, eh)\<rbrace>"
                by (metis (no_types, lifting) cqw_correct encode_prod_enc)
              then have "ev_enc \<lbrace>(h, r1, r2, eh)\<rbrace> = \<lbrace>ev h r1 r2 eh\<rbrace>"
                using rec_get_got_got_code is_rec y_code_suc is_get_got_got_c ih c_def by metis
              then have "ev_enc \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>
                          = \<lbrace>ev h r1 r2 eh\<rbrace>"
                using code_eq by simp
              then show ?thesis unfolding got_r1 got_r2 encode_etree_def by simp
            qed
            ultimately show ?thesis using c_def by simp
          next
            case not_get_got_got: False
            then have not_is_get_got_got: "\<not> is_get_got_got c"
              unfolding c_def e_get using is_get_got_got_correct by blast

            then show ?thesis
            proof (cases "\<exists>e1 e2 eh. E = [e1, e2, eh]")
              (* prRec \<and> y > 0 \<and> E = [e1, e2, eh] *)
              case True
              then obtain e1 e2 eh where E_prop: "E = [e1, e2, eh]" by auto
              then have exists_get: "(\<exists>v. e1 = Get v) \<or> (\<exists>v. e2 = Get v)
                  \<or> (\<exists>va v. e1 = Get va \<and> eh = Get v) \<or> (\<exists>va v. e2 = Get va \<and> eh = Get v)"
                using  not_get_got_got by (metis pr_eval.enc.cases)

              have is_get_three_c: "is_get_three c"
                unfolding c_def e_get using E_prop is_get_three_correct by blast
              then have "ev_enc c =
                  \<langle>0, \<lbrace>[
                    ev_enc \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace>,
                    ev_enc \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace>,
                    etree_ind c 2
                  ]\<rbrace>\<rangle>"
                using not_is_got pre_rec_cond not_is_get_got_got_got not_is_get_got_got
                  is_rec y_code_suc
                by simp
              moreover have "ev f x y e = Get [ev h' x y' e1, ev (prRec g h h') x y' e2, eh]"
                unfolding f_rec y_suc e_get E_prop using exists_get by auto
              moreover have "\<lbrace>Get [ev h' x y' e1, ev (prRec g h h') x y' e2, eh]\<rbrace> =
                  \<langle>0, \<lbrace>[
                    ev_enc \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace>,
                    ev_enc \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace>,
                    etree_ind c 2
                  ]\<rbrace>\<rangle>"
              proof -
                have "etree_ind c 0 = \<lbrace>e1\<rbrace>"
                  unfolding c_def e_get E_prop
                  using etree_ind_correct[of "0" "[e1, e2, eh]" "f" "x" "y"]
                  by simp
                then have "\<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace> = \<lbrace>(\<lbrace>h'\<rbrace>, x, y', \<lbrace>e1\<rbrace>)\<rbrace>"
                  unfolding c_def e_get E_prop x_code_def y_code_def
                  using prRec_h'_correct cqy_correct cqz_correct y_suc
                  by (metis diff_Suc_1 encode_nat_def f_rec)
                also have "... = \<lbrace>(h', x, y', \<lbrace>e1\<rbrace>)\<rbrace>"
                  by (metis encode_nat_def encode_prod_enc)
                finally have "\<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace> = \<lbrace>(h', x, y', e1)\<rbrace>"
                  by (metis (no_types, lifting) cqw_correct encode_prod_enc)
                then have req_1: "ev_enc \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace> = \<lbrace>ev h' x y' e1\<rbrace>"
                  using rec_get_three_code is_rec y_code_suc is_get_three_c ih c_def by metis

                have "etree_ind c 1 = \<lbrace>e2\<rbrace>"
                  unfolding c_def e_get E_prop
                  using etree_ind_correct[of "1" "[e1, e2, eh]" "f" "x" "y"]
                  by simp
                then have "\<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace> = \<lbrace>(\<lbrace>f\<rbrace>, x, y', \<lbrace>e2\<rbrace>)\<rbrace>"
                  unfolding c_def e_get E_prop f_code_def x_code_def y_code_def
                  using cqx_correct cqy_correct cqz_correct y_suc
                  by (metis diff_Suc_1 encode_nat_def)
                also have "... = \<lbrace>(f, x, y', \<lbrace>e2\<rbrace>)\<rbrace>"
                  by (metis encode_nat_def encode_prod_enc)
                finally have "\<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace> = \<lbrace>(f, x, y', e2)\<rbrace>"
                  by (metis (no_types, lifting) cqw_correct encode_prod_enc)
                then have req_2:  "ev_enc \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace> = \<lbrace>ev f x y' e2\<rbrace>"
                  using rec_get_three_code is_rec y_code_suc is_get_three_c ih c_def by metis

                have req_3: "etree_ind c 2 = \<lbrace>eh\<rbrace>"
                  unfolding c_def e_get E_prop
                  using etree_ind_correct[of "2" "[e1, e2, eh]" "f" "x" "y"]
                  by simp

                show ?thesis
                  using req_1 req_2 req_3 encode_etree_def unfolding f_rec by simp
              qed
              ultimately show ?thesis using c_def by simp
            next
              case not_get_three: False
              then have not_is_get_three: "\<not> is_get_three c"
                unfolding c_def e_get using is_get_three_correct by blast

              then show ?thesis
              proof (cases "E = []")
                (* prRec \<and> y > 0 \<and> E = [] *)
                case True
                then have "is_get_empty c"
                  unfolding c_def e_get using is_get_empty_correct by auto
                then have "ev_enc c = \<lbrace>Get [Get [], Get [], Get []]\<rbrace>"
                  using not_is_got pre_rec_cond not_is_get_got_got_got not_is_get_got_got not_is_get_three
                    is_rec y_code_suc
                  by simp
                moreover have "ev f x y e = Get [Get [], Get [], Get []]"
                  unfolding f_rec y_suc e_get True by simp
                ultimately show ?thesis using c_def by simp
              next
                (* prRec \<and> y > 0 otherwise *)
                case not_get_empty: False
                then have not_is_get_empty: "\<not> is_get_empty c"
                  unfolding c_def e_get using is_get_empty_correct by blast

                have exists_cases: "(\<exists>ve. E = [ve]) \<or> (\<exists>ve vg. E = [ve, vg])
                    \<or> (\<exists>ve vg vi vk vl. E = (ve # vg # vi # vk # vl))"
                  using not_get_got_got_got not_get_got_got not_get_three not_get_empty
                  by (metis remdups_adj.cases)

                have "ev_enc c = \<lbrace>undefined::etree\<rbrace>"
                  using not_is_got pre_rec_cond not_is_get_got_got_got not_is_get_got_got not_is_get_three
                    not_is_get_empty y_code_suc
                  by simp
                moreover have "ev f x y e = undefined"
                  unfolding f_rec y_suc e_get using exists_cases by auto
                ultimately show ?thesis using c_def by simp
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed

lemma ev_enc_correct: "ev_enc \<lbrace>(f, x, y, e)\<rbrace> = \<lbrace>ev f x y e\<rbrace>"
proof -
  have "\<And>c. \<forall>f x y e. \<lbrace>(f, x, y, e)\<rbrace> \<le> c \<longrightarrow> ev_enc \<lbrace>(f, x, y, e)\<rbrace> = \<lbrace>ev f x y e\<rbrace>"
  proof -
    fix c
    show "\<forall>f x y e. \<lbrace>(f, x, y, e)\<rbrace> \<le> c \<longrightarrow> ev_enc \<lbrace>(f, x, y, e)\<rbrace> = \<lbrace>ev f x y e\<rbrace>"
    proof (induction c)
      case 0
      then show ?case
        using transfinite_ev_enc_correct
        by (metis bot.extremum_strict bot_nat_def le_0_eq)
    next
      case (Suc c)
      then show ?case
        using transfinite_ev_enc_correct
        by (metis le_SucE less_Suc_eq_le)
    qed
  qed
  then show ?thesis by blast
qed

(* course-of-values *)
definition cov_element :: "any \<Rightarrow> nat \<Rightarrow> any" where
  "cov_element c i \<equiv> opt_nth_enc c (length_enc c - i - 1) - 1"
lemma cov_element_correct: "i < length l \<Longrightarrow> cov_element \<lbrace>l\<rbrace> i = \<lbrace>l ! (length l - i - 1)\<rbrace>"
proof -
  assume ineq: "i < length l"
  have len_l: "length_enc \<lbrace>l\<rbrace> = length l"
    using length_enc_correct by auto
  then have "length_enc \<lbrace>l\<rbrace> - i - 1 < length l"
    by (simp add: Suc_diff_Suc Suc_less_SucD diff_less_Suc ineq)
  then have "opt_nth_enc \<lbrace>l\<rbrace> (length_enc \<lbrace>l\<rbrace> - i - 1) = \<lbrace>Some (l ! (length_enc \<lbrace>l\<rbrace> - i - 1))\<rbrace>"
    using opt_nth_enc_correct by (metis opt_nth_def)
  then show ?thesis
    unfolding cov_element_def
    using len_l encode_option_unwrap by auto
qed
lemma n2pr_cov_element: "n2pr cov_element"
  unfolding cov_element_def using n2pr_length_enc n2pr_opt_nth_enc n2pr_subI by simp

definition cov_ev_enc_h :: "any \<Rightarrow> any \<Rightarrow> any" where
  "cov_ev_enc_h c cov = (
    if is_got c then
      e_code c
    else if is_prInit c \<and> is_get c then
      \<langle>1 , (rif_enc (f_code c) \<lbrace>(x_code c, y_code c)\<rbrace>)\<rangle>
    else if is_prSub c \<and> is_get_got_got_got c then
      etree_ind c 2
    else if is_prSub c \<and> is_get_got_got c then
      \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
            cov_element cov \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>
    else if is_prSub c \<and> is_get_three c then
      \<langle>0, \<lbrace>[
        cov_element cov \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace>,
        cov_element cov \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace>,
        etree_ind c 2
      ]\<rbrace>\<rangle>
    else if is_prSub c \<and> is_get_empty c then
      \<lbrace>Get [Get [], Get [], Get []]\<rbrace>
    else if is_prRec c \<and> y_code c = 0 \<and> is_get_got c then
      etree_ind c 0
    else if is_prRec c \<and> y_code c = 0 \<and> is_get_one c then
      \<langle>0, \<lbrace>[cov_element cov \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace>]\<rbrace>\<rangle>
    else if is_prRec c \<and> y_code c = 0  \<and> is_get_empty c then
      \<lbrace>Get [Get []]\<rbrace>
    else if is_prRec c \<and> y_code c > 0 \<and> is_get_got_got_got c then
      etree_ind c 2
    else if is_prRec c \<and> y_code c > 0 \<and> is_get_got_got c then
      \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
            cov_element cov \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>
    else if is_prRec c \<and> y_code c > 0 \<and> is_get_three c then
      \<langle>0, \<lbrace>[
        cov_element cov \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace>,
        cov_element cov \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace>,
        etree_ind c 2
      ]\<rbrace>\<rangle>
    else if is_prRec c \<and> is_get_empty c then
      \<lbrace>Get [Get [], Get [], Get []]\<rbrace>
    else \<lbrace>undefined::etree\<rbrace>
  )"
lemma n2pr_cov_ev_enc_h: "n2pr cov_ev_enc_h"
proof -
  have "n2pr (\<lambda>c cov. \<lbrace>is_prInit c \<and> is_get c\<rbrace>)"
    using n2pr_is_prInit n2pr_is_get n2pr_and
    by simp
  moreover have "n2pr (\<lambda>c cov. \<langle>1 , (rif_enc (f_code c) \<lbrace>(x_code c, y_code c)\<rbrace>)\<rangle>)"
    using n2pr_rif_enc n2pr_f_code n2pr_x_code n2pr_y_code
    by auto
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prSub c \<and> is_get_got_got_got c\<rbrace>)"
    using n2pr_is_prSub n2pr_is_get_got_got_got
    by auto
  moreover have n2pr_etree_ind_0: "n2pr (\<lambda>c cov. etree_ind c 0)"
    using n2pr_etree_ind n2pr_comp_subI
    by auto
  moreover have n2pr_etree_ind_1: "n2pr (\<lambda>c cov. etree_ind c 1)"
    using n2pr_etree_ind n2pr_comp_subI
    by auto
  moreover have n2pr_etree_ind_2: "n2pr (\<lambda>c cov. etree_ind c 2)"
    using n2pr_etree_ind n2pr_comp_subI
    by auto
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prSub c \<and> is_get_got_got c\<rbrace>)"
    using n2pr_is_prSub n2pr_is_get_got_got n2pr_and
    by simp
  moreover have
    "n2pr (\<lambda>c cov. \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
            cov_element cov \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>)"
  proof -
    have "n2pr (\<lambda>c cov. \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>)"
      using n2pr_prSub_g n2pr_got_value n2pr_etree_ind_0 n2pr_etree_ind_1 n2pr_etree_ind_2 n2pr_Pair
      by auto
    then have "n2pr (\<lambda>c cov.
        cov_element cov \<lbrace>(prSub_g c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>)"
      using n2pr_cov_element by auto
    then show ?thesis
      using n2pr_etree_ind_0 n2pr_etree_ind_1 n2pr_etree_ind_2 encode_list.simps n2pr_Pair
      by fastforce
  qed
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prSub c \<and> is_get_three c\<rbrace>)"
    using n2pr_is_prSub n2pr_is_get_three n2pr_and by simp
  moreover have "n2pr (\<lambda>c cov.
        \<langle>0, \<lbrace>[
          cov_element cov \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace>,
          cov_element cov \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace>,
          etree_ind c 2
        ]\<rbrace>\<rangle>
      )"
  proof -
    have "n2pr (\<lambda>c cov. cov_element cov \<lbrace>(prSub_h1 c, x_code c, y_code c, etree_ind c 0)\<rbrace>)"
      using n2pr_cov_element n2pr_prSub_h1 n2pr_x_code n2pr_y_code n2pr_etree_ind_0
      by auto
    moreover have "n2pr (\<lambda>c cov. cov_element cov \<lbrace>(prSub_h2 c, x_code c, y_code c, etree_ind c 1)\<rbrace>)"
      using n2pr_cov_element n2pr_prSub_h2 n2pr_x_code n2pr_y_code n2pr_etree_ind_1
      by auto
    ultimately show ?thesis
      using n2pr_etree_ind_2
      by fastforce
  qed
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prSub c \<and> is_get_empty c\<rbrace>)"
    using n2pr_is_prSub n2pr_is_get_empty n2pr_and by simp
  moreover have "n2pr (\<lambda>c cov. \<lbrace>Get [Get [], Get [], Get []]\<rbrace>)"
    by simp
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prRec c \<and> y_code c = 0 \<and> is_get_got c\<rbrace>)"
    using n2pr_is_prRec n2pr_y_code n2pr_eqI n2pr_is_get_got n2pr_and by simp
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prRec c \<and> y_code c = 0  \<and> is_get_one c\<rbrace>)"
    using n2pr_is_prRec n2pr_y_code n2pr_eqI n2pr_is_get_one n2pr_and by simp
  moreover have "n2pr (\<lambda>c cov. \<langle>0, \<lbrace>[cov_element cov \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace>]\<rbrace>\<rangle>)"
  proof -
    have "n2pr (\<lambda>c cov. \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace>)"
      using n2pr_prRec_g n2pr_x_code n2pr_etree_ind_0 n2pr_Pair
      by auto
    then have "n2pr (\<lambda>c cov.
        cov_element cov \<lbrace>(prRec_g c, x_code c, 0::nat, etree_ind c 0)\<rbrace>)"
      using n2pr_cov_element by auto
    then show ?thesis
      using n2pr_etree_ind_0 n2pr_Pair
      by auto
  qed
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prRec c \<and> y_code c = 0  \<and> is_get_empty c\<rbrace>)"
    using n2pr_is_prRec n2pr_y_code n2pr_eqI n2pr_is_get_empty n2pr_and
    by simp
  moreover have "n2pr (\<lambda>c cov. \<lbrace>Get [Get []]\<rbrace>)"
    by simp
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prRec c \<and> y_code c > 0 \<and> is_get_got_got_got c\<rbrace>)"
    using n2pr_is_prRec n2pr_y_code n2pr_lt n2pr_is_get_got_got_got n2pr_and
    by auto
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prRec c \<and> y_code c > 0 \<and> is_get_got_got c\<rbrace>)"
    using n2pr_is_prRec n2pr_y_code n2pr_lt n2pr_is_get_got_got n2pr_and
    by auto
  moreover have
    "n2pr (\<lambda>c cov. \<langle>0, \<lbrace>[etree_ind c 0, etree_ind c 1,
            cov_element cov \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>]\<rbrace>\<rangle>)"
  proof -
    have "n2pr (\<lambda>c cov. \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>)"
      using n2pr_prRec_h n2pr_got_value n2pr_etree_ind_0 n2pr_etree_ind_1 n2pr_etree_ind_2 n2pr_Pair
      by auto
    then have "n2pr (\<lambda>c cov.
        cov_element cov \<lbrace>(prRec_h c, got_value (etree_ind c 0), got_value (etree_ind c 1), etree_ind c 2)\<rbrace>)"
      using n2pr_cov_element by auto
    then show ?thesis
      using n2pr_etree_ind_0 n2pr_etree_ind_1 n2pr_etree_ind_2 encode_list.simps n2pr_Pair
      by fastforce
  qed
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prRec c \<and> y_code c > 0 \<and> is_get_three c\<rbrace>)"
    using n2pr_is_prRec n2pr_y_code n2pr_lt n2pr_is_get_three n2pr_and
    by auto
  moreover have "n2pr (\<lambda>c cov.
        \<langle>0, \<lbrace>[
          cov_element cov \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace>,
          cov_element cov \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace>,
          etree_ind c 2
        ]\<rbrace>\<rangle>
      )"
  proof -
    have "n2pr (\<lambda>c cov. cov_element cov \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace>)"
    proof -
      have "n2pr (\<lambda>c cov. \<lbrace>(prRec_h' c, x_code c, y_code c - 1, etree_ind c 0)\<rbrace>)"
        using n2pr_prRec_h' n2pr_x_code n2pr_y_code n2pr_etree_ind_0
        by fastforce
      then show ?thesis
        using n2pr_cov_element
        by auto
    qed
    moreover have "n2pr (\<lambda>c cov. cov_element cov \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace>)"
    proof -
      have "n2pr (\<lambda>c cov. \<lbrace>(f_code c, x_code c, y_code c - 1, etree_ind c 1)\<rbrace>)"
        using n2pr_f_code n2pr_x_code n2pr_y_code n2pr_etree_ind_1
        by fastforce
      then show ?thesis
        using n2pr_cov_element
        by auto
    qed
    ultimately show ?thesis
      using n2pr_cov_element n2pr_etree_ind_2
      by fastforce
  qed
  moreover have "n2pr (\<lambda>c cov. \<lbrace>is_prRec c \<and> is_get_empty c\<rbrace>)"
    using n2pr_is_prRec n2pr_is_get_empty n2pr_and
    by simp
  moreover have "n2pr (\<lambda>c cov. \<lbrace>undefined::etree\<rbrace>)"
    by simp
  ultimately show ?thesis
    unfolding cov_ev_enc_h_def
    using n2pr_is_got n2pr_e_code n2pr_if
    by simp
qed

(* cov_ev_enc x y = \<lbrace>[ev_enc y, ev_enc (y - 1), ..., ev_enc 0]\<rbrace> *)
definition cov_ev_enc :: n2f where
  "cov_ev_enc \<equiv> n2comp_cov (\<lambda>x y. ev_enc 0) cov_ev_enc_h (\<lambda>x y. Suc y)"
lemma cov_ev_enc_correct: "i \<le> c \<Longrightarrow> cov_element (cov_ev_enc x c) i = ev_enc i"
proof (induction c arbitrary: i x)
  case 0
  assume i_ineq: "i \<le> 0"
  have "cov_ev_enc x 0 = \<lbrace>[ev_enc 0]\<rbrace>"
    unfolding cov_ev_enc_def n2comp_cov_def using n2comp_rec.simps(1) by simp
  then have "cov_element (cov_ev_enc x 0) 0 = ev_enc 0"
    using cov_element_correct
    by (metis One_nat_def add_diff_cancel_left' diff_diff_cancel diff_is_0_eq encode_nat_def
        length_Cons less_numeral_extra(1) list.size(3) nth_Cons_0 plus_1_eq_Suc)
  then show "cov_element (cov_ev_enc x 0) i = ev_enc i"
    using i_ineq by simp
next
  case (Suc c)
  assume ih: "\<And>i x. i \<le> c \<Longrightarrow> cov_element (cov_ev_enc x c) i = ev_enc i"
    and i_ineq: "i \<le> Suc c"

  have "cov_ev_enc_h (Suc c) (cov_ev_enc x c) = ev_enc (Suc c)"
  proof -
    have
      "is_prSub (Suc c) \<and> is_get_got_got (Suc c)
      \<Longrightarrow> cov_element
            (cov_ev_enc x c)
            \<lbrace>(prSub_g (Suc c), got_value (etree_ind (Suc c) 0), got_value (etree_ind (Suc c) 1), etree_ind (Suc c) 2)\<rbrace>
          = ev_enc \<lbrace>(prSub_g (Suc c), got_value (etree_ind (Suc c) 0), got_value (etree_ind (Suc c) 1), etree_ind (Suc c) 2)\<rbrace>"
      using sub_get_got_got_code ih less_Suc_eq_le by blast
    moreover have
      "is_prSub (Suc c) \<and> is_get_three (Suc c)
      \<Longrightarrow> cov_element
            (cov_ev_enc x c)
            \<lbrace>(prSub_h1 (Suc c), x_code (Suc c), y_code (Suc c), etree_ind (Suc c) 0)\<rbrace>
          = ev_enc \<lbrace>(prSub_h1 (Suc c), x_code (Suc c), y_code (Suc c), etree_ind (Suc c) 0)\<rbrace>
        \<and> cov_element
            (cov_ev_enc x c)
            \<lbrace>(prSub_h2 (Suc c), x_code (Suc c), y_code (Suc c), etree_ind (Suc c) 1)\<rbrace>
          = ev_enc \<lbrace>(prSub_h2 (Suc c), x_code (Suc c), y_code (Suc c), etree_ind (Suc c) 1)\<rbrace>"
      using sub_get_three_code ih less_Suc_eq_le by blast
    moreover have
      "is_prRec (Suc c) \<and> is_get_one (Suc c)
      \<Longrightarrow> cov_element
            (cov_ev_enc x c)
            \<lbrace>(prRec_g (Suc c), x_code (Suc c), 0::nat, etree_ind (Suc c) 0)\<rbrace>
          = ev_enc \<lbrace>(prRec_g (Suc c), x_code (Suc c), 0::nat, etree_ind (Suc c) 0)\<rbrace>"
      using rec_get_one_code ih less_Suc_eq_le by blast
    moreover have
      "is_prRec (Suc c) \<and> y_code (Suc c) > 0 \<and> is_get_got_got (Suc c)
      \<Longrightarrow> cov_element
            (cov_ev_enc x c)
            \<lbrace>(prRec_h (Suc c), got_value (etree_ind (Suc c) 0), got_value (etree_ind (Suc c) 1), etree_ind (Suc c) 2)\<rbrace>
          = ev_enc \<lbrace>(prRec_h (Suc c), got_value (etree_ind (Suc c) 0), got_value (etree_ind (Suc c) 1), etree_ind (Suc c) 2)\<rbrace>"
      using rec_get_got_got_code ih less_Suc_eq_le by blast
    moreover have
      "is_prRec (Suc c) \<and> y_code (Suc c) > 0 \<and> is_get_three (Suc c)
        \<Longrightarrow> cov_element
              (cov_ev_enc x c)
              \<lbrace>(prRec_h' (Suc c), x_code (Suc c), y_code (Suc c) - 1, etree_ind (Suc c) 0)\<rbrace>
            = ev_enc \<lbrace>(prRec_h' (Suc c), x_code (Suc c), y_code (Suc c) - 1, etree_ind (Suc c) 0)\<rbrace>
          \<and> cov_element
              (cov_ev_enc x c)
              \<lbrace>(f_code (Suc c), x_code (Suc c), y_code (Suc c) - 1, etree_ind (Suc c) 1)\<rbrace>
            = ev_enc \<lbrace>(f_code (Suc c), x_code (Suc c), y_code (Suc c) - 1, etree_ind (Suc c) 1)\<rbrace>"
      using rec_get_three_code ih less_Suc_eq_le by blast
    ultimately show ?thesis
      unfolding cov_ev_enc_h_def
      using ev_enc.simps[of "Suc c"]
      by (smt (z3))
  qed
  moreover have "cov_ev_enc x (Suc c) = Suc \<lbrace>(cov_ev_enc_h (Suc c) (cov_ev_enc x c), cov_ev_enc x c)\<rbrace>"
    unfolding cov_ev_enc_def n2comp_cov_def n2comp_rec.simps(2) by simp
  ultimately have cov_suc_eq: "cov_ev_enc x (Suc c) = Suc \<lbrace>(ev_enc (Suc c), cov_ev_enc x c)\<rbrace>"
    by simp
  show "cov_element (cov_ev_enc x (Suc c)) i = ev_enc i"
  proof (cases "i \<le> c")
    case True
    then have "cov_element (cov_ev_enc x c) i = ev_enc i"
      using ih by simp
    moreover have "cov_element (cov_ev_enc x (Suc c)) i = cov_element (cov_ev_enc x c) i"
    proof -
      have nth_code_suc: "\<And>j lc (x::any). j < length_enc lc \<Longrightarrow> opt_nth_enc (Suc \<lbrace>(x, lc)\<rbrace>) (Suc j) = opt_nth_enc lc j"
      proof -
        fix j lc x
        show "j < length_enc lc \<Longrightarrow> opt_nth_enc (Suc \<lbrace>(x::any, lc)\<rbrace>) (Suc j) = opt_nth_enc lc j"
        proof -
          assume j_ineq: "j < length_enc lc"
          have "opt_nth_enc \<lbrace>x # (decode lc)\<rbrace> (Suc j) = opt_nth_enc lc j"
            unfolding opt_nth_enc_correct opt_nth_def
            using i_ineq encode_decode_bij
            by (smt (verit, best) Suc_less_eq length_Cons nth_Cons_Suc opt_nth_def opt_nth_enc_correct)
          moreover have "Suc \<lbrace>(x, lc)\<rbrace> = \<lbrace>x # (decode lc)\<rbrace>"
            unfolding encode_list.simps(2) encode_nat_def
            by (simp add: encode_decode_bij)
          ultimately show ?thesis by simp
        qed
      qed
      have len_suc: "length_enc (cov_ev_enc x (Suc c)) = Suc (length_enc (cov_ev_enc x c))"
        using cov_suc_eq cov_ev_enc_def n2comp_cov_len by presburger
      show ?thesis
        unfolding cov_element_def len_suc
        using nth_code_suc[of "length_enc (cov_ev_enc x c) - i - 1" "cov_ev_enc x c" "ev_enc (Suc c)"]
        using  cov_suc_eq cov_ev_enc_def
        by (metis Suc_diff_le True diff_Suc_1 diff_le_self diff_right_commute less_eq_Suc_le n2comp_cov_len)
    qed
    ultimately show ?thesis by simp
  next
    case False
    then have i_suc: "i = Suc c"
      using i_ineq by simp
    have len_eq: "length_enc (cov_ev_enc x (Suc c)) = Suc (Suc c)"
      unfolding cov_ev_enc_def using n2comp_cov_len by simp
    have "\<And>(xc::any) (lc::any). opt_nth_enc (Suc \<lbrace>(xc, lc)\<rbrace>) 0 = \<lbrace>Some xc\<rbrace>"
    proof -
      fix xc::any fix lc::any
      show "opt_nth_enc (Suc \<lbrace>(xc, lc)\<rbrace>) 0 = \<lbrace>Some xc\<rbrace>"
      proof -
        have "Suc \<lbrace>(xc, lc)\<rbrace> = \<lbrace>xc # (decode lc)\<rbrace>"
          using encode_nat_def encode_decode_bij by (metis encode_list.simps(2))
        then show ?thesis
          using opt_nth_enc_correct[of "xc # (decode lc)" "0"]
          by (simp add: opt_nth_Some)
      qed
    qed
    then show ?thesis
      unfolding cov_element_def i_suc
      using len_eq cov_suc_eq
      by (metis diff_Suc_1 diff_right_commute diff_self_eq_0 encode_nat_def encode_option_unwrap)
  qed
qed
lemma n2pr_cov_ev_enc: "n2pr cov_ev_enc"
  unfolding cov_ev_enc_def using n2pr_cov_ev_enc_h n2pr_n2comp_covI by simp

lemma n2pr_ev_enc: "n2pr (\<lambda>x y. ev_enc x)"
proof -
  have "n2pr (\<lambda>x y. cov_ev_enc 0 x)"
    using n2pr_cov_ev_enc by auto
  then have "n2pr (\<lambda>x y. cov_element (cov_ev_enc 0 x) x)"
    using n2pr_cov_element n2pr_comp_subI by force
  moreover have "(\<lambda>x y. ev_enc x) = (\<lambda>x y. cov_element (cov_ev_enc 0 x) x)"
    using cov_ev_enc_correct by simp
  ultimately show ?thesis
    by (simp add: cov_ev_enc_correct)
qed

(* finalized lemmas stating the primitive-recursiveness of ev, ei, and et *)
lemma n2pr_ev: "n2pr X \<Longrightarrow> n2pr Y \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>e x y\<rbrace>)
                  \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>ev f (X x y) (Y x y) (e x y)\<rbrace>)"
proof -
  assume n2pr_X: "n2pr X"
    and n2pr_Y: "n2pr Y"
    and n2pr_e: "n2pr (\<lambda>x y. \<lbrace>e x y\<rbrace>)"

  have "(\<lambda>x y. \<lbrace>ev f (X x y) (Y x y) (e x y)\<rbrace>) = (\<lambda>x y. ev_enc \<lbrace>(f, X x y, Y x y, e x y)\<rbrace>)"
    using ev_enc_correct by simp
  moreover have "n2pr (\<lambda>x y. ev_enc \<lbrace>(f, X x y, Y x y, e x y)\<rbrace>)"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>(f, X x y, Y x y, e x y)\<rbrace>)"
      using n2pr_X n2pr_Y n2pr_e by auto
    then show ?thesis using n2pr_ev_enc n2pr_comp_subI by blast
  qed
  ultimately show ?thesis by simp
qed

definition ei_enc :: n2f where
  "ei_enc  = n2comp_rec (\<lambda>x y. \<lbrace>Get []\<rbrace>) (\<lambda>x y. ev_enc \<lbrace>(ctx x, cty x, ctz x, y)\<rbrace>) (\<lambda>x y. x)"
lemma ei_enc_correct: "ei_enc \<lbrace>(f, x, y)\<rbrace> s = \<lbrace>ei f x y s\<rbrace>"
proof (induction s)
  case 0
  then show ?case by (simp add: ei_enc_def)
next
  case (Suc s)
  assume ih: "ei_enc \<lbrace>(f, x, y)\<rbrace> s = \<lbrace>ei f x y s\<rbrace>"
  let ?c = "\<lbrace>(f, x, y)\<rbrace>"
  have "ctx ?c = \<lbrace>f\<rbrace>"
    by (simp add: encode_prod_def)
  moreover have "cty ?c = x"
    by (simp add: encode_prod_def)
  moreover have "ctz ?c = y"
    by (simp add: encode_prod_def)
  ultimately have "ei_enc ?c (Suc s) = ev_enc \<lbrace>(\<lbrace>f\<rbrace>, x, y, ei_enc ?c s)\<rbrace>"
    using ei_enc_def n2comp_rec.simps(2)
    by presburger
  then have "ei_enc ?c (Suc s) = ev_enc \<lbrace>(f, x, y, ei_enc ?c s)\<rbrace>"
    by (simp add: encode_prod_def)
  also have "... = ev_enc \<lbrace>(f, x, y, ei f x y s)\<rbrace>"
    using ih by (simp add: encode_prod_def)
  also have "... = \<lbrace>ev f x y (ei f x y s)\<rbrace>"
    using ev_enc_correct by simp
  finally show "ei_enc ?c (Suc s) = \<lbrace>ei f x y (Suc s)\<rbrace>"
    using ei.simps(2) by simp
qed
lemma n2pr_ei_enc: "n2pr ei_enc"
proof -
  have "n2pr (\<lambda>x y. \<lbrace>(ctx x, cty x, ctz x, y)\<rbrace>)"
    unfolding ctx_def cty_def ctz_def
    using n2pr_cpxI n2pr_cpyI
    by fastforce
  then have "n2pr (\<lambda>x y. ev_enc \<lbrace>(ctx x, cty x, ctz x, y)\<rbrace>)"
    using n2pr_ev_enc n2pr_comp_subI by blast
  then show ?thesis
    unfolding ei_enc_def
    using n2pr_comp_primrecI by fastforce
qed

lemma n2pr_ei: "n2pr X \<Longrightarrow> n2pr Y \<Longrightarrow> n2pr s \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>ei f (X x y) (Y x y) (s x y)\<rbrace>)"
proof -
  assume n2pr_X: "n2pr X"
    and n2pr_Y: "n2pr Y"
    and n2pr_s: "n2pr s"

  have "n2pr (\<lambda>x y. ei_enc \<lbrace>(f, X x y, Y x y)\<rbrace> (s x y))"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>(f, X x y, Y x y)\<rbrace>)"
      using n2pr_X n2pr_Y by fastforce
    then show ?thesis
      using n2pr_ei_enc n2pr_s n2pr_comp_subI by blast
  qed
  then show ?thesis
    using ei_enc_correct by simp
qed

definition et_enc :: n2f where
  "et_enc c s \<equiv> \<lbrace>cpx (ei_enc c s) = 1\<rbrace>"
lemma et_enc_correct: "et_enc \<lbrace>(f, x, y)\<rbrace> s = \<lbrace>et f x y s\<rbrace>"
proof -
  have "et f x y s \<longleftrightarrow> cpx \<lbrace>ei f x y s\<rbrace> = 1"
  proof
    show "et f x y s \<Longrightarrow> cpx \<lbrace>ei f x y s\<rbrace> = 1"
      unfolding et_def using encode_etree_def by auto
  next
    show "cpx \<lbrace>ei f x y s\<rbrace> = 1 \<Longrightarrow> et f x y s"
    proof -
      assume eq: "cpx \<lbrace>ei f x y s\<rbrace> = 1"
      then obtain r where "\<lbrace>ei f x y s\<rbrace> = \<langle>1, r\<rangle>"
        by (metis cpair_inv)
      then have "ei f x y s = Got r"
        using encode_etree_def enc.simps(2)
        by (metis encode_eqD)
      then show ?thesis unfolding et_def by simp
    qed
  qed
  then show ?thesis by (simp add: ei_enc_correct et_enc_def)
qed
lemma n2pr_et_enc: "n2pr et_enc"
  unfolding et_enc_def using n2pr_ei_enc n2pr_cpxI n2pr_eqI by simp

lemma n2pr_et_encI: "n2pr fxy \<Longrightarrow> n2pr s \<Longrightarrow> n2pr (\<lambda>x y. et_enc (fxy x y) (s x y))"
  by (simp add: n2pr_comp_subI n2pr_et_enc)

lemma n2pr_etI: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr X \<Longrightarrow> n2pr Y \<Longrightarrow> n2pr s 
                 \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>et (f x y) (X x y) (Y x y) (s x y)\<rbrace>)"
proof -
  assume n2pr_f: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>)" and n2pr_X: "n2pr X" and n2pr_Y: "n2pr Y" and 
         n2pr_s: "n2pr s"

  have "(\<lambda>x y. \<lbrace>et (f x y) (X x y) (Y x y) (s x y)\<rbrace>) = (\<lambda>x y. et_enc \<lbrace>(f x y, X x y, Y x y)\<rbrace> (s x y))"
    by (simp add: et_enc_correct)
  moreover have "n2pr (\<lambda>x y. et_enc \<lbrace>(f x y, X x y, Y x y)\<rbrace> (s x y))"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>(f x y, X x y, Y x y)\<rbrace>)"
      using n2pr_f n2pr_X n2pr_Y by fastforce
    then show ?thesis
      using n2pr_et_enc n2pr_s n2pr_comp_subI by blast
  qed
  ultimately show ?thesis by simp
qed

definition er_enc :: n2f where
  "er_enc c s \<equiv> if et_enc c s \<noteq> 0 then cpy (ei_enc c s) else \<lbrace>undefined :: nat\<rbrace>"

lemma er_enc_correct: "er_enc \<lbrace>(f, x, y)\<rbrace> s = er f x y s"
proof (cases "et f x y s")
  show "et f x y s \<Longrightarrow> er_enc \<lbrace>(f, x, y)\<rbrace> s = er f x y s"
    by (metis dual_order.eq_iff ei_enc_correct encode_boolE er_enc_def er_eq_res etE et_enc_correct got_value_correct
        got_value_def not_one_le_zero)
next
  show "\<not> et f x y s \<Longrightarrow> er_enc \<lbrace>(f, x, y)\<rbrace> s = er f x y s"
    using encode_bool_ne0 er_def er_enc_def et_enc_correct by auto
qed

lemma n2pr_er_enc: "n2pr er_enc"
  by (unfold er_enc_def, auto intro: n2pr_ei_enc n2pr_et_enc)

lemma n2pr_er_encI: "n2pr fxy \<Longrightarrow> n2pr s \<Longrightarrow> n2pr (\<lambda>x y. er_enc (fxy x y) (s x y))"
  by (simp add: n2pr_comp_subI n2pr_er_enc)

lemma n2pr_erI: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr X \<Longrightarrow> n2pr Y \<Longrightarrow> n2pr s 
                \<Longrightarrow> n2pr (\<lambda>x y. er (f x y) (X x y) (Y x y) (s x y))"
proof -
  assume n2pr_f: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>)" and n2pr_X: "n2pr X" and n2pr_Y: "n2pr Y" and n2pr_s: "n2pr s"
  have "(\<lambda>x y. er (f x y) (X x y) (Y x y) (s x y)) = (\<lambda>x y. er_enc \<lbrace>(f x y, X x y, Y x y)\<rbrace> (s x y))"
    by (simp add: er_enc_correct)
  moreover have "n2pr (\<lambda>x y. er_enc \<lbrace>(f x y, X x y, Y x y)\<rbrace> (s x y))"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>(f x y, X x y, Y x y)\<rbrace>)"
      using n2pr_f n2pr_X n2pr_Y by fastforce
    then show ?thesis
      using n2pr_comp_subI n2pr_er_enc n2pr_s by blast
  qed
  ultimately show ?thesis by simp
qed

(* functions for emulating an arbitrary primitive-recursive function *)
definition et_enc_pred :: n2f where
  "et_enc_pred c s \<equiv> et_enc c (Suc s)"
lemma n2pr_et_enc_pred: "n2pr et_enc_pred"
  unfolding et_enc_pred_def using n2pr_et_enc n2pr_Suc_y n2pr_comp_subI n2pr_projL by blast
lemma et_enc_pred_correct: "et_enc_pred \<lbrace>(f, x, y)\<rbrace> s = 1 \<longleftrightarrow> pr_eval.et f x y (Suc s)"
  unfolding et_enc_pred_def using pr_eval.et_enc_correct by auto

definition find_step :: n2f where
  "find_step \<equiv> n2comp_mu et_enc_pred"

lemma find_step_correct: "ec f x y s \<Longrightarrow> find_step \<lbrace>(f, x, y)\<rbrace> 0 = s"
proof -
  assume s_prop: "ec f x y s"
  have s_not_0: "s > 0"
    using s_prop bot_nat_0.not_eq_extremum by fastforce
  have s_least: "\<forall>s' < s. \<not> et f x y s'"
    using s_prop ec_def by simp

  have "et f x y s"
    using ec_def etI s_prop by auto
  then have pred_s_prop: "et_enc_pred \<lbrace>(f, x, y)\<rbrace> (s - 1) \<noteq> 0"
    using et_enc_pred_correct s_not_0
    by (metis Suc_diff_1 zero_neq_one)
  moreover have "\<forall>s' < s - 1. et_enc_pred \<lbrace>(f, x, y)\<rbrace> s' = 0"
    by (simp add: s_least encode_bool_false et_enc_correct et_enc_pred_def)
  ultimately have "s - 1 = (LEAST s. et_enc_pred \<lbrace>(f, x, y)\<rbrace> s \<noteq> 0)"
    by (meson LeastI nat_neq_iff not_less_Least)
  then show "find_step \<lbrace>(f, x, y)\<rbrace> 0 = s"
    unfolding find_step_def n2comp_mu_def
    using pred_s_prop s_not_0 by auto
qed

lemma find_step_not_0: "find_step \<lbrace>(f::pridx, x::nat, y::nat)\<rbrace> 0 \<noteq> 0"
  using find_step_correct by (metis ec_0 eval_safe_live)

lemma ei_find_step_eq: "cpy (ei_enc \<lbrace>(f::pridx, x, y)\<rbrace> (find_step \<lbrace>(f, x, y)\<rbrace> 0)) = pr2fi f x y"
proof -
  obtain s where s_prop: "ec f x y s" using eval_safe_live by blast
  then have "find_step \<lbrace>(f, x, y)\<rbrace> 0 = s"
    using find_step_correct by simp
  then have "ei_enc \<lbrace>(f, x, y)\<rbrace> (find_step \<lbrace>(f, x, y)\<rbrace> 0) = \<lbrace>Got (pr2fi f x y)\<rbrace>"
    using s_prop ei_enc_correct by (simp add: ec_def)
  then show ?thesis by (simp add: encode_etree_def)
qed

end (* locale pr_eval *)

end