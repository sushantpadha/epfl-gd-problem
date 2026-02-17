(* Computable quantifiers built atop basic grounded arithmetic (BGA) *)
theory BGA_Quant
  imports BGA_RecDef BGA_Primrec
begin

subsection "Full GA quantifiers as BGA computations"

context bga
begin

lemma n2pr_type_trueI [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>c x y \<^bold>T\<rbrace>)"
  unfolding trmTypeTrue_def by simp

lemma n2pr_type_falseI [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>c x y \<^bold>F\<rbrace>)"
  unfolding trmTypeFalse_def trmNeg_def by (auto simp add: n2pr_trmOprI)

lemma n2pr_type_natI [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>c x y \<^bold>N\<rbrace>)"
  unfolding trmEq_def by (auto simp add: n2pr_trmOprI)

lemma n2pr_sucI [intro!]: "n2pr (\<lambda>x y. \<lbrace>n x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>\<^bold>S (n x y)\<rbrace>)"
  by (auto simp add: trmSuc_def n2pr_trmOprI)

lemma n2pr_trm_num [intro!]: "n2pr s \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>\<^bold>n(s x y)\<rbrace>)"
proof -
  assume s: "n2pr s"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>\<^bold>0\<rbrace>) (\<lambda>x y. \<lbrace>\<^bold>S (decode_undef y)\<rbrace>) (\<lambda>x y. x)"
  have eq: "\<And>x y. ?f x y = \<lbrace>\<^bold>ny\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>\<^bold>ny\<rbrace>"
    proof (induction y, simp add: trm_nat_cons.trm_num.simps)
      fix y
      assume ih: "?f x y = \<lbrace>\<^bold>ny\<rbrace>"
      have "?f x (Suc y) = \<lbrace>\<^bold>S (decode_undef (?f x y))\<rbrace>" by simp
      also have "... = \<lbrace>\<^bold>S (decode_undef \<lbrace>\<^bold>ny\<rbrace>)\<rbrace>" using ih by simp
      also have "... = \<lbrace>\<^bold>S (\<^bold>ny)\<rbrace>"
        by (metis UNIV_I decode_undef_def encode_eqE2 imageI)
      also have "... = \<lbrace>\<^bold>n(Suc y)\<rbrace>"
        using trm_nat_cons.trm_num_suc by simp
      finally show "?f x (Suc y) = \<lbrace>\<^bold>n(Suc y)\<rbrace>" by simp
    qed
  qed
  then have "(\<lambda>x y. ?f 0 (s x y)) = (\<lambda>x y. \<lbrace>\<^bold>n(s x y)\<rbrace>)" by simp
  have "n2pr ?f" by (intro n2pr_comp_primrecI, auto)
  have "n2pr (\<lambda>x y. 0)" by simp
  then have "n2pr (\<lambda>x y. ?f 0 (s x y))"
    by (metis (no_types, lifting) \<open>n2pr ?f\<close> n2comp_sub.simps n2pr_comp_sub s)
  then show "n2pr (\<lambda>x y. \<lbrace>\<^bold>n(s x y)\<rbrace>)"
    using eq by auto
qed

type_synonym step = nat

(* step function expressing the unbounded search for a proof of judgment H \<turnstile> c *)
(* XXX maybe we don't actually need this but it's a natural starter... *)
fun step_provable :: "trm fset \<Rightarrow> trm \<Rightarrow> step \<Rightarrow> bool" where
    "step_provable H c (0) = False"
  | "step_provable H c (Suc s) = (step_provable H c s \<or> decode_undef s \<P>\<lbrakk>H \<turnstile> c\<rbrakk>)"

(* The strictly-positive existential quantifier as a primitive-recursive step function:
   searches for a concrete value to substitute for variable that makes the term unconditionally true,
   assuming other free variables either already have concrete values or are irrelevant.
   Splits the step count into a pair \<langle>x,y\<rangle> whose x part encodes the potential proof to check
   and whose y part is the value to substitute for the existentially quantified variable 0. *)
fun step_ex_pos :: "trm \<Rightarrow> var \<Rightarrow> step \<Rightarrow> bool" where
    "step_ex_pos c x (0) = False"
  | "step_ex_pos c x (Suc s) = (step_ex_pos c x s \<or> decode_undef (cpx s) \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>n(cpy s)] \<downharpoonright> c\<rbrakk>)"

(* The strictly-positive universal quantifier as a primitive-recursive step function:
   searches for a proof that a term is true for all natural-number values the variable could take. *)
fun step_all_pos :: "trm \<Rightarrow> var \<Rightarrow> step \<Rightarrow> bool" where
    "step_all_pos c x (0) = False"
  | "step_all_pos c x (Suc s) = (step_all_pos c x s \<or> decode_undef s \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>)"

(* The two-sided existential quantifier, which uses both single-sided quantifiers simultaneously *)
fun step_ex :: "trm \<Rightarrow> var \<Rightarrow> step \<Rightarrow> bool option" where
    "step_ex c x (0) = None"
  | "step_ex c x (Suc s) = (if step_ex c x s \<noteq> None then step_ex c x s else
                          if step_ex_pos (c \<^bold>T) x s then Some True else
                          if step_all_pos (c \<^bold>F) x s then Some False else None)"

(* The two-sided universal quantifier, which uses both single-sided quantifiers simultaneously *)
fun step_all :: "trm \<Rightarrow> var \<Rightarrow> step \<Rightarrow> bool option" where
    "step_all c x (0) = None"
  | "step_all c x (Suc s) = (if step_all c x s \<noteq> None then step_all c x s else
                          if step_all_pos (c \<^bold>T) x s then Some True else
                          if step_ex_pos (c \<^bold>F) x s then Some False else None)"


(* Alternative formulation, TBD: *)
(* The strictly-positive, inductive universal quantifier as a primitive-recursive step function:
   searches for a pair of proofs forming an inductive argument for the universal truth. *)
(* While more complex, the attraction of this formulation is that
   the quantifier-free base GA that it builds on can be even simpler,
   not even necessarily including the induction rule. *)
fun step_alli_pos :: "trm \<Rightarrow> step \<Rightarrow> bool" where
    "step_alli_pos c (0) = False"
  | "step_alli_pos c (Suc s) = (step_alli_pos c s \<or>
                                (decode_undef (cpx s) \<P>\<lbrakk>{||} \<turnstile> [0\<mapsto>\<^bold>0]\<downharpoonright>c\<rbrakk>) \<and>
                                (decode_undef (cpy s) \<P>\<lbrakk>c \<triangleright> {||} \<turnstile> [0\<mapsto>\<^bold>S(\<^bold>v0)]\<downharpoonright>c\<rbrakk>))"



subsubsection "Semantic correctness"
(* prove semantic correctness: that they yield true/false correctly
   when the correct things exist (or don't exist) *)

lemma step_ex_pos_t: " (\<exists>s. step_ex_pos c x s) \<longleftrightarrow> (\<exists>P i. P \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>ni] \<downharpoonright> c\<rbrakk>)"
proof
  assume "(\<exists>s. step_ex_pos c x s)"
  then show "(\<exists>P i. P \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>ni] \<downharpoonright> c\<rbrakk>)" by (metis step_ex_pos.simps(1,2) zero_induct)
next
  assume ex_proof: "\<exists>P i. P \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>ni] \<downharpoonright> c\<rbrakk>"
  then obtain P i where Pi_prop: "P \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>ni] \<downharpoonright> c\<rbrakk>" by presburger
  show "\<exists>s. step_ex_pos c x s"
  proof
    define s :: any where "s \<equiv> \<lbrace>(\<lbrace>P\<rbrace>, \<lbrace>i\<rbrace>)\<rbrace>"
    have "decode_undef (cpx s) = P"
      by (simp add: s_def encode_prod_def decode_encode decode_undef_eq)
    moreover have "cpy s = i" by (simp add: s_def encode_prod_def)
    ultimately have "decode_undef (cpx s) \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>n(cpy s)] \<downharpoonright> c\<rbrakk>" by (simp add: Pi_prop)
    then show "step_ex_pos c x (Suc s)" by (simp add: s_def)
  qed
qed

lemma step_all_pos_t: "(\<exists>s. step_all_pos c x s) \<longleftrightarrow> (\<exists>P. P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>)"
proof
  assume "(\<exists>s. step_all_pos c x s)"
  then show "(\<exists>P. P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>)" by (metis step_all_pos.simps(1,2) zero_induct)
next
  assume ex_proof: "\<exists>P. P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>"
  then obtain P where P_prop: "P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>" by presburger
  show "\<exists>s. step_all_pos c x s"
  proof
    define s :: any where "s \<equiv> \<lbrace>P\<rbrace>"
    have "decode_undef s = P"
      by (simp add: s_def decode_encode decode_undef_eq)
    then have "decode_undef s \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>" by (simp add: P_prop)
    then show "step_all_pos c x (Suc s)" by (simp add: s_def)
  qed
qed

lemma "step_ex c x s = Some False \<Longrightarrow> (\<forall>s'. s \<le> s' \<longrightarrow> step_ex c x s' = Some False)"
proof -
  assume cond: "step_ex c x s = Some False"
  show "\<forall>s'. s \<le> s' \<longrightarrow> step_ex c x s' = Some False"
  proof
    fix s'
    show "s \<le> s' \<longrightarrow> step_ex c x s' = Some False"
    proof (induction s')
      case 0
      then show ?case using cond by force
    next
      case (Suc s')
      assume ih: "s \<le> s' \<longrightarrow> step_ex c x s' = Some False"
      then show ?case using cond le_Suc_eq by (metis option.discI step_ex.simps(2))
    qed
  qed
qed

lemma false_ex_exists_s: "step_ex c x s = Some False \<Longrightarrow> (\<exists>s' < s. step_all_pos (c \<^bold>F) x s')"
proof (induction s, simp)
  fix s
  assume ih: "(step_ex c x s = Some False) \<Longrightarrow> (\<exists>s' < s. step_all_pos (c \<^bold>F) x s')"
  show "(step_ex c x (Suc s) = Some False) \<Longrightarrow> (\<exists>s' < Suc s. step_all_pos (c \<^bold>F) x s')"
  proof -
    assume sucs_false: "step_ex c x (Suc s) = Some False"
    then show "\<exists>s' < Suc s. step_all_pos (c \<^bold>F) x s'"
    proof (cases "step_all c x s")
      case None
      then show ?thesis
        by (metis ih lessI less_SucI option.inject step_ex.simps(2) sucs_false)
    next
      case (Some a)
      then show ?thesis
        by (metis sucs_false ih less_Suc_eq option.inject step_ex.simps(2))
    qed
  qed
qed

lemma true_ex_exists_s: "step_ex c x s = Some True \<Longrightarrow> (\<exists>s' < s. step_ex_pos (c \<^bold>T) x s')"
proof (induction s, simp)
  fix s
  assume ih: "(step_ex c x s = Some True) \<Longrightarrow> (\<exists>s' < s. step_ex_pos (c \<^bold>T) x s')"
  show "(step_ex c x (Suc s) = Some True) \<Longrightarrow> (\<exists>s' < Suc s. step_ex_pos (c \<^bold>T) x s')"
  proof -
    assume sucs_true: "step_ex c x (Suc s) = Some True"
    then show "\<exists>s' < Suc s. step_ex_pos (c \<^bold>T) x s'"
    proof (cases "step_ex c x s")
      case None
      then show ?thesis by (metis sucs_true lessI option.discI option.inject step_ex.simps(2))
    next
      case (Some a)
      then show ?thesis
        using sucs_true ih
        by (metis (full_types) less_Suc_eq step_ex.simps(2))
    qed
  qed
qed

lemma step_ex_t: "(\<exists>s. step_ex c x s = Some True) \<longleftrightarrow> (\<exists>P i. P \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>ni] \<downharpoonright> c\<rbrakk>)"
proof
  assume "\<exists>s. (step_ex c x s = Some True)"
  then show "(\<exists>P i. P \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>ni] \<downharpoonright> c\<rbrakk>)"
    using true_ex_exists_s step_ex_pos_t by (metis trmTypeTrue_def)
next
  assume proof_ex: "\<exists>P i. P \<P>\<lbrakk>{||} \<turnstile> [x\<mapsto>\<^bold>ni] \<downharpoonright> c\<rbrakk>"
  then have eq_ex_pos: "\<exists>s. step_ex_pos (c \<^bold>T) x s" using step_ex_pos_t trmTypeTrue_def by simp
  then have "\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c \<^bold>F \<Longrightarrow> \<forall>i. {||} \<turnstile> ([x\<mapsto>\<^bold>ni] \<downharpoonright> c) \<^bold>F" oops (* ex_semantics temp broken
    using ex_semantics trmNeg_def trmTypeFalse_def by auto
  then have "\<forall>s'. \<not> step_all_pos (c \<^bold>F) x s'"
    by (metis consistent_theory entails_provesI proof_ex step_all_pos_t trmTypeFalse_def)
  then show "\<exists>s. (step_ex c x s = Some True)"
    using eq_ex_pos false_ex_exists_s
    by (metis (full_types) not_None_eq[of "step_ex c x _"] step_ex.simps(2)[of c])
qed
*)

lemma false_all_exists_s: "step_all c x s = Some False \<Longrightarrow> (\<exists>s' < s. step_ex_pos (c \<^bold>F) x s')"
proof (induction s, simp)
  fix s
  assume ih: "(step_all c x s = Some False) \<Longrightarrow> (\<exists>s' < s. step_ex_pos (c \<^bold>F) x s')"
  show "(step_all c x (Suc s) = Some False) \<Longrightarrow> (\<exists>s' < Suc s. step_ex_pos (c \<^bold>F) x s')"
  proof -
    assume sucs_false: "step_all c x (Suc s) = Some False"
    then show "\<exists>s' < Suc s. step_ex_pos (c \<^bold>F) x s'"
    proof (cases "step_ex c x s")
      case None
      then show ?thesis
        by (metis ih lessI less_SucI option.inject step_all.simps(2) sucs_false)
    next
      case (Some a)
      then show ?thesis
        by (metis sucs_false ih less_Suc_eq option.inject step_all.simps(2))
    qed
  qed
qed

lemma true_all_exists_s: "step_all c x s = Some True \<Longrightarrow> (\<exists>s' < s. step_all_pos (c \<^bold>T) x s')"
proof (induction s, simp)
  fix s
  assume ih: "(step_all c x s = Some True) \<Longrightarrow> (\<exists>s' < s. step_all_pos (c \<^bold>T) x s')"
  show "(step_all c x (Suc s) = Some True) \<Longrightarrow> (\<exists>s' < Suc s. step_all_pos (c \<^bold>T) x s')"
  proof -
    assume sucs_true: "step_all c x (Suc s) = Some True"
    then show "\<exists>s' < Suc s. step_all_pos (c \<^bold>T) x s'"
    proof (cases "step_all c x s")
      case None
      then show ?thesis by (metis sucs_true lessI option.discI option.inject step_all.simps(2))
    next
      case (Some a)
      then show ?thesis
        using sucs_true ih
        by (metis (full_types) less_Suc_eq step_all.simps(2))
    qed
  qed
qed

lemma step_all_t: "(\<exists>s. step_all c x s = Some True) \<longleftrightarrow> (\<exists>P. P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>)"
proof
  assume "\<exists>s. step_all c x s = Some True"
  then show "\<exists>P. P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>"
    using true_all_exists_s step_all_pos_t by (metis trmTypeTrue_def)
next
  assume proof_ex: "\<exists>P. P \<P>\<lbrakk>\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c\<rbrakk>"
  then have eq_all_pos: "\<exists>s. step_all_pos (c \<^bold>T) x s" using step_all_pos_t trmTypeTrue_def by simp
  then have "\<^bold>vx \<^bold>N \<triangleright> {||} \<turnstile> c \<^bold>T \<Longrightarrow> \<forall>i. {||} \<turnstile> ([x\<mapsto>\<^bold>ni] \<downharpoonright> c) \<^bold>T" oops (* all_semantics temp broken
    by (simp add: all_semantics trmTypeTrue_def)
  then have all_false_ex: "\<forall>s'. \<not> step_ex_pos (c \<^bold>F) x s'"
    by (metis consistent_theory entails_provesI trmNeg_subm proof_ex step_ex_pos_t
        trmTypeFalse_def trmTypeTrue_def)
  then show "\<exists>s. step_all c x s = Some True"
    using eq_all_pos false_all_exists_s
    by (metis (full_types) not_Some_eq[of "step_all c x _"] step_all.simps(2)[of c])
  qed
*)

lemma step_alli_pos_t: "(\<exists>s. step_alli_pos c s)
          \<longleftrightarrow> (\<exists>P Q. (P \<P>\<lbrakk>{||} \<turnstile> [0\<mapsto>\<^bold>0] \<downharpoonright> c\<rbrakk> \<and> Q \<P>\<lbrakk>c \<triangleright> {||} \<turnstile> [0\<mapsto>\<^bold>S (\<^bold>v0)] \<downharpoonright> c\<rbrakk>))"
proof
  assume "\<exists>s. step_alli_pos c s"
  then show "\<exists>P Q. (P \<P>\<lbrakk>{||} \<turnstile> [0\<mapsto>\<^bold>0] \<downharpoonright> c\<rbrakk> \<and> Q \<P>\<lbrakk>c \<triangleright> {||} \<turnstile> [0\<mapsto>\<^bold>S (\<^bold>v0)] \<downharpoonright> c\<rbrakk>)"
    by (metis step_alli_pos.simps(1,2) zero_induct)
next
  assume "\<exists>P Q. (P \<P>\<lbrakk>{||} \<turnstile> [0\<mapsto>\<^bold>0] \<downharpoonright> c\<rbrakk> \<and> Q \<P>\<lbrakk>c \<triangleright> {||} \<turnstile> [0\<mapsto>\<^bold>S (\<^bold>v0)] \<downharpoonright> c\<rbrakk>)"
  then obtain P Q where "P \<P>\<lbrakk>{||} \<turnstile> [0\<mapsto>\<^bold>0] \<downharpoonright> c\<rbrakk> \<and> Q \<P>\<lbrakk>c \<triangleright> {||} \<turnstile> [0\<mapsto>\<^bold>S (\<^bold>v0)] \<downharpoonright> c\<rbrakk>" by presburger
  moreover have "decode_undef (cpx \<lbrace>(P, Q)\<rbrace>) = P"
    by (simp add: decode_encode decode_undef_eq encode_prod_def)
  moreover have "decode_undef (cpy \<lbrace>(P, Q)\<rbrace>) = Q"
    by (simp add: decode_encode decode_undef_eq encode_prod_def)
  ultimately have "step_alli_pos c (Suc \<lbrace>(P, Q)\<rbrace>)" by simp
  then show "\<exists>s. step_alli_pos c s" by meson
qed



subsubsection "Primitive recursiveness"
(* prove these step functions primitive recursive *)

(* weird and temporary lemma to get this into the locale *)
lemma n2pr_provesI [intro!]: "n2pr (\<lambda>x y. \<lbrace>P x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>H x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>c x y\<rbrace>) 
                              \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(P x y) \<P>\<lbrakk>H x y \<turnstile> c x y\<rbrakk>\<rbrace>)"
  by (simp add: pr3_derives prf_derives_primrec.intro prf_derives_primrec.n2pr_provesI)

lemma n2pr_step_provable [intro!]: "n2pr (\<lambda>x y. \<lbrace>H x\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>) \<Longrightarrow>
                                    n2pr (\<lambda>x y. \<lbrace>step_provable (H x) (c x) y\<rbrace>)"
proof -
  assume H: "n2pr (\<lambda>x y. \<lbrace>H x\<rbrace>)" and c: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>)"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>False\<rbrace>) (\<lambda>x y. if x = 1 then \<lbrace>True\<rbrace> else y) (\<lambda>x y. \<lbrace>decode_undef y \<P>\<lbrakk>H x \<turnstile> c x\<rbrakk>\<rbrace>)"
  have eq: "\<And>x y. ?f x y = \<lbrace>step_provable (H x) (c x) y\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>step_provable (H x) (c x) y\<rbrace>"
    proof (induction y, simp)
      fix y
      assume ih: "?f x y = \<lbrace>step_provable (H x) (c x) y\<rbrace>"
      then show "?f x (Suc y) = \<lbrace>step_provable (H x) (c x) (Suc y)\<rbrace>"
        by (cases "decode y \<P>\<lbrakk>H x \<turnstile> c x\<rbrakk>", auto)
    qed
  qed
  from H c have pr: "n2pr ?f"
    by (intro n2pr_comp_primrecI, auto simp add: n2prc_if_n2pr)
  show ?thesis using eq pr by presburger
qed

lemma n2pr_step_ex_pos [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. n x) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>step_ex_pos (c x) (n x) y\<rbrace>)"
proof -
  assume c: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>)" and n: "n2pr (\<lambda>x y. n x)"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>False\<rbrace>) (\<lambda>x y. if x = 1 then \<lbrace>True\<rbrace> else y) (\<lambda>x y. \<lbrace>decode_undef (cpx y) \<P>\<lbrakk>{||} \<turnstile> [n x\<mapsto>\<^bold>n(cpy y)] \<downharpoonright> c x\<rbrakk>\<rbrace>)"
  have eq: "\<And>x y. ?f x y = \<lbrace>step_ex_pos (c x) (n x) y\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>step_ex_pos (c x) (n x) y\<rbrace>"
    proof (induction y, simp)
      fix y
      assume ih: "?f x y = \<lbrace>step_ex_pos (c x) (n x) y\<rbrace>"
      then show "?f x (Suc y) = \<lbrace>step_ex_pos (c x) (n x) (Suc y)\<rbrace>"
        by (cases "decode (cpx y) \<P>\<lbrakk>{||} \<turnstile> [n x\<mapsto>\<^bold>n(cpy y)] \<downharpoonright> c x\<rbrakk>", auto)
    qed
  qed
  from c n have pr: "n2pr ?f"
    by (intro n2pr_comp_primrecI, auto simp add: n2prc_if_n2pr)
  show ?thesis using eq pr by presburger
qed

lemma n2pr_step_all_pos [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. n x) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>step_all_pos (c x) (n x) y\<rbrace>)"
proof -
  assume c: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>)" and n: "n2pr (\<lambda>x y. n x)"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>False\<rbrace>) (\<lambda>x y. if x = 1 then \<lbrace>True\<rbrace> else y) (\<lambda>x y. \<lbrace>decode_undef y \<P>\<lbrakk>\<^bold>v(n x) \<^bold>N \<triangleright> {||} \<turnstile> c x\<rbrakk>\<rbrace>)"
  have eq: "\<And>x y. ?f x y = \<lbrace>step_all_pos (c x) (n x) y\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>step_all_pos (c x) (n x) y\<rbrace>"
    proof (induction y, simp)
      fix y
      assume ih: "?f x y = \<lbrace>step_all_pos (c x) (n x) y\<rbrace>"
      then show "?f x (Suc y) = \<lbrace>step_all_pos (c x) (n x) (Suc y)\<rbrace>"
        by (cases "decode y \<P>\<lbrakk>\<^bold>v(n x) \<^bold>N \<triangleright> {||} \<turnstile> c x\<rbrakk>", auto)
    qed
  qed
  from c n have pr: "n2pr ?f"
    by (intro n2pr_comp_primrecI, auto simp add: n2prc_if_n2pr)
  show ?thesis using eq pr by presburger
qed

lemma n2pr_step_ex [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. n x) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>step_ex (c x) (n x) y\<rbrace>)"
proof -
  assume c: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>)" and n: "n2pr (\<lambda>x y. n x)"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>None::bool option\<rbrace>) (\<lambda>x y. if y > 0 then y else x)
                           (\<lambda>x y. \<lbrace>if step_ex_pos (c x \<^bold>T) (n x) y then Some True else
                                    if step_all_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
  have eq: "\<And>x y. ?f x y = \<lbrace>step_ex (c x) (n x) y\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>step_ex (c x) (n x) y\<rbrace>"
    proof (induction y, simp)
      fix y
      assume ih: "?f x y = \<lbrace>step_ex (c x) (n x) y\<rbrace>"
      then show "?f x (Suc y) = \<lbrace>step_ex (c x) (n x) (Suc y)\<rbrace>"
      proof (cases "step_ex (c x) (n x) y")
        case None
        then have "?f x y = \<lbrace>None\<rbrace>"
          by (metis encode_option_def ih option.simps(4))
        then have "?f x (Suc y) = \<lbrace>if step_ex_pos (c x \<^bold>T) (n x) y then Some True else
                                    if step_all_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>"
          by (simp add: encode_option_def)
        then show ?thesis by (simp add: None)
      next
        case (Some a)
        then have "?f x y = \<lbrace>Some a\<rbrace>" using ih by simp
        then have "?f x (Suc y) = \<lbrace>Some a\<rbrace>" by (simp add: encode_option_def)
        then show ?thesis by (simp add: Some)
      qed
    qed
  qed
  from c have pr: "n2pr ?f"
  proof (intro n2pr_comp_primrecI, auto simp add: n2prc_if_n2pr)
    have "n2pr (\<lambda>x y. \<lbrace>c x \<^bold>T\<rbrace>)" by (simp add: c n2pr_type_trueI)
    then have "n2pr (\<lambda>x y. \<lbrace>step_ex_pos (c x \<^bold>T) (n x) y\<rbrace>)" by (simp add: n2pr_step_ex_pos n)
    have "n2pr (\<lambda>x y. \<lbrace>c x \<^bold>F\<rbrace>)" by (simp add: c n2pr_type_falseI)
    then have "n2pr (\<lambda>x y. \<lbrace>step_all_pos (c x \<^bold>F) (n x) y\<rbrace>)" by (simp add: n2pr_step_all_pos n)
    then have "n2pr (\<lambda>x y. if step_all_pos (c x \<^bold>F) (n x) y then \<lbrace>Some False\<rbrace> else \<lbrace>None\<rbrace>)" by (simp add: n2pr_if)
    then have "n2pr (\<lambda>x y. \<lbrace>if step_all_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
      by (smt (verit, del_insts) encode_nat_def pr2I pr2_n2pr)
    then have "n2pr (\<lambda>x y. if step_ex_pos (c x \<^bold>T) (n x) y then \<lbrace>Some True\<rbrace> else \<lbrace>if step_all_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
      by (simp add: \<open>n2pr (\<lambda>x y. \<lbrace>step_ex_pos (c x \<^bold>T) (n x) y\<rbrace>)\<close> n2pr_if)
    then show "n2pr (\<lambda>x y. \<lbrace>if step_ex_pos (c x \<^bold>T) (n x) y then Some True else if step_all_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
      by (simp add: pr2I pr2_n2pr)
  qed
  show ?thesis using eq pr by presburger
qed

lemma n2pr_step_all [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. n x) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>step_all (c x) (n x) y\<rbrace>)"
proof -
  assume c: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>)" and n: "n2pr (\<lambda>x y. n x)"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>None::bool option\<rbrace>) (\<lambda>x y. if y > 0 then y else x)
                           (\<lambda>x y. \<lbrace>if step_all_pos (c x \<^bold>T) (n x) y then Some True else
                                    if step_ex_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
  have eq: "\<And>x y. ?f x y = \<lbrace>step_all (c x) (n x) y\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>step_all (c x) (n x) y\<rbrace>"
    proof (induction y, simp)
      fix y
      assume ih: "?f x y = \<lbrace>step_all (c x) (n x) y\<rbrace>"
      then show "?f x (Suc y) = \<lbrace>step_all (c x) (n x) (Suc y)\<rbrace>"
      proof (cases "step_all (c x) (n x) y")
        case None
        then have "?f x y = \<lbrace>None\<rbrace>"
          by (metis encode_option_def ih option.simps(4))
        then have "?f x (Suc y) = \<lbrace>if step_all_pos (c x \<^bold>T) (n x) y then Some True else
                                    if step_ex_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>"
          by (simp add: encode_option_def)
        then show ?thesis by (simp add: None)
      next
        case (Some a)
        then have "?f x y = \<lbrace>Some a\<rbrace>" using ih by simp
        then have "?f x (Suc y) = \<lbrace>Some a\<rbrace>" by (simp add: encode_option_def)
        then show ?thesis by (simp add: Some)
      qed
    qed
  qed
  from c have pr: "n2pr ?f"
  proof (intro n2pr_comp_primrecI, auto simp add: n2prc_if_n2pr)
    have "n2pr (\<lambda>x y. \<lbrace>c x \<^bold>T\<rbrace>)" by (simp add: c n2pr_type_trueI)
    then have "n2pr (\<lambda>x y. \<lbrace>step_all_pos (c x \<^bold>T) (n x) y\<rbrace>)" by (simp add: n2pr_step_all_pos n)
    have "n2pr (\<lambda>x y. \<lbrace>c x \<^bold>F\<rbrace>)" by (simp add: c n2pr_type_falseI)
    then have "n2pr (\<lambda>x y. \<lbrace>step_ex_pos (c x \<^bold>F) (n x) y\<rbrace>)" by (simp add: n2pr_step_ex_pos n)
    then have "n2pr (\<lambda>x y. if step_ex_pos (c x \<^bold>F) (n x) y then \<lbrace>Some False\<rbrace> else \<lbrace>None\<rbrace>)" by (simp add: n2pr_if)
    then have "n2pr (\<lambda>x y. \<lbrace>if step_ex_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
      by (smt (verit, del_insts) encode_nat_def pr2I pr2_n2pr)
    then have "n2pr (\<lambda>x y. if step_all_pos (c x \<^bold>T) (n x) y then \<lbrace>Some True\<rbrace> else \<lbrace>if step_ex_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
      by (simp add: \<open>n2pr (\<lambda>x y. \<lbrace>step_all_pos (c x \<^bold>T) (n x) y\<rbrace>)\<close> n2pr_if)
    then show "n2pr (\<lambda>x y. \<lbrace>if step_all_pos (c x \<^bold>T) (n x) y then Some True else if step_ex_pos (c x \<^bold>F) (n x) y then Some False else None\<rbrace>)"
      by (simp add: pr2I pr2_n2pr)
  qed
  show ?thesis using eq pr by presburger
qed

lemma n2pr_step_alli_pos [intro!]: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>step_alli_pos (c x) y\<rbrace>)"
proof -
  assume c: "n2pr (\<lambda>x y. \<lbrace>c x\<rbrace>)"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>False\<rbrace>) (\<lambda>x y. if x = 1 then \<lbrace>True\<rbrace> else y) (\<lambda>x y. \<lbrace>(decode_undef (cpx y) \<P>\<lbrakk>{||} \<turnstile> [0\<mapsto>\<^bold>0]\<downharpoonright>c x\<rbrakk>) \<and>
                                (decode_undef (cpy y) \<P>\<lbrakk>c x \<triangleright> {||} \<turnstile> [0\<mapsto>\<^bold>S(\<^bold>v0)]\<downharpoonright>c x\<rbrakk>)\<rbrace>)"
  have eq: "\<And>x y. ?f x y = \<lbrace>step_alli_pos (c x) y\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>step_alli_pos (c x) y\<rbrace>"
    proof (induction y, simp)
      fix y
      assume ih: "?f x y = \<lbrace>step_alli_pos (c x) y\<rbrace>"
      then show "?f x (Suc y) = \<lbrace>step_alli_pos (c x) (Suc y)\<rbrace>"
        by (smt (verit, ccfv_threshold) encode_boolE n2comp_rec.simps(2) step_alli_pos.simps(2))
    qed
  qed
  from c have pr: "n2pr ?f"
    by (intro n2pr_comp_primrecI, auto simp add: n2prc_if_n2pr)
  show ?thesis using eq pr by presburger
qed

(* prove that they can be expressed in the logic itself reflectively *)
fun pr2_defining_functions :: "pridx \<Rightarrow> pridx fset" where
    "pr2_defining_functions (prInit i) = {| prInit i |}"
  | "pr2_defining_functions (prSub g h1 h2) =
      (prSub g h1 h2) \<triangleright> (pr2_defining_functions g |\<union>| pr2_defining_functions h1 |\<union>| pr2_defining_functions h2)"
  | "pr2_defining_functions (prRec g h h') =
      (prRec g h h') \<triangleright> (pr2_defining_functions g |\<union>| pr2_defining_functions h |\<union>| pr2_defining_functions h')"

lemma pr2_defined_contains:
  "\<forall>f' |\<in>| pr2_defining_functions f. bga.pr2_contains_definition d f' \<Longrightarrow> bga.pr2_ga_defined d f"
proof (induction f)
  case (prInit i)
  then show ?case by (simp add: bga.pr2_ga_defined.intros(1))
next
  case f_sub: (prSub g h1 h2)
  let ?f = "prSub g h1 h2"
  assume ih_g: "\<forall>f' |\<in>| pr2_defining_functions g. bga.pr2_contains_definition d f' \<Longrightarrow> bga.pr2_ga_defined d g"
    and ih_h1: "\<forall>f' |\<in>| pr2_defining_functions h1. bga.pr2_contains_definition d f' \<Longrightarrow> bga.pr2_ga_defined d h1"
    and ih_h2: "\<forall>f' |\<in>| pr2_defining_functions h2. bga.pr2_contains_definition d f' \<Longrightarrow> bga.pr2_ga_defined d h2"
    and f_contains: "\<forall>f'|\<in>| pr2_defining_functions ?f. bga.pr2_contains_definition d f'"

  have "bga.pr2_ga_defined d g"
    using ih_g f_contains pr2_defining_functions.simps(2) by blast
  moreover have "bga.pr2_ga_defined d h1"
    using ih_h1 f_contains pr2_defining_functions.simps(2) by blast
  moreover have "bga.pr2_ga_defined d h2"
    using ih_h2 f_contains pr2_defining_functions.simps(2) by blast
  ultimately show ?case
    using f_contains by (simp add: bga.pr2_ga_defined.intros(2))
next
  case f_rec: (prRec g h h')
  let ?f = "prRec g h h'"
  assume ih_g: "\<forall>f' |\<in>| pr2_defining_functions g. bga.pr2_contains_definition d f' \<Longrightarrow> bga.pr2_ga_defined d g"
    and ih_h: "\<forall>f' |\<in>| pr2_defining_functions h. bga.pr2_contains_definition d f' \<Longrightarrow> bga.pr2_ga_defined d h"
    and ih_h': "\<forall>f' |\<in>| pr2_defining_functions h'. bga.pr2_contains_definition d f' \<Longrightarrow> bga.pr2_ga_defined d h'"
    and f_contains: "\<forall>f' |\<in>| pr2_defining_functions ?f. bga.pr2_contains_definition d f'"

  have "bga.pr2_ga_defined d g"
    using ih_g f_contains pr2_defining_functions.simps(3) by blast
  moreover have "bga.pr2_ga_defined d h"
    using ih_h f_contains pr2_defining_functions.simps(3) by blast
  moreover have "bga.pr2_ga_defined d h'"
    using ih_h' f_contains pr2_defining_functions.simps(3) by blast
  ultimately show ?case
    using f_contains by (simp add: bga.pr2_ga_defined.intros(3))
qed

lemma ex_dfns_for_fset: "\<exists>d. \<forall>f |\<in>| S. \<lbrace>f\<rbrace> < length d \<and> d ! \<lbrace>f\<rbrace> = g f"
proof (induction S)
  case empty
  then show ?case by simp
next
  case (insert x S)
  assume ih: "\<exists>d. \<forall>f |\<in>| S. \<lbrace>f\<rbrace> < length d \<and> d ! \<lbrace>f\<rbrace> = g f"
  then obtain d where d_prop: "\<forall>f |\<in>| S. \<lbrace>f\<rbrace> < length d \<and> d ! \<lbrace>f\<rbrace> = g f" by auto

  show ?case
  proof (cases "\<lbrace>x\<rbrace> < length d")
    case True
    have "\<forall>f |\<in>| S. d[\<lbrace>x\<rbrace> := g x] ! \<lbrace>f\<rbrace> = g f"
      by (simp add: d_prop True encode_eq nth_list_update)
    moreover have "d[\<lbrace>x\<rbrace> := g x] ! \<lbrace>x\<rbrace> = g x"
      using True by simp
    ultimately have "\<forall>f |\<in>| (x \<triangleright> S). \<lbrace>f\<rbrace> < length (d[\<lbrace>x\<rbrace> := g x])
        \<and> d[\<lbrace>x\<rbrace> := g x] ! \<lbrace>f\<rbrace> = g f"
      using True d_prop by simp
    then show ?thesis by blast
  next
    case False
    have "\<exists>d'. length d' = Suc \<lbrace>x\<rbrace> \<and> d' ! \<lbrace>x\<rbrace> = g x"
      by (meson length_replicate lessI nth_replicate)
    then have "\<exists>d'. \<lbrace>x\<rbrace> < length (d @ d') \<and> (d @ d') ! \<lbrace>x\<rbrace> = g x"
      by (metis (lifting) False ext add.commute length_append length_list_update list_update_append
          not_add_less1 not_less_eq nth_list_update)
    moreover have "\<And>d'. \<forall>f |\<in>| S. \<lbrace>f\<rbrace> < length (d @ d') \<and> (d @ d') ! \<lbrace>f\<rbrace> = g f"
      by (simp add: d_prop nth_append_left trans_less_add1)
    ultimately show ?thesis by blast
  qed
qed

lemma insert_new_index: "\<forall>i |\<in>| S. i < length d
        \<Longrightarrow> \<forall>i |\<in>| S. i \<noteq> c
        \<Longrightarrow> \<exists>d'. (\<forall>i |\<in>| S. i < length d' \<and> d' ! i = d ! i) \<and> c < length d' \<and> d' ! c = def"
proof -
  assume d_prop: "\<forall>i |\<in>| S. i < length d"
    and c_diff: "\<forall>i |\<in>| S. i \<noteq> c"
  show "\<exists>d'. (\<forall>i |\<in>| S. i < length d' \<and> d' ! i = d ! i) \<and> c < length d' \<and> d' ! c = def"
  proof (cases "c < length d")
    case True
    let ?d' = "d[c := def]"
    have "\<forall>i |\<in>| S. i < length ?d' \<and> ?d' ! i = d ! i"
      using True c_diff d_prop by auto
    moreover have "c < length ?d' \<and> ?d' ! c = def"
      using True by simp
    ultimately show ?thesis by blast
  next
    case False
    have "\<exists>d'. length d' = Suc c \<and> d' ! c = def"
      by (meson length_replicate lessI nth_replicate)
    then have "\<exists>d'. c < length (d @ d') \<and> (d @ d') ! c = def"
      by (metis (lifting) False ext add.commute length_append length_list_update list_update_append
          not_add_less1 not_less_eq nth_list_update)
    moreover have "\<And>d'. \<forall>i |\<in>| S. i < length (d @ d') \<and> (d @ d') ! i = d ! i"
      by (simp add: d_prop nth_append_left trans_less_add1)
    ultimately show ?thesis by blast
  qed
qed

(* each primitive-recursive function can be expressed in a GA instance *)
lemma pridx_to_ga: "\<exists>dfns. bga.pr2_ga_expressible dfns f"
  using pr2_defined_contains ex_dfns_for_fset bga.pr2_to_ga bga.pr2_contains_definition_def
  by metis

(* each primitive-recursive function, when wrapped with unbounded search, can be expressed in a GA instance *)
lemma mu_pridx_to_ga: "\<exists>dfns. bga.gr2_ga_expressible dfns (grMu (pridx_gridx g))"
proof -
  obtain d where d_prop:
    "\<forall>f' |\<in>| pr2_defining_functions g. \<lbrace>f'\<rbrace> < length d \<and> d ! \<lbrace>f'\<rbrace> = bga.def_trmPR2 f'"
    using pr2_defined_contains ex_dfns_for_fset by metis

  let ?S = "encode |`| pr2_defining_functions g"

  have "\<forall>i |\<in>| ?S. i < length d"
    using d_prop by simp
  moreover have "\<forall>i |\<in>| ?S. i \<noteq> \<lbrace>grMu (pridx_gridx g)\<rbrace>"
  proof -
    have "\<forall>f'::pridx. \<lbrace>f'\<rbrace> \<noteq> \<lbrace>grMu (pridx_gridx g)\<rbrace>"
      by (metis encode_eq encode_pridx_gridx gridx.distinct(11,5,9) pridx_gridx.elims)
    then show ?thesis by simp
  qed
  ultimately obtain d_mu where
    "(\<forall>f' |\<in>| pr2_defining_functions g. \<lbrace>f'\<rbrace> < length d_mu \<and> d_mu ! \<lbrace>f'\<rbrace> = d ! \<lbrace>f'\<rbrace>)
      \<and> \<lbrace>grMu (pridx_gridx g)\<rbrace> < length d_mu
      \<and> d_mu ! \<lbrace>grMu (pridx_gridx g)\<rbrace> = bga.def_trmGR2 (grMu (pridx_gridx g))"
    using insert_new_index
    by (smt (verit, best) rev_fimage_eqI)
  then have d_mu_prop:
    "(\<forall>f' |\<in>| pr2_defining_functions g. \<lbrace>f'\<rbrace> < length d_mu \<and> d_mu ! \<lbrace>f'\<rbrace> = bga.def_trmPR2 f')
      \<and> \<lbrace>grMu (pridx_gridx g)\<rbrace> < length d_mu
      \<and> d_mu ! \<lbrace>grMu (pridx_gridx g)\<rbrace> = bga.def_trmGR2 (grMu (pridx_gridx g))"
    using d_prop by simp

  let ?S_mu = "\<lbrace>grMu (pridx_gridx g)\<rbrace> \<triangleright> ?S"

  have "\<forall>i |\<in>| ?S_mu. i < length d_mu"
    using d_mu_prop by simp
  moreover have "\<forall>i |\<in>| ?S_mu. i \<noteq> bga.unbounded_search_code (pridx_gridx g)"
  proof -
    have "\<forall>f'::gridx. \<lbrace>f'\<rbrace> \<noteq> bga.unbounded_search_code (pridx_gridx g)"
    proof
      fix f' :: gridx
      show "\<lbrace>f'\<rbrace> \<noteq> bga.unbounded_search_code (pridx_gridx g)"
        unfolding bga.unbounded_search_code_def
        by (cases f') (auto simp: encode_eq encode_gridx_def)
    qed
    then show ?thesis using encode_pridx_gridx by fastforce
  qed
  ultimately obtain d_mu_us where
    "\<forall>i |\<in>| ?S_mu. i < length d_mu_us \<and> d_mu_us ! i = d_mu ! i
      \<and> bga.unbounded_search_code (pridx_gridx g) < length d_mu_us
      \<and> d_mu_us ! (bga.unbounded_search_code (pridx_gridx g)) = bga.unbounded_search_def (pridx_gridx g)"
    using insert_new_index[of "?S_mu" "d_mu" "bga.unbounded_search_code (pridx_gridx g)"
                            "bga.unbounded_search_def (pridx_gridx g)"]
    by auto
  then have d_mu_us_prop:
    "(\<forall>f' |\<in>| pr2_defining_functions g. \<lbrace>f'\<rbrace> < length d_mu_us \<and> d_mu_us ! \<lbrace>f'\<rbrace> = bga.def_trmPR2 f')
      \<and> \<lbrace>grMu (pridx_gridx g)\<rbrace> < length d_mu_us
      \<and> d_mu_us ! \<lbrace>grMu (pridx_gridx g)\<rbrace> = bga.def_trmGR2 (grMu (pridx_gridx g))
      \<and> bga.unbounded_search_code (pridx_gridx g) < length d_mu_us
      \<and> d_mu_us ! (bga.unbounded_search_code (pridx_gridx g)) = bga.unbounded_search_def (pridx_gridx g)"
    using d_mu_prop by simp

  have "bga.pr2_ga_defined d g"
    using d_prop pr2_defined_contains bga.pr2_contains_definition_def by simp
  then have "bga.gr2_ga_defined d (pridx_gridx g)"
    using bga.defined_pridx_gridx by simp
  then have "bga.gr2_ga_defined d_mu_us (pridx_gridx g)"
    using d_mu_us_prop bga.defined_pridx_gridx bga.pr2_contains_definition_def pr2_defined_contains
    by presburger
  then have "bga.gr2_ga_defined d_mu_us (grMu (pridx_gridx g))"
    using d_mu_us_prop bga.gr2_ga_defined.intros(4) bga.gr2_contains_definition_def by simp
  then show ?thesis using bga.mu_pridx_def bga.mu_pridx_expressible by auto
qed

lemma metacircular_ga:
  "\<exists>dfns. \<forall>f::pridx. \<exists>t::trm. \<forall>x y. \<exists>sp. bga.os dfns (asn_val x y) sp t (pr2fi f x y)"
proof -
  obtain et_enc_pred_i :: pridx where et_enc_pred_i_prop: "pr2fi et_enc_pred_i = pr_eval.et_enc_pred"
    using n2pr_pr2fi pr_eval.n2pr_et_enc_pred by auto
  obtain cpair_i :: pridx where cpair_i_prop: "pr2fi cpair_i = cpair"
    using n2pr_pr2fi n2pr_cpair by auto
  obtain ei_i :: pridx where ei_i_prop: "pr2fi ei_i = (\<lambda>x y. cpy (pr_eval.ei_enc x y))"
    using n2pr_pr2fi pr_eval.n2pr_ei_enc n2pr_cpyI by presburger

  have "\<exists>dfns. bga.gr2_ga_defined dfns (mu_pridx et_enc_pred_i)
          \<and> bga.pr2_ga_defined dfns cpair_i
          \<and> bga.pr2_ga_defined dfns ei_i"
  proof -
    define S where "S \<equiv> pr2_defining_functions et_enc_pred_i
      |\<union>| pr2_defining_functions cpair_i |\<union>| pr2_defining_functions ei_i"
    obtain d where d_prop: "\<forall>f' |\<in>| S. bga.pr2_contains_definition d f'"
      unfolding bga.pr2_contains_definition_def
      using ex_dfns_for_fset
      by blast

    define S_enc where "S_enc \<equiv> encode |`| S"
    have "\<forall>i |\<in>| S_enc. i < length d"
      using d_prop by (simp add: bga.pr2_contains_definition_def S_enc_def)
    moreover have "\<forall>i |\<in>| S_enc. i \<noteq> \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace>"
    proof -
      have "\<forall>f'::pridx. \<lbrace>f'\<rbrace> \<noteq> \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace>"
        by (metis encode_eq encode_pridx_gridx gridx.distinct(11,5,9) pridx_gridx.elims)
      then show ?thesis by (simp add: S_enc_def)
    qed
    ultimately obtain d_mu where
      "(\<forall>f' |\<in>| S. \<lbrace>f'\<rbrace> < length d_mu \<and> d_mu ! \<lbrace>f'\<rbrace> = d ! \<lbrace>f'\<rbrace>)
        \<and> \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace> < length d_mu
        \<and> d_mu ! \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace> = bga.def_trmGR2 (grMu (pridx_gridx et_enc_pred_i))"
      unfolding S_def S_enc_def
      using insert_new_index
      by (smt (verit, best) rev_fimage_eqI)
    then have d_mu_prop:
      "(\<forall>f' |\<in>| S. \<lbrace>f'\<rbrace> < length d_mu \<and> d_mu ! \<lbrace>f'\<rbrace> = bga.def_trmPR2 f')
        \<and> \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace> < length d_mu
        \<and> d_mu ! \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace> = bga.def_trmGR2 (grMu (pridx_gridx et_enc_pred_i))"
      using d_prop by (simp add: S_def bga.pr2_contains_definition_def)

    define S_mu_enc where "S_mu_enc \<equiv> \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace> \<triangleright> S_enc"

    have "\<forall>i |\<in>| S_mu_enc. i < length d_mu"
      unfolding S_mu_enc_def using d_mu_prop S_enc_def by fastforce
    moreover have "\<forall>i |\<in>| S_mu_enc. i \<noteq> bga.unbounded_search_code (pridx_gridx et_enc_pred_i)"
    proof -
      have "\<forall>f'::gridx. \<lbrace>f'\<rbrace> \<noteq> bga.unbounded_search_code (pridx_gridx et_enc_pred_i)"
      proof
        fix f' :: gridx
        show "\<lbrace>f'\<rbrace> \<noteq> bga.unbounded_search_code (pridx_gridx et_enc_pred_i)"
          unfolding bga.unbounded_search_code_def
          by (cases f') (auto simp: encode_eq encode_gridx_def)
      qed
      then show ?thesis
        unfolding S_mu_enc_def S_enc_def
        using encode_pridx_gridx
        by fastforce
    qed
    ultimately obtain d_mu_us where
      "\<forall>i |\<in>| S_mu_enc. i < length d_mu_us \<and> d_mu_us ! i = d_mu ! i
        \<and> bga.unbounded_search_code (pridx_gridx et_enc_pred_i) < length d_mu_us
        \<and> d_mu_us ! (bga.unbounded_search_code (pridx_gridx et_enc_pred_i))
            = bga.unbounded_search_def (pridx_gridx et_enc_pred_i)"
      using insert_new_index[of "S_mu_enc" "d_mu" "bga.unbounded_search_code (pridx_gridx et_enc_pred_i)"
                              "bga.unbounded_search_def (pridx_gridx et_enc_pred_i)"]
      by auto
    then have d_mu_us_prop:
      "(\<forall>f' |\<in>| S. \<lbrace>f'\<rbrace> < length d_mu_us \<and> d_mu_us ! \<lbrace>f'\<rbrace> = bga.def_trmPR2 f')
        \<and> \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace> < length d_mu_us
        \<and> d_mu_us ! \<lbrace>grMu (pridx_gridx et_enc_pred_i)\<rbrace> = bga.def_trmGR2 (grMu (pridx_gridx et_enc_pred_i))
        \<and> bga.unbounded_search_code (pridx_gridx et_enc_pred_i) < length d_mu_us
        \<and> d_mu_us ! (bga.unbounded_search_code (pridx_gridx et_enc_pred_i))
          = bga.unbounded_search_def (pridx_gridx et_enc_pred_i)"
      using d_mu_prop by (simp add: S_enc_def S_mu_enc_def)

    have "bga.gr2_ga_defined d (pridx_gridx et_enc_pred_i)"
      by (simp add: pr2_defined_contains defined_pridx_gridx d_prop S_def bga.defined_pridx_gridx)
    then have "bga.gr2_ga_defined d_mu_us (pridx_gridx et_enc_pred_i)"
      using d_mu_us_prop
      by (simp add: S_def pr2_defined_contains bga.pr2_contains_definition_def bga.defined_pridx_gridx)
    moreover have "bga.pr2_ga_defined d_mu_us cpair_i"
      by (simp add: S_def d_mu_us_prop bga.pr2_contains_definition_def pr2_defined_contains)
    moreover have "bga.pr2_ga_defined d_mu_us ei_i"
      by (simp add: S_def d_mu_us_prop bga.pr2_contains_definition_def pr2_defined_contains)
    ultimately show ?thesis
      by (metis d_mu_us_prop bga.gr2_contains_definition_def bga.gr2_ga_defined.intros(4) mu_pridx_def)
  qed
  then show ?thesis
    using et_enc_pred_i_prop cpair_i_prop ei_i_prop bga.metacircular_cond
    by blast
qed

(* prove that the quantification rules are definable or admissible rules in the logic *)

end

end