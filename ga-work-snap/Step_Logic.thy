section "Logical operators implemented as step functions"

theory Step_Logic
  imports Step_Recursion
begin


section "Logical negation"

(* grounded logical negation defined computationally as a step function *)
(* XXX do we want evaluation to be delayed 1 step so we can get unprovability proofs based on y? *)
definition sfNeg :: "n2f \<Rightarrow> n2f" where
  "sfNeg p x y \<equiv> if sflock p x y = Suc 1 then Suc 0 else
                  if sflock p x y = Suc 0 then Suc 1 else 0"

lemma sfNeg_mono_suc: "sfNeg p x y = Suc r \<Longrightarrow> sfNeg p x (Suc y) = Suc r"
  by (metis Zero_not_Suc sfNeg_def sflock.simps(2))

lemma sfNeg_mono_d: "sfNeg p x y = Suc r \<Longrightarrow> sfNeg p x (y+d) = Suc r"
  by (induction d, auto simp: sfNeg_mono_suc)

lemma sfNeg_mono: "sfNeg p x y = Suc r \<Longrightarrow> y \<le> z \<Longrightarrow> sfNeg p x z = Suc r"
  using nat_le_iff_add sfNeg_mono_d by auto

lemma sflocked_sfNeg: "sflocked (sfNeg p)"
  using sfNeg_mono sflockedI by blast

lemma assumes p: "sfd p x y 1" shows "sfd (sfNeg p) x y 0"
proof -
  have "sflock p x y = Suc 1" using p sfd_def sflock_pred0 by force
  then have eqy: "sfNeg p x y = Suc 0" by (simp add: sfNeg_def)
  have "\<forall>z<y. sflock p x z = 0" using p sfd_def sflock_pred0 by auto
  then have "\<forall>z<y. sfNeg p x z = 0" by (simp add: sfNeg_def)
  then show ?thesis by (simp add: eqy sfd_def)
qed

lemma assumes p: "sfd p x y 0" shows "sfd (sfNeg p) x y 1"
proof -
  have "sflock p x y = Suc 0" using p sfd_def sflock_pred0 by force
  then have eqy: "sfNeg p x y = Suc 1" by (simp add: sfNeg_def)
  have "\<forall>z<y. sflock p x z = 0" using p sfd_def sflock_pred0 by auto
  then have "\<forall>z<y. sfNeg p x z = 0" by (simp add: sfNeg_def)
  then show ?thesis by (simp add: eqy sfd_def)
qed

lemma assumes d: "sfd p x y r" and r: "r > 1" shows "sfnt (sfNeg p) x"
proof -
  have "\<forall>z<y. sflock p x z = 0" by (meson d sfdE sfd_sflock)
  then have lty: "\<forall>z<y. sfNeg p x z = 0" by (simp add: sfNeg_def)
  have "\<forall>z\<ge>y. sflock p x z = Suc r" by (metis d sfdE sfd_sflock sflock_mono)
  then have "\<forall>z\<ge>y. sfNeg p x z = 0" using r sfNeg_def by auto
  then show ?thesis using lty not_le_imp_less sfnt_def by auto
qed


section "Logical disjunction"

(* XXX these work but I decided a different formulation of disjunction is better,
   based on enumeration rather than single-value termination

(* grounded logical disjunction defined computationally:
   takes two step functions computing the argument values p and q,
   and produces a step function computing the grounded result p \<or> q. *)
definition sfOr :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "sfOr p q \<equiv> sfpar (sfpar (sfOnly p 1) (sfOnly q 1)) (sfOnly2 p q 0)"

lemma n2pr_sfOrI [intro!]: "n2pr p \<Longrightarrow> n2pr q \<Longrightarrow> n2pr (sfOr p q)"
  by (unfold sfOr_def, auto)

(* the condition for sfOr to evaluate to true *)
lemma sfOr_sfde_1: "sfde (sfOr p q) x 1 \<longleftrightarrow> sfde p x 1 \<or> sfde q x 1"
proof (intro iffI)
  assume d: "sfde (sfOr p q) x 1"
  define pq where "pq \<equiv> sfpar (sfOnly p 1) (sfOnly q 1)"
  obtain y where "sfd (sfOr p q) x y 1" using d sfde_def by auto
  then have "pq x y = Suc 1"
    by (metis One_nat_def n_not_Suc_n old.nat.distinct(1) pq_def sfOnly2_ne0_eqr sfOr_def sfdE
        sflock_locked sflocked_sfOnly2 sflocked_sfpar sfpar_sflockE)
  then have "sfOnly p 1 x y = Suc 1 \<or> sfOnly q 1 x y = Suc 1"
    by (metis pq_def sflock_locked sflocked_sfOnly sfpar_sflockE)
  then show "sfde p x 1 \<or> sfde q x 1"
    by (metis Zero_not_Suc sfOnly_def sfde_sflock sflocked_lock sflocked_sfde)
next
  assume dp: "sfde p x 1 \<or> sfde q x 1"
  have nt0: "sfnt (sfOnly2 p q 0) x"
    using dp sfOnly2_sfde_ne_sfntI1 sfOnly2_sfde_ne_sfntI2 by auto
  define pq where "pq \<equiv> sfpar (sfOnly p 1) (sfOnly q 1)"
  obtain y where "sflock p x y = Suc 1 \<or> sflock q x y = Suc 1"
    by (meson dp sfdeE sfde_sflock)
  then have "sfOnly p 1 x y = Suc 1 \<or> sfOnly q 1 x y = Suc 1"
    using sfOnly_def by presburger
  then have "pq x y = Suc 1"
    using pq_def sfOnly_ne0_eqr sflock_locked sflocked_sfOnly sfpar_any_result sfpar_sole_result
    by force
  then show "sfde (sfOr p q) x 1"
    by (simp add: nt0 pq_def sfOr_def sflocked_sfde sflocked_sfpar sfpar_sfnt_sfdeI2)
qed

(* the condition for sfOr to evaluate to false *)
lemma sfOr_sfde_0: "sfde (sfOr p q) x 0 \<longleftrightarrow> sfde p x 0 \<and> sfde q x 0"
proof (intro iffI)
  assume d: "sfde (sfOr p q) x 0"
  have nt1: "sfnt (sfpar (sfOnly p 1) (sfOnly q 1)) x"
    by (metis d sfOnly_sfdeI sfOnly_sfde_ne_sfntI sfOnly_sfntI sfOr_sfde_1 sfnt_nex_sfde
        sfpar_sfnt_sfdeI2 zero_neq_one)
  then have "sfde (sfOnly2 p q 0) x 0" using d sfOr_def sfpar_sfnt_sfdeI1 by auto
  then show "sfde p x 0 \<and> sfde q x 0"
    by (metis sfOnly2_sfde_ne_sfntI1 sfOnly2_sfde_ne_sfntI2 sfOnly2_sfntI1 sfOnly2_sfntI2
        sfnt_nex_sfde)
next
  assume d: "sfde p x 0 \<and> sfde q x 0"
  have nt1: "sfnt (sfpar (sfOnly p 1) (sfOnly q 1)) x"
    using d sfOnly_sfde_ne_sfntI sfnt_nex_sfd sfpar_sfnt_sfdI2 by force
  have "sfde (sfOnly2 p q 0) x 0" by (simp add: d sfOnly2_sfdeI)
  then show "sfde (sfOr p q) x 0"
    using nt1 sfOr_def sfpar_sfnt_sfdeI1 by auto
qed

(* conjunction only ever yields an encoded boolean result *)
lemma assumes r: "sfOr p q x y = Suc r" shows "r = 0 \<or> r = 1"
proof -
  have "sfpar (sfOnly p 1) (sfOnly q 1) x y = Suc r \<or> sfOnly2 p q 0 x y = Suc r"
    by (smt (verit, ccfv_threshold) r sfOr_def sflock_locked sflocked_sfOnly2 sflocked_sfpar
        sfpar_sflockE)
  then show ?thesis
  proof (elim disjE)
    assume "sfpar (sfOnly p 1) (sfOnly q 1) x y = Suc r"
    then have "r = 1"
      by (metis nat.distinct(1) nat.sel(2) sfOnly_ne0_eqr sfdeE sfpar_sfdeE)
    then show "r = 0 \<or> r = 1" by simp
  next
    assume "sfOnly2 p q 0 x y = Suc r"
    then have "r = 0"
      by (metis Zero_not_Suc nat.sel(2) sfOnly2_ne0_eqr)
    then show "r = 0 \<or> r = 1" by simp
  qed
qed

*)

end