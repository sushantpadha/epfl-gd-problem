section "Basic definitions for formal systems of arithmetic"

theory Arithmetic
  imports Classical_Logic Grounded_Logic Function Step_Enumerable
begin


subsection "Arithmetic syntax"

(* natural number constructors *)
locale trm_nat_zero = fixes trm0 :: trm ("\<^bold>0")
locale trm_nat_suc = fixes trmSuc :: tc1 ("\<^bold>S _" [191] 190)
locale trm_nat_cons = trm_nat_zero + trm_nat_suc
begin

(* construct the literal numeral representation of a natural number in abstract syntax *)
fun trm_num :: "nat \<Rightarrow> trm" ("\<^bold>n_" [195] 195) where
    trm_num_0:   "trm_num (0) = \<^bold>0"
  | trm_num_suc: "trm_num (Suc i) = \<^bold>S (trm_num i)"

(* convenient shorthands for small numerals of interest *)
definition trm1 :: trm ("\<^bold>1") where "\<^bold>1 \<equiv> \<^bold>S \<^bold>0"
(*definition trm2 :: trm ("\<^bold>2") where "\<^bold>2 \<equiv> \<^bold>S \<^bold>1" when needed*)

end

locale trm_nat_pred = fixes trmPred :: tc1 ("\<^bold>P _" [191] 190)
locale trm_nat_add = fixes trmAdd :: tc2 (infixl "\<^bold>+" 165)
locale trm_nat_sub = fixes trmSub :: tc2 (infixl "\<^bold>-" 165)
locale trm_nat_mul = fixes trmMul :: tc2 (infixl "\<^bold>*" 170)

(* natural number type predicate for grounded deduction *)
locale trm_type_nat = fixes trmNat :: "trm \<Rightarrow> trm" ("_ \<^bold>N" [105] 105)

(* ordering inequality operators *)
locale trm_le = fixes trmLe :: tc2 (infix "\<^bold>\<le>" 150)
locale trm_lt = fixes trmLt :: tc2 (infix "\<^bold><" 150)
locale trm_ge = fixes trmGe :: tc2 (infix "\<^bold>\<ge>" 150)
locale trm_gt = fixes trmGt :: tc2 (infix "\<^bold>>" 150)

(* if-zero-else: conditional evaluation based on whether a natural number is zero *)
locale trm_ifz = fixes trmIfz :: tc3 ("_ \<^bold>\<zero>\<^bold>? _ \<^bold>: _" [101,100,100] 100)

(* GA-specific weak function-evaluation rules suitable for any standard semantics,
   leaving it undefined whether functions of unevaluated arguments ever reduce *)
locale ga_appI = entails + trm_dfns + trm_dap + trm_type_nat +
  assumes ir_appI: "dfn_subp d A t \<Longrightarrow> \<forall>i<length A. \<Gamma> \<turnstile> (A!i) \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c 
                    \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>trmApp d A]c"
locale ga_appE = entails + trm_dfns + trm_dap + trm_type_nat +
  assumes ir_appE: "dfn_subp d A t \<Longrightarrow> \<forall>i<length A. \<Gamma> \<turnstile> (A!i) \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>trmApp d A]c
                    \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c"

locale ga_app2I = well_formed_formula + entails + trm_dfns + trm_app2 + trm_type_nat +
  assumes ir_app2I: "dfn_sub2p d x y t \<Longrightarrow> \<Gamma> \<turnstile> x \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> y \<^bold>N \<Longrightarrow> wff c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c 
                     \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c"
locale ga_app2E = well_formed_formula + entails + trm_dfns + trm_app2 + trm_type_nat +
  assumes ir_app2E: "dfn_sub2p d x y t \<Longrightarrow> \<Gamma> \<turnstile> x \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> y \<^bold>N \<Longrightarrow> wff c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c 
                     \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c"


subsection "Arithmetic operators with term constructor assumptions"

(* same operators with distributivity-of-substitution assumptions *)
(* XXX obsolete *)
locale trm_nat_zero_subm = trm_nat_zero + assumes trm0_subm [simp]: "M\<downharpoonright>\<^bold>0 = \<^bold>0" begin
lemma trm0_sub1 [simp]: "[i\<Zpinj>s]\<^bold>0 = \<^bold>0" by (simp add: istc0_def istc0_sub1_distE subm_dist0_def)
lemma trm0_free [simp]: "free i \<^bold>0 = False" by (simp add: sub1_trm_free_iff_ex_ne)
lemma trm0_fresh [simp]: "fresh i \<^bold>0 = True" by (simp add: fresh_def)
end
locale trm_nat_suc_subm = trm_nat_suc + assumes trmSuc_subm [simp]: "M\<downharpoonright>(\<^bold>S a) = \<^bold>S(M\<downharpoonright>a)" begin
lemma trmSuc_sub1 [simp]: "[i\<Zpinj>s](\<^bold>S a) = \<^bold>S([i\<Zpinj>s]a)"
  by (metis sub1_def trmSuc_subm trm_sub1_eq_subm trm_to_trm_def)
lemma trmSuc_free [simp]: "free i (\<^bold>S a) = free i a" oops
end
locale trm_nat_cons_subm = trm_nat_cons + trm_nat_zero_subm + trm_nat_suc_subm
begin
lemma trm_num_subm [simp]: "M\<downharpoonright>\<^bold>nj = \<^bold>nj" by (induction j, auto)
lemma trm_num_sub1 [simp]: "[i\<Zpinj>s]\<^bold>nj = \<^bold>nj"
  by (simp add: trm_nat_zero_subm.trm0_sub1 trm_nat_zero_subm_def)
end

(* same operators with term constructor assumptions *)
locale trm_nat_zero_istc = trm_nat_zero + assumes trm0_istc: "istc0 \<^bold>0" begin
lemma trm0_subm [simp]: "M\<downharpoonright>\<^bold>0 = \<^bold>0" by (simp add: istc0_subm_distE trm0_istc)
lemma trm0_sub1 [simp]: "[i\<Zpinj>s]\<^bold>0 = \<^bold>0" by (simp add: istc0_sub1_distE trm0_istc)
lemma trm0_free [simp]: "free i \<^bold>0 = False" by (simp add: sub1_trm_free_iff_ex_ne)
lemma trm0_fresh [simp]: "fresh i \<^bold>0 = True" by (simp add: fresh_def)
end

locale trm_nat_suc_istc = trm_nat_suc + assumes trmSuc_istc: "istc1 trmSuc" begin
lemma trmSuc_subm [simp]: "M\<downharpoonright>(\<^bold>S a) = \<^bold>S(M\<downharpoonright>a)" by (simp add: istc1_subm_distE trmSuc_istc)
lemma trmSuc_sub1 [simp]: "[i\<Zpinj>s](\<^bold>S a) = \<^bold>S([i\<Zpinj>s]a)" by (simp add: istc1_sub1_distE trmSuc_istc)
lemma trmSuc_free [simp]: "free i (\<^bold>S a) = free i a" by (simp add: istc1_free_distE trmSuc_istc)
lemma trmSuc_fresh [simp]: "fresh i (\<^bold>S a) = fresh i a" by (simp add: fresh_def)
end

locale trm_nat_cons_istc = trm_nat_cons + trm_nat_zero_istc + trm_nat_suc_istc
begin
lemma trm_num_subm [simp]: "M\<downharpoonright>\<^bold>nj = \<^bold>nj" by (induction j, auto)
lemma trm_num_sub1 [simp]: "[i\<Zpinj>s]\<^bold>nj = \<^bold>nj" by (simp add: istc0_def istc0_sub1_distE subm_dist0_def)
lemma trm_num_free [simp]: "free i (\<^bold>nj) = False" by (induction j, auto)
lemma trm_num_fresh [simp]: "fresh i (\<^bold>nj) = True" by (simp add: fresh_def)
end

locale trm_nat_pred_istc = trm_nat_pred + assumes trmPred_istc: "istc1 trmPred" begin
lemma trmPred_subm [simp]: "M\<downharpoonright>(\<^bold>P a) = \<^bold>P(M\<downharpoonright>a)" by (simp add: istc1_subm_distE trmPred_istc)
lemma trmPred_sub1 [simp]: "[i\<Zpinj>s](\<^bold>P a) = \<^bold>P([i\<Zpinj>s]a)" by (simp add: istc1_sub1_distE trmPred_istc)
lemma trmPred_free [simp]: "free i (\<^bold>P a) = free i a" by (simp add: istc1_free_distE trmPred_istc)
lemma trmPred_fresh [simp]: "fresh i (\<^bold>P a) = fresh i a" by (simp add: fresh_def)
end

locale trm_type_nat_istc = trm_type_nat + assumes trmNat_istc: "istc1 trmNat" begin
lemma trmNat_subm [simp]: "M\<downharpoonright>(a \<^bold>N) = (M\<downharpoonright>a) \<^bold>N" by (simp add: istc1_subm_distE trmNat_istc)
lemma trmNat_sub1 [simp]: "[i\<Zpinj>s](a \<^bold>N) = ([i\<Zpinj>s]a) \<^bold>N" by (simp add: istc1_sub1_distE trmNat_istc)
lemma trmNat_free [simp]: "free i (a \<^bold>N) = free i a" by (simp add: istc1_free_distE trmNat_istc)
lemma trmNat_fresh [simp]: "fresh i (a \<^bold>N) = fresh i a" by (simp add: fresh_def)
end

locale trm_le_istc = trm_le + assumes trmLe_istc: "istc2 trmLe"
begin
lemma trmLe_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>\<le> b) = ([i\<Zpinj>s]a \<^bold>\<le> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmLe_istc)
lemma trmLe_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>\<le> b) = (M\<downharpoonright>a \<^bold>\<le> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmLe_istc)
lemma trmLe_free_dist [simp]: "free v (a \<^bold>\<le> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmLe_istc)
lemma trmLe_fresh_dist [simp]: "fresh v (a \<^bold>\<le> b) \<longleftrightarrow> fresh v a \<and> fresh v b" by (simp add: istc2_fresh_distE trmLe_istc)
end

locale trm_lt_istc = trm_lt + assumes trmLt_istc: "istc2 trmLt"
begin
lemma trmLt_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>< b) = ([i\<Zpinj>s]a \<^bold>< [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmLt_istc)
lemma trmLt_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>< b) = (M\<downharpoonright>a \<^bold>< M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmLt_istc)
lemma trmLt_free_dist [simp]: "free v (a \<^bold>< b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmLt_istc)
lemma trmLt_fresh_dist [simp]: "fresh v (a \<^bold>< b) \<longleftrightarrow> fresh v a \<and> fresh v b" by (simp add: istc2_fresh_distE trmLt_istc)
end

locale trm_ge_istc = trm_ge + assumes trmGe_istc: "istc2 trmGe"
begin
lemma trmGe_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>\<ge> b) = ([i\<Zpinj>s]a \<^bold>\<ge> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmGe_istc)
lemma trmGe_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>\<ge> b) = (M\<downharpoonright>a \<^bold>\<ge> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmGe_istc)
lemma trmGe_free_dist [simp]: "free v (a \<^bold>\<ge> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmGe_istc)
lemma trmGe_fresh_dist [simp]: "fresh v (a \<^bold>\<ge> b) \<longleftrightarrow> fresh v a \<and> fresh v b" by (simp add: istc2_fresh_distE trmGe_istc)
end

locale trm_gt_istc = trm_gt + assumes trmGt_istc: "istc2 trmGt"
begin
lemma trmGt_sub1_dist [simp]: "[i\<Zpinj>s](a \<^bold>> b) = ([i\<Zpinj>s]a \<^bold>> [i\<Zpinj>s]b)" by (simp add: istc2_sub1_distE trmGt_istc)
lemma trmGt_subm_dist [simp]: "M \<downharpoonright> (a \<^bold>> b) = (M\<downharpoonright>a \<^bold>> M\<downharpoonright>b)" by (simp add: istc2_subm_distE trmGt_istc)
lemma trmGt_free_dist [simp]: "free v (a \<^bold>> b) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmGt_istc)
lemma trmGt_fresh_dist [simp]: "fresh v (a \<^bold>> b) \<longleftrightarrow> fresh v a \<and> fresh v b" by (simp add: istc2_fresh_distE trmGt_istc)
end

locale trm_ifz_istc = trm_ifz + assumes trmIfz_istc: "istc3 trmIfz"
begin
lemma trmIfz_sub1_dist [simp]: "[i\<Zpinj>s](c \<^bold>\<zero>\<^bold>? a \<^bold>: b) = ([i\<Zpinj>s]c \<^bold>\<zero>\<^bold>? [i\<Zpinj>s]a \<^bold>: [i\<Zpinj>s]b)" by (simp add: istc3_sub1_distE trmIfz_istc)
lemma trmIfz_subm_dist [simp]: "M \<downharpoonright> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) = (M\<downharpoonright>c \<^bold>\<zero>\<^bold>? M\<downharpoonright>a \<^bold>: M\<downharpoonright>b)" by (simp add: istc3_subm_distE trmIfz_istc)
lemma trmIfz_free_dist [simp]: "free v (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<longleftrightarrow> free v c \<or> free v a \<or> free v b" by (simp add: istc3_free_distE trmIfz_istc)
lemma trmIfz_fresh_dist [simp]: "fresh v (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<longleftrightarrow> fresh v c \<and> fresh v a \<and> fresh v b" by (simp add: istc3_fresh_distE trmIfz_istc)
end


subsection "Well-formed arithmetic terms"

locale trm_nat_zero_wft = well_formed_term + trm_nat_zero +
  assumes wft_trm0 [simp]: "wft \<^bold>0"
locale trm_nat_suc_wft = well_formed_term + trm_nat_suc +
  assumes wft_trmSuc [simp]: "wft (\<^bold>S a) \<longleftrightarrow> wft a"
locale trm_nat_cons_wft = trm_nat_cons + trm_nat_zero_wft + trm_nat_suc_wft
begin
lemma wft_num [simp]: "wft (\<^bold>ni)" by (induction i, auto)
lemma wft_trm1 [simp]: "wft \<^bold>1" by (simp add: trm1_def)
end

locale trm_nat_pred_wft = well_formed_term + trm_nat_pred +
  assumes wft_trmPred [simp]: "wft (\<^bold>P a) \<longleftrightarrow> wft a"

locale trm_type_nat_wft = well_formed_formula + well_formed_term + trm_type_nat +
  assumes wft_trmNat [simp]: "wff (a \<^bold>N) \<longleftrightarrow> wft a"

locale trm_ifz_wft = well_formed_term + trm_ifz +
  assumes wft_trmIfz [simp]: "wft (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<longleftrightarrow> wft c \<and> wft a \<and> wft b"

locale trm_app2_wft = well_formed_term + trm_app2 +
  assumes wft_trmApp2 [simp]: "wft (d\<^bold>[a,b\<^bold>]) \<longleftrightarrow> wft a \<and> wft b"


subsection "Natural-number operators as primitives"

locale trm_nat_zero_prim =
  fixes opr0 :: opr
begin
definition trm0 :: "trm" ("\<^bold>0") where "\<^bold>0 \<equiv> trmOpr opr0 0 []"
sublocale trm_nat_zero_istc trm0 by (unfold_locales, unfold trm0_def, simp)
end

locale trm_nat_suc_prim =
  fixes oprSuc :: opr
begin
definition trmSuc :: "trm \<Rightarrow> trm" ("\<^bold>S _" [191] 190) where "\<^bold>S a \<equiv> trmOpr oprSuc 0 [a]"
sublocale trm_nat_suc_istc trmSuc by (unfold_locales, unfold trmSuc_def, simp)
end

locale trm_nat_cons_prim = trm_nat_zero_prim + trm_nat_suc_prim
begin
sublocale trm_nat_cons_istc trm0 trmSuc by (unfold_locales)
end

(* the predecessor operator as a primitive *)
locale trm_nat_pred_prim =
  fixes oprPred :: opr
begin
definition trmPred :: "trm \<Rightarrow> trm" ("\<^bold>P _" [191] 190) where "\<^bold>P a \<equiv> trmOpr oprPred 0 [a]"
sublocale trm_nat_pred_istc trmPred by (unfold_locales, unfold trmPred_def, simp)
end

(* If-zero-else conditional evaluation as a primitive *)
locale trm_ifz_prim =
  fixes oprIfz :: opr
begin
definition trmIfz :: "trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("_ \<^bold>\<zero>\<^bold>? _ \<^bold>: _" [101,100,100] 100)
  where "n \<^bold>\<zero>\<^bold>? a \<^bold>: b \<equiv> trmOpr oprIfz 0 [n,a,b]"
sublocale trm_ifz_istc trmIfz by (unfold_locales, unfold trmIfz_def, simp)
end


subsection "Natural-number operators as non-primitives defined with respect to others"

(* the natural-number type predicate defined as a reflexive equality test,
   appropriate for grounded systems in which all objects are natural numbers *)
locale trm_type_nat_def = trm_eq
begin
definition trmNat :: "trm \<Rightarrow> trm" ("_ \<^bold>N" [105] 105) where "a \<^bold>N \<equiv> a \<^bold>= a"
sublocale trm_type_nat trmNat .
end

locale trm_type_nat_def_istc = trm_type_nat_def + trm_eq_istc
begin
sublocale trm_type_nat_istc trmNat
proof (unfold_locales, intro istc1I)
  show "inj trmNat" by (metis inj_def istc2_injE(1) trmEq_istc trmNat_def)
  show "subm_dist1 trmNat" by (simp add: subm_dist1_def trm_type_nat_def.trmNat_def)
qed
end

(* define the boolean true and false constants based on zero being a natural number *)
locale trm_bool_def_nat = trm_nat_zero + trm_eq + trm_ne
begin
definition trmTrue :: "trm" ("\<^bold>\<T>") where "trmTrue \<equiv> \<^bold>0 \<^bold>= \<^bold>0"
definition trmFalse :: "trm" ("\<^bold>\<F>") where "trmFalse \<equiv> \<^bold>0 \<^bold>\<noteq> \<^bold>0"
sublocale trm_bool_true trmTrue .
sublocale trm_bool_false trmFalse .
end

(* ordering operators defined in terms of clamping natural-number subtraction *)
locale trm_le_def = trm_nat_sub + trm_nat_zero + trm_eq
begin
definition trmLe :: tc2 (infix "\<^bold>\<le>" 150) where
  "a \<^bold>\<le> b \<equiv> (a \<^bold>- b) \<^bold>= \<^bold>0"
sublocale trm_le trmLe .
end

locale trm_lt_def = trm_nat_sub + trm_nat_zero + trm_ne
begin
definition trmLt :: tc2 (infix "\<^bold><" 150) where
  "a \<^bold>< b \<equiv> (b \<^bold>- a) \<^bold>\<noteq> \<^bold>0"
sublocale trm_lt trmLt .
end

locale trm_ge_def = trm_nat_sub + trm_nat_zero + trm_eq
begin
definition trmGe :: tc2 (infix "\<^bold>\<ge>" 150) where
  "a \<^bold>\<ge> b \<equiv> (b \<^bold>- a) \<^bold>= \<^bold>0"
sublocale trm_ge trmGe .
end

locale trm_gt_def = trm_nat_sub + trm_nat_zero + trm_ne
begin
definition trmGt :: tc2 (infix "\<^bold>>" 150) where
  "a \<^bold>> b \<equiv> (a \<^bold>- b) \<^bold>\<noteq> \<^bold>0"
sublocale trm_gt trmGt .
end

(* if-zero defined in terms of if-then-else and equality *)
locale trm_ifz_def = trm_if + trm_eq + trm_nat_zero
begin
definition trmIfz :: "trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("_ \<^bold>\<zero>\<^bold>? _ \<^bold>: _" [101,100,100] 100) where
  "n \<^bold>\<zero>\<^bold>? a \<^bold>: b \<equiv> n \<^bold>= \<^bold>0 \<^bold>? a \<^bold>: b"
sublocale trm_ifz trmIfz .
end

subsection "Natural-number judgment as a primitive"

locale trm_type_nat_prim =
  fixes oprEq :: opr
begin
  definition trmNat :: "trm \<Rightarrow> trm" ("_ \<^bold>N" [105] 105) where "a \<^bold>N \<equiv> trmOpr oprEq 0 [a, a]"
  sublocale trm_type_nat trmNat .
end


subsection "Classical Peano-style inference rules for natural numbers"

text "These rules are intended to be usable also in logical systems more powerful than PRA,
      but which can express natural numbers and primitive-recursive functions on them."

(* successor equality elimination (injectivity) is common to classical and grounded arithmetic *)
locale ca_nat_suc_eqE = entails + trm_eq + trm_nat_suc +
  assumes ir_suc_eqE: "\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= b"               (* injectivity of successor *)

(* the successor of any natural number is not equal to zero:
   classical arithmetic assumes a is syntactically constrained to be a natural number *)
locale ca_nat_suc_ne0 = entails + trm_ne + trm_nat_cons +
  assumes ir_suc_ne0: "\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0"                              (* infinitude of successor *)

locale ca_nat_cons = entails + trm_nat_cons + ca_nat_suc_eqE + ca_nat_suc_ne0

(* mathematical induction over the natural numbers *)
locale ca_nat_ind = entails + trm_nat_cons +
  assumes ir_nat_ind: "\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>0]c \<Longrightarrow> c \<triangleright> \<Gamma> \<turnstile> [i\<Zpinj>\<^bold>S(\<^bold>vi)]c \<Longrightarrow> \<Gamma> \<turnstile> c"

(* addition is primitive in some formulations of number theory (e.g., Peano arithmetic) *)
locale ca_nat_add = entails + trm_eq + trm_nat_cons + trm_nat_add +
  assumes ir_add0: "\<Gamma> \<turnstile> a \<^bold>+ \<^bold>0 \<^bold>= a"
    and   ir_addS: "\<Gamma> \<turnstile> a \<^bold>+ \<^bold>S b \<^bold>= \<^bold>S (a \<^bold>+ b)"

(* multiplication is primitive in some formulations of number theory (e.g., Peano arithmetic) *)
locale ca_nat_mul = entails + trm_eq + trm_nat_cons + trm_nat_add + trm_nat_mul +
  assumes ir_mul0: "\<Gamma> \<turnstile> a \<^bold>* \<^bold>0 \<^bold>= \<^bold>0"
    and   ir_mulS: "\<Gamma> \<turnstile> a \<^bold>* \<^bold>S b \<^bold>= a \<^bold>+ (a \<^bold>* b)"


subsection "Natural-number inference rules for grounded arithmetic (GA)"

(* XXX in ga_ locale names, get rid of the _nat_ in rules not about the nat type predicate? *)

(* the most fundamental: zero is a natural number, which is a type-introduction rule in GA *)
locale ga_nat_zero = entails + trm_nat_zero + trm_type_nat +
  assumes ir_0: "\<Gamma> \<turnstile> \<^bold>0 \<^bold>N"

(* grounded arithmetic imposes an explicit natural-number type precondition *)
locale ga_nat_suc_ne0 = entails + trm_nat_cons + trm_type_nat + trm_ne + 
  assumes ir_suc_ne0: "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0"                  (* infinitude of successor *)

(* grounded arithmetic needs a few more primitive rules due to the lack of excluded middle *)
locale ga_nat_suc_eqI = entails + trm_eq + trm_nat_suc +
  assumes ir_suc_eqI: "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b"     (* successor equality introduction *)

(* grounded successor injectivity is unchanged from classical arithmetic *)
locale ga_nat_suc_eqE = ca_nat_suc_eqE

(* grounded similarly needs introduction and elimination rules for inequality *)
locale ga_nat_suc_neI = entails + trm_ne + trm_nat_suc +
  assumes ir_suc_neI: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b"     (* successor inequality introduction *)
locale ga_nat_suc_neE = entails + trm_ne + trm_nat_suc +
  assumes ir_suc_neE: "\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<noteq> b"     (* successor inequality elimination *)

(* typing rules for successor, derivable from the basic successor rules *)
locale ga_nat_sucTI = entails + trm_nat_suc + trm_type_nat +
  assumes ir_sucTI: "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>Sa \<^bold>N"               (* derivable from ir_suc_eqI *)
locale ga_nat_sucTE = entails + trm_nat_suc + trm_type_nat +
  assumes ir_sucTE: "\<Gamma> \<turnstile> \<^bold>Sa \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N"               (* derivable from ir_suc_eqE *)
locale ga_nat_suc_type = ga_nat_sucTI + ga_nat_sucTE

(* all the natural-number constructor rules in grounded arithmetic *)
locale ga_nat_cons = entails + trm_nat_cons + trm_type_nat + trm_eq + 
                     ga_nat_zero + ga_nat_suc_ne0 +
                     ga_nat_suc_eqI + ga_nat_suc_eqE +
                     ga_nat_suc_neI + ga_nat_suc_neE

(* natural numbers are reflexive, equal to themselves
   (derivable from gd_nat_obj and gd_eq_refl in GD) *)
locale ga_nat_eq_refl = entails + trm_eq + trm_type_nat +
  assumes ir_nat_eq_refl: "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= a"

(* GA-specific rule that equality is reflexive *only* for natural numbers (untrue in GD).
   But GA-style equality is definable in GD via a function like (a \<^bold>=\<^sub>N b) \<equiv> (a \<^bold>N \<and> a \<^bold>= b). *)
locale ga_eq_refl_nat = entails + trm_eq + trm_type_nat +
  assumes ir_eq_refl_nat: "\<Gamma> \<turnstile> a \<^bold>= a \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N"

(* GA-specific rules that anything unequal to anything else is a natural number;
   either is derivable from the other by reflexivity and substitution of equals for equals *)
locale ga_ne_nat1 = entails + trm_ne + trm_type_nat +
  assumes ir_ne_nat1: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N"
locale ga_ne_nat2 = entails + trm_ne + trm_type_nat +
  assumes ir_ne_nat2: "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>N"

(* natural-number predecessor *)
locale ga_pred_suc_eq = entails + trm_nat_suc + trm_nat_pred + trm_type_nat + trm_eq +
  assumes ir_pred_suc_eq: "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>P (\<^bold>S a) \<^bold>= a"   (* basic predecessor rule *)
locale ga_pred_zero_eq = entails + trm_nat_zero + trm_nat_suc + trm_nat_pred + trm_eq +
  assumes ir_pred_zero_eq: "\<Gamma> \<turnstile> \<^bold>P \<^bold>0 \<^bold>= \<^bold>0"                  (* for clamping predecessor *)

(* conditional-evaluation introduction rules using only the natural-number type predicate *)
locale ga_if_eqI1 = entails + trm_if + trm_type_nat + trm_eq + 
  assumes ir_nat_if_eqI1: "\<Gamma> \<turnstile> c \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= a"
locale ga_if_eqI2 = entails + trm_if + trm_type_nat + trm_eq + trm_neg +
  assumes ir_nat_if_eqI2: "\<Gamma> \<turnstile> \<^bold>\<not>c \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= b"

(* conditional if-zero introduction rules using only the natural-number type predicate *)
locale ga_ifz_eqI1 = well_formed_term + entails +
                     trm_nat_zero + trm_type_nat + trm_eq + trm_ifz +
  assumes ir_nat_ifz_eqI1: "\<Gamma> \<turnstile> c \<^bold>= \<^bold>0 \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> wft b \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a"
locale ga_ifz_eqI2 = well_formed_term + entails +
                     trm_nat_zero + trm_type_nat + trm_eq + trm_ne + trm_ifz +
  assumes ir_nat_ifz_eqI2: "\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0 \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>N \<Longrightarrow> wft a \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b"
locale ga_ifz_eqI = ga_ifz_eqI2 + ga_ifz_eqI1


(* minimal basis for grounded arithmetic relying only on natural numbers
   and equality and inequality, no other propositional logic operators *)
locale ga_minimal = entails_wfp + trm_dfns + trm_nat_cons + trm_nat_pred_istc +
                    ga_nat_zero + ga_nat_sucTI +
                    ga_pred_suc_eq + ga_nat_suc_eqE + ga_nat_suc_ne0 + ga_nat_suc_neI + 
                    ga_nat_eq_refl + ga_eq_refl_nat + gd_ne_minimal + ga_app2I +
                    trm_var_wft + trm_nat_pred_wft + trm_eq_wff
begin

(* GA-specific: anything that is equal to anything is a natural number *)
lemma ir_eq_any_nat1: "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N"
  by (simp add: ir_eq_any_refl1 ir_eq_refl_nat)
lemma ir_eq_any_nat2: "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>N"
  by (simp add: ir_eq_any_refl2 ir_eq_refl_nat)

(* for any natural number i, GA can prove that the numeral for i is a natural number *)
lemma ir_numTI: "\<Gamma> \<turnstile> \<^bold>ni \<^bold>N"
proof (induction i)
  have "\<Gamma> \<turnstile> \<^bold>0 \<^bold>N" by (rule ir_0)
  then show "\<Gamma> \<turnstile> \<^bold>n0 \<^bold>N" by simp
next
  fix i
  assume "\<Gamma> \<turnstile> \<^bold>ni \<^bold>N"
  then have "\<Gamma> \<turnstile> \<^bold>S(\<^bold>ni) \<^bold>N" by (simp add: ir_sucTI)
  then show "\<Gamma> \<turnstile> \<^bold>nSuc i \<^bold>N" by simp
qed

(* zero is reflexive, equal to itself *)
lemma ir_0_refl: "\<Gamma> \<turnstile> \<^bold>0 \<^bold>= \<^bold>0" by (simp add: ir_0 ir_nat_eq_refl)

(* the numeral for 0 is equal to the constant 0 *)
lemma ir_n0_eq_0: "\<Gamma> \<turnstile> \<^bold>n0 \<^bold>= \<^bold>0" by (simp add: ir_0_refl)
lemma ir_0_eq_n0: "\<Gamma> \<turnstile> \<^bold>0 \<^bold>= \<^bold>n0" by (simp add: ir_0_refl)

(* GA proves that any concrete numeral is reflexive, equal to itself *)
lemma ir_eq_num_refl: "\<Gamma> \<turnstile> \<^bold>ni \<^bold>= \<^bold>ni"
  by (simp add: ir_nat_eq_refl ir_numTI)

(* GA can prove any two unequal numerals to be unequal *)
lemma ir_ne_num_neI: "x \<noteq> y \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>nx \<^bold>\<noteq> \<^bold>ny"
proof -
  have "\<And>x y. x < y \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>nx \<^bold>\<noteq> \<^bold>ny"
  proof -
    fix x y
    show "x < y \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>nx \<^bold>\<noteq> \<^bold>ny"
    proof (induction x arbitrary: y)
      fix y
      show "0 < y \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>n0 \<^bold>\<noteq> \<^bold>ny"
        by (metis Zero_not_Suc gr0_implies_Suc ir_ne_sym ir_numTI ir_suc_ne0 trm_num.elims)
    next
      fix x y
      assume "\<And>y. x < y \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>nx \<^bold>\<noteq> \<^bold>ny" and "Suc x < y"
      then show "\<Gamma> \<turnstile> \<^bold>nSuc x \<^bold>\<noteq> \<^bold>ny" using Suc_less_eq2 ir_suc_neI by force
    qed
  qed
  then show "x \<noteq> y \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>nx \<^bold>\<noteq> \<^bold>ny"
    by (meson ir_ne_sym linorder_neqE_nat)
qed

(* successor type elimination *)
lemma ir_sucTE: "\<Gamma> \<turnstile> \<^bold>Sa \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N"
  using ir_eq_any_nat2 ir_nat_eq_refl ir_suc_eqE by blast

(* anything equal to the successor of anything is not equal to zero *)
lemma ir_eq_suc_ne0: "\<Gamma> \<turnstile> a \<^bold>= \<^bold>Sb \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<noteq> \<^bold>0"
proof -
  assume eq: "\<Gamma> \<turnstile> a \<^bold>= \<^bold>Sb"
  then have "\<Gamma> \<turnstile> \<^bold>Sb \<^bold>N" by (simp add: ir_eq_any_nat2)
  then have "\<Gamma> \<turnstile> b \<^bold>N" using ir_sucTE by blast 
  then have "\<Gamma> \<turnstile> \<^bold>Sb \<^bold>\<noteq> \<^bold>0" by (simp add: ir_suc_ne0)
  then show "\<Gamma> \<turnstile> a \<^bold>\<noteq> \<^bold>0" using eq ir_eq_sym ir_ne_eq_ne1 by blast
qed

(* predecessor cancels successor for any concrete numeral *)
lemma ir_num_pred_eq: "\<Gamma> \<turnstile> \<^bold>P(\<^bold>S(\<^bold>ni)) \<^bold>= \<^bold>ni"
  by (simp add: ir_numTI ir_pred_suc_eq)

(* equality to successor implies predecessor equality of predecessor *)
lemma eq_suc_pred_eq: "\<Gamma> \<turnstile> a \<^bold>= \<^bold>Sb \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>Pa \<^bold>= b"
proof -
  assume eqs: "\<Gamma> \<turnstile> a \<^bold>= \<^bold>Sb"
  then have "\<Gamma> \<turnstile> b \<^bold>N" using ir_eq_any_nat2 ir_sucTE by blast
  then have peq:  "\<Gamma> \<turnstile> \<^bold>P(\<^bold>Sb) \<^bold>= b" using ir_pred_suc_eq by auto
  obtain i where f: "fresh i b" using fresh_trm_ex by blast
  from eqs have "\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>Sb](\<^bold>P(\<^bold>vi) \<^bold>= b) \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>a](\<^bold>P(\<^bold>vi) \<^bold>= b)"
    by (meson entails_wff ir_eq_subsym peq wff_trmEq wft_trmPred wft_var)
  then show "\<Gamma> \<turnstile> \<^bold>Pa \<^bold>= b" by (simp add: f peq sub1_trm_fresh_eq)
qed

(* a useful special case of application-introduction to equality *)
lemma ir_app2_eqI:
  assumes t: "dfn_sub2p d a b t" and a: "\<Gamma> \<turnstile> a \<^bold>N" and b: "\<Gamma> \<turnstile> b \<^bold>N" and c: "\<Gamma> \<turnstile> t \<^bold>= c"
  shows "\<Gamma> \<turnstile> d\<^bold>[a,b\<^bold>] \<^bold>= c"
proof -
  obtain i where f: "fresh i c" using fresh_trm_ex by auto
  have "\<Gamma> \<turnstile> [i\<Zpinj>t](\<^bold>vi \<^bold>= c)" by (simp add: c f sub1_trm_fresh_eq)
  then have "\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[a,b\<^bold>]](\<^bold>vi \<^bold>= c)"
    by (metis a b c entails_wff ir_app2I t wff_trmEq wft_var)
  then show "\<Gamma> \<turnstile> d\<^bold>[a,b\<^bold>] \<^bold>= c" by (simp add: f sub1_trm_fresh_eq)
qed

(* a formula provably equal to one numeral is provably unequal to all others *)
lemma eq_num_ne: assumes eq: "\<emptyset> \<turnstile> a \<^bold>= \<^bold>ni" and ne: "i \<noteq> j" shows "\<emptyset> \<turnstile> a \<^bold>\<noteq> \<^bold>nj"
  using eq ir_ne_num_neI ir_ne_trans ne by force

end


subsection "GA-specific inference rules for predicate-logic quantifiers"

(* inference rules for existential quantification over natural numbers *)
locale ga_exI = entails + trm_ex + trm_type_nat +
  assumes ir_exI: "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b \<Longrightarrow> \<Gamma> \<turnstile> trmEx b"
locale ga_exE = entails + trm_ex + trm_type_nat +
  assumes ir_exE: "\<Gamma> \<turnstile> trmEx b \<Longrightarrow> \<^bold>v\<^sub>0 \<^bold>N \<triangleright> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c \<Longrightarrow> \<Gamma> \<turnstile> c"
locale ga_ex = ga_exI + ga_exE

(* traditional inference rules for universal quantification over natural numbers *)
locale ga_allI = entails + trm_all + trm_type_nat +
  assumes ir_allI: "\<^bold>v\<^sub>0 \<^bold>N \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> b \<Longrightarrow> \<Gamma> \<turnstile> trmAll b"
locale ga_allE = entails + trm_all + trm_type_nat +
  assumes ir_allE: "\<Gamma> \<turnstile> trmAll b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b"
locale ga_all = ga_allI + ga_allE

(* inductive universal quantification introduction rule *)
locale ga_all_indI = entails + trm_all + trm_nat_cons + trm_type_nat +
  assumes ir_all_indI: "\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<^bold>0]\<downharpoonright>b \<Longrightarrow> \<^bold>v\<^sub>0 \<^bold>N \<triangleright> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<^bold>S \<^bold>v\<^sub>0]\<downharpoonright>b \<Longrightarrow> \<Gamma> \<turnstile> trmAll b"


subsection "Deriving natural-number inference rules from standard axioms"

(* first a locale just rich enough to express the natural-number axioms as assumptions *)
locale nat_axioms = entails + trm_imp + trm_eq + trm_ne + trm_nat_cons +
  assumes ax_suc_ne0: "\<emptyset> \<turnstile> \<^bold>S \<^bold>v\<^sub>0 \<^bold>\<noteq> \<^bold>0"                  (* non-wraparound of successor *)
    and   ax_suc_inj: "\<emptyset> \<turnstile> \<^bold>S \<^bold>v\<^sub>0 \<^bold>= \<^bold>S \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1"    (* injectivity of successor *)

(* then a locale rich enough to derive corresponding inference rules from the axioms *)
locale nat_axioms_rules = nat_axioms + 
                          entails_subm + trm_imp_subm + trm_eq_subm + trm_ne_subm + 
                          trm_nat_cons_subm + cl_struct + cl_imp
begin

(* expand the axioms into inference rules *)
lemma ir_suc_ne0: "\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0"
proof -
  have "\<emptyset> \<turnstile> \<^bold>S \<^bold>v\<^sub>0 \<^bold>\<noteq> \<^bold>0" by (rule ax_suc_ne0)
  then have "[0\<mapsto>a]\<downharpoonright>\<emptyset> \<turnstile> [0\<mapsto>a]\<downharpoonright>(\<^bold>S \<^bold>v\<^sub>0 \<^bold>\<noteq> \<^bold>0)" by (rule entails_subm)
  then have "\<emptyset> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0" by (simp add: emptyset_fset_def)
  then show "\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0" by (rule ir_wkempty)
qed

lemma ir_suc_eqE: "\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= b"
proof -
  assume sab: "\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b"
  have "\<emptyset> \<turnstile> \<^bold>S \<^bold>v\<^sub>0 \<^bold>= \<^bold>S \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1" by (rule ax_suc_inj)
  then have "[0\<mapsto>a,1\<mapsto>b]\<downharpoonright>\<emptyset> \<turnstile> [0\<mapsto>a,1\<mapsto>b]\<downharpoonright>(\<^bold>S \<^bold>v\<^sub>0 \<^bold>= \<^bold>S \<^bold>v\<^sub>1 \<^bold>\<longrightarrow> \<^bold>v\<^sub>0 \<^bold>= \<^bold>v\<^sub>1)" by (rule entails_subm)
  then have "\<emptyset> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b \<^bold>\<longrightarrow> a \<^bold>= b" by (simp add: emptyset_fset_def)
  then have imp: "\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b \<^bold>\<longrightarrow> a \<^bold>= b" by (rule ir_wkempty)
  from imp and sab show "\<Gamma> \<turnstile> a \<^bold>= b" by (rule ir_impE)
qed

end


subsection "Natural number inference rules for type-rich grounded deduction (GD)"

(* any natural number is a comparable object in GD *)
locale gd_nat_obj = entails + trm_type_nat + trm_type_obj +
  assumes ir_nat_obj: "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>O"         (* a natural number is an object *)

(* any comparable object may be type-tested for whether it is a natural number *)
locale gd_obj_nat_bool = entails + trm_type_nat + trm_type_obj + trm_type_bool +
  assumes ir_obj_nat_bool: "\<Gamma> \<turnstile> a \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> (a \<^bold>N) \<^bold>B"

(* GD natural-number rules inherited from GA *)
locale gd_nat_zero = ga_nat_zero
locale gd_nat_suc_ne0 = ga_nat_suc_ne0
locale gd_nat_suc_eqI = ga_nat_suc_eqI
locale gd_nat_suc_eqE = ga_nat_suc_eqE
locale gd_nat_suc_neI = ga_nat_suc_neI
locale gd_nat_suc_neE = ga_nat_suc_neE

locale gd_nat_cons = gd_nat_suc_ne0 + gd_nat_suc_eqI + gd_nat_suc_eqE + gd_nat_suc_neI + gd_nat_suc_neE

(* typing rules for successor, derivable from the basic successor rules *)
locale gd_nat_sucTI = ga_nat_sucTI
locale gd_nat_sucTE = ga_nat_sucTE
locale gd_nat_suc_type = gd_nat_sucTI + gd_nat_sucTE

(* sometimes we need a primitive predecessor operation too *)
locale gd_pred_suc_eq = ga_pred_suc_eq
locale gd_pred_zero_eq = ga_pred_zero_eq

(* typing rules for predecessor, sometimes need to be primitive *)
locale gd_nat_pred_type = entails + trm_nat_pred + trm_type_nat +
  assumes ir_pred_TI: "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>Pa \<^bold>N"
    and   ir_pred_TE: "\<Gamma> \<turnstile> \<^bold>Pa \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N"

(* grounded natural-number induction requires habeas quid typing conditions *)
locale gd_nat_ind = entails + trm_nat_cons + trm_type_nat +
  assumes  ir_nat_ind: "hyp_not_free i \<Gamma> \<Longrightarrow> \<Gamma> \<turnstile> [i\<mapsto>\<^bold>0]\<downharpoonright>c \<Longrightarrow> \<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma> \<turnstile> [i\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c
                        \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> [i\<mapsto>a]\<downharpoonright>c"


section "Proof derivation rules for natural numbers"

subsection "Classical natural-number proof derivation rules"

locale prf_ga_nat_zero = prf_derives + trm_nat_zero + trm_type_nat +
  assumes pr_0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>0 \<^bold>N\<rbrakk>"
begin
sublocale ga_nat_zero entails "\<^bold>0" trmNat
proof (unfold_locales)
  fix \<Gamma>
  show "\<Gamma> \<turnstile> \<^bold>0 \<^bold>N" using entails_derivesI pr_0 valid.simps(1) by blast
qed
end

locale prf_ca_nat_suc_eqE = prf_derives + trm_nat_suc + trm_eq + 
  assumes pr_suc_eqE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"      (* injectivity of successor *)
begin
sublocale ca_nat_suc_eqE entails "(\<^bold>=)" trmSuc
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>= b"
    by (meson entails.cases entails_derivesI pr_suc_eqE prf_derives.proves_contains
        proves_valid)
qed
end

locale prf_ca_suc_ne0 = prf_derives + trm_ne + trm_nat_cons +
  assumes pr_suc_ne0: "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>"                (* classical infinitude of successor *)

locale prf_ca_nat_cons = prf_derives + trm_nat_cons + prf_ca_nat_suc_eqE + prf_ca_suc_ne0

(* classical mathematical induction on arbitrary variables,
   or only on variable 0 for minimalist formulations *)
locale prf_ca_nat_ind = prf_derives + trm_nat_cons +
  assumes pr_nat_ind: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>0]c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> [i\<Zpinj>\<^bold>S(\<^bold>vi)]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
locale prf_ca_nat_ind0 = prf_derives + trm_nat_cons +
  assumes pr_nat_ind0: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>0]c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> [0\<Zpinj>\<^bold>S(\<^bold>v0)]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

(* all the basic natural-number rules *)
locale prf_ca_nat_rules = prf_ca_nat_cons + prf_ca_nat_ind

(* derive the natural-number entailments from the proof-derivation rules *)
locale prf_ca_nat = prf_derives_mono + prf_ca_nat_rules
begin
print_locale ca_nat_cons
sublocale ca_nat_cons "(\<turnstile>)"  "\<^bold>0" trmSuc "(\<^bold>=)" "(\<^bold>\<noteq>)"
proof (unfold_locales)
  fix \<Gamma> a
  have "[] \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>" by (rule pr_suc_ne0)
  then show "\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0" by (intro entails_derivesI, auto)
qed

sublocale ca_nat_ind "(\<turnstile>)" "\<^bold>0" trmSuc
proof (unfold_locales)
  fix \<Gamma> i c
  show "\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>0]c \<Longrightarrow> c \<triangleright> \<Gamma> \<turnstile> [i\<Zpinj>\<^bold>S(\<^bold>vi)]c \<Longrightarrow> \<Gamma> \<turnstile> c"
  proof (elim entails_containsE)
    fix P1 P2
    assume v1: "valid P1" and p1: "P1 \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>0]c\<rbrakk>" and 
           v2: "valid P2" and p2: "P2 \<C>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> [i\<Zpinj>\<^bold>S(\<^bold>vi)]c\<rbrakk>"
    from v1 and v2 have v': "valid (P1 @ P2)" by (rule valid_appendI)
    from p1 have p1': "P1 @ P2 \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>\<^bold>0]c\<rbrakk>" by (simp)
    from p2 have p2': "P1 @ P2 \<C>\<lbrakk>c \<triangleright> \<Gamma> \<turnstile> [i\<Zpinj>\<^bold>S(\<^bold>vi)]c\<rbrakk>" by (simp)
    from p1' and p2' have p': "P1 @ P2 \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" by (rule pr_nat_ind)
    from v' and p' show "\<Gamma> \<turnstile> c" by (rule entails_derivesI)
  qed
qed

end


subsection "Grounded arithmetic proof derivation rules"

locale prf_ga_nat_suc_ne0 = prf_derives + trm_nat_cons + trm_type_nat + trm_ne + 
  assumes pr_suc_ne0: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>"
begin
sublocale ga_nat_suc_ne0  entails "\<^bold>0" trmSuc trmNat "(\<^bold>\<noteq>)"
proof (unfold_locales)
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0"
    by (metis entails_containsE pr_suc_ne0 prf_derives.entails_derivesI)
qed
end

locale prf_ga_nat_suc_eqI = prf_derives + trm_nat_suc + trm_eq +
  assumes pr_suc_eqI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>"
begin
sublocale ga_nat_suc_eqI entails "(\<^bold>=)" trmSuc
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<^bold>= b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b"
    by (meson entails_containsE entails_derivesI pr_suc_eqI)
qed
end

locale prf_ga_nat_suc_eqE = prf_ca_nat_suc_eqE

locale prf_ga_nat_suc_neI = prf_derives + trm_nat_suc + trm_ne +
  assumes pr_suc_neI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>"
begin
sublocale ga_nat_suc_neI entails "(\<^bold>\<noteq>)" trmSuc
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b"
    by (meson entails_containsE entails_derivesI pr_suc_neI)
qed
end

locale prf_ga_nat_suc_neE = prf_derives + trm_nat_suc + trm_ne +
  assumes pr_suc_neE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
begin
sublocale ga_nat_suc_neE entails "(\<^bold>\<noteq>)" trmSuc
proof (unfold_locales)
  fix \<Gamma> a b
  show "\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>\<noteq> b"
    by (meson entails_containsE entails_derivesI pr_suc_neE)
qed
end

(* all the natural-number constructor rules in grounded arithmetic (GA) *)
locale prf_ga_nat_cons = prf_derives + trm_nat_cons + trm_type_nat + trm_eq +
                         prf_ga_nat_zero + prf_ga_nat_suc_ne0 + 
                         prf_ga_nat_suc_eqI + prf_ga_nat_suc_eqE +
                         prf_ga_nat_suc_neI + prf_ga_nat_suc_neE

locale prf_gd_nat_pred_type = prf_derives + trm_nat_pred + trm_type_nat +
  assumes pr_pred_TI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>Pa \<^bold>N\<rbrakk>"
    and   pr_pred_TE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>Pa \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>"

(* XXX switch to single-variable substitution, from which multi-variable is deriable *)
locale prf_gd_nat_ind = prf_ga_nat_cons + trm_type_nat +
  assumes  pr_nat_ind:   "hyp_not_free i \<Gamma> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>\<^bold>0]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma> \<turnstile> [i\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c\<rbrakk>
                                    \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>a]\<downharpoonright>c\<rbrakk>"

(* minimalist formulation of grounded arithmetic induction, avoiding need for hyp_not_free by
   lifting the background hypotheses but constraining the induction variable to be variable 0 *)
locale prf_gd_nat_ind0 = prf_ga_nat_cons + trm_type_nat +
  assumes  pr_nat_ind0:   "P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>0]c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v0 \<^bold>N \<triangleright> c \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> [0\<Zpinj>\<^bold>S(\<^bold>v0)]c\<rbrakk>
                                    \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<Zpinj>a]c\<rbrakk>"


(* natural-number predecessor *)
locale prf_ga_pred_suc_eq = prf_derives + trm_nat_suc + trm_nat_pred + trm_type_nat + trm_eq +
  assumes pr_pred_suc_eq: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P (\<^bold>S a) \<^bold>= a\<rbrakk>"
begin
sublocale ga_pred_suc_eq entails trmSuc trmPred trmNat trmEq
proof (unfold_locales)
  fix \<Gamma> a
  show "\<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> \<Gamma> \<turnstile> \<^bold>P (\<^bold>S a) \<^bold>= a"
    by (meson entails_containsE pr_pred_suc_eq prf_derives.entails_derivesI)
qed
end


(* if-zero-else conditional evaluation *)
locale prf_ga_ifz_eqI1 = well_formed_term + prf_derives_mono +
                         trm_nat_zero + trm_type_nat + trm_eq + trm_ifz +
  assumes pr_nat_ifz_eqI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> wft b \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a\<rbrakk>"
begin
sublocale ga_ifz_eqI1 wft entails "\<^bold>0" trmNat "(\<^bold>=)" trmIfz
proof (unfold_locales)
  fix \<Gamma> c a b
  show "\<Gamma> \<turnstile> c \<^bold>= \<^bold>0 \<Longrightarrow> \<Gamma> \<turnstile> a \<^bold>N \<Longrightarrow> wft b \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a"
    by (meson entails_contains2E pr_nat_ifz_eqI1 prf_derives.entails_derivesI)
qed
end

locale prf_ga_ifz_eqI2 = well_formed_term + prf_derives_mono +
                         trm_nat_zero + trm_type_nat + trm_eq + trm_ne + trm_ifz +
  assumes pr_nat_ifz_eqI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk> \<Longrightarrow> wft a \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b\<rbrakk>"
begin
sublocale ga_ifz_eqI2 wft entails "\<^bold>0" trmNat "(\<^bold>=)" "(\<^bold>\<noteq>)" trmIfz
proof (unfold_locales)
  fix \<Gamma> c a b
  show "\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0 \<Longrightarrow> \<Gamma> \<turnstile> b \<^bold>N \<Longrightarrow> wft a \<Longrightarrow> \<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b"
    by (meson entails_contains2E pr_nat_ifz_eqI2 prf_derives.entails_derivesI)
qed
end

locale prf_ga_ifz_eqI = prf_ga_ifz_eqI2 + prf_ga_ifz_eqI1


locale prf_ga_app2I = well_formed_formula + prf_derives_mono + trm_dfns + trm_app2 + trm_type_nat +
  assumes pr_app2I: "dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow> wff c \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>
                     \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>"
begin

sublocale ga_app2I wff entails dfns trmApp2 trmNat
proof (unfold_locales)
  fix d x y t \<Gamma> i c
  assume d: "dfn_sub2p d x y t" and x: "\<Gamma> \<turnstile> x \<^bold>N" and y: "\<Gamma> \<turnstile> y \<^bold>N" and w: "wff c" and c: "\<Gamma> \<turnstile> [i\<Zpinj>t]c"
  obtain Px where vx: "valid Px" and Px: "Px \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk>" by (meson entails_containsE x)
  obtain Py where vy: "valid Py" and Py: "Py \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>" by (meson entails_containsE y)
  obtain Pc where vc: "valid Pc" and Pc: "Pc \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" by (meson entails_containsE c)
  define P where "P \<equiv> Px @ Py @ Pc"
  have v': "valid P" by (simp add: P_def valid_appendI vc vx vy)
  have x': "P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk>" by (simp add: P_def Px)
  have y': "P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>" by (simp add: P_def Py)
  have c': "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" by (simp add: P_def Pc)
  have "P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" using c' d pr_app2I w x' y' by blast
  then show "\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c" using entails_derivesI v' by auto
qed

end

locale prf_ga_app2E = prf_derives_mono + trm_dfns + trm_app2 + trm_type_nat +
  assumes pr_app2E: "dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow> wff c \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk> 
                     \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>"
begin

sublocale ga_app2E wff entails dfns trmApp2 trmNat
proof (unfold_locales)
  fix d x y t \<Gamma> i c
  assume d: "dfn_sub2p d x y t" and x: "\<Gamma> \<turnstile> x \<^bold>N" and y: "\<Gamma> \<turnstile> y \<^bold>N" and w: "wff c" and c: "\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c"
  obtain Px where vx: "valid Px" and Px: "Px \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk>" by (meson entails_containsE x)
  obtain Py where vy: "valid Py" and Py: "Py \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>" by (meson entails_containsE y)
  obtain Pc where vc: "valid Pc" and Pc: "Pc \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" by (meson entails_containsE c)
  define P where "P \<equiv> Px @ Py @ Pc"
  have v': "valid P" by (simp add: P_def valid_appendI vc vx vy)
  have x': "P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk>" by (simp add: P_def Px)
  have y': "P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>" by (simp add: P_def Py)
  have c': "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" by (simp add: P_def Pc)
  thm  pr_app2E
  have "P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" using c' d pr_app2E x' y' by auto
  then show "\<Gamma> \<turnstile> [i\<Zpinj>t]c" using entails_derivesI v' by auto
qed

end


subsection "GA-specific proof derivation rules for predicate-logic quantifiers"

(* inference rules for existential quantification over natural numbers *)
locale prf_ga_exI = prf_derives + trm_ex + trm_type_nat +
  assumes pr_exI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmEx b\<rbrakk>"
locale prf_ga_exE = prf_derives + trm_ex + trm_type_nat +
  assumes pr_exE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmEx b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v\<^sub>0 \<^bold>N \<triangleright> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> \<upharpoonleft>c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"

(* traditional inference rules for universal quantification over natural numbers *)
locale prf_ga_allI = prf_derives + trm_all + trm_type_nat +
  assumes pr_allI: "P \<C>\<lbrakk>\<^bold>v\<^sub>0 \<^bold>N \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmAll b\<rbrakk>"
locale prf_ga_allE = prf_derives + trm_all + trm_type_nat +
  assumes pr_allE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> trmAll b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<upharpoonleft>a]\<downharpoonright>b\<rbrakk>"

(* inductive universal quantification introduction rule *)
locale prf_ga_all_indI = prf_derives + trm_all + trm_nat_cons + trm_type_nat +
  assumes pr_all_indI: "P \<C>\<lbrakk>\<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<^bold>0]\<downharpoonright>b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>v\<^sub>0 \<^bold>N \<triangleright> b \<triangleright> \<upharpoonleft>\<Gamma> \<turnstile> [0\<mapsto>\<^bold>S \<^bold>v\<^sub>0]\<downharpoonright>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> trmAll b\<rbrakk>"


(* XXX derive the corresponding inference rules *)


subsection "Primitive-recursive functions"
(* XXX obsoleted by the above? *)

(* a target logic with a term representation for every 2-argument primitive-recursive function *)
locale trm_pr2_rep =
  fixes trmPR2 :: "pridx \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm"

(* a target logic that can prove an equality statement for all correct results *)
locale trm_pr2_eq = entails + trm_eq + trm_nat_cons + trm_pr2_rep +
  assumes pr2_eq: "pr2fi f x y = z \<Longrightarrow> \<Gamma> \<turnstile> trmPR2 f (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz"

(* a target logic that can prove an inequality statement for all incorrect results *)
locale trm_pr2_ne = entails + trm_ne + trm_nat_cons + trm_pr2_rep +
  assumes pr2_eq: "pr2fi f x y \<noteq> z \<Longrightarrow> \<Gamma> \<turnstile> trmPR2 f (\<^bold>nx) (\<^bold>ny) \<^bold>\<noteq> \<^bold>nz"

locale trm_pr2 = trm_pr2_eq + trm_pr2_ne

(* a simpler and likely better way to express representability of primitive-recursive functions *)
locale trm_n2pr = entails + trm_eq + trm_nat_cons +
  assumes trm_n2pr: "n2pr f \<Longrightarrow> \<exists>t. \<forall>x y. \<Gamma> \<turnstile> [0\<mapsto>\<^bold>nx,1\<mapsto>\<^bold>ny]\<downharpoonright>t \<^bold>= \<^bold>n(f x y)"


subsection "General-recursive functions"
(* XXX obsoleted by the above? *)

(* a target logic with a term representation for every 2-argument general-recursive function *)
locale trm_gr2 =
  fixes trmGR2 :: "gridx \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm"

(* a target logic that can prove the correct results of any 2-argument general-recursive function *)
locale trm_gr2_eq = entails + trm_eq + trm_nat_cons + trm_gr2 +
  assumes gr2_eq: "gr2fi f x y = z \<Longrightarrow> \<Gamma> \<turnstile> trmGR2 f (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz"

(* a simpler and likely better way to express representability of general-recursive functions,
   restricting attention to total general-recursive functions *)
locale trm_n2gr = entails + trm_eq + trm_nat_cons +
  assumes trm_n2gr: "n2gr f \<Longrightarrow> \<exists>t. \<forall>x y. \<Gamma> \<turnstile> [0\<mapsto>\<^bold>nx,1\<mapsto>\<^bold>ny]\<downharpoonright>t \<^bold>= \<^bold>n(f x y)"


subsection "Classical arithmetic truth"

(* a minimalistic formulation of classical first-order arithmetic *)
(* XXX not sure yet if this formulation will be useful;
   it is intended as a "reference model" for classical arithmetic truth *)
locale classical_arithmetic
begin

type_synonym n2b = "nat \<Rightarrow> nat \<Rightarrow> bool"

(* a classical arithmetic term (cat) *)
datatype cat =
    catVar var          (* variable *)
  | catNat nat          (* constant *)
  | catFun n2f cat cat  (* 2-argument function *)

(* a classical arithmetic formula (caf) *)
datatype caf =
    cafRel n2b cat cat
  | cafNot caf          ("\<^bold>\<not>_" [140] 140)
  | cafOr  caf caf      (infixr "\<^bold>\<or>" 130)
  | cafEx  caf

definition catEq :: "cat \<Rightarrow> cat \<Rightarrow> caf" (infix "\<^bold>=" 150) where "x \<^bold>= y \<equiv> cafRel (=) x y"
definition catLt :: "cat \<Rightarrow> cat \<Rightarrow> caf" (infix "\<^bold><" 150) where "x \<^bold>< y \<equiv> cafRel (<) x y"
definition catLe :: "cat \<Rightarrow> cat \<Rightarrow> caf" (infix "\<^bold>\<le>" 150) where "x \<^bold>\<le> y \<equiv> cafRel (\<le>) x y"
definition catGt :: "cat \<Rightarrow> cat \<Rightarrow> caf" (infix "\<^bold>>" 150) where "x \<^bold>> y \<equiv> cafRel (>) x y"
definition catGe :: "cat \<Rightarrow> cat \<Rightarrow> caf" (infix "\<^bold>\<ge>" 150) where "x \<^bold>\<ge> y \<equiv> cafRel (\<ge>) x y"

definition cafAnd :: "caf \<Rightarrow> caf \<Rightarrow> caf" (infixr "\<^bold>\<and>" 135) where "p \<^bold>\<and> q \<equiv> \<^bold>\<not>(\<^bold>\<not>p \<^bold>\<or> \<^bold>\<not>q)"
definition cafImp :: "caf \<Rightarrow> caf \<Rightarrow> caf" (infixr "\<^bold>\<longrightarrow>" 135) where "p \<^bold>\<longrightarrow> q \<equiv> \<^bold>\<not>p \<^bold>\<or> q"
definition cafIff :: "caf \<Rightarrow> caf \<Rightarrow> caf" (infixr "\<^bold>\<longleftrightarrow>" 135) where "p \<^bold>\<longleftrightarrow> q \<equiv> (p \<^bold>\<longrightarrow> q) \<^bold>\<and> (q \<^bold>\<longrightarrow> p)"
definition cafAll :: "caf \<Rightarrow> caf" where "cafAll p \<equiv> \<^bold>\<not>cafEx (\<^bold>\<not>p)"

(* determine the natural-number value of an arithmetic term under a total assignment *)
fun cat_val :: "asn \<Rightarrow> cat \<Rightarrow> nat" where
    "cat_val A (catVar v) = A v"
  | "cat_val A (catNat n) = n"
  | "cat_val A (catFun f x y) = f (cat_val A x) (cat_val A y)"

(* determine the classical truth of a formula under a total assignment *)
fun caf_true :: "asn \<Rightarrow> caf \<Rightarrow> bool" where
    "caf_true A (cafRel R a b) = R (cat_val A a) (cat_val A b)"
  | "caf_true A (cafNot p) = (\<not> caf_true A p)"
  | "caf_true A (cafOr p q) = (caf_true A p \<or> caf_true A q)"
  | "caf_true A (cafEx p) = (\<exists>n. caf_true (\<lambda>v. case v of 0 \<Rightarrow> n | Suc vp \<Rightarrow> A vp) p)"

end


subsection "Modeling the natural numbers"

(* a model that uniquely identifies certain encoded semantic values as natural numbers *)
locale model_nat = model +
  fixes natv :: "nat \<Rightarrow> any"    (* map any natural number n to the semantic value denoting n *)
  assumes natv_inj: "inj natv"  (* each natural number has a unique semantic value *)
begin

(* whether a semantic value denotes some natural number *)
definition vnat :: "any \<Rightarrow> bool" where
  "vnat v \<equiv> v \<in> range natv"

(* whether a term denotes a natural number under an assignment *)
abbreviation tnat :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tnat A t \<equiv> vnat (val A t)"

(* whether a term denotes the natural-number constant zero *)
definition tnat0 :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tnat0 A t \<equiv> val A t = natv 0"

(* the natural number that value v denotes, assuming v denotes a natural number *)
definition vnatn :: "any \<Rightarrow> nat" where
  "vnatn v \<equiv> SOME n. natv n = v"

(* Some n if value v denotes natural number n, otherwise None *)
definition vnatn_opt :: "any \<Rightarrow> nat option" where
  "vnatn_opt v \<equiv> if vnat v then Some (vnatn v) else None"

lemma vnatn_natv: "vnatn (natv n) = n"
proof -
  have "\<forall>n na. n = na \<or> natv n \<noteq> natv na"
    by (metis (no_types) inj_def natv_inj)
  then show ?thesis
    using vnatn_def by auto
qed

lemma natv_vnatn: "vnat v \<Longrightarrow> natv (vnatn v) = v"
  using vnat_def vnatn_natv by fastforce

end

locale model_nat_zero = model_nat + trm_nat_zero +
  assumes val_0: "val A \<^bold>0 = natv 0"
begin

lemma tnat_0: "tnat A \<^bold>0" by (simp add: val_0 vnat_def)

end

locale model_nat_suc = model_nat + trm_nat_suc +
  assumes tnat_suc: "tnat A (\<^bold>S t) \<longleftrightarrow> tnat A t"
    and   val_suc: "val A t = natv n \<Longrightarrow> val A (\<^bold>S t) = natv (Suc n)"

(* a model of a predecessor operator that leaves the 0-case behavior unspecified *)
locale model_nat_pred = model_nat + trm_nat_pred +
  assumes tnat_predE: "tnat A (\<^bold>P t) \<Longrightarrow> tnat A t"
    and   val_pred_suc: "val A t = natv (Suc n) \<Longrightarrow> val A (\<^bold>P t) = natv n"
begin

lemma tnat_predI: "val A t = natv (Suc n) \<Longrightarrow> tnat A (\<^bold>P t)"
  by (simp add: val_pred_suc vnat_def)

end

(* a model in which we can prove that a term never yields a natural number *)
locale model_nat_nvi = model_nat + model_nvi +
  assumes "\<forall>i. nvi A t i \<Longrightarrow> \<not>tnat A t"

(* a model of a predecessor operator that clamps at zero, i.e., \<^bold>P \<^bold>0 = \<^bold>0 *)
locale model_nat_pred_clamp = model_nat_pred +
  assumes val_pred_zero: "val A t = natv 0 \<Longrightarrow> val A (\<^bold>P t) = natv 0"
begin

lemma tnat_predI: "tnat A t \<Longrightarrow> tnat A (\<^bold>P t)"
proof -
  assume t: "tnat A t"
  then obtain n where n: "natv n = val A t" using natv_vnatn by auto
  show "tnat A (\<^bold>P t)"
  proof (cases n)
    show "n = 0 \<Longrightarrow> tnat A (\<^bold>P t)" using n t val_pred_zero by auto
  next
    fix np
    show "n = Suc np \<Longrightarrow> tnat A (\<^bold>P t)" by (metis n tnat_predI)
  qed
qed

lemma tnat_pred: "tnat A (\<^bold>P t) \<longleftrightarrow> tnat A t"
  using tnat_predE tnat_predI by blast

end

locale model_nat_cons = model_nat_zero + model_nat_suc + trm_nat_cons +
  assumes natv_nz: "natv i \<noteq> 0"
begin

(* form a substitution map from an assignment to substitute variables with concrete numerals *)
definition asn_subm :: "asn \<Rightarrow> (var \<rightharpoonup> trm)" where
    "asn_subm A i \<equiv> if vnat (A i) then Some (\<^bold>n(vnatn (A i))) else None"

lemma asn_subm_vnat: "vnat (A i) \<Longrightarrow> asn_subm A i = Some (\<^bold>n(vnatn (A i)))"
  by (simp add: asn_subm_def)
lemma asn_subm_nvnat: "\<not>vnat (A i) \<Longrightarrow> asn_subm A i = None"
  by (simp add: asn_subm_def)

lemma val_num: "val A (\<^bold>ni) = natv i"
proof (induction i)
  show "val A (\<^bold>n0) = natv 0" by (simp add: val_0)
next
  fix i
  show "val A (\<^bold>ni) = natv i \<Longrightarrow> val A (\<^bold>nSuc i) = natv (Suc i)" by (simp add: val_suc)
qed

lemma asn_subm_asn0_eq: "asn_subm A\<^sub>0 = empty"
  by (metis asn0_def asn_subm_def natv_nz natv_vnatn)

lemma asn_subm_asn1_eq: "asn_subm (asn1 (natv x)) = [0 \<mapsto> \<^bold>nx]"
proof -
  have "\<And>i. asn_subm (asn1 (natv x)) i = [0 \<mapsto> \<^bold>nx] i"
  proof -
    fix i
    show "asn_subm (asn1 (natv x)) i = [0 \<mapsto> \<^bold>nx] i"
    proof (cases "i = 0")
      show "i = 0 \<Longrightarrow> asn_subm (asn1 (natv x)) i = [0 \<mapsto> \<^bold>nx] i"
        by (simp add: asn_subm_def vnat_def vnatn_natv)
      show "i \<noteq> 0 \<Longrightarrow> asn_subm (asn1 (natv x)) i = [0 \<mapsto> \<^bold>nx] i"
        by (metis asn1_gt_eq asn_subm_nvnat bot_nat_0.not_eq_extremum fun_upd_other natv_nz
            natv_vnatn)
    qed
  qed
  then show ?thesis by auto
qed

lemma asn_subm_asn2_eq: "asn_subm (asn2 (natv x) (natv y)) = [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny]"
proof -
  have "\<And>i. asn_subm (asn2 (natv x) (natv y)) i = [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] i"
  proof -
    fix i
    show "asn_subm (asn2 (natv x) (natv y)) i = [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] i"
    proof (cases "i = 0")
      show "i = 0 \<Longrightarrow> asn_subm (asn2 (natv x) (natv y)) i = [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] i"
        by (simp add: asn_subm_vnat vnat_def vnatn_natv)
    next
      assume ne0: "i \<noteq> 0"
      show "asn_subm (asn2 (natv x) (natv y)) i = [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] i"
      proof (cases "i = 1")
        show "i = 1 \<Longrightarrow> asn_subm (asn2 (natv x) (natv y)) i = [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] i"
          by (simp add: asn_subm_vnat vnat_def vnatn_natv)
      next
        assume ne1: "i \<noteq> 1"
        then have i: "i > 1" by (simp add: nat_neq_iff ne0)
        then show "asn_subm (asn2 (natv x) (natv y)) i = [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] i"
          by (metis ne1 asn2_2_eq asn_subm_def fun_upd_apply natv_nz natv_vnatn ne0)
      qed
    qed
  qed
  then show ?thesis by auto
qed

end

(* a model in which substitution of numerals for variables in an unconditional proof
   implies the satisfaction of the original predicate under the corresponding assignment *)
locale model_nat_subm = entails + model_true + model_nat_cons +
  assumes entails_asn_subm_tsat: "\<emptyset> \<turnstile> asn_subm A \<downharpoonright> p \<Longrightarrow> tsat A p"
begin

lemma entails_tsat_asn0: assumes p: "\<emptyset> \<turnstile> p" shows "tsat A\<^sub>0 p"
proof -
  have "\<emptyset> \<turnstile> asn_subm A\<^sub>0 \<downharpoonright> p" using asn_subm_asn0_eq p subm_trm_empty by auto
  then show "tsat A\<^sub>0 p" by (simp add: entails_asn_subm_tsat)
qed

lemma entails_tsat_asn1: "\<emptyset> \<turnstile> [0 \<mapsto> \<^bold>nx] \<downharpoonright> p \<Longrightarrow> tsat (asn1 (natv x)) p"
  using asn_subm_asn1_eq entails_asn_subm_tsat by auto

lemma entails_tsat_asn2: "\<emptyset> \<turnstile> [0 \<mapsto> \<^bold>nx, 1 \<mapsto> \<^bold>ny] \<downharpoonright> p \<Longrightarrow> tsat (asn2 (natv x) (natv y)) p"
  using asn_subm_asn2_eq entails_asn_subm_tsat by presburger

end

(* a model in which the natural-number type predicate works as expected *)
locale model_type_nat = model_true + model_nat + trm_type_nat +
  assumes tsat_type_nat: "tsat A (t \<^bold>N) \<longleftrightarrow> tnat A t"

(* a model in which natural numbers are comparable for equality and inequality *)
locale model_eq_nat = model_nat + model_eq + model_ne +
  assumes vnat_vcmp: "vnat v \<Longrightarrow> vcmp v"   (* natural numbers are comparable *)
begin

lemma tbool_nat_eqI: "vnat (val A ta) \<Longrightarrow> vnat (val A tb) \<Longrightarrow> tbool A (ta \<^bold>= tb)"
  by (simp add: tbool_eqI vnat_vcmp)
lemma tbool_nat_neI: "vnat (val A ta) \<Longrightarrow> vnat (val A tb) \<Longrightarrow> tbool A (ta \<^bold>\<noteq> tb)"
  by (simp add: tbool_neI vnat_vcmp)

end

(* a model in which all comparable values are natural numbers, e.g.,
   a pure arithmetic in which natural numbers are the only objects in the domain of discourse,
   or a type-rich system in which all objects are semantically encoded into natural numbers *)
locale model_eq_nat_only = model_eq_nat +
  assumes vcmp_vnat: "vcmp v \<Longrightarrow> vnat v"  (* all comparable values are natural numbers *)
begin

lemma vcmp_iff_vnat: "vcmp v \<longleftrightarrow> vnat v"
  using vcmp_vnat vnat_vcmp by blast

end

(* an model of weak function application where beta substitution is guaranteed to work
   only provided the function's arguments evaluate to natural numbers *)
locale model_app2_nat = model_subm + model_cmp + model_type_nat  + trm_app2 + trm_dfns +
  assumes tsat_app2_nat: "dfn_is d 2 b \<Longrightarrow> tnat A x \<Longrightarrow> tnat A y \<Longrightarrow>
                          val A (d\<^bold>[x,y\<^bold>]) = val (asn2 (val A x) (val A y)) b"
begin

lemma jt_app2_natI [intro]: "pt P \<Longrightarrow> dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow>
                             P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<Zpinj>d\<^bold>[x,y\<^bold>]]c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and d: "dfn_sub2p d x y t" and hx: "P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk>" and hy: "P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>" and
         h: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sc: "tsat A ([i\<Zpinj>t]c)" by (elim pjtE)
  obtain b where db: "dfn_is d 2 b" and bt: "[0 \<mapsto> x, 1 \<mapsto> y] \<downharpoonright> b = t"
    using d dfn_sub2pE by blast
  have Nx: "tnat A x" by (metis hs hx pjtE pt tsat_type_nat)
  have Ny: "tnat A y" by (metis hs hy pjtE pt tsat_type_nat)
  have "val A t = val A ([0 \<mapsto> x, 1 \<mapsto> y] \<downharpoonright> b)" using bt by auto
  also have "... = val (subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A) b" using val_subm_asn_trm by auto
  also have "... = val (asn2 (val A x) (val A y)) b"
    using asn_equiv_subm_asn2 db free_vars_val_eq trm_dfns.dfn_is_def by blast
  also have "... = val A (d\<^bold>[x,y\<^bold>])"
    using Nx Ny db tsat_app2_nat by force
  finally have "val A t = val A (d\<^bold>[x,y\<^bold>])" .
  then show "tsat A ([i\<Zpinj>d\<^bold>[x, y\<^bold>]]c)"
    by (metis sc sub1_asn_def val_sub1_asn_trm)
qed

lemma jt_app2_natE [intro]: "pt P \<Longrightarrow> dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow>
                             P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<Zpinj>t]c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and d: "dfn_sub2p d x y t" and hx: "P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk>" and hy: "P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk>" and
         h: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sc: "tsat A ([i\<Zpinj>d\<^bold>[x,y\<^bold>]]c)" by (elim pjtE)
  obtain b where db: "dfn_is d 2 b" and bt: "[0 \<mapsto> x, 1 \<mapsto> y] \<downharpoonright> b = t"
    using d dfn_sub2pE by blast
  have Nx: "tnat A x" by (metis hs hx pjtE pt tsat_type_nat)
  have Ny: "tnat A y" by (metis hs hy pjtE pt tsat_type_nat)
  have "val A t = val A ([0 \<mapsto> x, 1 \<mapsto> y] \<downharpoonright> b)" using bt by auto
  also have "... = val (subm_asn [0 \<mapsto> x, 1 \<mapsto> y] A) b" using val_subm_asn_trm by auto
  also have "... = val (asn2 (val A x) (val A y)) b"
    using asn_equiv_subm_asn2 db free_vars_val_eq trm_dfns.dfn_is_def by blast
  also have "... = val A (d\<^bold>[x,y\<^bold>])"
    using Nx Ny db tsat_app2_nat by force
  finally have "val A t = val A (d\<^bold>[x,y\<^bold>])" .
  then show "tsat A ([i\<Zpinj>t]c)"
    by (metis sc sub1_asn_def val_sub1_asn_trm)
qed

end

(* a step model of conditional evaluation that can deduce both evaluation and non-evaluation *)
locale model_cmpin_ifz = trm_nat_cons + trm_ifz + model_nat_cons + model_cmpin + 
  assumes tcmpin_ifz: "tcmpin A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) (Suc i)
                      \<Longrightarrow> tcmpin A c i \<and> (if val A c = natv 0 then tcmpin A a i else tcmpin A b i)"
begin

lemma tcmpin_ifz_ex: "tcmpin A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) i
                      \<Longrightarrow> \<exists>j<i. tcmpin A c j \<and> (if val A c = natv 0 then tcmpin A a j else tcmpin A b j)"
  by (metis ex_least_nat_less tcmpin_0 tcmpin_ifz)

end



section "Truth preservation of grounded inference rules about natural numbers"

(* rules involving only the natural number constructors and type predicate *)
locale prf_ga_model_nat_cons = model_eq_nat_only + model_nat_cons + model_type_nat + model_subm
begin

lemma jt_0 [intro]: "jt \<Gamma> (\<^bold>0 \<^bold>N)"
proof (intro jtI)
  fix A
  have "tnat A \<^bold>0" by (simp add: tnat_0)
  then show "tsat A (\<^bold>0 \<^bold>N)" using tsat_type_nat by blast
qed

lemma jt_suc_ne0 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>S a \<^bold>\<noteq> \<^bold>0)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ha: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have ts: "tsat A (a \<^bold>N)" by (elim pjtE)
  then obtain v where "val A a = natv v" by (metis natv_vnatn tsat_type_nat)
  then have vsa: "val A (\<^bold>S a) = natv (Suc v)" by (simp add: val_suc)
  then show "tsat A (\<^bold>S a \<^bold>\<noteq> \<^bold>0)"
    by (metis bot_nat_0.extremum less_Suc_eq_le less_numeral_extra(3) tbool_nat_neI tnat_0 tnat_suc ts
        tsat_neI tsat_type_nat val_0 vnatn_natv)
qed

lemma jt_suc_eqI [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> jt \<Gamma> (a \<^bold>= b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sna: "tsat A (\<^bold>S a \<^bold>= \<^bold>S b)" by (elim pjtE)
  obtain na where na: "val A a = natv na"
    by (metis natv_vnatn sna tbool_eq tbool_or tnat_suc vcmp_vnat)
  obtain nb where nb: "val A b = natv nb"
    by (metis natv_vnatn sna tbool_eq tbool_or tnat_suc vcmp_vnat)
  have "Suc na = Suc nb" by (metis na nb sna tsat_eqE val_suc vnatn_natv)
  then have "na = nb" by simp
  then show "tsat A (a \<^bold>= b)"
    by (metis model_nat.vnat_def model_nat_axioms na nb rangeI tbool_eq tsat_eq vcmp_iff_vnat)
qed

lemma jt_suc_eqE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>S a \<^bold>= \<^bold>S b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sna: "tsat A (a \<^bold>= b)" by (elim pjtE)
  then show "tsat A (\<^bold>S a \<^bold>= \<^bold>S b)"
    by (metis natv_vnatn tbool_eq tbool_ne tnat_suc tsat_eqE tsat_ne tsat_neE val_suc
        vcmp_iff_vnat)
qed

lemma jt_suc_neI [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk> \<Longrightarrow> jt \<Gamma> (a \<^bold>\<noteq> b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sna: "tsat A (\<^bold>S a \<^bold>\<noteq> \<^bold>S b)" by (elim pjtE)
  then show "tsat A (a \<^bold>\<noteq> b)"
    by (metis natv_vnatn tbool_neE tbool_neI tnat_suc tsat_neE tsat_neI val_suc vcmp_iff_vnat)
qed

lemma jt_suc_neE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>S a \<^bold>\<noteq> \<^bold>S b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and ab: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and ab and hs have sna: "tsat A (a \<^bold>\<noteq> b)" by (elim pjtE)
  obtain na where na: "val A a = natv na"
    by (metis natv_vnatn sna tbool_neE vboolI1 vcmp_iff_vnat)
  obtain nb where nb: "val A b = natv nb"
    by (metis natv_vnatn sna tbool_neE vboolI1 vcmp_iff_vnat)
  have "na \<noteq> nb" by (metis na nb sna tsat_neE)
  then have "Suc na \<noteq> Suc nb" by simp
  then have "val A (\<^bold>S a) \<noteq> val A (\<^bold>S b)"
    by (metis model_nat.vnatn_natv model_nat_axioms na nb val_suc)
  then show "tsat A (\<^bold>S a \<^bold>\<noteq> \<^bold>S b)"
    by (meson sna tbool_neE tbool_neI tnat_suc tsat_neI vboolI1 vcmp_iff_vnat)
qed

end

(* rules involving the predecessor operator *)
locale prf_ga_model_nat_pred = prf_ga_model_nat_cons + model_nat_pred
begin

lemma jt_pred_eq [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>P (\<^bold>S a) \<^bold>= a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and an: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>" and hs: "hsat A \<Gamma>"
  obtain na where na: "val A a = natv na"
    by (metis an hs natv_vnatn pjtE pt tsat_type_nat)
  then show "tsat A (\<^bold>P (\<^bold>S a) \<^bold>= a)"
    by (metis tbool_nat_eqI tnat_predI tsat_eqI val_pred_suc val_suc)
qed

end

locale prf_ga_model_nat_pred_clamp = prf_ga_model_nat_pred + model_nat_pred_clamp
begin

lemma jt_pred_TI [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> jt \<Gamma> (\<^bold>P a \<^bold>N)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and a: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have "tsat A (a \<^bold>N)" by (elim pjtE)
  then show "tsat A (\<^bold>P a \<^bold>N)" by (simp add: tnat_predI tsat_type_nat)
qed

lemma jt_pred_TE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk> \<Longrightarrow> jt \<Gamma> (a \<^bold>N)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and a: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have "tsat A (\<^bold>P a \<^bold>N)" by (elim pjtE)
  then show "tsat A (a \<^bold>N)" using tnat_predE tsat_type_nat by blast
qed

(* mathematical induction *)
(* XXX this proof could probably avoid depending on the predecessor operator if we wanted *)
lemma jt_nat_ind [intro]: "pt P \<Longrightarrow> hyp_not_free i \<Gamma> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>\<^bold>0]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>
                                \<Longrightarrow> P \<C>\<lbrakk>\<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma> \<turnstile> [i\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<mapsto>a]\<downharpoonright>c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and hf: "hyp_not_free i \<Gamma>" and base: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<mapsto>\<^bold>0]\<downharpoonright>c\<rbrakk>" and ty: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>"
                    and ind: "P \<C>\<lbrakk>\<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma> \<turnstile> [i\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sty: "tsat A (a \<^bold>N)" by (elim pjtE)
  from pt and base and hs have sbase: "tsat A ([i\<mapsto>\<^bold>0]\<downharpoonright>c)" by (elim pjtE)
  have jtind: "jt (\<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma>) ([i\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c)" using ind pt pt_def by auto
  obtain n where "val A a = natv n"
    by (metis model_nat.natv_vnatn model_nat_axioms sty tsat_type_nat)
  then show "tsat A ([i\<mapsto>a]\<downharpoonright>c)"
  proof (induction n arbitrary: a)
    case 0
    then have "val A a = val A \<^bold>0" by (simp add: val_0)
    then have "subm_asn [i \<mapsto> a] A = subm_asn [i \<mapsto> \<^bold>0] A" using subm_same_val by blast
    then have "val A ([i \<mapsto> a] \<downharpoonright> c) = val A ([i \<mapsto> \<^bold>0] \<downharpoonright> c)" by (metis val_subm_asn_trm)
    then show ?case using sbase by presburger 
  next
    case (Suc n)
    then have va: "val A (\<^bold>P a) = natv n" by (simp add: val_pred_suc)
    then have ts: "tsat A ([i \<mapsto> (\<^bold>P a)] \<downharpoonright> c)" using Suc.IH by blast
    let ?A = "subm_asn [i\<mapsto>\<^bold>P a] A"
    from ts have tsA: "tsat ?A c" using val_subm_asn_trm by auto
    from hs have "hsat ?A \<Gamma>" using not_free_preserves_sat hf by simp
    then have hsAc: "hsat ?A (c \<triangleright> \<Gamma>)" by (simp add: tsA hsat_insert)
    from va have "tsat ?A (\<^bold>vi \<^bold>N)"
      by (metis Suc.prems model_nat_pred.tnat_predI model_nat_pred_axioms subm_var_eq tsat_type_nat
          val_subm_asn_trm)
    then have "hsat ?A (\<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma>)" by (simp add: hsAc hsat_insert)
    then have "tsat ?A ([i\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c)" using jt_def jtind by simp
    then have "tsat (subm_asn [i\<mapsto>\<^bold>S(\<^bold>vi)] ?A) c" using val_subm_asn_trm by simp
    have "\<And>x. subm_asn [i\<mapsto>\<^bold>S(\<^bold>vi)] ?A x = subm_asn [i\<mapsto>\<^bold>S(\<^bold>P a)] A x"
    proof -
      fix x
      show "subm_asn [i\<mapsto>\<^bold>S(\<^bold>vi)] ?A x = subm_asn [i\<mapsto>\<^bold>S(\<^bold>P a)] A x"
      proof (cases "x = i")
        case True
        then show ?thesis
          by (metis fun_upd_same option.simps(5) subm_asn_def subm_var_eq va val_subm_asn_trm
              val_suc)
      next
        case False
        then show ?thesis by (simp add: subm_asn_def)
      qed
    qed
    then have "subm_asn [i\<mapsto>\<^bold>S(\<^bold>vi)] ?A = subm_asn [i\<mapsto>\<^bold>S(\<^bold>P a)] A" by blast
    then have "tsat (subm_asn [i\<mapsto>\<^bold>S(\<^bold>P a)] A) c"
      using \<open>tsat (subm_asn [i \<mapsto> \<^bold>S (\<^bold>vi)] (subm_asn [i \<mapsto> \<^bold>P a] A)) c\<close> by argo
    then show ?case
      by (metis Suc.prems subm_same_val va val_subm_asn_trm val_suc)
  qed
qed

end


(* if-zero-else conditional evaluation based on substitution *)
locale prf_ga_model_ifzI = model_eq_nat_only + model_nat_zero + trm_ifz + 
  assumes tsat_if: "tnat A c \<Longrightarrow>
      (if tnat0 A c then tsat A ([v\<mapsto>a]\<downharpoonright>p) else tsat A ([v\<mapsto>b]\<downharpoonright>p)) \<longleftrightarrow> tsat A ([v\<mapsto>c \<^bold>\<zero>\<^bold>? a \<^bold>: b]\<downharpoonright>p)"
begin

lemma jt_ifzI1 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [v \<mapsto> a] \<downharpoonright> p\<rbrakk> \<Longrightarrow> jt \<Gamma> ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk>" and pa: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [v \<mapsto> a] \<downharpoonright> p\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sat: "tsat A (c \<^bold>= \<^bold>0)" by (elim pjtE)
  then have vc: "val A c = val A \<^bold>0" using tsat_eqE by blast
  then have eq0: "tnat0 A c" by (simp add: val_0 tnat0_def)
  from pt and pa and hs have "tsat A ([v\<mapsto>a]\<downharpoonright>p)" by (elim pjtE)
  then show "tsat A ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)" using eq0 tnat_0 tsat_if vc by presburger
qed

lemma jt_ifzI2 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [v \<mapsto> b] \<downharpoonright> p\<rbrakk> \<Longrightarrow> jt \<Gamma> ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk>" and pa: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [v \<mapsto> b] \<downharpoonright> p\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sat: "tsat A (c \<^bold>\<noteq> \<^bold>0)" by (elim pjtE)
  then have vc: "val A c \<noteq> val A \<^bold>0" using tsat_neE by blast
  then have ne0: "\<not>tnat0 A c" by (simp add: val_0 tnat0_def)
  from pt and pa and hs have "tsat A ([v\<mapsto>b]\<downharpoonright>p)" by (elim pjtE)
  then show "tsat A ([v \<mapsto> c \<^bold>\<zero>\<^bold>? a \<^bold>: b] \<downharpoonright> p)"
    by (metis ne0 sat tbool_neE tsat_if vboolI1 vcmp_vnat)
qed

end

(* if-zero-else conditional evaluation based on equality *)
locale prf_gd_model_ifz_eq = model_eq_nat_only + model_nat_zero + model_type_nat + trm_ifz +
  assumes vcmp_if_eq: "tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<longleftrightarrow> tnat A c \<and> (if tnat0 A c then vcmp (val A a) else vcmp (val A b))"
    and   tsat_if_eq: "tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<Longrightarrow> (if tnat0 A c then val A a else val A b) = val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
begin

lemma jt_ifz_eqI1 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> jt \<Gamma> ((c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk>" and o: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and c and hs have tsc: "tsat A (c \<^bold>= \<^bold>0)" by (elim pjtE)
  from pt and o and hs have tsa: "tsat A (a \<^bold>N)" by (elim pjtE)
  from tsc have tb: "tbool A (c \<^bold>= \<^bold>0)" by (simp add: vboolI1)
  from tsa have cmp: "tcmp A a" by (simp add: tsat_type_nat vcmp_iff_vnat)
  then have "tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)" by (metis tnat0_def tnat_0 tsat_eqE tsc val_0 vcmp_if_eq)
  then have "(if tnat0 A c then val A a else val A b) = val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
    by (simp add: tsat_if_eq)
  then have "val A a = val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)" by (metis tnat0_def tsat_eqE tsc val_0)
  then show "tsat A ((c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a)" using cmp tbool_eq tsat_eq by simp
qed

lemma jt_ifz_eqI2 [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk> \<Longrightarrow> jt \<Gamma> ((c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and c: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk>" and o: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk>" and hs: "hsat A \<Gamma>"
  from pt and c and hs have tsc: "tsat A (c \<^bold>\<noteq> \<^bold>0)" by (elim pjtE)
  from pt and o and hs have tsb: "tsat A (b \<^bold>N)" by (elim pjtE)
  from tsc have tb: "tbool A (c \<^bold>\<noteq> \<^bold>0)" by (simp add: vboolI1)
  from tsb have cmp: "tcmp A b" by (simp add: tsat_type_nat vcmp_iff_vnat)
  then have "tcmp A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
    by (metis tbool_neE tnat0_def tsat_neE tsc val_0 vcmp_if_eq vcmp_iff_vnat)
  then have "(if tnat0 A c then val A a else val A b) = val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
    by (simp add: tsat_if_eq)
  then have "val A b = val A (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)" by (metis tnat0_def tsat_neE tsc val_0)
  then show "tsat A ((c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b)" using cmp tbool_eq tsat_eq by simp
qed

(* when needed...
lemma jt_if_eqE [intro]: "pt P \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk>
                      \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> jt \<Gamma> q"
proof (intro jtI)
  fix A
  assume pt: "pt P" and "P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk>" and t: "P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>"
                    and f: "P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have eq: "tsat A ((c \<^bold>? a \<^bold>: b) \<^bold>= x)" by (elim pjtE)
  then have cmp: "tcmp A (c \<^bold>? a \<^bold>: b)" using tbool_eq vboolI1 by auto
  then have cbool: "tbool A c" by (simp add: vcmp_if_eq)
  show "tsat A q"
  proof (cases "tsat A c")
    case True
    then have "val A a = val A (c \<^bold>? a \<^bold>: b)" using cmp tsat_if_eq by force
    then have "tsat A (a \<^bold>= (c \<^bold>? a \<^bold>: b))" by (simp add: cmp tbool_eq tsat_eq)
    then have "tsat A (a \<^bold>= x)" by (metis eq tbool_eq tsat_eq vboolI1)
    then have "hsat A (c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma>)" by (simp add: True hs hsat_insert)
    then show ?thesis using pjtE pt t by blast
  next
    case False
    then have nc: "tsat A (\<^bold>\<not>c)" using cbool tsat_neg by blast
    then have "val A b = val A (c \<^bold>? a \<^bold>: b)" using False cmp tsat_if_eq by force
    then have "tsat A (b \<^bold>= (c \<^bold>? a \<^bold>: b))" by (simp add: cmp tbool_eq tsat_eq)
    then have "tsat A (b \<^bold>= x)" by (metis eq tbool_eq tsat_eq vboolI1)
    then have "hsat A (\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma>)" by (simp add: nc hs hsat_insert)
    then show ?thesis using pjtE pt f by blast
  qed
qed
*)

end


subsection "Equality to numerals"

(* an arithmetic model including the assumptions allowing us to reason that
   whenever it is provable that any two things are either equal or unequal,
   both operands are provably equal to some numeral *)
locale model_eq_num = model_nat_cons + model_type_nat + model_eq_nat_only +
                      model_consistent + model_complete + model_asn0 +
                      trm_nat_cons_wft + trm_type_nat_wft + trm_eq_wff + trm_ne_wff
begin

(* a well-formed formula can be equal to only one numeral *)
lemma eq_num_unique: "wft a \<Longrightarrow> \<emptyset> \<turnstile> a \<^bold>= \<^bold>ni \<Longrightarrow> \<emptyset> \<turnstile> a \<^bold>= \<^bold>nj \<Longrightarrow> i = j"
  by (metis model_consistent tsat_eqE val_num vnatn_natv wff_trmEq wft_num)

lemma nat_ex1_num: assumes w: "wft a" and nat: "\<emptyset> \<turnstile> a \<^bold>N" shows "\<exists>!i. \<emptyset> \<turnstile> a \<^bold>= \<^bold>ni"
proof -
  have sat: "tsat A\<^sub>0 (a \<^bold>N)" using model_consistent nat w by auto
  then obtain i where "val A\<^sub>0 a = natv i" by (metis natv_vnatn tsat_type_nat)
  then have "tsat A\<^sub>0 (a \<^bold>= \<^bold>ni)"
    using sat tbool_eq tsat_eq tsat_type_nat val_num vcmp_iff_vnat by force
  then have "\<emptyset> \<turnstile> a \<^bold>= \<^bold>ni"
    using model_complete tsat_asn0 w wff_trmEq wft_num by blast
  then show "\<exists>!i. \<emptyset> \<turnstile> a \<^bold>= \<^bold>ni" using eq_num_unique w by auto
qed

lemma eq_ex1_num1: "wff (a \<^bold>= b) \<Longrightarrow> \<emptyset> \<turnstile> a \<^bold>= b \<Longrightarrow> \<exists>!i. \<emptyset> \<turnstile> a \<^bold>= \<^bold>ni"
  by (metis model_complete model_consistent nat_ex1_num tbool_eq tsat_type_nat vboolI1 vcmp_iff_vnat
      wff_trmEq wft_trmNat)

lemma eq_ex1_num2: "wff (a \<^bold>= b) \<Longrightarrow> \<emptyset> \<turnstile> a \<^bold>= b \<Longrightarrow> \<exists>!i. \<emptyset> \<turnstile> b \<^bold>= \<^bold>ni"
  by (metis model_complete model_consistent nat_ex1_num tbool_eq tsat_type_nat vboolI1 vcmp_iff_vnat
      wff_trmEq wft_trmNat)

(* any two unequal values are each nevertheless equal to some numeral *)
lemma ne_ex: assumes w: "wff (a \<^bold>\<noteq> b)" and ne: "\<emptyset> \<turnstile> a \<^bold>\<noteq> b" shows "\<exists>!i. \<emptyset> \<turnstile> a \<^bold>= \<^bold>ni"
proof -
  have sat: "tsat A\<^sub>0 (a \<^bold>\<noteq> b)" using model_consistent ne w by auto
  then obtain i where "val A\<^sub>0 a = natv i"
    by (metis natv_vnatn tbool_neE vboolI1 vcmp_iff_vnat)
  then have "tsat A\<^sub>0 (a \<^bold>= \<^bold>ni)"
    by (metis sat tbool_eq tbool_neE tsat_eq val_num vboolI1)
  then have "\<emptyset> \<turnstile> a \<^bold>= \<^bold>ni"
    using model_complete tsat_asn0 w wff_trmEq wff_trmNe wft_num by blast
  then show "\<exists>!i. \<emptyset> \<turnstile> a \<^bold>= \<^bold>ni"
    using eq_num_unique w wff_trmNe by blast
qed

(* same for the second unequal operand *)
lemma ne_ex_2: "wff (a \<^bold>\<noteq> b) \<Longrightarrow> \<emptyset> \<turnstile> a \<^bold>\<noteq> b \<Longrightarrow> \<exists>!i. \<emptyset> \<turnstile> b \<^bold>= \<^bold>ni"
  by (metis model_complete model_consistent ne_ex tbool_neE tbool_neI tsat_neE tsat_neI
      wff_trmNe)

end


section "Representation of recursive definitions"

(* a system that can prove the correct evaluation of recursive functions *)
locale rec_fun_rep = entails + trm_nat_cons + trm_eq
begin

(* function f is represented by term constructor c *)
definition n2f_rep :: "n2f \<Rightarrow> tc2 \<Rightarrow> bool" where
  "n2f_rep f c \<equiv> istc2 c \<and> (\<forall>x y. \<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y))"

(* primitive-recursive function f is represented by term constructor c *)
definition pr2_rep :: "n2f \<Rightarrow> tc2 \<Rightarrow> bool" where
  "pr2_rep f c \<equiv> n2pr f \<and> n2f_rep f c"

(* total general-recursive function f is represented by term constructor c *)
definition grf_rep :: "n2f \<Rightarrow> tc2 \<Rightarrow> bool" where
  "grf_rep f c \<equiv> n2gr f \<and> n2f_rep f c"

definition recf_rep :: "(nat \<Rightarrow> nat) \<Rightarrow> tc1 \<Rightarrow> bool" where
  "recf_rep f c \<equiv> recf f \<and> istc1 c \<and> (\<forall>x. \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>n(f x))"

(*
lemma prf_repI: "n2pr f \<Longrightarrow> istc2 c \<Longrightarrow> (\<And>x y. \<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y)) \<Longrightarrow> pr2_rep f"
  using prf_rep_def by blast
lemma prf_repE: "pr2_rep f \<Longrightarrow>
                 (\<And>c. n2pr f \<Longrightarrow> istc2 c \<Longrightarrow> (\<And>x y. \<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y)) \<Longrightarrow> P) \<Longrightarrow> P"
  using prf_rep_def by blast

lemma grf_repI: "n2gr f \<Longrightarrow> istc2 c \<Longrightarrow> (\<And>x y. \<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y)) \<Longrightarrow> grf_rep f"
  using grf_rep_def by blast
lemma grf_repE: "grf_rep f \<Longrightarrow>
                 (\<And>c. n2gr f \<Longrightarrow> istc2 c \<Longrightarrow> (\<And>x y. \<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y)) \<Longrightarrow> P) \<Longrightarrow> P"
  using grf_rep_def by blast
*)

lemma recf_repI: "recf f \<Longrightarrow> istc1 c \<Longrightarrow> (\<And>x. \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>n(f x)) \<Longrightarrow> recf_rep f c"
  using recf_rep_def by blast
lemma recf_repE: "recf_rep f c \<Longrightarrow>
                  (recf f \<Longrightarrow> istc1 c \<Longrightarrow> (\<And>x. \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>n(f x)) \<Longrightarrow> P) \<Longrightarrow> P"
  using recf_rep_def by blast

(* a term constructor that represents a (typically general-recursive) search for
   the first result that a (typically primitive-recursive) step function decides eventually *)
(* XXX separate implication strength from iff strength?
   the latter probably requires and implies that the logic is consistent,
   at least if the explosion rule is also present *)
definition rep_sfde :: "n2f \<Rightarrow> tc1 \<Rightarrow> bool" where
  "rep_sfde f c \<equiv> istc1 c \<and> (\<forall>x r. sfde f x r \<longleftrightarrow> \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr)"

lemma rep_sfdeI: "istc1 c \<Longrightarrow> (\<And>x r. sfde f x r \<longleftrightarrow> (\<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr)) \<Longrightarrow> rep_sfde f c"
  by (simp add: rep_sfde_def)
lemma rep_sfdeE: "rep_sfde f c \<Longrightarrow>
                  (istc1 c \<Longrightarrow> (\<And>x r. sfde f x r = (\<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr)) \<Longrightarrow> P) \<Longrightarrow> P"
  using rep_sfde_def by blast

lemma rep_sfde_sfnt: "rep_sfde f c \<Longrightarrow> sfnt f x \<Longrightarrow> \<not> \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr"
  using rep_sfde_def sfnt_nex_sfde by blast

(* a term constructor that represents a (typically general-recursive) search
   for a particular result that a (typically primitive-recursive) step function enumerates *)
(* XXX separate implication strength from iff strength?
   the latter probably requires and implies that the logic is consistent,
   at least if the explosion rule is also present *)
definition rep_sfe :: "n2f \<Rightarrow> tc2 \<Rightarrow> bool" where
  "rep_sfe f p \<equiv> istc2 p \<and> (\<forall>x r. sfe f x r \<longleftrightarrow> \<emptyset> \<turnstile> p (\<^bold>nx) (\<^bold>nr))"

lemma rep_sfeI: "istc2 p \<Longrightarrow> (\<And>x r. sfe f x r = (\<emptyset> \<turnstile> p (\<^bold>nx) (\<^bold>nr))) \<Longrightarrow> rep_sfe f p"
  by (simp add: rep_sfe_def)


(* defining representation of partial general-recursive step functions is more tricky
   because there may be values of the parameter x for which the step function never terminates.
   rep_sf_imp is looser, not caring how the corresponding term constructor behaves for such x;
   rep_sf_iff is tighter, demanding that no result equality be provable in such cases. *)
definition rep_sf_imp :: "n2f \<Rightarrow> tc1 \<Rightarrow> bool" where
  "rep_sf_imp f c \<equiv> istc1 c \<and> (\<forall>x r. sfde f x r \<longrightarrow> \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr)"
definition rep_sf_iff :: "n2f \<Rightarrow> tc1 \<Rightarrow> bool" where
  "rep_sf_iff f c \<equiv> istc1 c \<and> (\<forall>x r. sfde f x r \<longleftrightarrow> \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr)"

lemma rep_sf_iff_imp: "rep_sf_iff f c \<Longrightarrow> rep_sf_imp f c"
  by (simp add: rec_fun_rep.rep_sf_iff_def rep_sf_imp_def)

(* rep_sf_iff gives us unprovability for both incorrect results and nontermination *)
lemma rep_sf_iff_ne: "rep_sf_iff f c \<Longrightarrow> sfde f x r \<Longrightarrow> r' \<noteq> r \<Longrightarrow> \<not> \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr'"
  by (smt (verit, best) Zero_not_Suc linorder_cases nat.sel(2) rec_fun_rep.rep_sf_iff_def
      sfdeE)
lemma rep_sf_iff_sfnt: "rep_sf_iff f c \<Longrightarrow> sfnt f x \<Longrightarrow> \<not> \<emptyset> \<turnstile> c (\<^bold>nx) \<^bold>= \<^bold>nr"
  using rep_sf_iff_def sfnt_nex_sfde by blast

end

(* HOL functions that always represent valid term constructors,
   that correspond to desired functions if represented with the given definitions,
   and that correspond to the standard undefined function dfn_bot otherwise. *)
locale rec_fun_rep_of = rec_fun_rep + trm_nat_zero + trm_app2_istc + trm_dfns
begin

definition tc2_of_n2f :: "n2f \<Rightarrow> tc2" where
  "tc2_of_n2f f x y \<equiv> if \<exists>c. n2f_rep f c then (SOME c. n2f_rep f c) x y else dfn_bot\<^bold>[x,y\<^bold>]"

definition prf_of_tc2 :: "tc2 \<Rightarrow> n2f" where
  "prf_of_tc2 c x y \<equiv> if \<exists>f. pr2_rep f c then (SOME f. pr2_rep f c) x y else 0"

definition grf_of_tc2 :: "tc2 \<Rightarrow> n2f" where
  "grf_of_tc2 c x y \<equiv> if \<exists>f. grf_rep f c then (SOME f. grf_rep f c) x y else 0"


lemma n2f_rep_tc2_of_n2f: "n2f_rep f c \<Longrightarrow> n2f_rep f (tc2_of_n2f f)"
proof -
  assume "n2f_rep f c"
  then have s: "n2f_rep f (SOME c. n2f_rep f c)" by (metis someI_ex)
  then have "\<And>x y. tc2_of_n2f f x y = (SOME c. n2f_rep f c) x y" by (meson tc2_of_n2f_def)
  then have "tc2_of_n2f f = (SOME c. n2f_rep f c)" by auto
  then show "n2f_rep f (tc2_of_n2f f)" by (simp add: s)
qed

lemma istc2_tc2_of_n2f: "istc2 (tc2_of_n2f f)"
proof (cases "\<exists>c. n2f_rep f c")
  show "\<exists>c. n2f_rep f c \<Longrightarrow> istc2 (tc2_of_n2f f)"
    using n2f_rep_def n2f_rep_tc2_of_n2f by blast
next
  assume "\<nexists>c. n2f_rep f c"
  then have "\<And>x y. tc2_of_n2f f x y = dfn_bot\<^bold>[x,y\<^bold>]" by (simp add: tc2_of_n2f_def)
  then show "istc2 (tc2_of_n2f f)" using trmApp2_istc by presburger
qed

lemma tc2_of_n2f_eqE: "n2f_rep f c \<Longrightarrow> \<emptyset> \<turnstile> tc2_of_n2f f (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y)"
  using n2f_rep_def n2f_rep_tc2_of_n2f by force

lemma pr2_rep_tc2_of_n2f: "n2f_rep f c \<Longrightarrow> n2pr f \<Longrightarrow> pr2_rep f (tc2_of_n2f f)"
  by (simp add: n2f_rep_tc2_of_n2f pr2_rep_def)

lemma grf_rep_tc2_of_n2f: "n2f_rep f c \<Longrightarrow> n2gr f \<Longrightarrow> grf_rep f (tc2_of_n2f f)"
  by (simp add: grf_rep_def n2f_rep_tc2_of_n2f)


lemma pr2_rep_of_tc2: "pr2_rep f c \<Longrightarrow> pr2_rep (prf_of_tc2 c) c"
proof -
  assume f: "pr2_rep f c"
  then have s: "pr2_rep f (SOME c. pr2_rep f c)" by (metis someI_ex)
  then have "\<And>x y. prf_of_tc2 c x y = (SOME f. pr2_rep f c) x y" using f prf_of_tc2_def by auto
  then have "prf_of_tc2 c = (SOME f. pr2_rep f c)" by auto
  then show "pr2_rep (prf_of_tc2 c) c" by (metis f someI_ex)
qed

lemma grf_rep_of_tc2: "grf_rep f c \<Longrightarrow> grf_rep (grf_of_tc2 c) c"
proof -
  assume f: "grf_rep f c"
  then have s: "grf_rep f (SOME c. grf_rep f c)" by (metis someI_ex)
  then have "\<And>x y. grf_of_tc2 c x y = (SOME f. grf_rep f c) x y" using f grf_of_tc2_def by auto
  then have "grf_of_tc2 c = (SOME f. grf_rep f c)" by auto
  then show "grf_rep (grf_of_tc2 c) c" by (metis f someI_ex)
qed

end

(*
locale rec_fun_rep_model = rec_fun_rep + model_nat
begin
end
*)

locale rec_fun_rep_consistent = rec_fun_rep + consistent_eq_logic + ga_minimal
begin

(*
definition n2f_rep :: "n2f \<Rightarrow> tc2 \<Rightarrow> bool" where
  "n2f_rep f c \<equiv> istc2 c \<and> (\<forall>x y. \<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y))"

(* primitive-recursive function f is represented by term constructor c *)
definition pr2_rep :: "n2f \<Rightarrow> tc2 \<Rightarrow> bool" where
  "pr2_rep f c \<equiv> n2pr f \<and> n2f_rep f c"
*)

lemma pr2_rep_iff: assumes r: "pr2_rep f c" shows "\<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz \<longleftrightarrow> f x y = z"
proof (intro iffI)
  show "f x y = z \<Longrightarrow> \<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz"
    using n2f_rep_def pr2_rep_def r by blast
next
  assume eq: "\<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz"
  show "f x y = z"
  proof (cases "f x y = z")
    assume ne: "f x y \<noteq> z"
    have "\<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f x y)"
      using n2f_rep_def r rec_fun_rep.pr2_rep_def by force
    then have "\<emptyset> \<turnstile> c (\<^bold>nx) (\<^bold>ny) \<^bold>\<noteq> \<^bold>nz"
      by (simp add: ir_ne_num_neI ir_ne_trans ne)
    then show "f x y = z"
      using consistent_eq_def consistent_eq_empty eq by blast
  qed
qed

end

(* in a computable formal system, every term constructor represents a recursive computation *)
locale rec_fun_rep_computable = rec_fun_rep_of +
  assumes grf_rep_ex_tc2: "\<exists>f. grf_rep f c"
begin
lemma grf_rep_of_tc2 [simp]: "grf_rep (grf_of_tc2 c) c"
  using grf_rep_ex_tc2 grf_rep_of_tc2 by blast
end

(* in a universal formal system, every recursive function is represented by a term constructor *)
locale rec_fun_rep_universal = rec_fun_rep_of +
  assumes grf_rep_ex_grf: "\<exists>c. grf_rep f c"
begin
lemma grf_tc2_of_n2f [simp]: "grf_rep f (tc2_of_n2f f)"
  by (meson grf_rep_ex_grf grf_rep_tc2_of_n2f rec_fun_rep.grf_rep_def)
end


(* Cantor pairing functions represented *)
locale rep_tcCpair =
  fixes tcCpair :: tc2
locale rep_cpair = rec_fun_rep + rep_tcCpair +
  assumes rep_cpair: "pr2_rep cpair tcCpair"

locale rep_tcCpx =
  fixes tcCpx :: tc2
locale rep_cpx = rec_fun_rep + rep_tcCpx +
  assumes rep_cpx: "pr2_rep (\<lambda>a b. cpx a) tcCpx"

locale rep_tcCpy =
  fixes tcCpy :: tc2
locale rep_cpy = rec_fun_rep + rep_tcCpy +
  assumes rep_cpy: "pr2_rep (\<lambda>a b. cpy a) tcCpy"

locale rep_cpx_cpy = rep_cpx + rep_cpy
locale rep_cantor_pairing = rep_cpair + rep_cpx_cpy


context rep_cpair
begin
lemma ax_tcCpair_eq: "\<emptyset> \<turnstile> tcCpair (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n\<langle>x,y\<rangle>"
  using n2f_rep_def pr2_rep_def rep_cpair by blast
lemma istc2_tcCpair: "istc2 tcCpair"
  using n2f_rep_def pr2_rep_def rep_cpair by presburger
lemma tcCpair_sub1 [simp]: "[i\<Zpinj>s](tcCpair a b) = tcCpair ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  using istc2_sub1_distE n2f_rep_def pr2_rep_def rep_cpair by blast
lemma tcCpair_subm [simp]: "M \<downharpoonright> (tcCpair a b) = tcCpair (M \<downharpoonright> a) (M \<downharpoonright> b)"
  by (simp add: istc2_subm_distE istc2_tcCpair)

end

context rep_cpx
begin
lemma tcCpx_eq: "\<emptyset> \<turnstile> tcCpx (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(cpx x)"
  using n2f_rep_def pr2_rep_def rep_cpx by force
lemma istc2_tcCpx: "istc2 tcCpx"
  using n2f_rep_def pr2_rep_def rep_cpx by presburger
lemma tcCpx_sub1 [simp]: "[i\<Zpinj>s](tcCpx a b) = tcCpx ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  using istc2_sub1_distE n2f_rep_def pr2_rep_def rep_cpx by blast
lemma tcCpx_subm [simp]: "M \<downharpoonright> (tcCpx a b) = tcCpx (M \<downharpoonright> a) (M \<downharpoonright> b)"
  by (simp add: istc2_subm_distE istc2_tcCpx)
end

context rep_cpy
begin
lemma tcCpy_eq: "\<emptyset> \<turnstile> tcCpy (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(cpy x)"
  using n2f_rep_def pr2_rep_def rep_cpy by force
lemma istc2_tcCpy: "istc2 tcCpy"
  using n2f_rep_def pr2_rep_def rep_cpy by presburger
lemma tcCpy_sub1 [simp]: "[i\<Zpinj>s](tcCpy a b) = tcCpy ([i\<Zpinj>s]a) ([i\<Zpinj>s]b)"
  using istc2_sub1_distE n2f_rep_def pr2_rep_def rep_cpy by blast
lemma tcCpy_subm [simp]: "M \<downharpoonright> (tcCpy a b) = tcCpy (M \<downharpoonright> a) (M \<downharpoonright> b)"
  by (simp add: istc2_subm_distE istc2_tcCpy)
end

locale rep_cpair_subs = rep_cpair + gd_eq_minimal
begin

lemma ax_tcCpair_subs: "sub1_dist1 c \<Longrightarrow> wfp1 c \<Longrightarrow> \<emptyset> \<turnstile> c (tcCpair (\<^bold>nx) (\<^bold>ny)) \<longleftrightarrow> \<emptyset> \<turnstile> c (\<^bold>n\<langle>x,y\<rangle>)"
  using ax_tcCpair_eq ir_eq_subs_iffE by blast

lemma ax_tcCpairI: "\<emptyset> \<turnstile> c (\<^bold>n\<langle>x,y\<rangle>) \<Longrightarrow> sub1_dist1 c \<Longrightarrow> wfp1 c \<Longrightarrow> \<emptyset> \<turnstile> c (tcCpair (\<^bold>nx) (\<^bold>ny))"
  using ax_tcCpair_subs by blast

lemma ax_tcCpairE: "\<emptyset> \<turnstile> c (tcCpair (\<^bold>nx) (\<^bold>ny)) \<Longrightarrow> sub1_dist1 c \<Longrightarrow> wfp1 c \<Longrightarrow> \<emptyset> \<turnstile> c (\<^bold>n\<langle>x,y\<rangle>)"
  using ax_tcCpair_subs by auto

end

(* XXX ir_struct instead of cl_struct *)
locale rep_cpair_eq = rep_cpair + cl_struct + gd_eq_minimal
begin

lemma ir_tcCpair_eq: "\<Gamma> \<turnstile> tcCpair (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n\<langle>x,y\<rangle>"
  using ax_tcCpair_eq ir_wkempty by blast

lemma ir_tcCpair_subs: "sub1_dist1 c \<Longrightarrow> \<Gamma> \<turnstile> c (tcCpair (\<^bold>nx) (\<^bold>ny)) \<longleftrightarrow> \<Gamma> \<turnstile> c (\<^bold>n\<langle>x,y\<rangle>)"
  by (metis entails_wff ir_eq_subs_iffE ir_hyp ir_tcCpair_eq wff_trmEq wfp1_def)

lemma ir_tcCpairI: "\<Gamma> \<turnstile> c (\<^bold>n\<langle>x,y\<rangle>) \<Longrightarrow> sub1_dist1 c \<Longrightarrow> \<Gamma> \<turnstile> c (tcCpair (\<^bold>nx) (\<^bold>ny))"
  by (simp add: ir_tcCpair_subs)

lemma ir_tcCpairE: "\<Gamma> \<turnstile> c (tcCpair (\<^bold>nx) (\<^bold>ny)) \<Longrightarrow> sub1_dist1 c \<Longrightarrow> \<Gamma> \<turnstile> c (\<^bold>n\<langle>x,y\<rangle>)"
  by (simp add: ir_tcCpair_subs)

end

locale rep_cpair_consistent = rep_cpair + rec_fun_rep_consistent
begin
lemma tcCpair_eq_iff: "\<emptyset> \<turnstile> tcCpair (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz \<longleftrightarrow> cpair x y = z"
  using pr2_rep_iff rep_cpair by blast
end

locale rep_cpx_consistent = rep_cpx + rec_fun_rep_consistent
begin
lemma tcCpx_eq_iff: "\<emptyset> \<turnstile> tcCpx (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz \<longleftrightarrow> cpx x = z"
  using pr2_rep_iff rep_cpx by blast
end

locale rep_cpy_consistent = rep_cpy + rec_fun_rep_consistent
begin
lemma tcCpy_eq_iff: "\<emptyset> \<turnstile> tcCpy (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>nz \<longleftrightarrow> cpy x = z"
  using pr2_rep_iff rep_cpy by blast
end


subsection "Reflection"

(* a model of a system in which a judgment may be encoded into a term within the system *)
locale model_refl = entails +
  fixes trm_refl :: "trm fset \<Rightarrow> trm \<Rightarrow> trm"

(* a model in which a reflectively embedded judgment is true iff the judgment is provable *)
locale model_refl_iff = model_refl +
  assumes "\<Gamma> \<turnstile> c \<longleftrightarrow> \<emptyset> \<turnstile> trm_refl \<Gamma> c" (* XXX boldface syntax? *)
begin
end


subsection "Provability"

(* XXX  move this to Reflection.thy? *)

locale model_provable = model_nat_cons + entails
begin

(* Term t is reflectively provable under assignment A *)
definition tprv :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tprv A t \<equiv> \<emptyset> \<turnstile> (asn_subm A \<downharpoonright> t)"

end


subsection "Antisatisfaction/antitruth and truthiness"

(* A formula f is antisatisfied or antitrue (antiprovable?) under assignment A if
   hypothetically assuming f is true leads to a provable contradiction.
   Antitruth is the same as falsity in classical logic but different in GD. 
   Formula f is truthy if it is either provably or provably antitrue under A.
   This concept is reflective as it depends on the system's entailment relation. *)

locale model_antisat = model_nat_cons + entails + trm_bool_false
begin

(* antisatisfaction of terms *)
definition tanti :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tanti A t \<equiv> (asn_subm A \<downharpoonright> t) \<triangleright> \<emptyset> \<turnstile> \<^bold>\<F>"

(* truthiness of a term under an assignment A: t is provably either true or antitrue under A 
definition truthy :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "truthy A t \<equiv> \<emptyset> \<turnstile> (asn_subm A \<downharpoonright> t) \<or> tanti A t"
*)

end

locale model_truthy = model_true + model_antisat
begin

definition truthy :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "truthy A t \<equiv> tsat A t  \<or> tanti A t"

end

locale model_proofy = model_provable + model_antisat
begin

(* XXX contraproofy? meaning assuming leads to contradiction *)

definition tproofy :: "asn \<Rightarrow> trm \<Rightarrow> bool" where
  "tproofy A t \<equiv> tprv A t  \<or> tanti A t"

end


subsection "Reflective excluded middle"

(* Given an existing consistent reflective system with a model,
   we can construct a new consistent system satisfying the principle of
   reflective excluded middle. *)

locale model_rem = model_preserves_truth + model_refl + trm_or + trm_bool_false
begin

thm prf_derives.entails.simps

inductive derives_rem :: "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool" ("_ \<D>\<^sub>R\<lbrakk>_ \<turnstile> _\<rbrakk>" [50,50,50] 50) where
    "P \<D>\<^sub>R\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" if "P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  | "P \<D>\<^sub>R\<lbrakk>\<Gamma> \<turnstile> trm_refl \<emptyset> c \<^bold>\<or> trm_refl (c \<triangleright> \<emptyset>) \<^bold>\<F>\<rbrakk>"

end


end
