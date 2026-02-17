theory List_Recursion
  imports Recursion
begin

section "Basic list operations"

definition Cons_enc :: n2f where
  "Cons_enc x y \<equiv> Suc \<lbrace>(x - 1, y)\<rbrace>"

lemma Cons_enc_correct: "Cons_enc \<lbrace>Some a\<rbrace> \<lbrace>l\<rbrace> = \<lbrace>a # l\<rbrace>"
  by (metis Cons_enc_def encode_list.simps(2) encode_option_unwrap)

lemma n2pr_Cons_enc: "n2pr Cons_enc"
proof -
  have f1: "Cons_enc = (\<lambda>n na. 1 + \<langle>fst (n - 1, na),snd (n - 1, na)\<rangle>)"
    by (metis Cons_enc_def encode_nat_def encode_prod_def plus_1_eq_Suc)
  have "n2pr (\<lambda>n na. 1 + \<langle>fst (n - 1, na),snd (n - 1, na)\<rangle>)"
    by force
  then show ?thesis
    using f1 by argo
qed

lemma n2pr_Cons [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                           \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y # l x y\<rbrace>)"
  by (auto)

lemma n2pr_empty [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y = []\<rbrace>)"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  then have "n2pr (\<lambda>x y. \<lbrace>\<lbrace>l x y\<rbrace> = 0\<rbrace>)" by (simp add: n2pr_eqI)
  then show "n2pr (\<lambda>x y. \<lbrace>l x y = []\<rbrace>)" by (simp add: encode_list_eq0)
qed

abbreviation tl_enc :: "nat \<Rightarrow> nat" where
  "tl_enc l \<equiv> cpy (l - 1)"

lemma tl_enc_correct: "tl_enc \<lbrace>l\<rbrace> = \<lbrace>tl l\<rbrace>"
  by (metis add_diff_cancel_left' cpair_cpy_simp cpyI diff_0_eq_0 encode_list.elims encode_nat_def encode_prod_def list.sel(2,3) plus_1_eq_Suc prod.sel(2))

lemma n2pr_tl [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>tl (l x y)\<rbrace>)"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  then have pr: "n2pr (\<lambda>x y. tl_enc \<lbrace>l x y\<rbrace>)" by (simp add: n2pr_cpyI n2pr_subI)
  have "(\<lambda>x y. tl_enc \<lbrace>l x y\<rbrace>) = (\<lambda>x y. \<lbrace>tl (l x y)\<rbrace>)" using tl_enc_correct by auto
  then show "n2pr (\<lambda>x y. \<lbrace>tl (l x y)\<rbrace>)" using pr by simp
qed

definition opt_hd :: "'a list \<Rightarrow> 'a option" where
  "opt_hd xs \<equiv> if xs = [] then None else Some (hd xs)"

definition opt_hd_enc :: "nat \<Rightarrow> nat" where
  "opt_hd_enc l \<equiv> if l = 0 then 0 else Suc (cpx (l - 1))"

lemma cpx_hd: "l \<noteq> [] \<Longrightarrow> cpx (\<lbrace>l\<rbrace> - 1) = \<lbrace>l ! 0\<rbrace>"
  by (metis cpair_cpx_simp diff_Suc_1 encode_list.elims encode_nat_def encode_prod_def nth_Cons_0 prod.sel(1))

lemma opt_hd_enc_correct: "opt_hd_enc \<lbrace>l\<rbrace> = \<lbrace>opt_hd l\<rbrace>"
proof (cases l)
  case Nil
  then show ?thesis unfolding opt_hd_enc_def by (simp add: encode_option_def opt_hd_def)
next
  case (Cons x xs)
  then have "opt_hd_enc \<lbrace>l\<rbrace> = Suc (cpx (\<lbrace>l\<rbrace> - 1))" unfolding opt_hd_enc_def by simp
  also have "... = Suc \<lbrace>hd l\<rbrace>" using cpx_hd Cons by force
  also have "... = \<lbrace>Some (hd l)\<rbrace>" by (simp add: encode_option_def)
  finally show ?thesis by (simp add: Cons opt_hd_def)
qed

lemma n2pr_opt_hd_enc: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. opt_hd_enc \<lbrace>l x y\<rbrace>)"
  by (simp add: n2pr_SucI n2pr_cpxI n2pr_eqI n2pr_if n2pr_subI opt_hd_enc_def)

lemma n2pr_opt_hd: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>opt_hd (l x y)\<rbrace>)"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  then have pr_f: "n2pr (\<lambda>x y. opt_hd_enc \<lbrace>l x y\<rbrace>)"
    by (simp add: n2pr_opt_hd_enc)
  have "\<And>x y. opt_hd_enc \<lbrace>l x y\<rbrace> = \<lbrace>opt_hd (l x y)\<rbrace>"
    by (smt (verit, best) encode_nat_def opt_hd_enc_correct)
  then show ?thesis using pr_f by auto
qed

lemma n2pr_hd: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>hd (l x y)\<rbrace>)"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  then have pr_f: "n2pr (\<lambda>x y. if \<lbrace>(l x y)::'a list\<rbrace> = 0 then \<lbrace>(hd [])::'a\<rbrace> else opt_hd_enc \<lbrace>l x y\<rbrace> - 1)"
    by (simp add: n2pr_eqI n2pr_if n2pr_opt_hd_enc n2pr_subI)
  have "\<And>x y. (if \<lbrace>(l x y)::'a list\<rbrace> = 0 then \<lbrace>(hd [])::'a\<rbrace> else opt_hd_enc \<lbrace>l x y\<rbrace> - 1) = \<lbrace>hd (l x y)\<rbrace>"
  proof -
    fix x y
    show "(if \<lbrace>(l x y)::'a list\<rbrace> = 0 then \<lbrace>(hd [])::'a\<rbrace> else opt_hd_enc \<lbrace>l x y\<rbrace> - 1) = \<lbrace>hd (l x y)\<rbrace>"
    proof (cases "l x y", simp)
      fix a as
      assume "l x y = a # as"
      then show "(if \<lbrace>l x y\<rbrace> = 0 then \<lbrace>hd []\<rbrace> else opt_hd_enc \<lbrace>l x y\<rbrace> - 1) = \<lbrace>hd (l x y)\<rbrace>"
        using cpx_hd opt_hd_enc_def by fastforce
    qed
  qed
  then show ?thesis using pr_f by auto
qed

definition drop_enc :: n2f where
  "drop_enc \<equiv> n2comp_rec (\<lambda>x y. x) (\<lambda>x y. tl_enc y) (\<lambda>x y. x)"

lemma n2pr_drop_enc: "n2pr drop_enc" unfolding drop_enc_def by (intro n2pr_comp_primrecI, auto)

lemma drop_enc_correct: "drop_enc \<lbrace>l\<rbrace> n = \<lbrace>drop n l\<rbrace>"
proof (induction n, simp add: drop_enc_def)
  fix n
  assume ih: "drop_enc \<lbrace>l\<rbrace> n = \<lbrace>drop n l\<rbrace>"
  have "drop_enc \<lbrace>l\<rbrace> (Suc n) = cpy ((drop_enc \<lbrace>l\<rbrace> n) - 1)" unfolding drop_enc_def by simp
  also have "... = cpy (\<lbrace>drop n l\<rbrace> - 1)" using ih by simp
  also have "... = \<lbrace>tl (drop n l)\<rbrace>" using tl_enc_correct .
  also have "... = \<lbrace>drop (Suc n) l\<rbrace>" by (simp add: drop_Suc tl_drop)
  finally show "drop_enc \<lbrace>l\<rbrace> (Suc n) = \<lbrace>drop (Suc n) l\<rbrace>" unfolding drop_enc_def .
qed

lemma drop_enc_ge_len: "x \<ge> length l \<Longrightarrow> drop_enc \<lbrace>l\<rbrace> x = 0"
  by (metis drop_all drop_enc_correct encode_list.simps(1))

lemma drop_enc_lt_len: "x < length l \<Longrightarrow> drop_enc \<lbrace>l\<rbrace> x > 0"
  by (metis bot_nat_0.not_eq_extremum drop_enc_correct drop_eq_Nil2 encode_list_eq0 linorder_not_less)

lemma n2pr_drop [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                           \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>drop (n x y) (l x y)\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have heq: "(\<lambda>x y. drop_enc \<lbrace>l x y\<rbrace> (n x y)) = (\<lambda>x y. \<lbrace>drop (n x y) (l x y)\<rbrace>)"
    using drop_enc_correct by auto
  have "n2pr (\<lambda>x y. drop_enc \<lbrace>l x y\<rbrace> (n x y))"
    using l n n2pr_comp_subI n2pr_drop_enc drop_enc_def by simp
  then show "n2pr (\<lambda>x y. \<lbrace>drop (n x y) (l x y)\<rbrace>)" using heq by simp
qed

definition length_enc :: "nat \<Rightarrow> nat" where
  "length_enc l \<equiv> n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. max x y) (\<lambda>x y. if drop_enc x y = 0 then 0 else Suc y) l l"

lemma length_enc_correct: "length_enc \<lbrace>l\<rbrace> = length l"
proof -
  let ?len = "length l"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. max x y) (\<lambda>x y. if drop_enc x y = 0 then 0 else Suc y)"

  (* When the second argument is less than the length, we are increasing *)
  have inc: "\<And>y. Suc y < ?len \<Longrightarrow> ?f \<lbrace>l\<rbrace> y < ?len"
  proof -
    fix y
    assume le: "Suc y < ?len"
    then show "?f \<lbrace>l\<rbrace> y < ?len"
    proof (induction y)
      case 0
      then have "drop_enc \<lbrace>l\<rbrace> 0 > 0" using drop_enc_lt_len less_SucI by blast
      then have "?f \<lbrace>l\<rbrace> (Suc 0) = max (Suc 0) 0" unfolding length_enc_def by simp
      then show ?case
        using "0" length_enc_def n2comp_rec.simps(1) by presburger
    next
      case (Suc y)
      then have slt: "Suc y < ?len" using Suc_lessD by simp
      then have fy: "?f \<lbrace>l\<rbrace> y < ?len" using Suc.IH by simp
      have "drop_enc \<lbrace>l\<rbrace> (Suc y) > 0" using Suc.prems drop_enc_lt_len less_SucI by blast
      then have "?f \<lbrace>l\<rbrace> (Suc (Suc y)) = max (Suc (Suc y)) (?f \<lbrace>l\<rbrace> (Suc y))" by simp
      then show ?case
        unfolding length_enc_def
          by (smt (verit, ccfv_threshold) Suc.IH max_less_iff_conj max_nat.right_neutral n2comp_rec.simps(2) slt)
    qed
  qed

  (* When the second argument equals the length, we get the correct answer *)
  have eq: "\<And>y. Suc (Suc y) = Suc ?len \<Longrightarrow> ?f \<lbrace>l\<rbrace> (Suc y) = ?len"
  proof -
    fix y
    assume eq: "Suc (Suc y) = Suc ?len"
    then have "drop_enc \<lbrace>l\<rbrace> y > 0" by (metis drop_enc_lt_len lessI nat.inject)
    then have "?f \<lbrace>l\<rbrace> (Suc y) = max (Suc y) (?f \<lbrace>l\<rbrace> y)" unfolding length_enc_def by simp
    also have "... = Suc y"
      by (smt (verit, best) eq inc length_enc_def lessI max.absorb3 max_def max_nat.eq_neutr_iff n2comp_rec.elims nat.inject)
    finally show "?f \<lbrace>l\<rbrace> (Suc y) = ?len" using eq by linarith
  qed

  (* Any bigger and we get max of 0 and the correct answer *)
  have ge: "\<And>y. Suc (Suc y) > Suc ?len \<Longrightarrow> ?f \<lbrace>l\<rbrace> (Suc y) = ?len"
  proof -
    fix y
    assume gt: "Suc (Suc y) > Suc ?len"
    then show "?f \<lbrace>l\<rbrace> (Suc y) = ?len"
    proof (induction y)
      case 0
      then have "?len = 0" by simp
      then have "drop_enc \<lbrace>l\<rbrace> 0 = 0" unfolding drop_enc_def by simp
      then have step: "?f \<lbrace>l\<rbrace> (Suc 0) = max 0 (?f \<lbrace>l\<rbrace> 0)" unfolding length_enc_def by simp
      from eq have "?f \<lbrace>l\<rbrace> 0 = ?len"
        using \<open>length l = 0\<close> n2comp_rec.simps(1) length_enc_def by presburger
      then show ?case using step by fastforce
    next
      case (Suc y)
      then have sgt: "Suc (Suc y) > ?len" by blast
      then have "drop_enc \<lbrace>l\<rbrace> (Suc y) = 0"
        using drop_enc_ge_len less_Suc_eq_le by blast
      then have fsy: "?f \<lbrace>l\<rbrace> (Suc (Suc y)) = max 0 (?f \<lbrace>l\<rbrace> (Suc y))" unfolding length_enc_def by simp
      show ?case
      proof (cases "Suc y = ?len")
        case True
        then show ?thesis using eq fsy by auto
      next
        case False
        then show ?thesis using Suc.IH Suc.prems fsy by linarith
      qed
    qed
  qed

  show "length_enc \<lbrace>l\<rbrace> = ?len"
    unfolding length_enc_def
      by (smt (z3) dual_order.strict_iff_not encode_list_len ge le_imp_less_Suc lessI max.absorb3 max_Suc_Suc max_less_iff_conj max_nat.left_neutral n2comp_rec.simps(2))
qed

lemma n2pr_length_enc: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. length_enc (l x y))"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. max x y) (\<lambda>x y. if drop_enc x y = 0 then 0 else Suc y)"
  have "n2pr ?f"
    using n2pr_drop_enc n2pr_0 n2pr_Suc_y n2pr_comp_primrecI n2pr_eqI n2pr_if n2pr_max by presburger
  then show "n2pr (\<lambda>x y. length_enc (l x y))"
    unfolding length_enc_def
    using n2pr_comp_subI[of "?f"] using encode_nat_def l by presburger
qed

lemma n2pr_length [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. length (l x y))"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have heq: "(\<lambda>x y. length_enc \<lbrace>l x y\<rbrace>) = (\<lambda>x y. length (l x y))" using length_enc_correct by auto
  have "n2pr (\<lambda>x y. length_enc \<lbrace>l x y\<rbrace>)" using l n2pr_length_enc by simp
  then show "n2pr (\<lambda>x y. length (l x y))" using heq by simp
qed


section "Selection of nth element from a list"

definition opt_nth :: "'a list \<Rightarrow> nat \<Rightarrow> 'a option" where
  "opt_nth ls n \<equiv> if n < length ls then Some (ls ! n) else None"
definition opt_nth_enc :: n2f where
  "opt_nth_enc l n \<equiv> opt_hd_enc (drop_enc \<lbrace>l\<rbrace> n)"

lemma opt_nth_empty: "opt_nth [] n = None" by (simp add: opt_nth_def)
lemma opt_nth_Some: "n < length l \<Longrightarrow> opt_nth l n = Some (l ! n)" by (simp add: opt_nth_def)

lemma opt_nth_enc_correct: "opt_nth_enc \<lbrace>l\<rbrace> n = \<lbrace>opt_nth l n\<rbrace>"
proof -
  have "\<lbrace>opt_nth l n\<rbrace> = \<lbrace>opt_hd (drop n l)\<rbrace>"
    by (simp add: hd_drop_conv_nth opt_nth_def opt_hd_def)
  also have "... = opt_hd_enc \<lbrace>drop n l\<rbrace>" by (simp add: opt_hd_enc_correct)
  also have "... = opt_hd_enc (drop_enc \<lbrace>l\<rbrace> n)" by (metis drop_enc_correct)
  finally show ?thesis using encode_nat_def unfolding opt_nth_enc_def by presburger
qed

lemma n2pr_opt_nth_enc_base: "n2pr opt_nth_enc"
  unfolding opt_nth_enc_def
  by (metis (no_types, lifting) ext encode_nat_def n2pr_drop_enc n2pr_opt_hd_enc)

lemma n2pr_opt_nth_enc [intro]: "n2pr n \<Longrightarrow> n2pr l
                           \<Longrightarrow> n2pr (\<lambda>x y. opt_nth_enc (l x y) (n x y))"
proof -
  assume n: "n2pr n" and l: "n2pr l"
  then have "n2pr (\<lambda>x y. drop_enc (l x y) (n x y))"
    using n2pr_drop_enc n2pr_comp_subI by blast
  then have "n2pr opt_nth_enc"
    by (metis (no_types, lifting) ext n2pr_drop_enc encode_nat_def n2pr_opt_hd_enc opt_nth_enc_def)
  then show "n2pr (\<lambda>x y. opt_nth_enc (l x y) (n x y))"
    using n2pr_comp_subI n l by blast
qed

lemma opt_nth_enc_eq_Suc: "opt_nth_enc \<lbrace>L\<rbrace> n = Suc e \<Longrightarrow> L!n = e"
  by (metis One_nat_def Suc_pred Zero_not_Suc drop_enc_ge_len encode_nat_def encode_option_unwrap less_Suc_eq_0_disj
      linorder_not_less nat.inject opt_hd_enc_def opt_nth_def opt_nth_enc_correct opt_nth_enc_def)

lemma opt_nth_enc_len_Suc: "opt_nth_enc \<lbrace>L\<rbrace> n = Suc e \<Longrightarrow> n < length L"
  by (metis Zero_not_Suc drop_enc_ge_len encode_nat_def linorder_not_less opt_hd_enc_def opt_nth_enc_def)

lemma opt_nth_enc_len_0: "opt_nth_enc \<lbrace>L\<rbrace> n = 0 \<Longrightarrow> n \<ge> length L"
  by (metis drop_enc_lt_len encode_nat_def linorder_not_less nat.simps(3) opt_hd_enc_def opt_nth_enc_def
      order_less_irrefl)

lemma n2pr_opt_nth [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                           \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>opt_nth (l x y) (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  then have pr: "n2pr (\<lambda>x y. opt_nth_enc \<lbrace>l x y\<rbrace> (n x y))"
    by (simp add: n2pr_opt_nth_enc)
  have "(\<lambda>x y. opt_nth_enc \<lbrace>l x y\<rbrace> (n x y)) = (\<lambda>x y. \<lbrace>opt_nth (l x y) (n x y)\<rbrace>)"
    using opt_nth_enc_correct by auto
  then show ?thesis using pr by simp
qed

(* HOL's regular nth operation is primitive recursive conditioned on n being in range *)
lemma n2prc_nth: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                  \<Longrightarrow> n2prc (\<lambda>x y. n x y < length (l x y)) (\<lambda>x y. \<lbrace>l x y ! n x y\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  define f where "f \<equiv> \<lambda>x y. opt_nth_enc \<lbrace>l x y\<rbrace> (n x y) - 1"
  have f: "n2pr f"
    by (simp add: f_def l n n2pr_opt_nth_enc n2pr_subI)
  have "\<forall>x y. n x y < length (l x y) \<longrightarrow> \<lbrace>l x y ! n x y\<rbrace> = f x y"
    by (metis encode_option_unwrap f_def opt_nth_Some opt_nth_enc_correct)
  then show "n2prc (\<lambda>x y. n x y < length (l x y)) (\<lambda>x y. \<lbrace>l x y ! n x y\<rbrace>)"
    using f n2prc_def by blast
qed

(* an equivalent to HOL's standard nth that returns the constant undefined on invalid arguments *)
definition nthu :: "'a list \<Rightarrow> nat \<Rightarrow> 'a" where
  "nthu L n \<equiv> case opt_nth L n of Some e \<Rightarrow> e | None \<Rightarrow> undefined"

lemma nthu_eq_opt_nth: "n < length L \<Longrightarrow> opt_nth L n = Some e \<Longrightarrow> nthu L n = e"
  by (simp add: nthu_def)

lemma nthu_eq_nth_def: "n < length L \<Longrightarrow> nthu L n = L ! n"
  by (simp add: nthu_eq_opt_nth opt_nth_def)

lemma nthu_eq_nth_und: "n \<ge> length L \<Longrightarrow> nthu L n = undefined"
  by (simp add: nthu_def opt_nth_def)

(* unlike nth, nthu is unconditionally primitive recursive *)
lemma n2pr_nthu [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>nthu (l x y) (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y :: 'a list\<rbrace>)"
  define f where "f \<equiv> \<lambda>x y. if n x y < length (l x y) then opt_nth_enc \<lbrace>l x y\<rbrace> (n x y) - 1 else \<lbrace>undefined :: 'a\<rbrace>"
  have eq: "\<And>x y. \<lbrace>nthu (l x y) (n x y)\<rbrace> = f x y"
    by (metis encode_option_unwrap f_def linorder_not_less nthu_eq_nth_def nthu_eq_nth_und opt_nth_Some
        opt_nth_enc_correct)
  have fpr: "n2pr f"
    by (auto simp: f_def n l)
  then show "n2pr (\<lambda>x y. \<lbrace>nthu (l x y) (n x y)\<rbrace>)"
    by (simp add: eq)
qed

(* useful special case for lists of natural numbers *)
lemma n2pr_nthu_nat: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. nthu (l x y) (n x y))"
  using n2pr_nthu by fastforce

lemma nthu_append_left: "i < length xs \<Longrightarrow> nthu (xs @ ys) i = nthu xs i"
  by (simp add: nth_append_left nthu_eq_nth_def)

lemma nthu_append_right: "length xs \<le> i \<Longrightarrow> nthu (xs @ ys) i = nthu ys (i - length xs)"
  by (metis le_add_diff_inverse length_append linorder_le_less_linear nat_add_left_cancel_less
      nth_append_right nthu_eq_nth_def nthu_eq_nth_und)

lemma nthu_append_length: "nthu (xs @ x # ys) (length xs) = x"
  by (simp add: nthu_eq_nth_def)

lemma nthu_take: "i < n \<Longrightarrow> nthu (take n xs) i = nthu xs i"
  by (metis append_take_drop_id length_take linorder_not_less min_less_iff_conj nth_append_left
      nthu_eq_nth_def nthu_eq_nth_und)

lemma id_take_nthu_drop: "i < length xs \<Longrightarrow> xs = take i xs @ nthu xs i # drop (Suc i) xs"
  by (simp add: Cons_nth_drop_Suc nthu_eq_nth_def)


(* a useful combination primitive-recursive predicate: list element n exists and is equal to e *)
definition nth_eq :: "'a list \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> bool" where
  "nth_eq L n e \<equiv> n < length L \<and> L ! n = e"

lemma nth_eqI: "n < length L \<Longrightarrow> L ! n = e \<Longrightarrow> nth_eq L n e"
  by (simp add: nth_eq_def)

lemma nth_eqE: "nth_eq L n e \<Longrightarrow> (n < length L \<Longrightarrow> L ! n = e \<Longrightarrow> P) \<Longrightarrow> P"
  by (simp add: nth_eq_def)

lemma nth_eq_opt_nth: "nth_eq L n e \<longleftrightarrow> (opt_nth L n = Some e)"
  by (simp add: nth_eq_def opt_nth_def)

lemma n2pr_nth_eq [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>e x y\<rbrace>)
                             \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>nth_eq (l x y) (n x y) (e x y)\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)" and e: "n2pr (\<lambda>x y. \<lbrace>e x y\<rbrace>)"
  have eqv: "\<And>x y. nth_eq (l x y) (n x y) (e x y) \<longleftrightarrow> opt_nth_enc \<lbrace>l x y\<rbrace> (n x y) = Suc \<lbrace>e x y\<rbrace>"
  proof (intro iffI)
    fix x y
    assume eq: "nth_eq (l x y) (n x y) (e x y)"
    then show "opt_nth_enc \<lbrace>l x y\<rbrace> (n x y) = Suc \<lbrace>e x y\<rbrace>"
      by (metis One_nat_def Suc_pred drop_enc_lt_len encode_nat_def encode_option_unwrap less_Suc_eq_0_disj nth_eq_def
          opt_hd_enc_def opt_nth_Some opt_nth_enc_correct opt_nth_enc_def)
  next
    fix x y
    show "opt_nth_enc \<lbrace>l x y\<rbrace> (n x y) = Suc \<lbrace>e x y\<rbrace> \<Longrightarrow> nth_eq (l x y) (n x y) (e x y)"
      by (metis diff_Suc_1 encode_eq encode_option_unwrap nth_eq_def opt_nth_Some opt_nth_enc_correct
          opt_nth_enc_len_Suc)
  qed
  have "n2pr (\<lambda>x y. \<lbrace>opt_nth_enc \<lbrace>l x y\<rbrace> (n x y) = Suc \<lbrace>e x y\<rbrace>\<rbrace>)"
    by (simp add: e l n n2pr_SucI n2pr_eqI n2pr_opt_nth_enc)
  then show "n2pr (\<lambda>x y. \<lbrace>nth_eq (l x y) (n x y) (e x y)\<rbrace>)"
    using eqv by auto
qed


section "List encoding and decoding"

(* if iscode is primitive recursive for type 'a, then it is for type 'a list *)
instantiation list :: (n2pr_coding) n2pr_coding
begin

lemma n2pr_iscode_list: "iscode (lt::('a::n2pr_coding) list) lc \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode lt x\<rbrace>)"
proof -
  obtain et ec where "iscode (et::'a) ec" using iscode_def by blast
  then have "n2pr (\<lambda>x y. \<lbrace>iscode et x\<rbrace>)" by (simp add: n2pr_coding_iscode)
  then have [intro!]: "\<And>n. n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode et (n x y)\<rbrace>)"
    using n2pr_comp_subI by blast

  define isl where "isl \<equiv> \<lambda>lc. \<forall>i<length_enc lc. iscode et (opt_nth_enc lc i - 1)"
  have islpr: "n2pr (\<lambda>x y. \<lbrace>isl x\<rbrace>)"
    by (auto simp: isl_def n2pr_length_enc)

  have isleq: "\<And>lc. iscode lt lc \<longleftrightarrow> (\<forall>i<length_enc lc. iscode et (opt_nth_enc lc i - 1))"
  proof -
    fix lc
    (* any natural number may be interpreted as a 'nat list' N due to its bijective coding *)
    obtain N where N: "\<lbrace>N :: nat list\<rbrace> = lc" using encode_decode_bij by blast
    have "length N = length_enc lc"
      by (metis N length_enc_correct)
    have eq: "(\<forall>i<length N. iscode et (N ! i)) \<longleftrightarrow>
          (\<forall>i<length_enc lc. iscode et (opt_nth_enc lc i - 1))"
      by (metis N encode_nat_def encode_option_unwrap length_enc_correct opt_nth_def
          opt_nth_enc_correct)
    have "iscode lt \<lbrace>N\<rbrace> \<longleftrightarrow> (\<forall>i<length N. iscode et (N ! i))"
    proof (induction N)
      show "iscode lt \<lbrace>[]\<rbrace> = (\<forall>i<length []. iscode et ([] ! i))"
        by (metis encode_eqE2 encode_list.simps(1) iscode_encode_decode less_nat_zero_code
            list.size(3))
    next
      fix a N
      assume ih: "iscode lt \<lbrace>N\<rbrace> = (\<forall>i<length N. iscode et (N ! i))"
      show "iscode lt \<lbrace>a # N\<rbrace> = (\<forall>i<length (a # N). iscode et ((a # N) ! i))"
      proof (intro iffI)
        show "iscode lt \<lbrace>a # N\<rbrace> \<Longrightarrow> \<forall>i<length (a # N). iscode et ((a # N) ! i)"
          by (smt (verit) decode_encode encode_list_nat iscode_encode_decode length_enc_correct
              nth_map)
      next
        assume h: "\<forall>i<length (a # N). iscode et ((a # N) ! i)"
        then have "\<forall>i<length N. iscode et (N ! i)"
          by (metis length_Cons not_less_eq nth_Cons_Suc)
        then have "iscode lt \<lbrace>N\<rbrace>"
          by (simp add: ih)
        then show "iscode lt \<lbrace>a # N\<rbrace>"
          by (metis Zero_not_Suc h bot_nat_0.not_eq_extremum
              decode_encode encode_list.simps(2) encode_nat_def iscode_encode_decode length_Cons
              nth_Cons_0)
      qed
    qed
    then show "iscode lt lc = (\<forall>i<length_enc lc. iscode et (opt_nth_enc lc i - 1))"
      using N eq by blast
  qed

  have "\<And>x. \<lbrace>iscode lt x\<rbrace> = \<lbrace>isl x\<rbrace>"
    using isleq local.isl_def by presburger
  then show "n2pr (\<lambda>x y. \<lbrace>iscode lt x\<rbrace>)"
    by (simp add: islpr)
qed

instance proof qed (rule n2pr_iscode_list)

end


section "Appending lists"

definition append_enc :: n2f where
  "append_enc xs ys \<equiv> n2comp_rec (\<lambda>x y. cpy x) (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(x - 1, y)\<rbrace>) (\<lambda>x y. opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y))) \<lbrace>(xs, ys)\<rbrace> (length_enc xs)"

lemma append_enc_correct: "append_enc \<lbrace>xs\<rbrace> \<lbrace>ys\<rbrace> = \<lbrace>xs @ ys\<rbrace>"
proof -
  let ?inp = "\<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>ys\<rbrace>)\<rbrace>"
  let ?f = "n2comp_rec (\<lambda>x y. cpy x) (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(x - 1, y)\<rbrace>) (\<lambda>x y. opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y)))"
  have le: "\<And>y. y \<le> length xs \<Longrightarrow> ?f ?inp y = \<lbrace>(drop (length xs - y) xs) @ ys\<rbrace>"
  proof -
    fix y
    assume "y \<le> length xs"
    then show "?f ?inp y = \<lbrace>(drop (length xs - y) xs) @ ys\<rbrace>"
    proof (induction y)
      case 0
      then show ?case by (simp add: encode_prod_def append_enc_def)
    next
      case (Suc y)
      then have le: "y \<le> length xs" by linarith

      let ?n = "\<lbrace>Some (xs ! (length xs - (Suc y)))\<rbrace>"
      let ?rec = "?f ?inp y"

      have "\<lbrace>opt_nth xs (length xs - (Suc y))\<rbrace> = ?n"
        by (metis Suc.prems bot_nat_0.extremum_unique diff_Suc_less gr0_conv_Suc length_greater_0_conv list.size(3) opt_nth_def)
      then have "opt_nth_enc \<lbrace>xs\<rbrace> ((length_enc \<lbrace>xs\<rbrace>) - (Suc y)) = ?n"
        by (simp add: length_enc_correct opt_nth_enc_correct)
      then have "?f ?inp (Suc y) = (if ?n = 0 then ?rec else Suc \<lbrace>(?n - 1, ?rec)\<rbrace>)"
        by (simp add: encode_prod_def)
      also have "... = Suc \<lbrace>(?n - 1, ?rec)\<rbrace>"
        by (metis encode_eqE encode_list.simps(1) opt_hd_def opt_hd_enc_correct opt_hd_enc_def option.simps(3))
      also have "... = Suc \<lbrace>(xs ! (length xs - (Suc y)), ?rec)\<rbrace>"
        by (smt (verit) encode_nat_def encode_option_unwrap encode_prod_enc)
      also have "... = Suc \<lbrace>(xs ! (length xs - (Suc y)), \<lbrace>drop (length xs - y) xs @ ys\<rbrace>)\<rbrace>"
        using Suc.IH le by simp
      also have "... = \<lbrace>(xs ! (length xs - (Suc y))) # (drop (length xs - y) xs @ ys)\<rbrace>"
        by (simp add: encode_prod_def)
      finally show ?case
        by (metis (no_types, lifting) Cons_nth_drop_Suc Suc.prems Suc_diff_Suc Zero_not_Suc append_Cons bot_nat_0.extremum_unique diff_Suc_less length_greater_0_conv less_eq_Suc_le list.size(3))
    qed
  qed
  then show ?thesis by (simp add: append_enc_def length_enc_correct)
qed

lemma n2pr_append_enc: "n2pr xs \<Longrightarrow> n2pr ys \<Longrightarrow> n2pr (\<lambda>x y. append_enc (xs x y) (ys x y))"
proof -
  assume xs: "n2pr xs" and ys: "n2pr ys"
  let ?f = "n2comp_rec (\<lambda>x y. cpy x) (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(x - 1, y)\<rbrace>) (\<lambda>x y. opt_nth_enc (cpx x) (length_enc (cpx x) - Suc y))"
  have "n2pr ?f"
  proof (intro n2pr_comp_primrecI)
    show "n2pr (\<lambda>x y. cpy x)" by (simp add: n2pr_cpyI)
    show "n2pr (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(x - 1, y)\<rbrace>)"
      by (simp add: n2pr_Pair n2pr_SucI n2pr_eq0 n2pr_if n2pr_subI)
    have g: "n2pr (\<lambda>x y. (length_enc (cpx x)) - (Suc y))"
      by (simp add: n2pr_cpxI n2pr_length_enc n2pr_subI)
    have "n2pr (\<lambda>x y. cpx x)" using n2pr_cpxI by simp
    then show "n2pr (\<lambda>x y. opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y)))"
      by (metis (no_types, lifting) ext g n2pr_opt_nth_enc)
  qed
  then show "n2pr (\<lambda>x y. append_enc (xs x y) (ys x y))"
    unfolding append_enc_def using n2pr_comp_subI[of ?f] xs ys by (simp add: n2pr_Pair n2pr_length_enc)
qed

lemma n2pr_append [intro!]: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>)
                             \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l1 x y @ l2 x y\<rbrace>)"
proof -
  assume l1: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>)" and l2: "n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>)"
  then have pr_pair: "n2pr (\<lambda>x y. \<lbrace>(\<lbrace>l1 x y\<rbrace>, \<lbrace>l2 x y\<rbrace>)\<rbrace>)" by (simp add: n2pr_Pair)
  have "n2pr (\<lambda>x y. length (l1 x y))" by (simp add: l1 n2pr_length)
  then have pr: "n2pr (\<lambda>x y. append_enc \<lbrace>l1 x y\<rbrace> \<lbrace>l2 x y\<rbrace>)"
    by (simp add: l1 l2 n2pr_append_enc)
  have "\<And>x y. append_enc \<lbrace>l1 x y\<rbrace> \<lbrace>l2 x y\<rbrace> = \<lbrace>l1 x y @ l2 x y\<rbrace>"
    using append_enc_correct by blast
  then show ?thesis using pr by presburger
qed

definition take_enc :: n2f where
  "take_enc \<equiv> n2comp_rec
    (\<lambda>x y. 0)
    (\<lambda>x y. if x = 0 then y else append_enc y (Suc \<lbrace>(x-1, 0::nat)\<rbrace>))
    opt_nth_enc"

lemma take_enc_correct: "take_enc \<lbrace>l\<rbrace> n = \<lbrace>take n l\<rbrace>"
proof (induction n)
  case 0
  then show ?case by (simp add: take_enc_def)
next
  case (Suc n)
  assume ih: "take_enc \<lbrace>l\<rbrace> n = \<lbrace>take n l\<rbrace>"
  then show "take_enc \<lbrace>l\<rbrace> (Suc n) = \<lbrace>take (Suc n) l\<rbrace>"
  proof (cases "Suc n > length l")
    case True
    then have "opt_nth_enc \<lbrace>l\<rbrace> n = 0"
      by (simp add: drop_enc_ge_len opt_hd_enc_def opt_nth_enc_def)
    then have "take_enc \<lbrace>l\<rbrace> (Suc n) = take_enc \<lbrace>l\<rbrace> n" by (simp add: take_enc_def)
    also have "... = \<lbrace>take n l\<rbrace>" using ih by simp
    also have "... = \<lbrace>take (Suc n) l\<rbrace>" using take_all True by simp
    finally show ?thesis by simp
  next
    case False
    then have "opt_nth l n = Some (l ! n)" by (simp add: opt_nth_def)
    then have nth_def: "opt_nth_enc \<lbrace>l\<rbrace> n = \<lbrace>Some (l ! n)\<rbrace>" by (simp add: opt_nth_enc_correct)
    then have "\<not>(opt_nth_enc \<lbrace>l\<rbrace> n = 0)"
      by (metis decode_encode encode_list.simps(1) not_None_eq opt_hd_def opt_hd_enc_correct opt_hd_enc_def)
    then have "take_enc \<lbrace>l\<rbrace> (Suc n) = (append_enc (take_enc \<lbrace>l\<rbrace> n) (Suc \<lbrace>(\<lbrace>Some (l ! n)\<rbrace> - 1, \<lbrace>[]\<rbrace>)\<rbrace>))"
      by (simp add: nth_def take_enc_def)
    then show ?thesis
      by (metis (lifting) False append_enc_correct encode_list.simps(2) encode_option_unwrap ih not_less_eq take_Suc_conv_app_nth)
  qed
qed

lemma n2pr_take_enc: "n2pr take_enc"
  unfolding take_enc_def
proof (intro n2pr_comp_primrecI)
  show "n2pr (\<lambda>x y. 0)" by simp
  have "n2pr (\<lambda>x y. Suc \<lbrace>(x-1, 0)\<rbrace>)"
    by (simp add: n2pr_Pair n2pr_SucI n2pr_subI)
  then have "n2pr (\<lambda>x y. append_enc y (Suc \<lbrace>(x-1, 0)\<rbrace>))"
    using n2pr_append_enc[of "\<lambda>x y. y"] by auto
  then show "n2pr (\<lambda>x y. if x = 0 then y else append_enc y (Suc \<lbrace>(x-1, 0)\<rbrace>))"
    by fastforce
  show "n2pr opt_nth_enc"
    by (metis (no_types, lifting) ext n2pr_drop_enc encode_nat_def n2pr_opt_hd_enc opt_nth_enc_def)
qed

lemma n2pr_take [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                           \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>take (n x y) (l x y)\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have eq: "(\<lambda>x y. take_enc \<lbrace>l x y\<rbrace> (n x y)) = (\<lambda>x y. \<lbrace>take (n x y) (l x y)\<rbrace>)"
    using take_enc_correct by auto
  then have "n2pr (\<lambda>x y. take_enc \<lbrace>l x y\<rbrace> (n x y))" using l n n2pr_comp_subI n2pr_take_enc by blast
  then show ?thesis using eq by simp
qed

definition map_enc :: "n2f \<Rightarrow> nat \<Rightarrow> nat" where
"map_enc nf l \<equiv> n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(nf (x - 1) (x - 1), y)\<rbrace>) (\<lambda>x y. opt_nth_enc x ((length_enc x) - (Suc y))) l (length_enc l)"

lemma map_enc_correct: "\<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace> \<Longrightarrow> map_enc nf \<lbrace>xs\<rbrace> = \<lbrace>map f xs\<rbrace>"
proof -
  assume nf_correct: "\<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace>"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(nf (x - 1) (x - 1), y)\<rbrace>) (\<lambda>x y. opt_nth_enc x ((length_enc x) - (Suc y)))"
  show ?thesis
  proof -
    have "\<And>l. l \<le> length xs \<Longrightarrow> ?f \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (map f xs)\<rbrace>"
    proof -
      fix l
      assume "l \<le> length xs"
      then show "?f \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (map f xs)\<rbrace>"
      proof (induction l, simp)
        fix l
        assume ih: "l \<le> length xs \<Longrightarrow> ?f \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (map f xs)\<rbrace>" and le: "Suc l \<le> length xs"
        then have "l \<le> length xs" by linarith
        then have rec: "?f \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (map f xs)\<rbrace>" using ih by simp

        let ?n = "\<lbrace>Some (xs ! (length xs - (Suc l)))\<rbrace>"
        have "\<lbrace>opt_nth xs (length xs - (Suc l))\<rbrace> = ?n"
          by (metis le bot_nat_0.extremum_unique diff_Suc_less gr0_conv_Suc length_greater_0_conv list.size(3) opt_nth_def)
        then have "opt_nth_enc \<lbrace>xs\<rbrace> ((length_enc \<lbrace>xs\<rbrace>) - (Suc l)) = ?n"
          by (simp add: length_enc_correct opt_nth_enc_correct)
        then have "?f \<lbrace>xs\<rbrace> (Suc l) = (if ?n = 0 then ?f \<lbrace>xs\<rbrace> l else Suc \<lbrace>(nf (?n - 1) (?n - 1), ?f \<lbrace>xs\<rbrace> l)\<rbrace>)"
          by simp
        also have "... = Suc \<lbrace>(nf (?n - 1) (?n - 1), ?f \<lbrace>xs\<rbrace> l)\<rbrace>"
          by (metis encode_eqE encode_list.simps(1) opt_hd_def opt_hd_enc_correct opt_hd_enc_def option.simps(3))
        also have "... = Suc \<lbrace>(\<lbrace>f (xs ! (length xs - (Suc l)))\<rbrace>, ?f \<lbrace>xs\<rbrace> l)\<rbrace>"
          by (metis (lifting) encode_option_unwrap nf_correct)
        also have "... = \<lbrace>f (xs ! (length xs - (Suc l))) # (drop (length xs - l) (map f xs))\<rbrace>"
          by (simp add: encode_prod_def rec)
        finally show "?f \<lbrace>xs\<rbrace> (Suc l) = \<lbrace>drop (length xs - Suc l) (map f xs)\<rbrace>"
          by (smt (verit) Cons_nth_drop_Suc Suc_diff_Suc Zero_not_Suc bot_nat_0.extremum_unique diff_Suc_less drop_map le length_greater_0_conv less_eq_Suc_le list.simps(9) list.size(3))
      qed
    qed
    then show "map_enc nf \<lbrace>xs\<rbrace> = \<lbrace>map f xs\<rbrace>" by (simp add: length_enc_correct map_enc_def)
  qed
qed

lemma n2pr_map_enc: "n2pr nf \<Longrightarrow> n2pr l \<Longrightarrow> n2pr (\<lambda>x y. map_enc nf (l x y))"
proof -
  assume nf: "n2pr nf" and l: "n2pr l"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(nf (x - 1) (x - 1), y)\<rbrace>) (\<lambda>x y. opt_nth_enc x ((length_enc x) - (Suc y)))"
  have "n2pr ?f"
  proof (intro n2pr_comp_primrecI)
    show "n2pr (\<lambda>x y. 0)" by simp
    have "n2pr (\<lambda>x y. nf (x - 1) (x - 1))"
      using n2pr_comp_subI n2pr_pred_x nf by auto
    then show "n2pr (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(nf (x - 1) (x - 1), y)\<rbrace>)"
      by (simp add: n2pr_Pair n2pr_SucI n2pr_eq0 n2pr_if n2pr_subI)
    have "n2pr (\<lambda>x y. (length_enc x) - (Suc y))"
      using n2pr_length_enc by fastforce
    then show "n2pr (\<lambda>x y. opt_nth_enc x ((length_enc x) - (Suc y)))"
      by (metis (no_types, lifting) ext n2pr_opt_nth_enc n2pr_projL)
  qed
  then show ?thesis unfolding map_enc_def using n2pr_comp_subI[of ?f] l n2pr_length_enc by simp
qed

lemma n2pr_map [intro!]: "n2pr nf \<Longrightarrow> \<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                          \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>map f (l x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace>" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  let ?g = "map_enc nf"
  have correct: "\<And>xs. ?g \<lbrace>xs\<rbrace> = \<lbrace>map f xs\<rbrace>"
    by (simp add: map_enc_correct nf_correct)
  have "n2pr (\<lambda>x y. ?g \<lbrace>l x y\<rbrace>)"
    using n2pr_map_enc nf l by simp
  then show ?thesis using correct by simp
qed

definition map_enc_capture :: "n2f \<Rightarrow> n2f" where
"map_enc_capture nf a l \<equiv> n2comp_rec
                            (\<lambda>x y. 0)
                            (\<lambda>x y. if (cpx x) = 0 then y else Suc \<lbrace>(nf (cpy x) ((cpx x) - 1), y)\<rbrace>)
                            (\<lambda>x y. \<langle>opt_nth_enc (cpy x) ((length_enc (cpy x)) - (Suc y)), cpx x\<rangle>)
                            \<lbrace>(a, l)\<rbrace> (length_enc l)"

lemma map_enc_capture_correct: "\<forall>x a. nf \<lbrace>a\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f a x\<rbrace> \<Longrightarrow>
  map_enc_capture nf \<lbrace>a\<rbrace> \<lbrace>l\<rbrace> = \<lbrace>map (f a) l\<rbrace>"
proof -
  assume nf_correct: "\<forall>x a. nf \<lbrace>a\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f a x\<rbrace>"
  let ?f = "n2comp_rec (\<lambda>x y. 0)
                           (\<lambda>x y. if (cpx x) = 0 then y else Suc \<lbrace>(nf (cpy x) ((cpx x) - 1), y)\<rbrace>)
                           (\<lambda>x y. \<langle>opt_nth_enc (cpy x) ((length_enc (cpy x)) - (Suc y)), cpx x\<rangle>)"
  have "\<And>n. n \<le> length l \<Longrightarrow> ?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n = \<lbrace>drop (length l - n) (map (f a) l)\<rbrace>"
  proof -
    fix n
    assume "n \<le> length l"
    then show "?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n = \<lbrace>drop (length l - n) (map (f a) l)\<rbrace>"
    proof (induction n, simp)
      fix n
      assume ih: "n \<le> length l \<Longrightarrow> ?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n = \<lbrace>drop (length l - n) (map (f a) l)\<rbrace>"
        and le: "Suc n \<le> length l"
      then have "n \<le> length l" by linarith
      then have rec: "?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n = \<lbrace>drop (length l - n) (map (f a) l)\<rbrace>" using ih by simp

      let ?n = "\<lbrace>Some (l ! (length l - (Suc n)))\<rbrace>"
      have "\<lbrace>opt_nth l (length l - (Suc n))\<rbrace> = ?n"
        by (metis le bot_nat_0.extremum_unique diff_Suc_less gr0_conv_Suc length_greater_0_conv list.size(3) opt_nth_def)
      then have "opt_nth_enc (cpy \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace>) ((length_enc (cpy \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace>)) - (Suc n)) = ?n"
        by (simp add: length_enc_correct opt_nth_enc_correct encode_prod_def)
      then have "?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> (Suc n) = (if ?n = 0 then ?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n else Suc \<lbrace>(nf \<lbrace>a\<rbrace> (?n - 1), ?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n)\<rbrace>)"
        unfolding encode_prod_def by simp
      also have "... = Suc \<lbrace>(nf \<lbrace>a\<rbrace> (?n - 1), ?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n)\<rbrace>"
        by (metis encode_eqE encode_list.simps(1) opt_hd_def opt_hd_enc_correct opt_hd_enc_def option.simps(3))
      also have "... = Suc \<lbrace>(\<lbrace>f a (l ! (length l - (Suc n)))\<rbrace>, ?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> n)\<rbrace>"
        by (metis (lifting) encode_option_unwrap nf_correct)
      also have "... = \<lbrace>f a (l ! (length l - (Suc n))) # (drop (length l - n) (map (f a) l))\<rbrace>"
        by (simp add: rec)
      finally show "?f \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> (Suc n) = \<lbrace>drop (length l - Suc n) (map (f a) l)\<rbrace>"
        by (smt (verit) Cons_nth_drop_Suc Suc_diff_Suc Zero_not_Suc bot_nat_0.extremum_unique diff_Suc_less drop_map le length_greater_0_conv less_eq_Suc_le list.simps(9) list.size(3))
    qed
  qed
  then show ?thesis unfolding map_enc_capture_def by (simp add: length_enc_correct)
qed

lemma n2pr_map_enc_capture: "n2pr nf \<Longrightarrow> n2pr a \<Longrightarrow> n2pr l \<Longrightarrow> n2pr (\<lambda>x y. map_enc_capture nf (a x y) (l x y))"
proof -
  assume nf: "n2pr nf" and a: "n2pr a" and l: "n2pr l"
  let ?f = "n2comp_rec (\<lambda>x y. 0)
                           (\<lambda>x y. if (cpx x) = 0 then y else Suc \<lbrace>(nf (cpy x) ((cpx x) - 1), y)\<rbrace>)
                           (\<lambda>x y. \<langle>opt_nth_enc (cpy x) ((length_enc (cpy x)) - (Suc y)), cpx x\<rangle>)"
  have n2pr_f: "n2pr ?f"
  proof (intro n2pr_comp_primrecI)
    show "n2pr (\<lambda>x y. 0)" by simp
    have "n2pr (\<lambda>x y. cpy x)" by (simp add: n2pr_cpyI)
    then have "n2pr (\<lambda>x y. nf (cpy x) (cpx x - 1))"
      using n2pr_comp_subI n2pr_cpxI n2pr_subI nf n2pr_cpyI by auto
    then show "n2pr (\<lambda>x y. if cpx x = 0 then y else Suc \<lbrace>(nf (cpy x) (cpx x - 1), y)\<rbrace>)"
      by (simp add: n2pr_Pair n2pr_SucI n2pr_cpxI n2pr_eqI n2pr_if)
    have g: "n2pr (\<lambda>x y. (length_enc (cpy x)) - (Suc y))"
      using n2pr_subI n2pr_comp_subI n2pr_cpyI n2pr_length_enc n2pr_Suc by fastforce
    then have "n2pr (\<lambda>x y. opt_nth_enc (cpy x) ((length_enc (cpy x)) - (Suc y)))"
      by (metis (no_types, lifting) ext \<open>n2pr (\<lambda>x y. cpy x)\<close> n2pr_opt_nth_enc)
    then show " n2pr (\<lambda>x y. \<langle>opt_nth_enc (cpy x) (length_enc (cpy x) - Suc y),cpx x\<rangle>)"
      by fastforce
  qed
  have "n2pr (\<lambda>x y. \<lbrace>(a x y, l x y)\<rbrace>)" using a l n2pr_Pair by auto
  then show ?thesis unfolding map_enc_capture_def using n2pr_comp_subI[of ?f] n2pr_f n2pr_length_enc l by simp
qed

lemma n2pr_map_capture: "n2pr nf \<Longrightarrow> \<forall>a x. nf \<lbrace>a\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f a x\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                          \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>map (f (a x y)) (l x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a x. nf \<lbrace>a\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f a x\<rbrace>" and a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  then have correct: "(\<lambda>x y. map_enc_capture nf \<lbrace>a x y\<rbrace> \<lbrace>l x y\<rbrace>) = (\<lambda>x y. \<lbrace>map (f (a x y)) (l x y)\<rbrace>)"
    using map_enc_capture_correct by blast
  have "n2pr (\<lambda>x y. map_enc_capture nf \<lbrace>a x y\<rbrace> \<lbrace>l x y\<rbrace>)"
    using n2pr_map_enc_capture nf a l by simp
  then show ?thesis using correct by simp
qed

definition foldr_enc :: "n2f \<Rightarrow> n2f" where
  "foldr_enc nf xs d \<equiv> n2comp_rec (\<lambda>x y. cpy x) (\<lambda>x y. if x = 0 then y else nf (x-1) y) (\<lambda>x y. opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y))) \<lbrace>(xs, d)\<rbrace> (length_enc xs)"

lemma foldr_enc_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace> \<Longrightarrow> foldr_enc nf \<lbrace>xs\<rbrace> \<lbrace>d\<rbrace> = \<lbrace>foldr f xs d\<rbrace>"
proof -
  assume nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>"
  let ?f = "n2comp_rec (\<lambda>x y. cpy x) (\<lambda>x y. if x = 0 then y else nf (x-1) y) (\<lambda>x y. opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y)))"
  have "\<And>l. l \<le> length xs \<Longrightarrow> ?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> l = \<lbrace>foldr f (drop (length xs - l) xs) d\<rbrace>"
  proof -
    fix l
    assume "l \<le> length xs"
    then show "?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> l = \<lbrace>foldr f (drop (length xs - l) xs) d\<rbrace>"
    proof (induction l)
      case 0
      show ?case by (simp add: encode_prod_def foldr_enc_def)
    next
      case (Suc l)
      then have "l \<le> length xs" by linarith
      then have ih: "?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> l = \<lbrace>foldr f (drop (length xs - l) xs) d\<rbrace>" using Suc.IH by blast

      let ?n = "\<lbrace>Some (xs ! (length xs - (Suc l)))\<rbrace>"
      have "\<lbrace>opt_nth xs (length xs - (Suc l))\<rbrace> = ?n"
        by (metis Suc.prems bot_nat_0.extremum_unique diff_Suc_less gr0_conv_Suc length_greater_0_conv list.size(3) opt_nth_def)
      then have "opt_nth_enc (cpx \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace>) ((length_enc (cpx \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace>)) - (Suc l)) = ?n"
        by (simp add: encode_prod_def length_enc_correct opt_nth_enc_correct)
      then have "?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> (Suc l) = (if ?n = 0 then ?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> l else nf (?n - 1) (?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> l))" by (simp add: foldr_enc_def)
      also have "... =  nf (?n - 1) (?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> l)"
        by (metis encode_eqE encode_list.simps(1) opt_hd_def opt_hd_enc_correct opt_hd_enc_def option.simps(3))
      also have "... = \<lbrace>f (xs ! (length xs - (Suc l))) (foldr f (drop (length xs - l) xs) d)\<rbrace>"
        by (metis (no_types, lifting) encode_option_unwrap ih nf_correct)
      also have "... = \<lbrace>foldr f ((xs ! (length xs - (Suc l)))#(drop (length xs - l) xs)) d\<rbrace>" by simp
      finally show "?f \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>)\<rbrace> (Suc l) = \<lbrace>foldr f (drop (length xs - (Suc l)) xs) d\<rbrace>"
        by (smt (verit, ccfv_SIG) Cons_nth_drop_Suc Suc.prems Suc_diff_le Zero_not_Suc diff_Suc_Suc diff_Suc_less drop_Nil length_drop length_greater_0_conv list.size(3))
    qed
  qed
  then show "foldr_enc nf \<lbrace>xs\<rbrace> \<lbrace>d\<rbrace> = \<lbrace>foldr f xs d\<rbrace>" unfolding foldr_enc_def by (simp add: length_enc_correct)
qed

lemma n2pr_foldr_enc: "n2pr nf \<Longrightarrow> n2pr xs \<Longrightarrow> n2pr d \<Longrightarrow> n2pr (\<lambda>x y. foldr_enc nf (xs x y) (d x y))"
proof -
  assume nf: "n2pr nf" and xs: "n2pr xs" and d: "n2pr d"
  let ?f = "n2comp_rec (\<lambda>x y. cpy x) (\<lambda>x y. if x = 0 then y else nf (x-1) y) (\<lambda>x y. opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y)))"
  have "n2pr ?f"
  proof (intro n2pr_comp_primrecI, auto)
    show "n2pr (\<lambda>x. nf (x - Suc 0))" using n2pr_comp_subI n2pr_pred_x nf by auto
    have f: "n2pr (\<lambda>x y. (length_enc (cpx x)) - (Suc y))"
      using n2pr_comp_subI n2pr_cpxI n2pr_length_enc by fastforce
    have "n2pr (\<lambda>x y. cpx x)" using n2pr_cpxI by auto
    then show "n2pr (\<lambda>x y. opt_nth_enc (cpx x) (length_enc (cpx x) - Suc y))"
      by (metis (no_types, lifting) ext f n2pr_opt_nth_enc)
  qed
  then show ?thesis unfolding foldr_enc_def by (simp add: n2pr_comp_subI[of ?f] xs d n2pr_length_enc n2pr_Pair)
qed

lemma n2pr_foldr [intro!]: "n2pr nf \<Longrightarrow> \<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                          \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>foldr f (l x y) (d x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
                       and d: "n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>)"
  let ?f = "foldr_enc nf"
  have correct: "\<And>xs d. ?f \<lbrace>xs\<rbrace> \<lbrace>d\<rbrace> = \<lbrace>foldr f xs d\<rbrace>" using foldr_enc_correct nf_correct by blast
  have "n2pr (\<lambda>x y. ?f \<lbrace>l x y\<rbrace> \<lbrace>d x y\<rbrace>)" using n2pr_foldr_enc nf l d by simp
  then show ?thesis using correct by simp
qed

definition foldr_enc_capture :: "n2f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "foldr_enc_capture nf a xs d \<equiv> n2comp_rec
                                    (\<lambda>x y. cpy (cpy x))
                                    (\<lambda>x y. if (cpx x) = 0 then y else nf ((cpx x)-1) \<langle>y, cpy x\<rangle>)
                                    (\<lambda>x y. \<langle>opt_nth_enc (cpx (cpy x)) ((length_enc (cpx (cpy x))) - (Suc y)), cpx x\<rangle>)
                                    \<langle>a, xs, d\<rangle> (length_enc xs)"

lemma foldr_enc_capture_correct: "\<forall>a b c. a \<in> set xs \<longrightarrow> nf \<lbrace>a\<rbrace> \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle> = \<lbrace>f c a b\<rbrace> \<Longrightarrow> foldr_enc_capture nf \<lbrace>a\<rbrace> \<lbrace>xs\<rbrace> \<lbrace>d\<rbrace> = \<lbrace>foldr (f a) xs d\<rbrace>"
proof -
  assume nf_correct: "\<forall>a b c. a \<in> set xs \<longrightarrow> nf \<lbrace>a\<rbrace> \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle> = \<lbrace>f c a b\<rbrace>"
  let ?f = "n2comp_rec (\<lambda>x y. cpy (cpy x))
                           (\<lambda>x y. if (cpx x) = 0 then y else nf ((cpx x)-1) \<langle>y, cpy x\<rangle>)
                           (\<lambda>x y. \<langle>opt_nth_enc (cpx (cpy x)) ((length_enc (cpx (cpy x))) - (Suc y)), cpx x\<rangle>)"
  have "\<And>n. n \<le> length xs \<Longrightarrow> ?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n = \<lbrace>foldr (f a) (drop (length xs - n) xs) d\<rbrace>"
  proof -
    fix n
    assume "n \<le> length xs"
    then show "?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n = \<lbrace>foldr (f a) (drop (length xs - n) xs) d\<rbrace>"
    proof (induction n, simp)
      fix n
      assume "n \<le> length xs \<Longrightarrow> ?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n = \<lbrace>foldr (f a) (drop (length xs - n) xs) d\<rbrace>" and le: "Suc n \<le> length xs"
      then have ih: "?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n = \<lbrace>foldr (f a) (drop (length xs - n) xs) d\<rbrace>" by linarith

      let ?n = "\<lbrace>Some (xs ! (length xs - (Suc n)))\<rbrace>"
      have "\<lbrace>opt_nth xs (length xs - (Suc n))\<rbrace> = ?n"
        by (metis bot_nat_0.extremum_unique diff_Suc_less gr0_conv_Suc length_greater_0_conv list.size(3) opt_nth_def le)
      then have "opt_nth_enc (cpx (cpy \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle>)) ((length_enc (cpx (cpy \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle>))) - (Suc n)) = ?n"
        by (simp add: length_enc_correct opt_nth_enc_correct)
      then have "?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> (Suc n) = (if cpx \<langle>?n, \<lbrace>a\<rbrace>\<rangle> = 0 then ?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n else nf ((cpx \<langle>?n, \<lbrace>a\<rbrace>\<rangle>) - 1) \<langle>?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n, cpy \<langle>?n, \<lbrace>a\<rbrace>\<rangle>\<rangle>)"
        using cpair_cpx_simp n2comp_rec.simps(2) by presburger
      also have "... = (if ?n = 0 then ?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n else nf ((?n) - 1) \<langle>?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n, \<lbrace>a\<rbrace>\<rangle>)"
        using cpair_cpx_simp cpair_cpy_simp by presburger
      also have "... =  nf (?n - 1) \<langle>?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> n, \<lbrace>a\<rbrace>\<rangle>"
        by (metis Zero_not_Suc bot_nat_0.extremum_unique drop0 drop_enc_correct encode_eqE encode_list.simps(1) encode_nat_def less_eq_Suc_le list.size(3) opt_hd_enc_def opt_nth_def opt_nth_enc_correct opt_nth_enc_def option.simps(3))
      also have "... =  nf \<lbrace>xs ! (length xs - (Suc n))\<rbrace> \<langle>\<lbrace>foldr (f a) (drop (length xs - n) xs) d\<rbrace>, \<lbrace>a\<rbrace>\<rangle>"
        by (metis (lifting) encode_option_unwrap ih)
      also have "... = \<lbrace>f a (xs ! (length xs - (Suc n))) (foldr (f a) (drop (length xs - n) xs) d)\<rbrace>"
        using le nf_correct by auto
      also have "... = \<lbrace>foldr (f a) ((xs ! (length xs - (Suc n)))#(drop (length xs - n) xs)) d\<rbrace>" by simp
      finally show "?f \<langle>\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>, \<lbrace>d\<rbrace>\<rangle> (Suc n) = \<lbrace>foldr (f a) (drop (length xs - (Suc n)) xs) d\<rbrace>"
        by (metis (no_types, lifting) Cons_nth_drop_Suc Suc_diff_Suc Zero_not_Suc bot_nat_0.extremum_unique diff_Suc_less le length_greater_0_conv less_eq_Suc_le list.size(3))
    qed
  qed
  then show "foldr_enc_capture nf \<lbrace>a\<rbrace> \<lbrace>xs\<rbrace> \<lbrace>d\<rbrace> = \<lbrace>foldr (f a) xs d\<rbrace>"
    unfolding foldr_enc_capture_def by (simp add: length_enc_correct)
qed

lemma n2pr_foldr_enc_capture: "n2pr nf \<Longrightarrow> n2pr a \<Longrightarrow> n2pr xs \<Longrightarrow> n2pr d \<Longrightarrow> n2pr (\<lambda>x y. foldr_enc_capture nf (a x y) (xs x y) (d x y))"
proof -
  assume nf: "n2pr nf" and a: "n2pr a" and xs: "n2pr xs" and d: "n2pr d"
  let ?f = "n2comp_rec (\<lambda>x y. cpy (cpy x))
                           (\<lambda>x y. if (cpx x) = 0 then y else nf ((cpx x)-1) \<langle>y, cpy x\<rangle>)
                           (\<lambda>x y. \<langle>opt_nth_enc (cpx (cpy x)) ((length_enc (cpx (cpy x))) - (Suc y)), cpx x\<rangle>)"
  have n2pr_f: "n2pr ?f"
  proof (intro n2pr_comp_primrecI, auto simp add: nf)
    have "n2pr (\<lambda>x y. Suc y)"
      by auto
    then show "n2pr (\<lambda>x y. opt_nth_enc (cpx (cpy x)) (length_enc (cpx (cpy x)) - Suc y))"
      using n2pr_subI encode_nat_def n2pr_cpxI n2pr_cpyI n2pr_length_enc n2pr_opt_nth_enc n2pr_projL by presburger
  qed
  have "n2pr (\<lambda>x y. \<langle>a x y, xs x y, d x y\<rangle>)" using a xs d n2pr_cpairI by auto
  then show ?thesis unfolding foldr_enc_capture_def using n2pr_f n2pr_comp_subI n2pr_length_enc xs by auto
qed

lemma n2pr_foldr_capture: "n2pr nf \<Longrightarrow> \<forall>a b c. nf \<lbrace>a\<rbrace> \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle> = \<lbrace>f c a b\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>xs x y\<rbrace>) \<Longrightarrow>
                           n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>foldr (f (a x y)) (xs x y) (d x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b c. nf \<lbrace>a\<rbrace> \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle> = \<lbrace>f c a b\<rbrace>" and a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)"
    and xs: "n2pr (\<lambda>x y. \<lbrace>xs x y\<rbrace>)" and d: "n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>)"
  have correct: "\<And>x y. foldr_enc_capture nf \<lbrace>a x y\<rbrace> \<lbrace>xs x y\<rbrace> \<lbrace>d x y\<rbrace> = \<lbrace>foldr (f (a x y)) (xs x y) (d x y)\<rbrace>"
    using foldr_enc_capture_correct nf_correct by blast
  have "n2pr (\<lambda>x y. foldr_enc_capture nf \<lbrace>a x y\<rbrace> \<lbrace>xs x y\<rbrace> \<lbrace>d x y\<rbrace>)"
    using n2pr_foldr_enc_capture nf a xs d by simp
  then show ?thesis using correct by simp
qed

lemma n2pr_foldr_capture_strong: "n2pr nf \<Longrightarrow> (\<forall>a b c x y. a \<in> set (xs x y) \<longrightarrow> nf \<lbrace>a\<rbrace> \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle> = \<lbrace>f c a b\<rbrace>) \<Longrightarrow>
                           n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>xs x y\<rbrace>) \<Longrightarrow>
                           n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>foldr (f (a x y)) (xs x y) (d x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b c x y. a \<in> set (xs x y) \<longrightarrow> nf \<lbrace>a\<rbrace> \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle> = \<lbrace>f c a b\<rbrace>"
    and a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and xs: "n2pr (\<lambda>x y. \<lbrace>xs x y\<rbrace>)" and d: "n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>)"
  have correct: "\<And>x y. foldr_enc_capture nf \<lbrace>a x y\<rbrace> \<lbrace>xs x y\<rbrace> \<lbrace>d x y\<rbrace> = \<lbrace>foldr (f (a x y)) (xs x y) (d x y)\<rbrace>"
  proof -
    fix x y
    have "\<forall>a b c. a \<in> set (xs x y) \<longrightarrow> nf \<lbrace>a\<rbrace> \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle> = \<lbrace>f c a b\<rbrace>" using nf_correct by blast
    then show "foldr_enc_capture nf \<lbrace>a x y\<rbrace> \<lbrace>xs x y\<rbrace> \<lbrace>d x y\<rbrace> = \<lbrace>foldr (f (a x y)) (xs x y) (d x y)\<rbrace>"
      using foldr_enc_capture_correct by auto
  qed
  have "n2pr (\<lambda>x y. foldr_enc_capture nf \<lbrace>a x y\<rbrace> \<lbrace>xs x y\<rbrace> \<lbrace>d x y\<rbrace>)"
    using n2pr_foldr_enc_capture nf a xs d by simp
  then show ?thesis using correct by simp
qed

lemma n2pr_rev [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>rev (l x y)\<rbrace>)"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  let ?g = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(x - 1, y)\<rbrace>) opt_nth_enc"
  have correct: "\<And>xs. ?g \<lbrace>xs::'a list\<rbrace> (length xs) = \<lbrace>rev xs\<rbrace>"
  proof -
    fix xs
    have "\<And>l. l \<le> length (xs::'a list) \<Longrightarrow> ?g \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (rev xs)\<rbrace>"
    proof -
      fix l
      assume "l \<le> length xs"
      then show "?g \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (rev xs)\<rbrace>"
      proof (induction l, simp)
        fix l
        assume ih: "l \<le> length (xs::'a list) \<Longrightarrow> ?g \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (rev xs)\<rbrace>" and le: "Suc l \<le> length xs"
        then have "l \<le> length xs" by linarith
        then have rec: "?g \<lbrace>xs\<rbrace> l = \<lbrace>drop (length xs - l) (rev xs)\<rbrace>" using ih by simp

        let ?n = "\<lbrace>Some (xs ! l)\<rbrace>"
        have "\<lbrace>opt_nth xs l\<rbrace> = ?n" by (simp add: le less_eq_Suc_le opt_nth_def)
        then have "opt_nth_enc \<lbrace>xs\<rbrace> l = ?n" by (simp add: opt_nth_enc_correct)
        then have "?g \<lbrace>xs\<rbrace> (Suc l) = (if ?n = 0 then ?g \<lbrace>xs\<rbrace> l else Suc \<lbrace>(?n - 1, ?g \<lbrace>xs\<rbrace> l)\<rbrace>)" by simp
        also have "... = Suc \<lbrace>(\<lbrace>xs ! l\<rbrace>, ?g \<lbrace>xs\<rbrace> l)\<rbrace>" by (simp add: encode_option_def)
        also have "... = \<lbrace>xs ! l # drop (length xs - l) (rev xs)\<rbrace>" by (simp add: encode_prod_def rec)
        finally show "?g \<lbrace>xs\<rbrace> (Suc l) = \<lbrace>drop (length xs - Suc l) (rev xs)\<rbrace>"
          by (metis le less_eq_Suc_le rev.simps(2) rev_rev_ident rev_take take_Suc_conv_app_nth)
      qed
    qed
    then show "?g \<lbrace>xs\<rbrace> (length xs) = \<lbrace>rev xs\<rbrace>" by simp
  qed
  have "n2pr ?g"
  proof (intro n2pr_comp_primrecI)
    show "n2pr (\<lambda>x y. 0)" by simp
    show "n2pr (\<lambda>x y. if x = 0 then y else Suc \<lbrace>(x - 1, y)\<rbrace>)"
      by (simp add: n2pr_Pair n2pr_SucI n2pr_eq0 n2pr_if n2pr_subI)
    show "n2pr opt_nth_enc"
      by (metis (no_types, lifting) ext n2pr_opt_nth_enc n2pr_projL n2pr_projR)
  qed
  then have "n2pr (\<lambda>x y. ?g \<lbrace>l x y\<rbrace> (length (l x y)))"
    using l n2pr_comp_subI n2pr_length by blast
  then show ?thesis using correct by simp
qed

lemma n2pr_fold [intro!]: "n2pr nf \<Longrightarrow> \<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                          \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fold f (l x y) (d x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
                       and d: "n2pr (\<lambda>x y. \<lbrace>d x y\<rbrace>)"
  then have "n2pr (\<lambda>x y. \<lbrace>foldr f (rev (l x y)) (d x y)\<rbrace>)" by (simp add: n2pr_foldr n2pr_rev)
  then show ?thesis by (simp add: foldr_conv_fold)
qed

definition concat_enc :: "nat \<Rightarrow> nat" where
"concat_enc xs \<equiv> n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x = 0 then y else append_enc (x-1) y) (\<lambda>x y. opt_nth_enc x ((length_enc x) - (Suc y))) xs (length_enc xs)"

lemma concat_enc_correct: "concat_enc \<lbrace>xs\<rbrace> = \<lbrace>concat xs\<rbrace>"
proof -
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x = 0 then y else append_enc (x-1) y) (\<lambda>x y. opt_nth_enc x ((length_enc x) - (Suc y)))"
  have "\<And>l. l \<le> length xs \<Longrightarrow> ?f \<lbrace>xs\<rbrace> l = \<lbrace>concat (drop (length xs - l) xs)\<rbrace>"
  proof -
    fix l
    assume "l \<le> length xs"
    then show "?f \<lbrace>xs\<rbrace> l = \<lbrace>concat (drop (length xs - l) xs)\<rbrace>"
    proof (induction l, simp add: concat_enc_def)
      fix l
      assume ih: "(l \<le> length xs \<Longrightarrow> ?f \<lbrace>xs\<rbrace> l = \<lbrace>concat (drop (length xs - l) xs)\<rbrace>)" and le: "Suc l \<le> length xs"
      then have "l \<le> length xs" by linarith
      then have rec: "?f \<lbrace>xs\<rbrace> l = \<lbrace>concat (drop (length xs - l) xs)\<rbrace>" using ih by simp

      let ?n = "\<lbrace>Some (xs ! (length xs - (Suc l)))\<rbrace>"
      have nth: "\<lbrace>opt_nth xs (length xs - (Suc l))\<rbrace> = ?n"
        by (metis le bot_nat_0.extremum_unique diff_Suc_less gr0_conv_Suc length_greater_0_conv list.size(3) opt_nth_def)
      then have "opt_nth_enc \<lbrace>xs\<rbrace> ((length_enc \<lbrace>xs\<rbrace>) - (Suc l)) = ?n"
        by (simp add: length_enc_correct opt_nth_enc_correct)
      then have "?f \<lbrace>xs\<rbrace> (Suc l) = (if ?n = 0 then ?f \<lbrace>xs\<rbrace> l else append_enc (?n-1) (?f \<lbrace>xs\<rbrace> l))"
        by simp
      also have "... =  append_enc (?n-1) (?f \<lbrace>xs\<rbrace> l)"
        by (metis encode_eqE encode_list.simps(1) opt_hd_def opt_hd_enc_correct opt_hd_enc_def option.simps(3))
      also have "... = \<lbrace>(xs ! (length xs - (Suc l))) @ (concat (drop (length xs - l) xs))\<rbrace>"
        by (metis (no_types, lifting) append_enc_correct encode_option_unwrap rec)
      finally show "?f \<lbrace>xs\<rbrace> (Suc l) = \<lbrace>concat (drop (length xs - Suc l) xs)\<rbrace>"
        by (metis (no_types, lifting) Cons_nth_drop_Suc Suc_diff_Suc concat.simps(2) encode_eq le le_eq_less_or_eq nle_le not_less_eq_eq nth opt_nth_def option.simps(3))
    qed
  qed
  then show ?thesis by (simp add: concat_enc_def length_enc_correct)
qed

lemma n2pr_concat_enc: "n2pr xs \<Longrightarrow> n2pr (\<lambda>x y. concat_enc (xs x y))"
proof -
  assume xs: "n2pr xs"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x = 0 then y else append_enc (x-1) y) (\<lambda>x y. opt_nth_enc x ((length_enc x) - (Suc y)))"
  have "n2pr ?f"
  proof (intro n2pr_comp_primrecI, auto)
    show "n2pr (\<lambda>x. append_enc (x - Suc 0))"
      by (simp add: n2pr_append_enc n2pr_pred_x)
    have "n2pr (\<lambda>x y. length_enc x - Suc y)"
      by (simp add: n2pr_subI n2pr_dupx n2pr_length_enc)
    show "n2pr (\<lambda>x y. opt_nth_enc x (length_enc x - Suc y))"
      by (metis (no_types, lifting) ext \<open>n2pr (\<lambda>x y. length_enc x - Suc y)\<close> n2pr_opt_nth_enc n2pr_projL)
  qed
  then show ?thesis unfolding concat_enc_def
    by (simp add: n2pr_comp_subI[of ?f] xs n2pr_length_enc)
qed

lemma n2pr_concat [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>concat (l x y)\<rbrace>)"
proof -
  assume l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have correct: "\<And>x y. concat_enc \<lbrace>l x y\<rbrace> = \<lbrace>concat (l x y)\<rbrace>" by (simp add: concat_enc_correct)
  have "n2pr (\<lambda>x y. concat_enc \<lbrace>l x y\<rbrace>)" using l n2pr_concat_enc by auto
  then show ?thesis by (simp add: correct)
qed

definition n_lists_enc :: n2f where
"n_lists_enc \<equiv> n2comp_rec (\<lambda>x y. 1)
    (\<lambda>x y. concat_enc (map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) x y))
    (\<lambda>x y. x)"

lemma n_lists_enc_correct: "n_lists_enc \<lbrace>l\<rbrace> n = \<lbrace>List.n_lists n l\<rbrace>"
proof (induction n)
  case 0
  have "\<lbrace>[[]]\<rbrace> = 1"
    by (metis Cons_enc_correct Cons_enc_def One_nat_def bot_nat_0.not_eq_extremum cpair_surj cpair_xle cpair_yle encode_list.simps(1) encode_nat_def encode_option_unwrap encode_prod_def linorder_not_less prod.sel(1,2))
  then show ?case
    by (simp add: n_lists_enc_def)
next
  case (Suc n)
  let ?rec = "n_lists_enc \<lbrace>l\<rbrace> n"
  let ?m = "(map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) \<lbrace>l\<rbrace> ?rec)"
  have "\<And>y ys. Suc \<lbrace>(\<lbrace>y\<rbrace>, \<lbrace>ys\<rbrace>)\<rbrace> = \<lbrace>y#ys\<rbrace>" by simp
  then have "\<forall>x a. Suc \<lbrace>(\<lbrace>x\<rbrace>, \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>x # a\<rbrace>"
    by (simp add: encode_prod_def)
  then have "\<And>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) \<lbrace>ys\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>map (\<lambda>y. y#ys) x\<rbrace>"
    using map_enc_capture_correct[of "\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>" "\<lambda>ys y. y#ys"] by simp
  then have "\<forall>x a. (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) \<lbrace>x\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>(\<lambda>x ys. map (\<lambda>y. y#ys) x) x a\<rbrace>" by blast
  then have "map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) \<lbrace>l\<rbrace> \<lbrace>List.n_lists n l\<rbrace> = \<lbrace>map (\<lambda>ys. map (\<lambda>y. y#ys) l) (List.n_lists n l)\<rbrace>"
    using map_enc_capture_correct[of "\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x" "\<lambda>x ys. map (\<lambda>y. y#ys) x" "l" "List.n_lists n l"] by blast
  then have "map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) \<lbrace>l\<rbrace> \<lbrace>List.n_lists n l\<rbrace> = \<lbrace>map (\<lambda>ys. map (\<lambda>y. y#ys) l) (List.n_lists n l)\<rbrace>"
    by (simp add: length_enc_correct)
  then have "map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) \<lbrace>l\<rbrace> ?rec = \<lbrace>map (\<lambda>ys. map (\<lambda>y. y#ys) l) (List.n_lists n l)\<rbrace>"
    using Suc by fastforce
  then have mc: "?m = \<lbrace>map (\<lambda>ys. map (\<lambda>y. y#ys) l) (List.n_lists n l)\<rbrace>"
    by (simp add: encode_prod_def)

  have "n_lists_enc \<lbrace>l\<rbrace> (Suc n) = concat_enc ?m"
    by (simp add: encode_prod_def n_lists_enc_def)
  also have "... = \<lbrace>concat (map (\<lambda>ys. map (\<lambda>y. y#ys) l) (List.n_lists n l))\<rbrace>"
    by (simp add: concat_enc_correct mc)
  finally show ?case by simp
qed

lemma n2pr_n_lists_enc: "n2pr n_lists_enc"
  unfolding n_lists_enc_def
proof (intro n2pr_comp_primrecI, auto)
  have "n2pr (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>)" by (simp add: n2pr_Pair n2pr_SucI)
  then have "n2pr (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x)"
    using n2pr_comp_subI n2pr_Pair n2pr_length_enc n2pr_dupx n2pr_map_enc_capture by auto
  then have "n2pr (\<lambda>x y. map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) x y)"
    using n2pr_comp_subI[of "map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x)"] n2pr_Pair n2pr_length_enc n2pr_dupx n2pr_map_enc_capture by auto
  then show "n2pr (\<lambda>x y. concat_enc (map_enc_capture (\<lambda>x ys. map_enc_capture (\<lambda>ys y. Suc \<lbrace>(y, ys)\<rbrace>) ys x) x y))"
    using n2pr_concat_enc by auto
qed

lemma n2pr_n_lists [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>List.n_lists (n x y) (l x y)\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have correct: "\<And>x y. n_lists_enc \<lbrace>l x y\<rbrace> (n x y) = \<lbrace>List.n_lists (n x y) (l x y)\<rbrace>"
    by (simp add: n_lists_enc_correct)
  have "n2pr (\<lambda>x y. n_lists_enc \<lbrace>l x y\<rbrace> (n x y))"
    using l n n2pr_comp_subI n2pr_n_lists_enc by blast
  then show ?thesis using correct by simp
qed

lemma n2pr_upt: "n2pr i \<Longrightarrow> n2pr j \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>[i x y..<j x y]\<rbrace>)"
proof -
  assume i: "n2pr i" and j: "n2pr j"
  let ?f = "n2comp_rec (\<lambda>x y. 0) (\<lambda>x y. if x > 0 then append_enc y (Suc \<lbrace>(x-1, 0::nat)\<rbrace>) else 0) (\<lambda>i j. if i \<le> j then Suc j else 0)"
  have correct: "\<And>i j. ?f i j = \<lbrace>[i..<j]\<rbrace>"
  proof -
    fix i j
    show "?f i j = \<lbrace>[i..<j]\<rbrace>"
    proof (induction j, simp)
      fix j
      assume ih: "?f i j = \<lbrace>[i..<j]\<rbrace>"
      show "?f i (Suc j) = \<lbrace>[i..<Suc j]\<rbrace>"
      proof (cases "i \<le> j")
        case True
        then have "?f i (Suc j) = (if Suc j > 0 then append_enc (?f i j) (Suc \<lbrace>(j, 0::nat)\<rbrace>) else 0)" by simp
        also have "... = append_enc (?f i j) \<lbrace>[j]\<rbrace>" by simp
        also have "... = \<lbrace>[i..<j] @ [j]\<rbrace>"
          by (metis (lifting) append_enc_correct ih)
        finally show ?thesis using True upt_Suc_append by presburger
      next
        case False
        then show ?thesis by (simp add: encode_option_def)
      qed
    qed
  qed
  have "n2pr ?f"
  proof (intro n2pr_comp_primrecI, simp)
    have pr: "n2pr (\<lambda>x y. Suc \<lbrace>(x - 1, 0)\<rbrace>)" by (simp add: n2pr_Pair n2pr_SucI n2pr_subI)
    then have "n2pr (\<lambda>x y. append_enc y (Suc \<lbrace>(x - 1, 0)\<rbrace>))"
      using n2pr_append_enc[of "\<lambda>x y. y"] n2pr_projR by auto
    then show "n2pr (\<lambda>x y. if 0 < x then append_enc y (Suc \<lbrace>(x - 1, 0)\<rbrace>) else 0)" by auto
    show "n2pr (\<lambda>i j. if i \<le> j then Suc j else 0)" using n2pr_le n2pr_Suc n2pr_0 n2pr_if by simp
  qed
  then show ?thesis
    by (metis (no_types, lifting) correct i j n2comp_sub.simps n2pr_comp_sub)
qed

definition product_enc :: n2f where
"product_enc xs ys \<equiv> n2comp_rec (\<lambda>x y. 0)
                                    (\<lambda>x y. if cpx x = 0 then y else append_enc (map_enc_capture (\<lambda>x y. \<lbrace>(x,y)\<rbrace>) (cpx x - 1) (cpy x)) y)
                                    (\<lambda>x y. \<lbrace>(opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y)), cpy x)\<rbrace>) \<lbrace>(xs, ys)\<rbrace> (length_enc xs)"

lemma product_enc_correct: "product_enc \<lbrace>xs\<rbrace> \<lbrace>ys\<rbrace> = \<lbrace>List.product xs ys\<rbrace>"
proof -
  let ?f = "n2comp_rec (\<lambda>x y. 0)
                           (\<lambda>x y. if cpx x = 0 then y else append_enc (map_enc_capture (\<lambda>x y. \<lbrace>(x,y)\<rbrace>) (cpx x - 1) (cpy x)) y)
                           (\<lambda>x y. \<lbrace>(opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y)), cpy x)\<rbrace>)"
  have le: "\<And>y. y \<le> length xs \<Longrightarrow> ?f \<lbrace>(xs, ys)\<rbrace> y = \<lbrace>List.product (drop (length xs - y) xs) ys\<rbrace>"
  proof -
    fix y
    let ?inp = "\<lbrace>(xs, ys)\<rbrace>"
    have inpy: "cpy ?inp = \<lbrace>ys\<rbrace>" using encode_prod_def by (metis cpair_cpy snd_eqD)
    show "y \<le> length xs \<Longrightarrow> ?f ?inp y = \<lbrace>List.product (drop (length xs - y) xs) ys\<rbrace>"
    proof (induction y, simp add: product_enc_def)
      fix y
      let ?rec = "?f ?inp y"
      assume "y \<le> length xs \<Longrightarrow> ?rec = \<lbrace>List.product (drop (length xs - y) xs) ys\<rbrace>" and "Suc y \<le> length xs"
      then have ih: "?rec = \<lbrace>List.product (drop (length xs - y) xs) ys\<rbrace>" by linarith

      let ?h' = "\<lbrace>(opt_nth_enc (cpx ?inp) ((length_enc (cpx ?inp)) - (Suc y)), cpy ?inp)\<rbrace>"
      have "opt_nth_enc (cpx ?inp) ((length_enc (cpx ?inp)) - (Suc y)) = \<lbrace>Some (xs ! (length xs - Suc y))\<rbrace>"
        by (metis \<open>Suc y \<le> length xs\<close> bot_nat_0.extremum_unique cpair_cpx_simp diff_Suc_less encode_prod_def length_enc_correct length_greater_0_conv list.size(3) nat_le_linear not_less_eq_eq opt_nth_def opt_nth_enc_correct prod.sel(1))
      then have heq: "?h' = \<lbrace>(Some (xs ! (length xs - Suc y)), cpy ?inp)\<rbrace>"
        by (metis encode_nat_def encode_prod_def split_pairs)
      then have "cpx ?h' > 0"
        by (metis bot_nat_0.not_eq_extremum cpair_cpx_simp encode_eqE encode_list.simps(1) encode_prod_def opt_hd_def opt_hd_enc_correct opt_hd_enc_def option.simps(3) prod.sel(1))
      then have "?f ?inp (Suc y) = (append_enc (map_enc_capture (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) (\<lbrace>Some (xs ! (length xs - Suc y))\<rbrace>-1) (cpy ?inp)) ?rec)"
        by (smt (verit, ccfv_SIG) \<open>opt_nth_enc (cpx \<lbrace>(xs, ys)\<rbrace>) (length_enc (cpx \<lbrace>(xs, ys)\<rbrace>) - Suc y) = \<lbrace>Some (xs ! (length xs - Suc y))\<rbrace>\<close> bot_nat_0.not_eq_extremum cpair_cpx_simp cpair_cpy_simp encode_nat_def encode_prod_def n2comp_rec.simps(2) split_pairs)
      then have eq1: "?f ?inp (Suc y) = (append_enc (map_enc_capture (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) \<lbrace>xs ! (length xs - Suc y)\<rbrace> \<lbrace>ys\<rbrace>) ?rec)"
        using inpy by (metis (lifting) encode_option_unwrap)

      have "cpx ?h' - 1 = \<lbrace>(xs ! (length xs - Suc y))\<rbrace>"
        by (metis heq cpair_cpx_simp encode_nat_def encode_option_unwrap encode_prod_def prod.sel(1))
      have "\<forall>x a. \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>x\<rbrace>)\<rbrace> = \<lbrace>(a, x)\<rbrace>"
        by (simp add: encode_prod_def)
      then have "map_enc_capture (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) \<lbrace>xs ! (length xs - Suc y)\<rbrace> \<lbrace>ys\<rbrace> = \<lbrace>map (Pair (xs ! (length xs - Suc y))) ys\<rbrace>"
        using map_enc_capture_correct[of "(\<lambda>x y. \<lbrace>(x, y)\<rbrace>)" "Pair" "xs ! (length xs - Suc y)" "ys"] by auto
      then have "(map_enc_capture (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) \<lbrace>xs ! (length xs - Suc y)\<rbrace> \<lbrace>ys\<rbrace>) = \<lbrace>map (Pair (xs ! (length xs - Suc y))) ys\<rbrace>"
        by (simp add: encode_prod_def)
      then have "(append_enc (map_enc_capture (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) \<lbrace>xs ! (length xs - Suc y)\<rbrace> \<lbrace>ys\<rbrace>) ?rec) = \<lbrace>map (Pair (xs ! (length xs - Suc y))) ys @ List.product (drop (length xs - y) xs) ys\<rbrace>"
        by (simp add: append_enc_correct ih)
      then show "?f ?inp (Suc y) = \<lbrace>List.product (drop (length xs - Suc y) xs) ys\<rbrace>"
        by (metis (lifting) Cons_nth_drop_Suc Suc_diff_Suc \<open>Suc y \<le> length xs\<close> diff_Suc_less diff_diff_cancel drop_Nil eq1 length_drop length_greater_0_conv less_eq_Suc_le product.simps(2))
    qed
  qed
  have pair_eq: "\<lbrace>(xs, ys)\<rbrace> = \<lbrace>(\<lbrace>xs\<rbrace>, \<lbrace>ys\<rbrace>)\<rbrace>" using encode_prod_enc by blast
  have "?f \<lbrace>(xs, ys)\<rbrace> (length_enc \<lbrace>xs\<rbrace>) = \<lbrace>List.product (drop (length xs - length xs) xs) ys\<rbrace>"
    by (simp add: le length_enc_correct)
  then show ?thesis unfolding product_enc_def using pair_eq by auto
qed

lemma n2pr_product_enc: "n2pr l1 \<Longrightarrow> n2pr l2 \<Longrightarrow> n2pr (\<lambda>x y. product_enc (l1 x y) (l2 x y))"
proof -
  assume l1: "n2pr l1" and l2: "n2pr l2"
  let ?f = "n2comp_rec (\<lambda>x y. 0)
                           (\<lambda>x y. if cpx x = 0 then y else append_enc (map_enc_capture (\<lambda>x y. \<lbrace>(x,y)\<rbrace>) (cpx x - 1) (cpy x)) y)
                           (\<lambda>x y. \<lbrace>(opt_nth_enc (cpx x) ((length_enc (cpx x)) - (Suc y)), cpy x)\<rbrace>)"
  have f: "n2pr ?f"
  proof (intro n2pr_comp_primrecI, auto)
    have n2a: "n2pr (\<lambda>x y. \<lbrace>cpx x - Suc 0\<rbrace>)" by (simp add: n2pr_cpxI n2pr_subI)
    have "n2pr (\<lambda>x y. \<lbrace>(x,y)\<rbrace>)" by (simp add: encode_prod_def n2pr_cpair)
    then have "n2pr (\<lambda>x y. map_enc_capture (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) \<lbrace>cpx x - Suc 0\<rbrace> \<lbrace>cpy x\<rbrace>)"
      using n2pr_map_enc_capture n2a n2pr_cpyI by auto
    then show "n2pr (\<lambda>x y. append_enc (map_enc_capture (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) (cpx x - Suc 0) (cpy x)) y)"
      using n2pr_append_enc by auto
    have "n2pr (\<lambda>x y. length_enc (cpx x))"
      using n2pr_comp_subI n2pr_cpxI n2pr_length_enc by fastforce
    then have "n2pr (\<lambda>x y. length_enc (cpx x) - Suc y)" by fastforce
    then show "n2pr (\<lambda>x y. opt_nth_enc (cpx x) (length_enc (cpx x) - Suc y))"
      using n2pr_opt_nth_enc[of "\<lambda>x y. (length_enc (cpx x) - Suc y)" "\<lambda>x y. cpx x"] n2pr_cpxI[of "\<lambda>x y. x"] n2pr_projL by auto
  qed
  have "n2pr (\<lambda>x y. \<lbrace>(\<lbrace>l1 x y\<rbrace>, \<lbrace>l2 x y\<rbrace>)\<rbrace>)" using n2pr_Pair l1 l2 by auto
  then show ?thesis unfolding product_enc_def
    using n2pr_comp_subI[of ?f] f n2pr_length_enc l1 by auto
qed

lemma n2pr_product: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>List.product (l1 x y) (l2 x y)\<rbrace>)"
proof -
  assume l1: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>)" and l2: "n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>)"
  have correct: "\<And>x y. product_enc \<lbrace>l1 x y\<rbrace> \<lbrace>l2 x y\<rbrace> = \<lbrace>List.product (l1 x y) (l2 x y)\<rbrace>"
    by (simp add: product_enc_correct)
  have "n2pr (\<lambda>x y. product_enc \<lbrace>l1 x y\<rbrace> \<lbrace>l2 x y\<rbrace>)"
    using n2pr_product_enc l1 l2 by auto
  then show ?thesis using correct by simp
qed

definition list_all_enc :: "n2f \<Rightarrow> nat \<Rightarrow> nat" where
  "list_all_enc f l \<equiv> \<lbrace>(foldr_enc (+) (map_enc (\<lambda>x y. 1 - f x y) l) 0) = 0\<rbrace>"

lemma list_all_map: "list_all f (map g l) = list_all (f \<circ> g) l"
  by (induction l, auto)

lemma list_all_enc_correct: "\<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace> \<Longrightarrow> list_all_enc nf \<lbrace>l\<rbrace> = \<lbrace>list_all f l\<rbrace>"
proof -
  assume nf_correct: "\<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace>"
  then have nf1: "\<forall>a. 1 - nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>\<not>f a\<rbrace>" by (metis One_nat_def diff_Suc_1 diff_zero encode_boolE)
  then have map_eq: "map_enc (\<lambda>x y. 1 - nf x y) \<lbrace>l\<rbrace> = \<lbrace>map (\<lambda>a. \<not>f a) l\<rbrace>" by (simp add: map_enc_correct)
  then have map_enc: "\<lbrace>map (\<lambda>a. \<not>f a) l\<rbrace> = \<lbrace>map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l\<rbrace>" by (metis (mono_tags, lifting) nf1 encode_nat_def map_enc_correct)
  have "\<forall>a b. \<lbrace>a\<rbrace> + \<lbrace>b\<rbrace> = \<lbrace>((+)::nat \<Rightarrow> nat \<Rightarrow> nat) a b\<rbrace>" by simp
  then have fold_eq: "\<lbrace>foldr (+) (map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l) 0\<rbrace> = foldr_enc (+) \<lbrace>map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l\<rbrace> 0"
    using foldr_enc_correct[of "(+)" "(+)" "map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l"] by auto
  have "(foldr (+) (map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l) 0 = 0) = list_all f l"
  proof
    assume "foldr (+) (map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l) 0 = 0"
    then have "list_all (\<lambda>x. x = 0) (map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l)"
      by (induction l, auto)
    then have "list_all (\<lambda>x. \<lbrace>\<not>f x\<rbrace> = 0) l" by (metis (no_types, lifting) Ball_set comp_apply list_all_map)
    then show "list_all f l" using encode_bool_ne0 list.pred_mono_strong by blast
  next
    assume "list_all f l"
    then have "list_all (\<lambda>x. \<lbrace>\<not>f x\<rbrace> = 0) l" using encode_bool_false list.pred_mono_strong by fastforce
    then have "list_all (\<lambda>x. x = 0) (map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l)" using list_all_map[of "\<lambda>x. x = 0" "\<lambda>x. \<lbrace>\<not>f x\<rbrace>"] by (simp add: comp_def)
    then show "foldr (+) (map (\<lambda>a. \<lbrace>\<not>f a\<rbrace>) l) 0 = 0"
      by (induction l, auto)
  qed
  then show ?thesis using fold_eq map_enc list_all_enc_def map_eq by auto
qed

lemma n2pr_list_all_enc: "n2pr nf \<Longrightarrow> n2pr l \<Longrightarrow> n2pr (\<lambda>x y. list_all_enc nf (l x y))"
proof -
  assume nf: "n2pr nf" and l: "n2pr l"
  then have "n2pr (\<lambda>x y. 1 - nf x y)" by (simp add: n2pr_subI)
  then have "n2pr (\<lambda>x y. map_enc (\<lambda>x y. 1 - nf x y) (l x y))"
    using n2pr_map_enc[of "\<lambda>x y. 1 - nf x y" l] l by auto
  then have "n2pr (\<lambda>x y. foldr_enc (+) (map_enc (\<lambda>x y. 1 - nf x y) (l x y)) 0)"
    using n2pr_foldr_enc l by auto
  then show ?thesis unfolding list_all_enc_def using n2pr_eqI by auto
qed

lemma n2pr_list_all [intro!]: "n2pr nf \<Longrightarrow> \<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>list_all f (l x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace>" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have correct: "\<And>x y. list_all_enc nf \<lbrace>l x y\<rbrace> = \<lbrace>list_all f (l x y)\<rbrace>" using list_all_enc_correct nf_correct by blast
  have "n2pr (\<lambda>x y. list_all_enc nf \<lbrace>l x y\<rbrace>)" using l n2pr_list_all_enc nf by auto
  then show ?thesis using correct by simp
qed

lemma n2pr_list_ex [intro!]: "n2pr nf \<Longrightarrow> \<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>list_ex f (l x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a. nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>f a\<rbrace>" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  let ?f = "\<lambda>l. foldr (\<lambda>x acc. acc \<or> f x) l False"
  have correct: "\<And>l. ?f l = list_ex f l"
  proof -
    fix l
    show "?f l = list_ex f l"
    proof (induction l, simp)
      fix a l
      assume ih: "?f l = list_ex f l"
      have "?f (a#l) = f a \<or> ?f l" by auto
      then show "?f (a#l) = list_ex f (a#l)" using ih by auto
    qed
  qed
  have "n2pr (\<lambda>x y. \<lbrace>?f (l x y)\<rbrace>)"
  proof (intro n2pr_foldr)
    show "n2pr (\<lambda>x acc. 1-((1-acc)*(1-nf x x)))" using nf by auto
    show "\<forall>a b. 1-((1-\<lbrace>b\<rbrace>)*(1-nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace>)) = \<lbrace>b \<or> f a\<rbrace>"
      by (metis diff_self_eq_0 encode_boolE lambda_one lambda_zero minus_nat.diff_0 nf_correct)
    show "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)" using l .
    show "n2pr (\<lambda>x y. \<lbrace>False\<rbrace>)" by simp
  qed
  then show ?thesis using correct by simp
qed

lemma n2pr_list_ex_capture [intro!]: "n2pr nf \<Longrightarrow> \<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>list_ex (f (a x y)) (l x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" and a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  let ?f = "\<lambda>a l. foldr (\<lambda>x acc. acc \<or> f a x) l False"
  have correct: "\<And>a ls. ?f a ls = list_ex (f a) ls"
  proof -
    fix a ls
    show "?f a ls = list_ex (f a) ls"
    proof (induction ls, simp)
      fix l ls
      assume ih: "?f a ls = list_ex (f a) ls"
      have "?f a (l#ls) = f a l \<or> ?f a ls" by auto
      then show "?f a (l#ls) = list_ex (f a) (l#ls)" using ih by auto
    qed
  qed
  have "n2pr (\<lambda>x y. \<lbrace>?f (a x y) (l x y)\<rbrace>)"
  proof (intro n2pr_foldr_capture)
    show "n2pr (\<lambda>x y. 1-((1-cpx y)*(1-nf (cpy y) x)))" using nf by auto
    show "\<forall>a b c. 1 - (1 - cpx \<langle>\<lbrace>b\<rbrace>,\<lbrace>c\<rbrace>\<rangle>) * (1 - nf (cpy \<langle>\<lbrace>b\<rbrace>,\<lbrace>c\<rbrace>\<rangle>) \<lbrace>a\<rbrace>) = \<lbrace>b \<or> f c a\<rbrace>"
      by (metis cpair_cpx_simp cpair_cpy_simp diff_self_eq_0 encode_boolE minus_nat.diff_0 mult_1 mult_zero_left nf_correct)
    show "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" using a .
    show "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)" using l .
    show "n2pr (\<lambda>x y. \<lbrace>False\<rbrace>)" by simp
  qed
  then show ?thesis using correct by simp
qed

lemma n2pr_list_ex_capture_strong [intro!]: "n2pr nf \<Longrightarrow> (\<forall>a b x y. b \<in> set (l x y) \<longrightarrow> nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>)
                 \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>list_ex (f (a x y)) (l x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b x y. b \<in> set (l x y) \<longrightarrow> nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" and a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  let ?f = "\<lambda>a l. foldr (\<lambda>x acc. acc \<or> f a x) l False"
  have correct: "\<And>a ls. ?f a ls = list_ex (f a) ls"
  proof -
    fix a ls
    show "?f a ls = list_ex (f a) ls"
    proof (induction ls, simp)
      fix l ls
      assume ih: "?f a ls = list_ex (f a) ls"
      have "?f a (l#ls) = f a l \<or> ?f a ls" by auto
      then show "?f a (l#ls) = list_ex (f a) (l#ls)" using ih by auto
    qed
  qed
  have "n2pr (\<lambda>x y. \<lbrace>?f (a x y) (l x y)\<rbrace>)"
  proof (intro n2pr_foldr_capture_strong)
    show "n2pr (\<lambda>x y. 1-((1-cpx y)*(1-nf (cpy y) x)))" using nf by auto
    show "\<forall>a b c x y. a \<in> set (l x y) \<longrightarrow> 1 - (1 - cpx \<langle>\<lbrace>b\<rbrace>,\<lbrace>c\<rbrace>\<rangle>) * (1 - nf (cpy \<langle>\<lbrace>b\<rbrace>,\<lbrace>c\<rbrace>\<rangle>) \<lbrace>a\<rbrace>) = \<lbrace>b \<or> f c a\<rbrace>"
      by (metis cpair_cpx_simp cpair_cpy_simp diff_self_eq_0 encode_boolE lambda_one lambda_zero minus_nat.diff_0 nf_correct)
    show "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" using a .
    show "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)" using l .
    show "n2pr (\<lambda>x y. \<lbrace>False\<rbrace>)" by simp
  qed
  then show ?thesis using correct by simp
qed

lemma n2pr_list_find_capture [intro!]: "n2pr nf \<Longrightarrow> \<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace> \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow>
                                        n2pr (\<lambda>x y. \<lbrace>List.find (f (a x y)) (l x y)\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" and a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  let ?f = "\<lambda>a l. foldr (\<lambda>x acc. if f a x then Some x else acc) l None"
  have correct: "\<And>a ls. ?f a ls = List.find (f a) ls"
  proof -
    fix a ls
    show "?f a ls = List.find (f a) ls"
    proof (induction ls, simp)
      fix l ls
      assume ih: "?f a ls = List.find (f a) ls"
      have "?f a (l#ls) = (if f a l then Some l else ?f a ls)" by auto
      then show "?f a (l#ls) = List.find (f a) (l#ls)" using ih by auto
    qed
  qed
  have "n2pr (\<lambda>x y. \<lbrace>?f (a x y) (l x y)\<rbrace>)"
  proof (intro n2pr_foldr_capture)
    show "n2pr (\<lambda>x y. if nf (cpy y) x = 1 then Suc x else cpx y)" using nf n2pr_if by auto
    have c: "\<forall>a b c. (nf (cpy \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle>) \<lbrace>a\<rbrace> = 1) = f c a" using nf_correct by auto
    have t: "\<forall>a b c. Suc \<lbrace>a\<rbrace> = \<lbrace>Some a\<rbrace>" by (simp add: encode_option_def)
    show "\<forall>a b c. (if nf (cpy \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle>) \<lbrace>a\<rbrace> = 1 then Suc \<lbrace>a\<rbrace> else cpx \<langle>\<lbrace>b\<rbrace>, \<lbrace>c\<rbrace>\<rangle>) = \<lbrace>if f c a then Some a else b\<rbrace>"
      using c t by (simp add: encode_option_def)
    show "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" using a .
    show "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)" using l .
    show "n2pr (\<lambda>x y. \<lbrace>None\<rbrace>)" by simp
  qed
  then show ?thesis using correct by simp
qed

section "Course-of-values recursion"

(* Course-of-values: returns list [f x y, f x (y-1), ..., f x 0] *)
definition n2comp_cov :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "n2comp_cov g h h' \<equiv> n2comp_rec (\<lambda>x y. Suc \<lbrace>(g x y, 0 :: nat)\<rbrace>) (\<lambda>x y. Suc \<lbrace>(h x y, y)\<rbrace>) h'"

lemma n2pr_n2comp_covI [intro]: "n2pr g \<Longrightarrow> n2pr h \<Longrightarrow> n2pr h' \<Longrightarrow> n2pr (n2comp_cov g h h')"
  unfolding n2comp_cov_def by (intro n2pr_comp_primrecI, auto)

lemma n2comp_cov_len: "length_enc (n2comp_cov g h h' x y) = Suc y"
proof (induction y)
  case 0
  have "n2comp_cov g h h' x 0 = \<lbrace>[g x 0]\<rbrace>" unfolding n2comp_cov_def by simp
  then show ?case by (metis length_Cons length_enc_correct list.size(3))
next
  case (Suc y)
  obtain l :: "nat list" where ldef: "\<lbrace>l\<rbrace> = n2comp_cov g h h' x y" using encode_decode_bij by blast
  then have "length l = Suc y" by (metis Suc length_enc_correct)
  have "n2comp_cov g h h' x (Suc y) = Suc \<lbrace>(h (h' x y) (n2comp_cov g h h' x y), n2comp_cov g h h' x y)\<rbrace>" unfolding n2comp_cov_def by simp
  then have "n2comp_cov g h h' x (Suc y) = \<lbrace>(h (h' x y) (n2comp_cov g h h' x y)) # l\<rbrace>" by (simp add: ldef)
  then show ?case by (metis \<open>length l = Suc y\<close> length_Cons length_enc_correct)
qed

lemma n2comp_cov_idx: "n \<le> y \<Longrightarrow> opt_nth_enc (n2comp_cov g h h' x y) n = Suc (cpx (n2comp_cov g h h' x (y-n) - 1))"
proof (induction n arbitrary: y)
  case 0
  obtain l :: "nat list" where ldef: "\<lbrace>l\<rbrace> = n2comp_cov g h h' x y" using encode_decode_bij by blast
  then have "opt_nth_enc (n2comp_cov g h h' x y) 0 = \<lbrace>opt_nth l 0\<rbrace>" by (metis opt_nth_enc_correct)
  also have "... = \<lbrace>Some (hd l)\<rbrace>"
    by (metis Zero_not_Suc hd_conv_nth ldef length_enc_correct length_greater_0_conv list.size(3) n2comp_cov_len opt_nth_def)
  finally show ?case
    by (metis bot_nat_0.not_eq_extremum diff_zero drop_enc_def encode_list.elims
    encode_nat_def ldef length_enc_correct less_Suc_eq_0_disj list.size(3)
    n2comp_cov_len n2comp_rec.simps(1) opt_hd_enc_def opt_nth_enc_def)
next
  case (Suc n)
  then obtain y' where ydef: "y = Suc y'" using Suc_le_D by presburger
  then have "n \<le> y'" using Suc.prems by simp
  then have ih: "opt_nth_enc (n2comp_cov g h h' x y') n = Suc (cpx (n2comp_cov g h h' x (y' - n) - 1))"
    using Suc.IH by simp
  obtain l :: "nat list" where ldef: "\<lbrace>l\<rbrace> = n2comp_cov g h h' x y'" using encode_decode_bij by blast
  have "y' - n = y - Suc n" by (simp add: ydef)
  then have prev: "opt_nth_enc (n2comp_cov g h h' x y') n = Suc (cpx (n2comp_cov g h h' x (y - Suc n) - 1))"
    using ih by simp
  have "n2comp_cov g h h' x y = Suc \<lbrace>(h (h' x y') (n2comp_cov g h h' x y'), n2comp_cov g h h' x y')\<rbrace>"
    unfolding n2comp_cov_def by (simp add: ydef)
  then have "n2comp_cov g h h' x y = \<lbrace>h (h' x y') \<lbrace>l\<rbrace> # l\<rbrace>" by (simp add: ldef)
  then have "opt_nth_enc (n2comp_cov g h h' x y) (Suc n) = \<lbrace>Some ((h (h' x y') \<lbrace>l\<rbrace> # l) ! Suc n)\<rbrace>"
    by (metis Suc.prems le_imp_less_Suc length_enc_correct n2comp_cov_len opt_nth_def opt_nth_enc_correct)
  also have "... = \<lbrace>Some (l ! n)\<rbrace>" by simp
  also have "... = \<lbrace>opt_nth_enc \<lbrace>l\<rbrace> n\<rbrace>"
    by (metis \<open>n \<le> y'\<close> encode_nat_def ldef le_imp_less_Suc length_enc_correct n2comp_cov_len opt_nth_def opt_nth_enc_correct)
  finally show ?case using prev ldef by simp
qed

lemma n2comp_cov_le: "y \<le> y' \<Longrightarrow> opt_nth_enc (n2comp_cov g h h' x y) n = opt_nth_enc (n2comp_cov g h h' x y') (y' - y + n)"
proof (induction n arbitrary: y y')
  case 0
  then show ?case by (simp add: n2comp_cov_idx)
next
  case (Suc n)
  let ?f = "n2comp_cov g h h' x"
  show ?case
  proof (cases "Suc n \<le> y")
    case True
    then obtain Py where pydef: "y = Suc Py" using Suc_le_D by presburger
    obtain l :: "nat list" where ldef: "\<lbrace>l\<rbrace> = ?f Py" using encode_decode_bij by auto
    from pydef have "?f y = Suc \<lbrace>(h (h' x Py) (n2comp_cov g h h' x Py), n2comp_cov g h h' x Py)\<rbrace>" by (simp add: n2comp_cov_def)
    then have "?f y = \<lbrace>h (h' x Py) \<lbrace>l\<rbrace> # l\<rbrace>" by (simp add: ldef)
    then have "opt_nth_enc (?f y) (Suc n) = opt_nth_enc (?f Py) n"
      by (metis Suc.IH Suc_eq_plus1 add.commute diff_add_inverse2 le_add2 pydef)
    also have "... = opt_nth_enc (?f y') (y' - Py + n)" using Suc.IH Suc.prems pydef by auto
    finally show ?thesis by (metis Suc.prems Suc_diff_Suc add_Suc_shift less_eq_Suc_le pydef)
  next
    case False
    obtain l :: "nat list" where ldef: "\<lbrace>l\<rbrace> = ?f y" using encode_decode_bij by blast
    obtain l' :: "nat list" where ldef': "\<lbrace>l'\<rbrace> = ?f y'" using encode_decode_bij by blast
    from False have none: "opt_nth_enc (?f y) (Suc n) = 0"
      by (metis drop_enc_ge_len encode_nat_def ldef length_enc_correct n2comp_cov_len not_less_eq_eq opt_hd_enc_def opt_nth_enc_def)
    have "y' - y + Suc n > y'" using False by linarith
    then have "opt_nth_enc (?f y') (y' - y + Suc n) = 0"
      by (metis False Suc_leI none drop_enc_ge_len encode_nat_def ldef ldef' length_enc_correct n2comp_cov_len not_less_eq_eq opt_nth_enc_def)
    then show ?thesis using none by presburger
  qed
qed

end
