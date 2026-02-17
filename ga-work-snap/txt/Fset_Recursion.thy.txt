theory Fset_Recursion
  imports List_Recursion
begin

section "Lists as representations of finite sets"

(* inset *)
definition inset_enc :: n2f where
  "inset_enc \<equiv> n2comp_rec
    (\<lambda>x y. 0)
    (\<lambda>x y. if x = 1 then 1 else y)
    (\<lambda>x y. \<lbrace>cpx x = opt_nth_enc (cpy x) y\<rbrace>)"

lemma inset_enc_correct: "inset_enc \<lbrace>(\<lbrace>Some a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace> (length l) = \<lbrace>a \<in> set l\<rbrace>"
proof -
  have a_index: "a \<in> set l \<longleftrightarrow> (\<exists>i. \<lbrace>Some a\<rbrace> = opt_nth_enc \<lbrace>l\<rbrace> i)"
  proof
    assume a: "a \<in> set l"
    then have "\<exists>i. a = l!i" by (metis in_set_conv_nth)
    then have "\<exists>i. Some a = opt_nth l i" by (metis a in_set_conv_nth opt_nth_def)
    then show "\<exists>i. \<lbrace>Some a\<rbrace> = opt_nth_enc \<lbrace>l\<rbrace> i" by (metis opt_nth_enc_correct)
  next
    assume "\<exists>i. \<lbrace>Some a\<rbrace> = opt_nth_enc \<lbrace>l\<rbrace> i"
    then have "\<exists>i. Some a = opt_nth l i" by (metis decode_encode opt_nth_enc_correct)
    then show "a \<in> set l" by (metis in_set_conv_nth opt_nth_def option.simps(1,3))
  qed
  have mono_eq: "\<forall> c i j. (inset_enc c i = 1 \<longrightarrow> i \<le> j \<longrightarrow> inset_enc c j = 1)"
  proof (intro allI impI)
    fix c i j
    assume "inset_enc c i = 1" and "i \<le> j"
    then show "inset_enc c j = 1"
    proof (induction j arbitrary: i c)
      case 0
      then show ?case by blast
    next
      case (Suc j)
      then show ?case by (smt (verit, best) inset_enc_def le_Suc_eq n2comp_rec.simps(2))
    qed
  qed
  show ?thesis
  proof (cases "a \<in> set l")
    case True
    define c where "c \<equiv> \<lbrace>(\<lbrace>Some a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace>"
    obtain i where a_eq: "\<lbrace>Some a\<rbrace> = opt_nth_enc \<lbrace>l\<rbrace> i" using a_index True by blast
    then have eq: "cpx c = opt_nth_enc (cpy c) i" by (simp add: c_def encode_prod_def)
    then have "inset_enc c (Suc i) = 1" by (simp add: encode_bool_true inset_enc_def)
    then show ?thesis unfolding c_def using True a_eq mono_eq
      by (metis (mono_tags, lifting) encode_bool_true encode_eq linorder_not_less not_less_eq_eq
          opt_nth_def opt_nth_enc_correct option.simps(3))
  next
    case False
    define c where "c \<equiv> \<lbrace>(\<lbrace>Some a\<rbrace>, \<lbrace>l\<rbrace>)\<rbrace>"
    have "\<forall>i. \<lbrace>Some a\<rbrace> \<noteq> opt_nth_enc \<lbrace>l\<rbrace> i" using a_index False by blast
    then have i_eq: "\<forall>i. \<lbrace>\<lbrace>Some a\<rbrace> = opt_nth_enc \<lbrace>l\<rbrace> i\<rbrace> = 0" by auto
    have "\<forall>i. inset_enc c i = 0"
    proof
      fix i
      show "inset_enc c i = 0"
      proof (induction i)
        case 0
        then show ?case by (simp add: inset_enc_def)
      next
        case (Suc i)
        assume ih: "inset_enc c i = 0"
        have neq: "\<lbrace>cpx c = opt_nth_enc (cpy c) i\<rbrace> \<noteq> 1"
          unfolding c_def
          by (simp add: i_eq  encode_prod_def)
        then have "inset_enc c (Suc i) = (if \<lbrace>cpx c = opt_nth_enc (cpy c) i\<rbrace> = 1 then 1 else inset_enc c i)"
          using inset_enc_def n2comp_rec.simps(2) by presburger
        then have "inset_enc c (Suc i) = 0" using ih neq by (simp add: c_def)
        then show ?case by auto
      qed
    qed
    then show ?thesis using False c_def by auto
  qed
qed

lemma n2pr_inset_enc: "n2pr inset_enc"
proof -
  have "n2pr (\<lambda>x y. 0)" by auto
  moreover have "n2pr (\<lambda>x y. if x = 1 then 1 else y)" by auto
  moreover have "n2pr (\<lambda>x y. \<lbrace>cpx x = opt_nth_enc (cpy x) y\<rbrace>)"
  proof -
    have eq: "(\<lambda>x y. \<lbrace>cpx x = opt_nth_enc (cpy x) y\<rbrace>) = n2comp_sub (\<lambda>x y. \<lbrace>x = y\<rbrace>) (\<lambda>x y. cpx x) (\<lambda>x y. opt_nth_enc (cpy x) y)"
      by fastforce
    have n2pr_eq: "n2pr (n2comp_sub (\<lambda>x y. \<lbrace>x = y\<rbrace>) (\<lambda>x y. cpx x) (\<lambda>x y. opt_nth_enc (cpy x) y))"
    proof -
      have "n2pr (\<lambda>x y. \<lbrace>x = y\<rbrace>)" by auto
      moreover have "n2pr (\<lambda>x y. cpx x)" by auto
      moreover have "n2pr (\<lambda>x y. opt_nth_enc (cpy x) y)"
      proof -
        have "(\<lambda>x y. opt_nth_enc (cpy x) y) = n2comp_sub opt_nth_enc (\<lambda>x y. cpy x) (\<lambda>x y. y)"
          by fastforce
        moreover have "n2pr (n2comp_sub opt_nth_enc (\<lambda>x y. cpy x) (\<lambda>x y. y))"
        proof -
          have "n2pr opt_nth_enc" using n2pr_opt_nth_enc
            by (metis (no_types, lifting) ext encode_nat_def n2pr_projL n2pr_projR)
          moreover have "n2pr (\<lambda>x y. cpy x)" by auto
          moreover have "n2pr (\<lambda>x y. y)" by auto
          ultimately show ?thesis using n2prSub by auto
        qed
        ultimately show ?thesis by auto
        qed
      ultimately show ?thesis using n2prSub by auto
    qed
    from eq and n2pr_eq show ?thesis by auto
  qed
  ultimately show ?thesis using inset_enc_def n2prRec by blast
qed

lemma n2pr_inset [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                            \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(a x y) \<in> set (l x y)\<rbrace>)"
proof -
  assume n2pr_a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)"
    and n2pr_l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have "(\<lambda>x y. \<lbrace>(a x y) \<in> set (l x y)\<rbrace>) = (\<lambda>x y. inset_enc \<lbrace>(\<lbrace>Some (a x y)\<rbrace>, \<lbrace>l x y\<rbrace>)\<rbrace> (length (l x y)))"
    using inset_enc_correct
    by (metis (no_types, lifting))
  also have "... = (\<lambda>x y. inset_enc \<lbrace>(\<lbrace>Some (a x y)\<rbrace>, \<lbrace>l x y\<rbrace>)\<rbrace> (length_enc \<lbrace>l x y\<rbrace>))"
    by (simp add: length_enc_correct)
  finally have eq: "(\<lambda>x y. \<lbrace>(a x y) \<in> set (l x y)\<rbrace>) = n2comp_sub (\<lambda>x y. inset_enc \<lbrace>(x, y)\<rbrace> (length_enc y)) (\<lambda>x y. \<lbrace>Some (a x y)\<rbrace>) (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
    by fastforce
  have n2pr_eq: "n2pr (n2comp_sub (\<lambda>x y. inset_enc \<lbrace>(x, y)\<rbrace> (length_enc y)) (\<lambda>x y. \<lbrace>Some (a x y)\<rbrace>) (\<lambda>x y. \<lbrace>l x y\<rbrace>))"
  proof -
    have eq_1: "(\<lambda>x y. inset_enc \<lbrace>(x, y)\<rbrace> (length_enc y)) = n2comp_sub inset_enc (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) (\<lambda>x y. length_enc y)"
      by fastforce
    have n2pr_eq_1: "n2pr (n2comp_sub inset_enc (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) (\<lambda>x y. length_enc y))"
    proof -
      have "n2pr inset_enc" by (simp add: n2pr_inset_enc)
      moreover have "n2pr (\<lambda>x y. \<lbrace>(x, y)\<rbrace>)" by (simp add: n2pr_Pair)
      moreover have "n2pr (\<lambda>x y. length_enc y)" using n2pr_length_enc by auto
      ultimately show ?thesis using n2prSub by auto
    qed
    have n2pr_1: "n2pr (\<lambda>x y. inset_enc \<lbrace>(x, y)\<rbrace> (length_enc y))" using eq_1 n2pr_eq_1 by argo
    have n2pr_2: "n2pr (\<lambda>x y. \<lbrace>Some (a x y)\<rbrace>)"
    proof -
      have "\<lbrace>Some (x::nat)\<rbrace> = Suc \<lbrace>x\<rbrace>" by (simp add: encode_option_def)
      then have "(\<lambda>x y. \<lbrace>Some (a x y)\<rbrace>) = (\<lambda>x y. Suc \<lbrace>a x y\<rbrace>)" by (simp add: encode_option_def)
      then show ?thesis using n2pr_a by auto
    qed
    have n2pr_3: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)" using n2pr_l by auto
    from n2pr_1 n2pr_2 n2pr_3 show ?thesis using n2prSub by auto
  qed
  from eq and n2pr_eq show ?thesis by auto
qed

(* subseteq *)
definition subseteq_enc :: n2f where
  "subseteq_enc \<equiv> n2comp_rec
    (\<lambda>x y. 1)
    (\<lambda>x y. if x = 0 then 0 else y)
    (\<lambda>x y. inset_enc \<lbrace>(opt_nth_enc (cpx x) y, cpy x)\<rbrace> (length_enc (cpy x)))"

lemma subseteq_enc_correct: "subseteq_enc \<lbrace>(\<lbrace>l1\<rbrace>, \<lbrace>l2\<rbrace>)\<rbrace> (length l1) = \<lbrace>set l1 \<subseteq> set l2\<rbrace>"
proof -
  have "set l1 \<subseteq> set l2 \<longleftrightarrow> (\<forall>i < length l1. l1!i \<in> set l2)"
    by (metis in_set_conv_nth subset_eq)
  then have equiv: "set l1 \<subseteq> set l2 \<longleftrightarrow>
    (\<forall>i < length l1. inset_enc \<lbrace>(opt_nth_enc \<lbrace>l1\<rbrace> i, \<lbrace>l2\<rbrace>)\<rbrace> (length_enc \<lbrace>l2\<rbrace>) = 1)"
    using length_enc_correct inset_enc_correct opt_nth_enc_correct
    by (metis encode_boolE opt_nth_def zero_neq_one)
  define c where "c \<equiv> \<lbrace>(\<lbrace>l1\<rbrace>, \<lbrace>l2\<rbrace>)\<rbrace>"
  show ?thesis
  proof (cases "set l1 \<subseteq> set l2")
    case True
    have "\<forall>i < length l1. subseteq_enc c i = 1"
    proof
      fix i
      show "i < length l1 \<longrightarrow> subseteq_enc c i = 1"
      proof (induction i)
        case 0
        then show ?case by (simp add: subseteq_enc_def)
      next
        case (Suc i)
        fix i
        assume ih: "i < length l1 \<longrightarrow> subseteq_enc c i = 1"
        show "Suc i < length l1 \<longrightarrow> subseteq_enc c (Suc i) = 1"
        proof
          assume ineq: "Suc i < length l1"
          then have "i < length l1" by auto
          then have "subseteq_enc c i = 1" using ih by auto
          moreover have "subseteq_enc c (Suc i) = (
            if inset_enc \<lbrace>(opt_nth_enc \<lbrace>l1\<rbrace> i, \<lbrace>l2\<rbrace>)\<rbrace> (length_enc \<lbrace>l2\<rbrace>) = 0 then 0
            else subseteq_enc c i
          )"
            by (simp add: c_def encode_prod_def subseteq_enc_def)
          moreover have "inset_enc \<lbrace>(opt_nth_enc \<lbrace>l1\<rbrace> i, \<lbrace>l2\<rbrace>)\<rbrace> (length_enc \<lbrace>l2\<rbrace>) = 1"
            using equiv True ineq by auto
          ultimately show "subseteq_enc c (Suc i) = 1" by auto
        qed
      qed
    qed
    then have "subseteq_enc c (length l1) = 1"
      by (smt (verit, best) Suc_pred True c_def cpair_cpx_simp cpair_cpy_simp encode_nat_def encode_prod_def equiv
          length_greater_0_conv lessI list.size(3) n2comp_rec.simps(1,2) prod.sel(1,2) subseteq_enc_def)
    then show ?thesis by (simp add: True c_def encode_bool_true)
  next
    case False
    obtain i where i_prop: "i < length l1 \<and> inset_enc \<lbrace>(opt_nth_enc \<lbrace>l1\<rbrace> i, \<lbrace>l2\<rbrace>)\<rbrace> (length_enc \<lbrace>l2\<rbrace>) = 0"
      using False equiv
      by (metis encode_boolE inset_enc_correct length_enc_correct opt_nth_def opt_nth_enc_correct)
    then have base: "subseteq_enc c (Suc i) = 0" by (simp add: c_def encode_prod_def subseteq_enc_def)
    have "\<forall>j. subseteq_enc c (i + 1 + j) = 0"
    proof
      fix j
      show "subseteq_enc c (i + 1 + j) = 0"
      proof (induction j)
        case 0
        then show ?case by (simp add: base)
      next
        case (Suc j)
        fix j
        assume ih: "subseteq_enc c (i + 1 + j) = 0"
        then have "subseteq_enc c (Suc (i + 1 + j)) = (
          if inset_enc \<lbrace>(opt_nth_enc \<lbrace>l1\<rbrace> i + 1 + j, \<lbrace>l2\<rbrace>)\<rbrace> (length_enc \<lbrace>l2\<rbrace>) = 0 then 0
          else subseteq_enc c (i + 1 + j)
        )"
          by (simp add: subseteq_enc_def)
        then have "subseteq_enc c (Suc (i + 1 + j)) = 0" using ih by auto
        then show "subseteq_enc c (i + 1 + (Suc j)) = 0" by auto
      qed
    qed
    then have "subseteq_enc c (length l1) = 0"
      by (metis Suc_eq_plus1 add_Suc i_prop less_imp_Suc_add)
    then show ?thesis unfolding c_def using False encode_bool_false by auto
  qed
qed

lemma n2pr_subseteq_enc: "n2pr subseteq_enc"
proof -
  have n2pr_1: "n2pr (\<lambda>x y. 1)" by simp
  have n2pr_2: "n2pr (\<lambda>x y. if x = 0 then 0 else y)" by auto
  define f :: n2f  where "f \<equiv> \<lambda>x y. \<lbrace>(opt_nth_enc (cpx x) y, cpy x)\<rbrace>"
  define g :: n2f where "g \<equiv> \<lambda>x y. length_enc (cpy x)"
  have n2pr_3: "n2pr (\<lambda>x y. inset_enc (f x y) (g x y))"
  proof -
    have "n2pr f"
    proof -
      have "f = n2comp_sub (\<lambda>x y. \<lbrace>(x, y)\<rbrace>) (\<lambda>x y. opt_nth_enc (cpx x) y) (\<lambda>x y. cpy x)"
        unfolding f_def by fastforce
      moreover have "n2pr (\<lambda>x y. \<lbrace>(x, y)\<rbrace>)" by auto
      moreover have "n2pr (\<lambda>x y. opt_nth_enc (cpx x) y)"
      proof -
        have "(\<lambda>x y. opt_nth_enc (cpx x) y) = n2comp_sub opt_nth_enc (\<lambda>x y. cpx x) (\<lambda>x y. y)"
          by fastforce
        moreover have "n2pr (\<lambda>x y. cpx x)" by auto
        moreover have "n2pr (\<lambda>x y. y)" by auto
        moreover have "n2pr (n2comp_sub opt_nth_enc (\<lambda>x y. cpx x) (\<lambda>x y. y))"
          using n2pr_opt_nth_enc
          by (metis (no_types, lifting) ext calculation(2) encode_nat_def n2comp_sub.simps n2pr_projR)
        ultimately show ?thesis by auto
      qed
      moreover have "n2pr (\<lambda>x y. cpy x)" by auto
      ultimately show ?thesis by (simp add: n2prSub)
    qed
    moreover have "n2pr g"
      unfolding g_def using n2pr_length_enc n2pr_comp_subI n2pr_cpyI by fastforce
    moreover have "n2pr (n2comp_sub inset_enc f g)"
      using n2prSub n2pr_inset_enc by (simp add: calculation(1,2))
    moreover have "(\<lambda>x y. inset_enc (f x y) (g x y)) = n2comp_sub inset_enc f g" by fastforce
    ultimately show ?thesis by auto
  qed
  have "n2pr (n2comp_rec (\<lambda>x y. 1) (\<lambda>x. If (x = 0) 0) (\<lambda>x y. inset_enc (f x y) (g x y)))"
    using n2pr_1 n2pr_2 n2pr_3 by (simp add: n2prRec)
  then show ?thesis using f_def g_def subseteq_enc_def by auto
qed

lemma n2pr_subseteq [intro!]: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>)
                               \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>set (l1 x y) \<subseteq> set (l2 x y)\<rbrace>)"
proof -
  assume n2pr_l1: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>)"
    and n2pr_l2: "n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>)"
  have "(\<lambda>x y. \<lbrace>set (l1 x y) \<subseteq> set (l2 x y)\<rbrace>)
        = (\<lambda>x y. subseteq_enc \<lbrace>(\<lbrace>l1 x y\<rbrace>, \<lbrace>l2 x y\<rbrace>)\<rbrace> (length_enc \<lbrace>l1 x y\<rbrace>))"
    using subseteq_enc_correct length_enc_correct by (metis (no_types, opaque_lifting))
  moreover have "n2pr (\<lambda>x y. subseteq_enc \<lbrace>(\<lbrace>l1 x y\<rbrace>, \<lbrace>l2 x y\<rbrace>)\<rbrace> (length_enc \<lbrace>l1 x y\<rbrace>))"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>(\<lbrace>l1 x y\<rbrace>, \<lbrace>l2 x y\<rbrace>)\<rbrace>)"
      using n2pr_l1 n2pr_l2 n2pr_Pair by auto
    moreover have "n2pr (\<lambda>x y. length_enc \<lbrace>l1 x y\<rbrace>)"
      using n2pr_length_enc n2pr_l1 n2pr_l2 by auto
    ultimately show ?thesis using n2pr_subseteq_enc n2pr_comp_subI by auto
  qed
  ultimately show ?thesis by auto
qed

(* seteq *)
lemma n2pr_seteq [intro!]: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>)
                               \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>set (l1 x y) = set (l2 x y)\<rbrace>)"
proof -
  assume n2pr_l1: "n2pr (\<lambda>x y. \<lbrace>l1 x y\<rbrace>)"
    and n2pr_l2: "n2pr (\<lambda>x y. \<lbrace>l2 x y\<rbrace>)"
  define subset12 where "subset12 = (\<lambda>x y. set (l1 x y) \<subseteq> set (l2 x y))"
  define subset21 where "subset21 = (\<lambda>x y. set (l2 x y) \<subseteq> set (l1 x y))"
  from n2pr_l1 and n2pr_l2 have n2pr_subset12: "n2pr (\<lambda>x y. \<lbrace>subset12 x y\<rbrace>)"
    unfolding subset12_def by auto
  from n2pr_l1 and n2pr_l2 have n2pr_subset21: "n2pr (\<lambda>x y. \<lbrace>subset21 x y\<rbrace>)"
    unfolding subset21_def by auto
  from n2pr_subset12 and n2pr_subset21 have "n2pr (\<lambda>x y. \<lbrace>(subset12 x y) \<and> (subset21 x y)\<rbrace>)" by auto
  moreover have "(\<lambda>x y. \<lbrace>set (l1 x y) = set (l2 x y)\<rbrace>) = (\<lambda>x y. \<lbrace>(subset12 x y) \<and> (subset21 x y)\<rbrace>)"
    unfolding subset12_def subset21_def by (simp add: set_eq_subset)
  ultimately show ?thesis by auto
qed

(* first_less_enc function and its properties used for insort function*)
(* first_less \<lbrace>(a, l)\<rbrace> (length l) = number of elements in the sorted list l strictly less than a *)
definition first_less_enc :: n2f where
  "first_less_enc \<equiv> n2comp_rec
    (\<lambda>x y. 0)
    (\<lambda>x y. if (cpx x) = 1 then (cpy x) else y)
    (\<lambda>x y. \<lbrace>(opt_nth_enc (cpy x) y < cpx x, Suc y)\<rbrace>)"

lemma first_less_enc_zero_def: "first_less_enc c 0 = 0"
  using first_less_enc_def n2comp_rec.simps(1) by presburger

lemma compare_codes: "\<lbrace>Some x\<rbrace> < \<lbrace>Some y\<rbrace> \<longleftrightarrow> x < y"
  for x y :: "'a::linordcoding"
  by (simp add: encode_less encode_option_def)

lemma first_less_enc_suc_def: "i < length l
  \<Longrightarrow> first_less_enc \<lbrace>(Some a, l)\<rbrace> (Suc i) = (if l ! i < a then (Suc i) else first_less_enc \<lbrace>(Some a, l)\<rbrace> i)"
  for l :: "'a::linordcoding list"
proof -
  assume ill_ineq: "i < length l"
  let ?c = "\<lbrace>(Some a, l)\<rbrace>"

  have "first_less_enc ?c (Suc i) = (
    if cpx \<lbrace>(opt_nth_enc (cpy ?c) i < cpx ?c, Suc i)\<rbrace> = 1
    then cpy \<lbrace>(opt_nth_enc (cpy ?c) i < cpx ?c, Suc i)\<rbrace>
    else first_less_enc ?c i
  )"
    using first_less_enc_def n2comp_rec.simps(2) by presburger
  also have "...
       = (if opt_nth_enc (cpy ?c) i < (cpx ?c) then (Suc i) else first_less_enc ?c i)"
    by (simp add: encode_bool_false encode_bool_true encode_prod_def)
  also have "... = (if opt_nth_enc \<lbrace>l\<rbrace> i < \<lbrace>Some a\<rbrace> then (Suc i) else first_less_enc ?c i)"
    by (simp add: encode_prod_def)
  finally show ?thesis using opt_nth_enc_correct opt_nth_def ill_ineq compare_codes by metis
qed

lemma first_less_enc_add_hd: "sorted (x # xs) \<Longrightarrow> i \<le> length xs
        \<Longrightarrow> first_less_enc \<lbrace>(Some a, x # xs)\<rbrace> (Suc i)
              = (if x < a then Suc (first_less_enc \<lbrace>(Some a, xs)\<rbrace> i) else 0)"
  for xs :: "'a::linordcoding list"
proof (induction i)
  case 0
  assume sx: "sorted (x # xs)"
    and ilxs_ineq: "0 \<le> length xs"
  then show ?case
    using first_less_enc_suc_def first_less_enc_zero_def
    by (metis length_Cons less_Suc_eq_le nth_Cons_0)
next
  case (Suc i)
  let ?cxs = "\<lbrace>(Some a, xs)\<rbrace>"
  let ?cxxs = "\<lbrace>(Some a, x # xs)\<rbrace>"
  assume ih: " sorted (x # xs) \<Longrightarrow> i \<le> length xs
      \<Longrightarrow> first_less_enc ?cxxs (Suc i) = (if x < a then Suc (first_less_enc ?cxs i) else 0)"
    and sx: "sorted (x # xs)"
    and silxs_ineq: "(Suc i) \<le> length xs"

  have ih_stmt: "first_less_enc ?cxxs (Suc i) = (if x < a then Suc (first_less_enc ?cxs i) else 0)"
    using ih sx silxs_ineq by simp

  have xxs_eq: "first_less_enc ?cxxs (Suc (Suc i))
    = (if (x # xs) ! (Suc i) < a then (Suc (Suc i)) else first_less_enc ?cxxs (Suc i))"
    using silxs_ineq first_less_enc_suc_def by (metis le_imp_less_Suc length_Cons)

  have xs_eq: "first_less_enc ?cxs (Suc i) = (if xs ! i < a then (Suc i) else first_less_enc ?cxs i)"
    using silxs_ineq first_less_enc_suc_def Suc_le_eq by blast

  show ?case
  proof (cases "(x # xs) ! (Suc i) < a")
    case True
    have "first_less_enc ?cxxs (Suc (Suc i)) = (Suc (Suc i))" using True xxs_eq by simp
    moreover have "first_less_enc ?cxs (Suc i) = Suc i" using True xs_eq by simp
    moreover have "x < a"
      using True sx
      by (metis less_eq_Suc_le linorder_not_less nth_Cons_Suc nth_mem order.strict_trans2 silxs_ineq
          sorted_simps(2))
    ultimately show ?thesis by simp
  next
    case False
    have "first_less_enc ?cxxs (Suc (Suc i)) = first_less_enc ?cxxs (Suc i)"
      using False xxs_eq by simp
    also have "... = (if x < a then Suc (first_less_enc ?cxs i) else 0)"
      using False ih_stmt by simp
    ultimately show ?thesis using False xs_eq by simp
  qed
qed

lemma first_less_enc_le_correct:
  "sorted l \<Longrightarrow> i \<le> length l
    \<Longrightarrow> \<forall>e \<in> set (take (first_less_enc \<lbrace>(Some a, l)\<rbrace> i) l). e < a"
  for l :: "'a::linordcoding list"
proof (induction i)
  case 0
  then show ?case using first_less_enc_def
    by (metis (lifting) length_pos_if_in_set list.size(3) n2comp_rec.simps(1) nat_less_le take0)
next
  case (Suc i)
  let ?c = "\<lbrace>(Some a, l)\<rbrace>"
  assume ih: "sorted l \<Longrightarrow> i \<le> length l \<Longrightarrow>  \<forall>e \<in> set (take (first_less_enc (?c) i) l). e < a"
    and sl: "sorted l"
    and ill_ineq: "(Suc i) \<le> length l"
  have ih_stmt: "\<forall>e \<in> set (take (first_less_enc (?c) i) l). e < a" using ih sl ill_ineq by simp

  have eq: "first_less_enc (?c) (Suc i) = (if l ! i < a then (Suc i) else first_less_enc (?c) i)"
    using ill_ineq first_less_enc_suc_def less_eq_Suc_le by blast

  show ?case
  proof (cases "l ! i < a")
    case True
    moreover have "first_less_enc (?c) (Suc i) = Suc i" using True eq by simp
    ultimately show ?thesis using sl
      by (smt (verit, best) ill_ineq in_set_conv_nth length_take less_eq_Suc_le linorder_not_le min.absorb2
          min_less_iff_conj nth_take sorted_iff_nth_mono)
  next
    case False
    then have "first_less_enc (?c) (Suc i) = first_less_enc (?c) i" using eq by simp
    then show ?thesis using ih_stmt by auto
  qed
qed

lemma n2pr_first_less_enc: "n2pr first_less_enc"
proof -
  have "n2pr (\<lambda>x y. 0)" by simp
  moreover have "n2pr ((\<lambda>x y. if (cpx x) = 1 then (cpy x) else y))" by auto
  moreover have "n2pr (\<lambda>x y. \<lbrace>(opt_nth_enc (cpy x) y < cpx x, Suc y)\<rbrace>)"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>opt_nth_enc (cpy x) y < cpx x\<rbrace>)"
      using n2pr_opt_nth_enc_base n2pr_cpxI n2pr_cpyI n2pr_comp_subI by force
    then show ?thesis by auto
  qed
  ultimately show ?thesis unfolding first_less_enc_def using n2pr_comp_primrecI by auto
qed

(* first_less a l = number of elements in the sorted list l strictly less than a *)
definition first_less :: "'a::linordcoding \<Rightarrow> 'a list \<Rightarrow> nat" where
  "first_less a l \<equiv> first_less_enc \<lbrace>(Some a, l)\<rbrace> (length l)"

lemma fla_ineq: "sorted l \<Longrightarrow> \<forall>e \<in> set (take (first_less a l) l). e < a"
  by (metis first_less_enc_le_correct first_less_def order_refl)

lemma fgea_ineq: "sorted l \<Longrightarrow> \<forall>e \<in> set (drop (first_less a l) l). e \<ge> a"
proof (induction l)
  case Nil
  then show ?case using first_less_def first_less_enc_zero_def by simp
next
  case (Cons x xs)
  assume ih: "sorted xs \<Longrightarrow> \<forall>e \<in> set (drop (first_less a xs) xs). e \<ge> a"
    and sx: "sorted (x # xs)"

  have ih_stmt: "\<forall>e \<in> set (drop (first_less a xs) xs). e \<ge> a" using ih sx by simp

  have "first_less a (x # xs) = (if x < a then Suc (first_less a xs) else 0)"
    unfolding first_less_def using first_less_enc_add_hd sx by fastforce
  then have drop_eq: "drop (first_less a (x # xs)) (x # xs)
     = (if x < a then drop (first_less a xs) xs else (x # xs))" by simp
  then show ?case using drop_eq ih_stmt sx by auto
qed

lemma n2pr_first_less: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)
                           \<Longrightarrow> n2pr (\<lambda>x y. first_less (a x y) (l x y))"
proof -
  assume n2pr_a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)"
    and n2pr_l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have "(\<lambda>x y. first_less (a x y) (l x y))
    = n2comp_sub first_less_enc (\<lambda>x y. \<lbrace>(Some (a x y), l x y)\<rbrace>) (\<lambda>x y. length (l x y))"
    using first_less_def by fastforce
  moreover have "n2pr (n2comp_sub first_less_enc (\<lambda>x y. \<lbrace>(Some (a x y), l x y)\<rbrace>) (\<lambda>x y. length (l x y)))"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>(Some (a x y), l x y)\<rbrace>)"
    proof -
      have "\<forall>x y. \<lbrace>Some (a x y)\<rbrace> = Suc \<lbrace>a x y\<rbrace>" by (simp add: encode_option_def)
      then have "n2pr (\<lambda>x y. \<lbrace>Some (a x y)\<rbrace>)" using n2pr_a by auto
      then show ?thesis using n2pr_l by auto
    qed
    moreover have "n2pr (\<lambda>x y. length (l x y))" using n2pr_l by auto
    ultimately show ?thesis using n2pr_opt_nth_enc_base n2prSub by (simp add: n2pr_first_less_enc)
  qed
  ultimately show ?thesis by auto
qed

(* insort *)
lemma insort_mid: "sorted (l1 @ l2) \<Longrightarrow> \<forall>e \<in> set l1. e < a \<Longrightarrow> insort a (l1 @ l2) = l1 @ (insort a l2)"
proof (induction l1)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  assume ih: "sorted (xs @ l2) \<Longrightarrow> \<forall>e\<in>set xs. e < a \<Longrightarrow> insort a (xs @ l2) = xs @ insort a l2"
  show "sorted ((x # xs) @ l2) \<Longrightarrow> \<forall>e\<in>set (x # xs). e < a \<Longrightarrow> insort a ((x # xs) @ l2) = (x # xs) @ (insort a l2)"
  proof -
    assume sxl2: "sorted ((x # xs) @ l2)"
      and ea_ineq: "\<forall>e \<in> set (x # xs). e < a"
    show "insort a ((x # xs) @ l2) = (x # xs) @ (insort a l2)"
    proof -
      have ih_stmt: "insort a (xs @ l2) = xs @ (insort a l2)" using sxl2 ea_ineq ih by simp
      have "x < a" using ea_ineq by simp
      then have "insort a (x # (xs @ l2)) = x # (insort a (xs @ l2))" by auto
      also have "... = x # (xs @ (insort a l2))" using ih_stmt by auto
      finally show ?thesis by auto
    qed
  qed
qed

lemma insort_correct: "sorted l \<Longrightarrow> insort a l = (take (first_less a l) l) @ (a # (drop (first_less a l) l))"
proof -
  assume sl: "sorted l"
  define i where "i \<equiv> first_less a l"

  have "l = (take i l) @ (drop i l)" by auto
  moreover have "\<forall>e \<in> set (take i l). e < a" unfolding i_def using sl fla_ineq by auto
  ultimately have "insort a l = (take i l) @ (insort a (drop i l))" using sl insort_mid by metis
  moreover have "insort a (drop i l) = a # (drop i l)"
    unfolding i_def using sl fgea_ineq by (metis insort_is_Cons)
  ultimately show ?thesis unfolding i_def by auto
qed

lemma n2pr_insort [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> (\<forall>x y. sorted (l x y))
                           \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>insort (a x y) (l x y)\<rbrace>)"
  for l :: "nat \<Rightarrow> nat \<Rightarrow> 'a::linordcoding list"
proof -
  assume n2pr_a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)"
    and n2pr_l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
    and sort_l: "(\<forall>x y. sorted (l x y))"
  have "(\<lambda>x y. \<lbrace>insort (a x y) (l x y)\<rbrace>)
    = (\<lambda>x y. \<lbrace>(take (first_less (a x y) (l x y)) (l x y))@((a x y)#(drop (first_less (a x y) (l x y)) (l x y)))\<rbrace>)"
    using insort_correct sort_l by (metis (mono_tags, lifting))
  moreover have "n2pr (\<lambda>x y. \<lbrace>(take (first_less (a x y) (l x y)) (l x y))@((a x y)#(drop (first_less (a x y) (l x y)) (l x y)))\<rbrace>)"
    using n2pr_a n2pr_l n2pr_first_less by auto
  ultimately show ?thesis by auto
qed

definition insort_enc :: n2f where
  "insort_enc x y \<equiv> append_enc
      (take_enc y (first_less_enc \<lbrace>(x, y)\<rbrace> (length_enc y)))
      (Cons_enc x (drop_enc y (first_less_enc \<lbrace>(x, y)\<rbrace> (length_enc y))))"

lemma insort_enc_correct: "sorted l \<Longrightarrow> insort_enc \<lbrace>Some a\<rbrace> \<lbrace>l\<rbrace> = \<lbrace>insort a l\<rbrace>"
  for a :: "'a::linordcoding"
proof -
  assume sl: "sorted l"

  let ?t = "take_enc \<lbrace>l\<rbrace> (first_less_enc \<lbrace>(Some a, l)\<rbrace> (length_enc \<lbrace>l\<rbrace>))"
  let ?d = "drop_enc \<lbrace>l\<rbrace> (first_less_enc \<lbrace>(Some a, l)\<rbrace> (length_enc \<lbrace>l\<rbrace>))"

  have take_eq: "?t = \<lbrace>take (first_less a l) l\<rbrace>"
    using first_less_def take_enc_correct length_enc_correct by metis
  then have len_eq: "length_enc (?t) = length (take (first_less a l) l)"
    using length_enc_correct by metis
  have cons_eq: "Cons_enc \<lbrace>Some a\<rbrace> ?d = \<lbrace>a # (drop (first_less a l) l)\<rbrace>"
    using first_less_def drop_enc_correct length_enc_correct Cons_enc_correct by metis

  have "\<lbrace>(take (first_less a l) l, a # (drop (first_less a l) l))\<rbrace> = \<lbrace>(\<lbrace>take (first_less a l) l\<rbrace>, \<lbrace>a # (drop (first_less a l) l)\<rbrace>)\<rbrace>"
    by (simp add: encode_prod_def)
  then have "\<lbrace>(take (first_less a l) l, a # (drop (first_less a l) l))\<rbrace> = \<lbrace>(?t, Cons_enc \<lbrace>Some a\<rbrace> ?d)\<rbrace>"
    using take_eq cons_eq by simp

  then have "append_enc ?t (Cons_enc \<lbrace>Some a\<rbrace> ?d)
    = \<lbrace>((take (first_less a l) l) @ (a # (drop (first_less a l) l)))\<rbrace>"
    using append_enc_correct len_eq cons_eq take_eq by metis

  moreover then have "\<lbrace>insort a l\<rbrace> = \<lbrace>((take (first_less a l) l) @ (a # (drop (first_less a l) l)))\<rbrace>"
    using sl insort_correct by metis

  ultimately show ?thesis using insort_enc_def
    by (simp add: encode_prod_def)
qed

lemma n2pr_insort_enc: "n2pr insort_enc"
proof -
  have "n2pr (\<lambda>x y. length_enc y)" using n2pr_length_enc by auto
  moreover have "n2pr (\<lambda>x y. \<lbrace>(x, y)\<rbrace>)" by auto
  ultimately have n2pr_flel: "n2pr (\<lambda>x y. first_less_enc \<lbrace>(x, y)\<rbrace> (length_enc y))"
    using n2pr_comp_subI n2pr_first_less_enc by blast
  
  have n2pr_tfl: "n2pr (\<lambda>x y. take_enc y (first_less_enc \<lbrace>(x, y)\<rbrace> (length_enc y)))"
    using n2pr_flel n2pr_comp_subI n2pr_take_enc n2pr_projR by blast
  
  have "n2pr (\<lambda>x y. drop_enc y (first_less_enc \<lbrace>(x, y)\<rbrace> (length_enc y)))"
    using n2pr_flel n2pr_comp_subI n2pr_drop_enc n2pr_projR by blast
  then have n2pr_cdfl: "n2pr (\<lambda>x y. Cons_enc x (drop_enc y (first_less_enc \<lbrace>(x, y)\<rbrace> (length_enc y))))"
    using n2pr_Cons_enc by (simp add: Cons_enc_def n2pr_Pair n2pr_SucI n2pr_subI)

  show ?thesis unfolding insort_enc_def
    using insort_enc_def n2pr_tfl n2pr_cdfl n2pr_append_enc by auto
qed

(* sort *)
definition sort_enc :: n2f where
  "sort_enc \<equiv> n2comp_rec (\<lambda>x y. 0) insort_enc opt_nth_enc"

lemma insort_sort_take: "\<forall>i < length l. insort (l ! i) (sort (take i l)) = sort (take (Suc i) l)"
proof (induction l)
  case Nil
  then show ?case by simp
next
  case (Cons a l)
  assume ih: "\<forall>i < length l. insort (l ! i) (sort (take i l)) = sort (take (Suc i) l)"
  show "\<forall>i < length (a # l). insort ((a # l) ! i) (sort (take i (a # l))) = sort (take (Suc i) (a # l))"
  proof
    fix i
    show "i < length (a # l) \<longrightarrow> insort ((a # l) ! i) (sort (take i (a # l))) = sort (take (Suc i) (a # l))"
    proof
      assume ilal_ineq: "i < length (a # l)"
      show "insort ((a # l) ! i) (sort (take i (a # l))) = sort (take (Suc i) (a # l))"
      proof (cases "i = 0", simp)
        assume not_zero: "i \<noteq> 0"
        have "sort (take (Suc i) (a # l)) = sort (a # (take i l))" by simp
        also have "... = insort a (sort (take i l))" by simp
        also have "... = insort a (insort (l ! (i - 1)) (sort (take (i - 1) l)))"
          using ih not_zero ilal_ineq by auto
        also have "... = insort (l ! (i - 1)) (insort a (sort (take (i - 1) l)))"
          by (simp add: insort_left_comm)
        also have "... = insort (l ! (i - 1)) (sort (take i (a # l)))"
          by (simp add: not_zero take_Cons')
        finally show ?thesis using not_zero by simp
      qed
    qed
  qed
qed

lemma sort_enc_correct: "sort_enc \<lbrace>l\<rbrace> (length l) = \<lbrace>sort l\<rbrace>"
  for l :: "'a::linordcoding list"
proof -
  have "\<And>i. i \<le> length l \<Longrightarrow> sort_enc \<lbrace>l\<rbrace> i = \<lbrace>sort (take i l)\<rbrace>"
  proof -
    fix i
    show "i \<le> length l \<Longrightarrow> sort_enc \<lbrace>l\<rbrace> i = \<lbrace>sort (take i l)\<rbrace>"
    proof (induction i)
      case 0
      then show ?case
        using sort_enc_def
        by (metis encode_list.simps(1) n2comp_rec.simps(1) sort_key_simps(1) take0)
    next
      case (Suc i)
      assume ih: "i \<le> length l \<Longrightarrow> sort_enc \<lbrace>l\<rbrace> i = \<lbrace>sort (take i l)\<rbrace>"
        and "(Suc i) \<le> length l"

      then have ill_ineq: "i < length l" by simp
      have ih_stmt: "sort_enc \<lbrace>l\<rbrace> i = \<lbrace>sort (take i l)\<rbrace>" using ih ill_ineq by simp

      have "sort_enc \<lbrace>l\<rbrace> (Suc i) = insort_enc (opt_nth_enc \<lbrace>l\<rbrace> i) (sort_enc \<lbrace>l\<rbrace> i)"
        using sort_enc_def
        using n2comp_rec.simps(2) by presburger
      also have "... = insort_enc \<lbrace>Some (l ! i)\<rbrace> \<lbrace>sort (take i l)\<rbrace>"
        using opt_nth_enc_correct opt_nth_def ill_ineq ih_stmt by metis
      also have "... = \<lbrace>insort (l ! i) (sort (take i l))\<rbrace>"
        using insort_enc_correct sorted_sort by blast
      finally show "sort_enc \<lbrace>l\<rbrace> (Suc i) = \<lbrace>sort (take (Suc i) l)\<rbrace>"
        using insort_sort_take ill_ineq by metis
    qed
  qed
  then show ?thesis by simp
qed

lemma n2pr_sort_enc: "n2pr sort_enc"
  unfolding sort_enc_def using n2pr_insort_enc n2pr_opt_nth_enc_base n2pr_comp_primrecI by simp

lemma n2pr_sort [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>sort (l x y)\<rbrace>)"
  for l :: "nat \<Rightarrow> nat \<Rightarrow> 'a::linordcoding list"
proof -
  assume n2pr_l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have "(\<lambda>x y. \<lbrace>sort (l x y)\<rbrace>) = (\<lambda>x y. sort_enc \<lbrace>l x y\<rbrace> (length (l x y)))"
    using sort_enc_correct by metis
  then show ?thesis using n2pr_l n2pr_sort_enc n2pr_length n2pr_comp_subI by auto
qed

(* remdups *)
definition remdups_enc :: n2f where
  "remdups_enc \<equiv> n2comp_rec
    (\<lambda>x y. 0)
    (\<lambda>x y. if inset_enc \<lbrace>(x, y)\<rbrace> (length_enc y) = 1 then y else Cons_enc x y)
    (\<lambda>x y. opt_nth_enc x (length_enc x - Suc y))"

lemma "j < length l \<Longrightarrow> l ! j \<in> set (remdups (drop (Suc j) l)) \<Longrightarrow> remdups (drop j l) = remdups (drop (Suc j) l)"
  by (metis Cons_nth_drop_Suc remdups.simps(2) set_remdups)

lemma remdups_enc_correct: "remdups_enc \<lbrace>l\<rbrace> (length l) = \<lbrace>remdups l\<rbrace>"
proof -
  have "\<And>i. i \<le> length l \<Longrightarrow> remdups_enc \<lbrace>l\<rbrace> i = \<lbrace>remdups (drop (length l - i) l)\<rbrace>"
  proof -
    fix i
    show "i \<le> length l \<Longrightarrow> remdups_enc \<lbrace>l\<rbrace> i = \<lbrace>remdups (drop (length l - i) l)\<rbrace>"
    proof (induction i)
      case 0
      have "remdups_enc \<lbrace>l\<rbrace> 0 = 0" using remdups_enc_def n2comp_rec.simps(1) by presburger
      then show ?case by simp
    next
      case (Suc i)
      assume ih: "i \<le> length l \<Longrightarrow> remdups_enc \<lbrace>l\<rbrace> i = \<lbrace>remdups (drop (length l - i) l)\<rbrace>"
        and sill_ineq: "Suc i \<le> length l"
      then have ih_stmt: "remdups_enc \<lbrace>l\<rbrace> i = \<lbrace>remdups (drop (length l - i) l)\<rbrace>" by simp

      define j where "j \<equiv> length l - (Suc i)"
      define rdi where "rdi \<equiv> remdups (drop (length l - i) l)"
      define rdi_e where "rdi_e \<equiv> remdups_enc \<lbrace>l\<rbrace> i"

      have "remdups (drop j l) = remdups ((l ! j) # drop (Suc j) l)"
        using j_def sill_ineq by (simp add: Cons_nth_drop_Suc less_diff_conv2)
      then have "remdups (drop j l) = (
          if (l ! j) \<in> set (remdups (drop (Suc j) l))
          then remdups (drop (Suc j) l)
          else (l ! j) # (remdups (drop (Suc j) l)))"
        by simp
      then have "\<lbrace>remdups (drop j l)\<rbrace> = (
          if \<lbrace>(l ! j) \<in> set rdi\<rbrace> = 1
          then \<lbrace>rdi\<rbrace>
          else \<lbrace>(l ! j) # rdi\<rbrace>)"
        using j_def rdi_def Suc_diff_Suc less_eq_Suc_le sill_ineq by auto
      also have "... = (
          if inset_enc \<lbrace>(\<lbrace>Some (l ! j)\<rbrace>, \<lbrace>rdi\<rbrace>)\<rbrace> (length rdi) = 1
          then \<lbrace>rdi\<rbrace>
          else Cons_enc \<lbrace>Some (l ! j)\<rbrace> \<lbrace>rdi\<rbrace>)"
        using inset_enc_correct Cons_enc_correct by metis
      also have "... = (
          if inset_enc \<lbrace>(opt_nth_enc \<lbrace>l\<rbrace> j, \<lbrace>rdi\<rbrace>)\<rbrace> (length rdi) = 1
          then \<lbrace>rdi\<rbrace>
          else Cons_enc (opt_nth_enc \<lbrace>l\<rbrace> j) \<lbrace>rdi\<rbrace>)"
        using j_def opt_nth_enc_correct opt_nth_def sill_ineq
        by (metis diff_Suc_less length_0_conv length_greater_0_conv less_Suc_eq_0_disj linorder_not_less)
      also have "... = (
          if inset_enc \<lbrace>(opt_nth_enc \<lbrace>l\<rbrace> j, rdi_e)\<rbrace> (length_enc rdi_e) = 1
          then rdi_e
          else Cons_enc (opt_nth_enc \<lbrace>l\<rbrace> j) rdi_e)"
        using ih_stmt rdi_def rdi_e_def length_enc_correct by metis
      finally have "\<lbrace>remdups (drop j l)\<rbrace> = remdups_enc \<lbrace>l\<rbrace> (Suc i)"
        using j_def rdi_e_def remdups_enc_def
        by (smt (verit, best) length_enc_correct n2comp_rec.simps(2))
      then show ?case using j_def by simp
    qed
  qed
  then show ?thesis by simp
qed

lemma n2pr_remdups_enc: "n2pr remdups_enc"
  unfolding remdups_enc_def
proof (intro n2pr_comp_primrecI)
  show "n2pr (\<lambda>x y. 0)" by simp
next
  show "n2pr (\<lambda>x y. if inset_enc \<lbrace>(x, y)\<rbrace> (length_enc y) = 1 then y else Cons_enc x y)"
  proof -
    have "n2pr (\<lambda>x y. inset_enc \<lbrace>(x, y)\<rbrace> (length_enc y))"
    proof -
      have "n2pr (\<lambda>x y. \<lbrace>(x, y)\<rbrace>)" by auto
      moreover have "n2pr (\<lambda>x y. length_enc y)" using n2pr_length_enc by auto
      ultimately show ?thesis using n2pr_inset_enc n2pr_comp_subI by blast
    qed
    then show ?thesis using n2pr_Cons_enc n2pr_comp_subI n2pr_eqI n2pr_if by auto
  qed
next
  show "n2pr (\<lambda>x y. opt_nth_enc x (length_enc x - Suc y))"
  proof -
    have "n2pr (\<lambda>x y. length_enc x - Suc y)"
      using n2pr_length_enc  by (simp add: n2pr_dupx n2pr_subI)
    then show ?thesis using n2pr_opt_nth_enc_base n2pr_comp_subI by auto
  qed
qed

lemma n2pr_remdups [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>remdups (l x y)\<rbrace>)"
proof -
  assume n2pr_l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have "(\<lambda>x y. \<lbrace>remdups (l x y)\<rbrace>) = (\<lambda>x y. remdups_enc \<lbrace>l x y\<rbrace> (length (l x y)))"
    using remdups_enc_correct by metis
  moreover have "n2pr (\<lambda>x y. remdups_enc \<lbrace>l x y\<rbrace> (length (l x y)))"
    using n2pr_l n2pr_remdups_enc n2pr_length n2pr_comp_subI by auto
  ultimately show ?thesis by simp
qed

(* fset_of_list *)
lemma n2pr_fset_of_list [intro!]: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fset_of_list (l x y)\<rbrace>)"
proof -
  assume n2pr_l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have "(\<lambda>x y. \<lbrace>fset_of_list (l x y)\<rbrace>) = (\<lambda>x y. \<lbrace>sort (remdups (map encode (l x y)))\<rbrace>)"
    by (metis encode_fset_def fset_of_list.rep_eq fset_of_list_map sorted_list_of_set_sort_remdups)
  moreover have "n2pr (\<lambda>x y. \<lbrace>sort (remdups (map encode (l x y)))\<rbrace>)"
  proof -
    have "n2pr (\<lambda>x y. \<lbrace>map encode (l x y)\<rbrace>)"
      using n2pr_map n2pr_l by (metis encode_nat_def n2pr_projR)
    then show ?thesis using n2pr_sort n2pr_remdups by metis
  qed
  ultimately show ?thesis by auto
qed

definition fset_of_list_enc :: n2f where
  "fset_of_list_enc x y \<equiv> sort_enc (remdups_enc (map_enc (\<lambda>x y. encode x) x) (length_enc x))
                                    (length_enc (remdups_enc (map_enc (\<lambda>x y. encode x) x) (length_enc x)))"

lemma fset_of_list_enc_correct: "fset_of_list_enc \<lbrace>l\<rbrace> y = \<lbrace>fset_of_list l\<rbrace>"
proof -
  let ?r = "remdups_enc (map_enc (\<lambda>x y. encode x) \<lbrace>l\<rbrace>) (length_enc \<lbrace>l\<rbrace>)"
  have "map_enc (\<lambda>x y. encode x) \<lbrace>l\<rbrace> = \<lbrace>map encode l\<rbrace>" by (simp add: length_enc_correct map_enc_correct)
  then have "?r = \<lbrace>remdups (map encode l)\<rbrace>" by (metis length_enc_correct length_map remdups_enc_correct)
  then have "sort_enc ?r (length_enc ?r) = \<lbrace>sort (remdups (map encode l))\<rbrace>" by (simp add: length_enc_correct sort_enc_correct)
  also have "... = \<lbrace>fset_of_list l\<rbrace>"
    by (metis encode_fset_def fset_of_list.rep_eq fset_of_list_map sorted_list_of_set_sort_remdups)
  finally show ?thesis using fset_of_list_enc_def by presburger
qed

lemma n2pr_fset_of_list_enc: "n2pr fset_of_list_enc"
proof -
  have "n2pr (\<lambda>x y. map_enc (\<lambda>x y. encode x) x)"
    using n2pr_map_enc by simp
  then have rd: "n2pr (\<lambda>x y. remdups_enc (map_enc (\<lambda>x y. encode x) x) (length_enc x))"
    using n2pr_remdups_enc n2pr_comp_subI n2pr_length_enc n2pr_dupx by force
  then have "n2pr (\<lambda> x y. length_enc (remdups_enc (map_enc (\<lambda>x y. encode x) x) (length_enc x)))"
    using n2pr_length_enc n2pr_comp_subI by simp
  then show ?thesis unfolding fset_of_list_enc_def using n2pr_comp_subI n2pr_sort_enc rd by blast
qed

section "Finite sets"

(* wishlist: primitive recursiveness of the basic fset operations
   used in Classical_Logic.thy and Grounded_Logic.thy:
   mainly insert, union, membership test.
   These should be trivial once the lists-as-finite-sets operations above
   are available; just need to keep the lists sorted and deduplicated.
*)

(* fmember *)
lemma n2pr_fmember [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fs x y\<rbrace>)
                        \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(a x y) |\<in>| (fs x y)\<rbrace>)"
proof -
  assume n2pr_a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)"
    and n2pr_fs: "n2pr (\<lambda>x y. \<lbrace>fs x y\<rbrace>)"
  have "n2pr (\<lambda>x y. \<lbrace>sorted_list_of_set (fset (encode |`| (fs x y)))\<rbrace>)"
    using encode_fset_def n2pr_fs by (metis (no_types, lifting) ext)
  moreover have "n2pr (\<lambda>x y. \<lbrace>\<lbrace>a x y\<rbrace>\<rbrace>)" using n2pr_a by auto
  ultimately have "n2pr (\<lambda>x y. \<lbrace>\<lbrace>a x y\<rbrace> \<in> set (sorted_list_of_set (fset (encode |`| (fs x y))))\<rbrace>)"
    using n2pr_inset by fastforce
  moreover have "(\<lambda>x y. \<lbrace>(a x y) |\<in>| (fs x y)\<rbrace>)
        = (\<lambda>x y. \<lbrace>\<lbrace>a x y\<rbrace> \<in> set (sorted_list_of_fset (encode |`| (fs x y)))\<rbrace>)"
    by fastforce
  ultimately show ?thesis by auto
qed

(* funion *)
lemma n2pr_funion [intro!]: "n2pr (\<lambda>x y. \<lbrace>fs1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fs2 x y\<rbrace>)
                        \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(fs1 x y) |\<union>| (fs2 x y)\<rbrace>)"
proof -
  assume n2pr_fs1: "n2pr (\<lambda>x y. \<lbrace>fs1 x y\<rbrace>)"
    and n2pr_fs2: "n2pr (\<lambda>x y. \<lbrace>fs2 x y\<rbrace>)"
  define e1 :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where "e1 \<equiv> \<lambda>x y. sorted_list_of_set (fset (encode |`| (fs1 x y)))"
  define e2 :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where "e2 \<equiv> \<lambda>x y. sorted_list_of_set (fset (encode |`| (fs2 x y)))"
  
  have eq: "(\<lambda>x y. \<lbrace>(fs1 x y) |\<union>| (fs2 x y)\<rbrace>) = (\<lambda>x y. \<lbrace>fset_of_list ((e1 x y) @ (e2 x y))\<rbrace>)"
  proof (rule ext)+
    fix x y
    have "\<lbrace>(fs1 x y) |\<union>| (fs2 x y)\<rbrace> = \<lbrace>sorted_list_of_set (fset (encode |`| ((fs1 x y) |\<union>| (fs2 x y))))\<rbrace>"
      using encode_fset_def by blast
    also have "... = \<lbrace>sorted_list_of_set (fset ((encode |`| (fs1 x y)) |\<union>| (encode |`| (fs2 x y))))\<rbrace>"
      by (simp add: fimage_funion)
    also have "... = \<lbrace>fset_of_list (e1 x y) |\<union>| fset_of_list (e2 x y)\<rbrace>"
      unfolding e1_def e2_def by (simp add: encode_fset_def fset_of_list.rep_eq)
    finally show "\<lbrace>(fs1 x y) |\<union>| (fs2 x y)\<rbrace> = \<lbrace>fset_of_list ((e1 x y) @ (e2 x y))\<rbrace>" by auto
  qed

  have "n2pr (\<lambda>x y. \<lbrace>e1 x y\<rbrace>)"
    unfolding e1_def using encode_fset_def n2pr_fs1 by (metis (no_types, lifting) ext)
  moreover have "n2pr (\<lambda>x y. \<lbrace>e2 x y\<rbrace>)"
    unfolding e2_def using encode_fset_def n2pr_fs2 by (metis (no_types, lifting) ext)
  ultimately have "n2pr (\<lambda>x y. \<lbrace>(e1 x y) @ (e2 x y)\<rbrace>)" by auto
  moreover have n2pr_eq: "n2pr (\<lambda>x y. \<lbrace>fset_of_list ((e1 x y) @ (e2 x y))\<rbrace>)"
    using calculation by fastforce

  from eq and n2pr_eq show ?thesis by auto
qed

(* finsert *)
lemma n2pr_finsert [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fs x y\<rbrace>)
                        \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(a x y) \<triangleright> (fs x y)\<rbrace>)"
proof -
  assume n2pr_a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)"
    and n2pr_fs: "n2pr (\<lambda>x y. \<lbrace>fs x y\<rbrace>)"
  have "\<And>x. \<lbrace>{|x|}\<rbrace> = \<lbrace>[\<lbrace>x\<rbrace>]\<rbrace>"
    using encode_fset_def
    by (metis (no_types, lifting) bot_fset.rep_eq distinct_singleton empty_set fimage_fempty fimage_finsert fset_simps(2)
        list.simps(15) sorted_list_of_set.idem_if_sorted_distinct sorted_wrt1)
  then have "(\<lambda>x y. \<lbrace>{|a x y|}\<rbrace>) = (\<lambda>x y. \<lbrace>[\<lbrace>a x y\<rbrace>]\<rbrace>)" by auto
  then have "n2pr (\<lambda>x y. \<lbrace>{|a x y|}\<rbrace>)" using n2pr_a by force
  moreover have "(\<lambda>x y. \<lbrace>(a x y) \<triangleright> (fs x y)\<rbrace>) = (\<lambda>x y. \<lbrace>{|a x y|} |\<union>| (fs x y)\<rbrace>)" by simp
  ultimately show ?thesis using n2pr_fs n2pr_funion by fastforce
qed

(* fset equality *)
lemma n2pr_feq [intro!]: "n2pr (\<lambda>x y. \<lbrace>a x y :: ('a::coding) fset\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>(a x y) = (b x y)\<rbrace>)"
proof -
  assume a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and b: "n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>)"
  have al: "n2pr (\<lambda>x y. \<lbrace>sorted_list_of_set (fset (encode |`| (a x y)))\<rbrace>)"
    using a encode_fset_def by (metis (no_types, lifting) ext)
  have bl: "n2pr (\<lambda>x y. \<lbrace>sorted_list_of_set (fset (encode |`| (b x y)))\<rbrace>)"
    using b encode_fset_def by (metis (no_types, lifting) ext)
  from al and bl have pr: "n2pr (\<lambda>x y. \<lbrace>set (sorted_list_of_set (fset (encode |`| (a x y)))) = set (sorted_list_of_set (fset (encode |`| (b x y))))\<rbrace>)"
    using n2pr_seteq by force
  have "(\<lambda>x y. \<lbrace>set (sorted_list_of_set (fset (encode |`| (a x y)))) = set (sorted_list_of_set (fset (encode |`| (b x y))))\<rbrace>)
        = (\<lambda>x y. \<lbrace>set (sorted_list_of_fset ((encode |`| (a x y)))) = set (sorted_list_of_fset ((encode |`| (b x y))))\<rbrace>)"
    by auto
  then have "(\<lambda>x y. \<lbrace>set (sorted_list_of_set (fset (encode |`| (a x y)))) = set (sorted_list_of_set (fset (encode |`| (b x y))))\<rbrace>)
        = (\<lambda>x y. \<lbrace>(a x y) = (b x y)\<rbrace>)"
    using encode_eq by fastforce
  then show ?thesis using pr by simp
qed

section "Primitive recursive decoding"

definition decode_undef :: "nat \<Rightarrow> 'a::coding" where
"decode_undef y \<equiv> if y \<in> range (encode::'a \<Rightarrow> nat) then (decode y)::'a else undefined"

lemma decode_undef_eq: "y \<in> range (encode::('a::coding) \<Rightarrow> nat) \<Longrightarrow> ((decode_undef y)::'a) = ((decode y)::'a)"
  by (simp add: decode_undef_def)

lemma encode_decode_undef: "y \<in> range (encode::('a::coding) \<Rightarrow> nat) \<Longrightarrow> \<lbrace>(decode_undef y)::'a\<rbrace> = y"
  by (simp add: decode_undef_eq encode_decode)

lemma decode_undef_encode: "decode_undef \<lbrace>x\<rbrace> = x"
  by (simp add: decode_encode decode_undef_eq)

lemma decode_undef_cpx: "decode_undef (cpx \<lbrace>a::('a::coding)\<times>('b::coding)\<rbrace>) = fst a" by (simp add: decode_undef_encode encode_prod_def)
lemma decode_undef_cpy: "decode_undef (cpy \<lbrace>a::('a::coding)\<times>('b::coding)\<rbrace>) = snd a" by (simp add: decode_undef_encode encode_prod_def)

lemma decode_to_nat_list: "(decode_undef \<lbrace>xs::('a::coding) list\<rbrace> :: 'a list) = (map decode_undef (decode_undef \<lbrace>xs\<rbrace>::nat list))"
proof (induction xs)
  case Nil
  then show ?case by (metis decode_undef_encode encode_list_nat list.simps(8))
next
  case (Cons a xs)
  then show ?case by (smt (z3) decode_undef_encode encode_map_encode list.simps(9))
qed

lemma decode_fset_to_list: "fset_of_list (decode_undef \<lbrace>xs::('a::coding) fset\<rbrace> :: 'a list) = xs"
 proof -
  have "fset_of_list (decode_undef \<lbrace>xs\<rbrace> :: 'a list) = fset_of_list (map decode_undef (decode_undef \<lbrace>sorted_list_of_set (fset (encode |`| xs))\<rbrace>))"
    using encode_fset_def decode_to_nat_list by (smt (verit, best) decode_undef_encode encode_map_encode fimage_iff list.map_ident_strong sorted_list_of_fset.rep_eq sorted_list_of_fset_simps(1))
  also have "... = fset_of_list (map decode_undef (sorted_list_of_set (fset (encode |`| xs))))" by (simp add: decode_undef_encode)
  finally show "fset_of_list (decode_undef \<lbrace>xs\<rbrace> :: 'a list) = xs"
    by (metis decode_undef_encode encode_list_nat exists_fset_of_list fset_of_list_map decode_to_nat_list sorted_list_of_fset.rep_eq sorted_list_of_fset_simps(2))
qed

locale n2pr_inrange =
  fixes enum :: "nat \<Rightarrow> ('a::coding) list"
  assumes n2pr_enum: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>enum (n x y)\<rbrace>)"
    and enum_correct: "\<lbrace>x\<rbrace> \<le> m \<Longrightarrow> x \<in> set (enum m)"
begin

definition inrange_enc :: n2f where
  "inrange_enc x y \<equiv> inset_enc \<lbrace>(\<lbrace>Some y\<rbrace>, \<lbrace>enum y\<rbrace>)\<rbrace> (length (enum y))"

lemma inrange_enc_correct: "\<And>y. inrange_enc 0 \<lbrace>y\<rbrace> = \<lbrace>y \<in> range (encode::'a \<Rightarrow> nat)\<rbrace>"
proof -
  fix y
  show "inrange_enc 0 \<lbrace>y\<rbrace> = \<lbrace>y \<in> range (encode::'a \<Rightarrow> nat)\<rbrace>"
  proof (cases "y \<in> range (encode::'a \<Rightarrow> nat)")
    case True
    then obtain x :: 'a where "y = \<lbrace>x\<rbrace>" by auto
    then have "x \<in> set (enum \<lbrace>x\<rbrace>)" by (simp add: enum_correct)
    then have "inset_enc \<lbrace>(\<lbrace>Some x\<rbrace>, \<lbrace>enum \<lbrace>x\<rbrace>\<rbrace>)\<rbrace> (length (enum \<lbrace>x\<rbrace>)) = 1"
      by (simp add: encode_bool_true inset_enc_correct)
    also have "... = inset_enc \<lbrace>(\<lbrace>Some y\<rbrace>, \<lbrace>enum y\<rbrace>)\<rbrace> (length (enum y))"
      by (metis \<open>y = \<lbrace>x\<rbrace>\<close> calculation encode_nat_def encode_option_def option.case(2))
    then show "inrange_enc 0 \<lbrace>y\<rbrace> = \<lbrace>y \<in> range (encode::'a \<Rightarrow> nat)\<rbrace>" by (simp add: True encode_bool_true inrange_enc_def)
  next
    case False
    then have "y \<notin> set (map encode (enum y))" by auto
    then show ?thesis
      by (smt (verit, best) False encode_list_nat encode_nat_def inset_enc_correct length_map inrange_enc_def)
  qed
qed

lemma n2pr_inrange_enc: "n2pr inrange_enc"
  unfolding inrange_enc_def
  by (intro n2pr_comp_subI[of inset_enc "\<lambda>x y. \<lbrace>(\<lbrace>Some y\<rbrace>, \<lbrace>enum y\<rbrace>)\<rbrace>"], auto simp add: n2pr_inset_enc encode_option_def n2pr_enum)

lemma n2pr_inrange: "n2pr (\<lambda>x y. \<lbrace>y \<in> range (encode::'a \<Rightarrow> nat)\<rbrace>)"
proof -
  have "n2pr (\<lambda>x y. inrange_enc 0 y)" using n2pr_inrange_enc n2pr_comp_subI by auto
  then show ?thesis using inrange_enc_correct by simp
qed

lemma n2pr_decode_undef [intro!]: "n2pr (\<lambda>x y. \<lbrace>(decode_undef y)::'a\<rbrace>)"
proof -
  have "\<And>x y. y \<in> range (encode::'a \<Rightarrow> nat) \<Longrightarrow> \<lbrace>(decode y)::'a\<rbrace> = y" using encode_decode by blast
  then have t: "n2prc (\<lambda>x y. y \<in> range (encode::'a \<Rightarrow> nat)) (\<lambda>x y. \<lbrace>(decode y)::'a\<rbrace>)"
    using n2pr_projR n2prc_def by blast
  have f: "n2prc (\<lambda>x y. \<not>y \<in> range (encode::'a \<Rightarrow> nat)) (\<lambda>x y. \<lbrace>undefined\<rbrace>)"
    using n2pr_const n2prc_def by blast
  have "n2pr (\<lambda>x y. \<lbrace>y \<in> range (encode::'a \<Rightarrow> nat)\<rbrace>)" by (simp add: n2pr_inrange)
  then have pr: "n2pr (\<lambda>x y. if y \<in> range (encode::'a \<Rightarrow> nat) then \<lbrace>(decode y)::'a\<rbrace> else \<lbrace>undefined::'a\<rbrace>)"
    using t f n2pr_if_strong by simp
  have "\<And>x y. (if y \<in> range (encode::'a \<Rightarrow> nat) then \<lbrace>(decode y)::'a\<rbrace> else \<lbrace>undefined::'a\<rbrace>) = \<lbrace>if y \<in> range (encode::'a \<Rightarrow> nat) then (decode y)::'a else undefined::'a\<rbrace>"
    by presburger
  then have "n2pr (\<lambda>x y. \<lbrace>if y \<in> range (encode::'a \<Rightarrow> nat) then (decode y)::'a else undefined::'a\<rbrace>)"
    using pr by presburger
  then show ?thesis
    by (smt (verit, best) decode_encode decode_undef_def n2comp_sub.simps n2pr_comp_sub range_eqI)
qed

end

end
