section "Primitive recursiveness of term syntax"

theory Syntax_Primrec
  imports Syntax_Substitution Syntax_Logic List_Recursion Fset_Recursion
begin


subsection "Primitive-recursiveness of some syntax functions"

lemma n2pr_trmVarI [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>trmVar (n x y)\<rbrace>)"
  unfolding encode_trm_def trm_encode.simps
  by (simp add: n2pr_cpairI)

lemma n2pr_trmOprI [intro!]: "n2pr op \<Longrightarrow> n2pr nb \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>T x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>trmOpr (op x y) (nb x y) (T x y)\<rbrace>)"
proof -
  assume op: "n2pr op" and nb: "n2pr nb" and T: "n2pr (\<lambda>x y. \<lbrace>T x y\<rbrace>)"
  then have "n2pr (\<lambda>x y. \<lbrace>map trm_encode (T x y)\<rbrace>)"
    using n2pr_map[of "\<lambda>x y. x" trm_encode] encode_trm_def by auto
  then show ?thesis
    unfolding encode_trm_def trm_encode.simps
    by (simp add: n2pr_cpairI op nb)
qed

lemma n2pr_trm_eq [intro!]: "n2pr (\<lambda>x y. \<lbrace>t1 x y :: trm\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y :: trm\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t1 x y = t2 x y\<rbrace>)"
proof -
  assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)"
  then have pr: "n2pr (\<lambda>x y. \<lbrace>\<lbrace>t1 x y\<rbrace> = \<lbrace>t2 x y\<rbrace>\<rbrace>)" by auto
  have "(\<lambda>x y. \<lbrace>\<lbrace>t1 x y\<rbrace> = \<lbrace>t2 x y\<rbrace>\<rbrace>) = (\<lambda>x y. \<lbrace>t1 x y = t2 x y\<rbrace>)" by fastforce
  then show ?thesis using pr by simp
qed

locale wft_primrec = well_formed_term +
  assumes n2pr_wft: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>wft (t x y)\<rbrace>)"

locale wff_primrec = well_formed_formula +
  assumes n2pr_wff: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>wff (t x y)\<rbrace>)"

subsection "Decoding some datatypes"

primrec enum_trms :: "nat \<Rightarrow> trm list" where
"enum_trms 0 = [trmVar 0]" |
"enum_trms (Suc n) = map trmVar [0..<Suc (Suc n)] @ concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n)))
                                                                (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)])))"

lemma var_in_enum_trms: "x \<le> n \<Longrightarrow> (trmVar x \<in> set (enum_trms n))"
proof (cases n, simp)
  case (Suc n')
  assume "x \<le> n"
  then have "trmVar x \<in> set (map trmVar [0..<Suc n])" by auto
  then show "trmVar x \<in> set (enum_trms n)" using Suc by auto
qed

lemma concat_map: "x \<in> set xs \<Longrightarrow> set (f x) \<subseteq> set (concat (map f xs))"
proof (induction xs, simp)
  fix a xs
  assume "x \<in> set xs \<Longrightarrow> set (f x) \<subseteq> set (concat (map f xs))" and "x \<in> set (a#xs)"
  then show "set (f x) \<subseteq> set (concat (map f (a # xs)))"
    by (cases "x = a", auto)
qed

lemma n_lists_sub: "set X \<subseteq> set Y \<Longrightarrow> set (List.n_lists n X) \<subseteq> set (List.n_lists n Y)"
  by (simp add: Collect_mono_iff dual_order.trans set_n_lists)

lemma h: "x \<subseteq> x' \<Longrightarrow> y \<subseteq> y' \<Longrightarrow> x \<union> y \<subseteq> x' \<union> y'"
  by blast

lemma enum_trms_mono: "set (enum_trms n) \<subseteq> set (enum_trms (Suc n))"
proof (induction n)
  case 0
  then show ?case
  proof
    fix x
    assume "x \<in> set (enum_trms 0)"
    then have "x = trmVar 0" by simp
    then show "x \<in> set (enum_trms (Suc 0))" using var_in_enum_trms by blast
  qed
next
  case (Suc n)
  have var: "set (map trmVar [0..<Suc (Suc (Suc n))]) \<subseteq> set (map trmVar [0..<Suc (Suc (Suc (Suc n)))])"
  proof
    fix t
    assume "t \<in> set (map trmVar [0..<Suc (Suc (Suc n))])"
    then have "t \<in> trmVar ` {0..<Suc (Suc (Suc n))}"
      by (metis list.set_map set_upt)
    then obtain x where x: "t = trmVar x \<and> x \<in> {0..<Suc (Suc (Suc n))}" by blast
    then have "x \<in> {0..<Suc (Suc (Suc (Suc n)))}" by fastforce
    then show "t \<in> set (map trmVar [0..<Suc (Suc (Suc (Suc n)))])" by (metis x image_eqI list.set_map set_upt)
  qed
  let ?opr = "\<lambda>n. concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n)))
                         (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)])))"
  have opr: "set (?opr n) \<subseteq> set (?opr (Suc n))"
  proof
    fix t
    assume "t \<in> set (?opr n)"
    then have "t \<in> (\<Union>x \<in> set (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n)))
                         (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)]))). set x)"
      by (metis set_concat)
    then obtain x where x: "x \<in> set (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n)))
                         (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)]))) \<and> t \<in> set x"
      by blast
    then have "x \<in> (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n))) `
                   set (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)]))"
      by (metis image_set)
    then obtain y where y: "x = map (trmOpr (fst y) (fst (snd y))) (List.n_lists (snd (snd y)) (enum_trms n))
      \<and> y \<in> set (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)]))"
      by blast
    from y have "fst y \<in> {0..<Suc (Suc n)}" by (metis fst_conv mem_Sigma_iff prod_eq_iff set_product set_upt snd_conv)
    then have y1: "fst y \<in> {0..<Suc (Suc (Suc n))}" by fastforce
    from y have "fst (snd y) \<in> {0..<Suc (Suc n)}" by (metis fst_conv mem_Sigma_iff prod_eq_iff set_product set_upt snd_conv)
    then have y2: "fst (snd y) \<in> {0..<Suc (Suc (Suc n))}" by fastforce
    from y have "snd (snd y) \<in> {0..<Suc (Suc n)}" by (metis fst_conv mem_Sigma_iff prod_eq_iff set_product set_upt snd_conv)
    then have y3: "snd (snd y) \<in> {0..<Suc (Suc (Suc n))}" by fastforce
    from y2 y3 have "snd y \<in> set (List.product [0..<Suc (Suc (Suc n))] [0..<Suc (Suc (Suc n))])"
      by (metis mem_Times_iff set_product set_upt)
    then have y_inset: "y \<in> set (List.product [0..<Suc (Suc (Suc n))] (List.product [0..<Suc (Suc (Suc n))] [0..<Suc (Suc (Suc n))]))"
      by (metis mem_Times_iff set_product set_upt y1)
    from y have t_construct: "t \<in> (trmOpr (fst y) (fst (snd y))) ` set (List.n_lists (snd (snd y)) (enum_trms n))"
      by (metis list.set_map x)
    have "set (List.n_lists (snd (snd y)) (enum_trms n)) \<subseteq> set (List.n_lists (snd (snd y)) (enum_trms (Suc n)))"
      using Suc n_lists_sub by blast
    then have "t \<in> (trmOpr (fst y) (fst (snd y))) ` set (List.n_lists (snd (snd y)) (enum_trms (Suc n)))"
      using t_construct by blast
    from y_inset have "x \<in> ((\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms (n)))) `
                         set (List.product [0..<Suc (Suc (Suc n))] (List.product [0..<Suc (Suc (Suc n))] [0..<Suc (Suc (Suc n))])))"
      using y by blast
    then have "x \<in> ((\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms (Suc n)))) `
                         set (List.product [0..<Suc (Suc (Suc n))] (List.product [0..<Suc (Suc (Suc n))] [0..<Suc (Suc (Suc n))])))"
(*      sorry
    then show "t \<in> set (?opr (Suc n))" sorry
  qed
  then show ?case unfolding enum_trms_def using var set_append h sorry *) oops

lemma enum_trms_subset: "m \<le> n \<Longrightarrow> set (enum_trms m) \<subseteq> set (enum_trms n)"
  oops

lemma trm_in_enum: "\<lbrace>t\<rbrace> \<le> n \<Longrightarrow> t \<in> set (enum_trms n)"
proof (induction t arbitrary: n)
  case (trmVar x)
  then have le: "x \<le> n" using dual_order.trans encode_trm_def by fastforce
  then show "trmVar x \<in> set (enum_trms n)" using var_in_enum_trms by simp
next
  case (trmOpr op nb T)
  then have gt0: "n > 0" by (simp add: dual_order.strict_trans1 opr_gt0)
  obtain n' where ndef: "n = Suc n'" using gt0 not0_implies_Suc by blast
  have et: "enum_trms n = map trmVar [0..<Suc n] @ concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n')))
                                                                (List.product [0..<Suc n] (List.product [0..<Suc n] [0..<Suc n])))"
    using enum_trms.simps(2) ndef by blast
  let ?m = "(\<lambda>op nb m. (map (trmOpr op nb) (List.n_lists m (enum_trms n'))))"
  have "\<And>t. t \<in> set T \<Longrightarrow> \<lbrace>t\<rbrace> < n" using arg_lt_op order_less_le_trans trmOpr.prems by blast
  then have "\<And>t. t \<in> set T \<Longrightarrow> \<lbrace>t\<rbrace> \<le> n'" by (simp add: less_Suc_eq_le ndef)
  then have "\<And>t. t \<in> set T \<Longrightarrow> t \<in> set (enum_trms n')" using trmOpr.IH by blast
  then have "T \<in> set (List.n_lists (length T) (enum_trms n'))"
    by (simp add: set_n_lists subset_code(1))
  then have inmap: "trmOpr op nb T \<in> set (map (trmOpr op nb) (List.n_lists (length T) (enum_trms n')))" by simp

  have "length T \<le> n"
    using arg_num_le_code le_trans trmOpr.prems by blast
  then have "(nb, length T) \<in> set [0..<Suc n] \<times> set [0..<Suc n]"
    by (metis SigmaI atMost_iff atMost_upto nb_le_code order_trans trmOpr.prems)
  then have "(op, (nb, length T)) \<in> set [0..<Suc n] \<times> (set [0..<Suc n] \<times> set [0..<Suc n])"
    by (metis (no_types, lifting) SigmaI atLeastLessThan_iff dual_order.trans less_Suc_eq_le op_le_code set_upt trmOpr.prems zero_le)
  then have "(op, (nb, length T)) \<in> set (List.product [0..<Suc n] (List.product [0..<Suc n] [0..<Suc n]))"
    by auto
  then have "set (map (trmOpr op nb) (List.n_lists (length T) (enum_trms n'))) \<subseteq>
             set (concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n')))
                                                                (List.product [0..<Suc n] (List.product [0..<Suc n] [0..<Suc n]))))"
    using concat_map[of "(op, (nb, length T))" "(List.product [0..<Suc n] (List.product [0..<Suc n] [0..<Suc n]))" "\<lambda>x. ?m (fst x) (fst (snd x)) (snd (snd x))"] by simp
  then have "trmOpr op nb T \<in> set (concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n')))
                                                                (List.product [0..<Suc n] (List.product [0..<Suc n] [0..<Suc n]))))"
    using inmap by blast
  then show ?case
    by (simp add: et)
qed

lemma n2pr_enum_trms: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>enum_trms (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n"
  let ?f = "n2comp_rec (\<lambda>x y. \<lbrace>[trmVar 0]\<rbrace>)
                           (\<lambda>x y. append_enc (map_enc (\<lambda>x _. \<lbrace>trmVar x\<rbrace>) \<lbrace>[0..<Suc x]\<rbrace>)
                                                       (concat_enc (map_enc_capture
                                                                    (\<lambda>y x. map_enc_capture
                                                                             (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                                                             x (n_lists_enc y (cpy (cpy x))))
                                                                     y (product_enc \<lbrace>[0..<Suc x]\<rbrace> (product_enc \<lbrace>[0..<Suc x]\<rbrace> \<lbrace>[0..<Suc x]\<rbrace>)))))
                           (\<lambda>x y. Suc y)"
  have correct: "\<And>n. ?f 0 n = \<lbrace>enum_trms n\<rbrace>"
  proof -
    fix n
    show "?f 0 n = \<lbrace>enum_trms n\<rbrace>"
    proof (induction n, simp)
      fix n
      assume ih: "?f 0 n = \<lbrace>enum_trms n\<rbrace>"
      have "\<And>T. \<lbrace>T::trm list\<rbrace> = \<lbrace>map trm_encode T\<rbrace>"
        by (metis (lifting) ext encode_list_nat encode_trm_def)
      then have "\<And>op nb. \<forall>T. \<langle>1, op, nb, \<lbrace>T\<rbrace>\<rangle> = \<lbrace>trmOpr op nb T\<rbrace>" by (simp add: encode_trm_def)
      then have nfeq: "\<forall>T a. \<langle>1, cpx \<lbrace>a\<rbrace>, cpx (cpy \<lbrace>a\<rbrace>), \<lbrace>T\<rbrace>\<rangle> = \<lbrace>trmOpr (fst a) (fst (snd a)) T\<rbrace>" by (simp add: encode_prod_def)
      have mc: "\<And>l acc. map_enc_capture (\<lambda>acc T. \<langle>1, cpx acc, cpx (cpy acc), T\<rangle>) \<lbrace>acc\<rbrace> \<lbrace>l\<rbrace> = \<lbrace>map (trmOpr (fst acc) (fst (snd acc))) l\<rbrace>"
      proof -
        fix l :: "trm list list" and acc :: "nat \<times> nat \<times> 'a"
        obtain pp :: "nat \<times> nat \<times> 'a" and tts :: "trm list" where
          "\<langle>1,cpx \<lbrace>pp\<rbrace>,cpx (cpy \<lbrace>pp\<rbrace>),\<lbrace>tts\<rbrace>\<rangle> \<noteq> \<lbrace>trmOpr (fst pp) (fst (snd pp)) tts\<rbrace> \<or> map_enc_capture (\<lambda>n na. \<langle>1,cpx n,cpx (cpy n),na\<rangle>) \<lbrace>acc\<rbrace> \<lbrace>l\<rbrace> = \<lbrace>map (trmOpr (fst acc) (fst (snd acc))) l\<rbrace>"
          using map_enc_capture_correct[of "\<lambda>a T. \<langle>1, cpx a, cpx (cpy a), T\<rangle>" "\<lambda>a T. trmOpr (fst a) (fst (snd a)) T" "acc" "l"] by blast
        then show "map_enc_capture (\<lambda>n na. \<langle>1,cpx n,cpx (cpy n),na\<rangle>) \<lbrace>acc\<rbrace> \<lbrace>l\<rbrace> = \<lbrace>map (trmOpr (fst acc) (fst (snd acc))) l\<rbrace>"
          using nfeq by blast
      qed
      have "\<And>x l. n_lists_enc \<lbrace>l\<rbrace> (cpy (cpy \<lbrace>x\<rbrace>)) = \<lbrace>List.n_lists (snd (snd x)) l\<rbrace>"
        by (simp add: encode_prod_def n_lists_enc_correct)
      then have "\<And>x l. map_enc_capture
                           (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                           \<lbrace>x\<rbrace> \<lbrace>n_lists_enc \<lbrace>l\<rbrace> (cpy (cpy \<lbrace>x\<rbrace>))\<rbrace> = \<lbrace>map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) l)\<rbrace>"
        by (metis (mono_tags, lifting) mc encode_nat_def)
      then have mc2: "\<forall>a x. map_enc_capture (\<lambda>x T. \<langle>1,cpx x,cpx (cpy x),T\<rangle>) \<lbrace>a\<rbrace> \<lbrace>n_lists_enc \<lbrace>x\<rbrace> (cpy (cpy \<lbrace>a\<rbrace>))\<rbrace> =
          \<lbrace>map (trmOpr (fst a) (fst (snd a))) (List.n_lists (snd (snd a)) x)\<rbrace>" by blast
      then have mc3: "\<And>x l. (map_enc_capture
                           (\<lambda>y x. map_enc_capture
                                   (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                   \<lbrace>x\<rbrace> \<lbrace>n_lists_enc y (cpy (cpy x))\<rbrace>)
                           \<lbrace>l\<rbrace> \<lbrace>List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)])\<rbrace>)
                          = \<lbrace>map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) l)) (List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)]))\<rbrace>"
      proof -
        fix x :: nat and l :: "trm list"
        show "(map_enc_capture
                           (\<lambda>y x. map_enc_capture
                                   (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                   \<lbrace>x\<rbrace> \<lbrace>n_lists_enc y (cpy (cpy x))\<rbrace>)
                           \<lbrace>l\<rbrace> \<lbrace>List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)])\<rbrace>)
                          = \<lbrace>map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) l)) (List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)]))\<rbrace>"
          using map_enc_capture_correct[of "\<lambda>l x. map_enc_capture (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>) x \<lbrace>n_lists_enc l (cpy (cpy x))\<rbrace>" "\<lambda>l x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) l)" "l" "(List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)]))"] encode_nat_def mc2 by moura
      qed

      have "\<And>x y. map_enc_capture
                   (\<lambda>y x. map_enc_capture
                           (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                           x (n_lists_enc y (cpy (cpy x))))
                   \<lbrace>y::trm list\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> \<lbrace>[0..<Suc (Suc x)]\<rbrace>))
                    = \<lbrace>map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) y)) (List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)]))\<rbrace>"
      proof -
        fix x :: nat and y :: "trm list"
        have "(product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> \<lbrace>[0..<Suc (Suc x)]\<rbrace>) = \<lbrace>(List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)])\<rbrace>"
          using product_enc_correct by blast
        have "product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> \<lbrace>[0..<Suc (Suc x)]\<rbrace>) = \<lbrace>List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)])\<rbrace>"
          by (simp add: product_enc_correct)
        then have "(map_enc_capture
                           (\<lambda>y x. map_enc_capture
                                   (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                   \<lbrace>x\<rbrace> \<lbrace>n_lists_enc y (cpy (cpy x))\<rbrace>)
                           \<lbrace>y\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> \<lbrace>[0..<Suc (Suc x)]\<rbrace>))) =
                       (map_enc_capture
                           (\<lambda>y x. map_enc_capture
                                   (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                   \<lbrace>x\<rbrace> \<lbrace>n_lists_enc y (cpy (cpy x))\<rbrace>)
                           \<lbrace>y\<rbrace> \<lbrace>List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)])\<rbrace>)"
          by (simp add: mult.commute)
        also have "... = \<lbrace>map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) y)) (List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)]))\<rbrace>"
          using mc3 by blast
        finally show "map_enc_capture
                   (\<lambda>y x. map_enc_capture
                           (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                           x (n_lists_enc y (cpy (cpy x))))
                   \<lbrace>y\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> \<lbrace>[0..<Suc (Suc x)]\<rbrace>))
                    = \<lbrace>map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) y)) (List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)]))\<rbrace>"
          by simp
      qed
      then have eq: "\<And>x y. concat_enc (map_enc_capture
                                     (\<lambda>y x. map_enc_capture
                                             (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                             x (n_lists_enc y (cpy (cpy x))))
                                     \<lbrace>y\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc x)]\<rbrace> \<lbrace>[0..<Suc (Suc x)]\<rbrace>))) = \<lbrace>concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) y)) (List.product [0..<Suc (Suc x)] (List.product [0..<Suc (Suc x)] [0..<Suc (Suc x)])))\<rbrace>"
        by (smt (verit) concat_enc_correct diff_zero length_map length_product length_upt mult.commute)
      then have "concat_enc (map_enc_capture
                             (\<lambda>y x. map_enc_capture
                                     (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                     x (n_lists_enc y (cpy (cpy x))))
                             (?f 0 n) (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> \<lbrace>[0..<Suc (Suc n)]\<rbrace>)))
              = concat_enc (map_enc_capture
                             (\<lambda>y x. map_enc_capture
                                     (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                     x (n_lists_enc y (cpy (cpy x))))
                             \<lbrace>enum_trms n\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> \<lbrace>[0..<Suc (Suc n)]\<rbrace>)))" using ih by simp
      then have eq1: "concat_enc (map_enc_capture
                             (\<lambda>y x. map_enc_capture
                                     (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                     x (n_lists_enc y (cpy (cpy x))))
                             (?f 0 n) (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> \<lbrace>[0..<Suc (Suc n)]\<rbrace>)))
               = \<lbrace>concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n))) (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)])))\<rbrace>"
        using eq by presburger

      have eq2: "map_enc (\<lambda>x _. \<lbrace>trmVar x\<rbrace>) \<lbrace>[0..<Suc (Suc n)]\<rbrace> = \<lbrace>map trmVar [0..<Suc (Suc n)]\<rbrace>"
        by (metis encode_nat_def map_enc_correct)

      have "?f 0 (Suc n) = append_enc (map_enc (\<lambda>x _. \<lbrace>trmVar x\<rbrace>) \<lbrace>[0..<Suc (Suc n)]\<rbrace>)
                                                       (concat_enc (map_enc_capture
                                                                     (\<lambda>y x. map_enc_capture
                                                                             (\<lambda>x T. \<langle>1, cpx x, cpx (cpy x), T\<rangle>)
                                                                             x (n_lists_enc y (cpy (cpy x))))
                                                                     (?f 0 n) (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> (product_enc \<lbrace>[0..<Suc (Suc n)]\<rbrace> \<lbrace>[0..<Suc (Suc n)]\<rbrace>))))"

        using n2comp_rec.simps(2) by blast
      also have "... = append_enc (\<lbrace>map trmVar [0..<Suc (Suc n)]\<rbrace>) (\<lbrace>concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n))) (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)])))\<rbrace>)"
        using eq1 eq2 by simp
      also have "... = \<lbrace>map trmVar [0..<Suc (Suc n)] @ concat (map (\<lambda>x. map (trmOpr (fst x) (fst (snd x))) (List.n_lists (snd (snd x)) (enum_trms n))) (List.product [0..<Suc (Suc n)] (List.product [0..<Suc (Suc n)] [0..<Suc (Suc n)])))\<rbrace>"
        using append_enc_correct by blast
      finally show "?f 0 (Suc n) = \<lbrace>enum_trms (Suc n)\<rbrace>"
        using enum_trms.simps(2) by presburger
    qed
  qed
  have "n2pr ?f"
  proof (intro n2pr_comp_primrecI, simp)
    have v: "n2pr (\<lambda>x _. \<lbrace>trmVar x\<rbrace>)" by (simp add: n2pr_trmVarI)
    have "n2pr (\<lambda>x _. \<lbrace>[0..<Suc x]\<rbrace>)"
      using n2pr_upt n2pr_SucI by auto
    then have pr1: "n2pr (\<lambda>x y. map_enc (\<lambda>x _. \<lbrace>trmVar x\<rbrace>) \<lbrace>[0..<Suc x]\<rbrace>)"
      using n2pr_map_enc v by auto
    have cpxy: "n2pr (\<lambda>x y. cpx (cpy x))" using n2pr_cpxI n2pr_cpyI by simp
    then have "n2pr (\<lambda>x T. cpair 1 (cpair (cpx x) (cpair (cpx (cpy x)) T)))" by fastforce
    then have n2opr: "n2pr (\<lambda>x T. \<langle>1,cpx x,cpx (cpy x),T\<rangle>)" by auto
    have "n2pr (\<lambda>x y. n_lists_enc y (cpy (cpy x)))" using n2pr_n_lists_enc cpxy by auto
    then have prmap2: "n2pr (\<lambda>y x. map_enc_capture (\<lambda>x T. \<langle>1,cpx x,cpx (cpy x),T\<rangle>) x (n_lists_enc y (cpy (cpy x))))"
      using n2pr_map_enc_capture[of "\<lambda>x T. \<langle>1,cpx x,cpx (cpy x),T\<rangle>" "\<lambda>x y. x" "\<lambda>x y. n_lists_enc y (cpy (cpy x))"] n2opr n2pr_projL by auto
    have upt: "n2pr (\<lambda>x y. \<lbrace>[0..<Suc x]\<rbrace>)" using n2pr_upt by auto
    then have "n2pr (\<lambda>x y.  product_enc \<lbrace>[0..<Suc x]\<rbrace> \<lbrace>[0..<Suc x]\<rbrace>)"
      using n2pr_product_enc by auto
    then have "n2pr (\<lambda>x y. product_enc \<lbrace>[0..<Suc x]\<rbrace> (product_enc \<lbrace>[0..<Suc x]\<rbrace> \<lbrace>[0..<Suc x]\<rbrace>))"
      using n2pr_product_enc[of "\<lambda>x y. \<lbrace>[0..<Suc x]\<rbrace>" "\<lambda>x y. product_enc \<lbrace>[0..<Suc x]\<rbrace> \<lbrace>[0..<Suc x]\<rbrace>"] upt encode_nat_def by auto
    then have "n2pr (\<lambda>x y. (map_enc_capture (\<lambda>y x. map_enc_capture (\<lambda>x T. \<langle>1,cpx x,cpx (cpy x),T\<rangle>) x (n_lists_enc y (cpy (cpy x))))
                   y (product_enc \<lbrace>[0..<Suc x]\<rbrace> (product_enc \<lbrace>[0..<Suc x]\<rbrace> \<lbrace>[0..<Suc x]\<rbrace>))))"
      using n2pr_map_enc_capture prmap2 n2pr_projR by auto
    then have pr2: "n2pr (\<lambda>x y. concat_enc
                 (map_enc_capture (\<lambda>y x. map_enc_capture (\<lambda>x T. \<langle>1,cpx x,cpx (cpy x),T\<rangle>) x (n_lists_enc y (cpy (cpy x))))
                   y (product_enc \<lbrace>[0..<Suc x]\<rbrace> (product_enc \<lbrace>[0..<Suc x]\<rbrace> \<lbrace>[0..<Suc x]\<rbrace>))))"
                 using n2pr_concat_enc n2pr_comp_subI by blast
    then show "n2pr
  (\<lambda>x y. append_enc (map_enc (\<lambda>x _. \<lbrace>trmVar x\<rbrace>) \<lbrace>[0..<Suc x]\<rbrace>)
       (concat_enc
      (map_enc_capture
        (\<lambda>y x. map_enc_capture (\<lambda>x T. \<langle>1,cpx x,cpx (cpy x),T\<rangle>) x
          (n_lists_enc y (cpy (cpy x))))
        y (product_enc \<lbrace>[0..<Suc x]\<rbrace>
         (product_enc \<lbrace>[0..<Suc x]\<rbrace> \<lbrace>[0..<Suc x]\<rbrace>)))))"
      using n2pr_append_enc n2pr_comp_subI[of append_enc] n2pr_Suc pr1 pr2 by auto
    show "n2pr (\<lambda>x. Suc)" by auto
  qed
  then have "n2pr (\<lambda>x y. ?f 0 (n x y))" using n2pr_comp_subI[of ?f "\<lambda>_ _. 0"] n by auto
  then show ?thesis using correct by simp
qed

interpretation trm: n2pr_inrange enum_trms
  using n2pr_enum_trms trm_in_enum by unfold_locales

definition enum_trm_lists :: "nat \<Rightarrow> (trm list) list" where
  "enum_trm_lists n \<equiv> concat (map (\<lambda>m. List.n_lists m (enum_trms n)) [0..<Suc n])"

lemma trm_list_in_enum: "\<lbrace>ts\<rbrace> \<le> n \<Longrightarrow> ts \<in> set (enum_trm_lists n)"
proof -
  assume le: "\<lbrace>ts\<rbrace> \<le> n"
  then have "\<And>t. t \<in> set ts \<Longrightarrow> \<lbrace>t\<rbrace> < n" using encode_list_lt order_less_le_trans by blast
  then have sub: "set ts \<subseteq> set (enum_trms n)"
    by (simp add: nat_less_le subsetI trm.enum_correct)
  have "length ts \<le> n" using dual_order.trans encode_list_len le by auto
  then have "length ts \<in> set [0..<Suc n]" by fastforce
  then have subset: "set (List.n_lists (length ts) (enum_trms n)) \<subseteq> set (concat (map (\<lambda>m. List.n_lists m (enum_trms n)) [0..<Suc n]))"
    by (meson concat_map)
  then have "ts \<in> set (concat (map (\<lambda>m. List.n_lists m (enum_trms n)) [0..<Suc n]))" using sub subset set_n_lists by blast
  then show ?thesis using enum_trm_lists_def by presburger
qed

lemma n2pr_enum_trm_lists: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>enum_trm_lists (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n"
  let ?nf = "\<lambda>n m. \<lbrace>List.n_lists m (enum_trms n)\<rbrace>"
  have n2pr_nf: "n2pr ?nf" using n2pr_n_lists n2pr_enum_trms by fastforce
  have "n2pr (\<lambda>x y. \<lbrace>[0..<Suc (n x y)]\<rbrace>)" using n n2pr_SucI n2pr_const n2pr_upt by presburger
  then have "n2pr (\<lambda>x y. \<lbrace>map (\<lambda>m. List.n_lists m (enum_trms (n x y))) [0..<Suc (n x y)]\<rbrace>)"
    using n2pr_map_capture[of ?nf "\<lambda>n m. List.n_lists m (enum_trms n)"] n2pr_nf encode_nat_def n by presburger
  then have "n2pr (\<lambda>x y. \<lbrace>concat (map (\<lambda>m. List.n_lists m (enum_trms (n x y))) [0..<Suc (n x y)])\<rbrace>)" by fastforce
  then show ?thesis using enum_trm_lists_def by presburger
qed

interpretation trm_list: n2pr_inrange enum_trm_lists
  using trm_list_in_enum n2pr_enum_trm_lists by unfold_locales

definition enum_trm_fsets :: "nat \<Rightarrow> (trm fset) list" where
  "enum_trm_fsets n \<equiv> map fset_of_list (enum_trm_lists n)"

lemma len_list_of_set: "length (sorted_list_of_fset X) = fcard X"
proof (induction X)
  case empty
  have "sorted_list_of_fset {||} = []" by (simp add: sorted_list_of_fset.rep_eq)
  then show ?case by (simp add: fcard_fempty)
next
  case (insert x X)
  then have "sorted_list_of_fset (x \<triangleright> X) = insort x (sorted_list_of_fset X)"
    by (simp add: sorted_list_of_fset.rep_eq)
  then have "length (sorted_list_of_fset (x \<triangleright> X)) = Suc (length (sorted_list_of_fset X))"
    by simp
  then show ?case by (simp add: fcard_finsert_disjoint insert.IH insert.hyps)
qed

lemma mem_map: "x \<in> set xs \<Longrightarrow> f x \<in> set (map f xs)" by simp

lemma trm_fset_in_enum: "\<lbrace>ts\<rbrace> \<le> n \<Longrightarrow> ts \<in> set (enum_trm_fsets n)"
proof -
  assume le: "\<lbrace>ts\<rbrace> \<le> n"
  then have "\<And>t. t |\<in>| ts \<Longrightarrow> \<lbrace>t\<rbrace> < n" using encode_fset_lt by fastforce
  then have sub: "ts |\<subseteq>| fset_of_list (enum_trms n)"
    by (simp add: fset_of_list.rep_eq fsubsetI less_or_eq_imp_le trm_in_enum)
  let ?l = "sorted_list_of_fset ts"
  have inv: "ts = fset_of_list ?l" by simp
  have "length ?l \<le> n" by (metis le encode_fset_fcard le_trans len_list_of_set)
  then have "length ?l \<in> set [0..<Suc n]" by fastforce
  then have subset: "set (List.n_lists (length ?l) (enum_trms n)) \<subseteq> set (concat (map (\<lambda>m. List.n_lists m (enum_trms n)) [0..<Suc n]))" by (meson concat_map)
  have "set ?l \<subseteq> set (enum_trms n)" using fset_of_list.rep_eq sub by fastforce
  then have "?l \<in> set (List.n_lists (length ?l) (enum_trms n))" by (simp add: set_n_lists)
  then have "?l \<in> set (concat (map (\<lambda>m. List.n_lists m (enum_trms n)) [0..<Suc n]))" using subset by blast
  then have "fset_of_list ?l \<in> set (map fset_of_list (concat (map (\<lambda>m. List.n_lists m (enum_trms n)) [0..<Suc n])))"
    using mem_map[of ?l "(concat (map (\<lambda>m. List.n_lists m (enum_trms n)) [0..<Suc n]))"] by blast
  then show ?thesis by (metis enum_trm_fsets_def enum_trm_lists_def inv)
qed

lemma n2pr_enum_trm_fsets: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>enum_trm_fsets (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n"
  let ?nf = "\<lambda>n m. \<lbrace>List.n_lists m (enum_trms n)\<rbrace>"
  have n2pr_nf: "n2pr ?nf" using n2pr_n_lists n2pr_enum_trms by fastforce
  have "n2pr (\<lambda>x y. \<lbrace>[0..<Suc (n x y)]\<rbrace>)" using n n2pr_SucI n2pr_const n2pr_upt by presburger
  then have "n2pr (\<lambda>x y. \<lbrace>map (\<lambda>m. List.n_lists m (enum_trms (n x y))) [0..<Suc (n x y)]\<rbrace>)"
    using n2pr_map_capture[of ?nf "\<lambda>n m. List.n_lists m (enum_trms n)"] n2pr_nf encode_nat_def n by presburger
  then have "n2pr (\<lambda>x y. \<lbrace>concat (map (\<lambda>m. List.n_lists m (enum_trms (n x y))) [0..<Suc (n x y)])\<rbrace>)" by fastforce
  then have "n2pr (\<lambda>x y. \<lbrace>map fset_of_list (concat (map (\<lambda>m. List.n_lists m (enum_trms (n x y))) [0..<Suc (n x y)]))\<rbrace>)"
  proof -
    have "\<And>f. \<not> n2pr (\<lambda>n na. \<lbrace>f n na::trm list list\<rbrace>) \<or> n2pr (\<lambda>n na. \<lbrace>map fset_of_list (f n na)\<rbrace>)"
      by (simp add: n2pr_map[of fset_of_list_enc] fset_of_list_enc_correct n2pr_fset_of_list_enc)
    then show ?thesis
      using \<open>n2pr (\<lambda>x y. \<lbrace>concat (map (\<lambda>m. List.n_lists m (enum_trms (n x y))) [0..<Suc (n x y)])\<rbrace>)\<close> by presburger
  qed
  then show ?thesis using enum_trm_fsets_def enum_trm_lists_def by presburger
qed

interpretation trm_fset: n2pr_inrange enum_trm_fsets
  using trm_fset_in_enum n2pr_enum_trm_fsets by unfold_locales

definition enum_prf_judgments :: "nat \<Rightarrow> (trm fset \<times> trm) list" where
  "enum_prf_judgments n \<equiv> List.product (enum_trm_fsets n) (enum_trms n)"

lemma prf_judgment_in_enum: "\<lbrace>x\<rbrace> \<le> n \<Longrightarrow> x \<in> set (enum_prf_judgments n)"
proof -
  assume le: "\<lbrace>x\<rbrace> \<le> n"
  then have "\<lbrace>fst x\<rbrace> \<le> n" by (metis dual_order.trans encode_prod_x_le eq_fst_iff)
  then have fst: "fst x \<in> set (enum_trm_fsets n)" using trm_fset_in_enum by simp
  from le have "\<lbrace>snd x\<rbrace> \<le> n" by (metis dual_order.trans encode_prod_y_le prod.collapse)
  then have snd: "snd x \<in> set (enum_trms n)" using trm_in_enum by simp
  have "set (enum_prf_judgments n) = set (enum_trm_fsets n) \<times> set (enum_trms n)"
    using enum_prf_judgments_def by force
  then show "x \<in> set (enum_prf_judgments n)" using fst mem_Times_iff snd by blast
qed

lemma n2pr_enum_prf_judgments: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>enum_prf_judgments (n x y)\<rbrace>)"
  unfolding enum_prf_judgments_def
  by (simp add: n2pr_enum_trm_fsets n2pr_enum_trms n2pr_product)

interpretation prf_judgment: n2pr_inrange enum_prf_judgments
  using prf_judgment_in_enum n2pr_enum_prf_judgments by unfold_locales

definition enum_prf_proofs :: "nat \<Rightarrow> (trm fset \<times> trm) list list" where
  "enum_prf_proofs n \<equiv> concat (map (\<lambda>m. List.n_lists m (enum_prf_judgments n)) [0..<Suc n])"

lemma prf_proof_in_enum: "\<lbrace>x\<rbrace> \<le> n \<Longrightarrow> x \<in> set (enum_prf_proofs n)"
proof -
  assume le: "\<lbrace>x\<rbrace> \<le> n"
  then have "length x \<in> set [0..<Suc n]" by (metis atMost_iff atMost_upto encode_list_len le_trans)
  then have subset: "set (List.n_lists (length x) (enum_prf_judgments n)) \<subseteq> set (concat (map (\<lambda>m. List.n_lists m (enum_prf_judgments n)) [0..<Suc n]))"
    using concat_map[of "length x" "[0..<Suc n]" "\<lambda>m. List.n_lists m (enum_prf_judgments n)"] by simp
  have "\<And>t. t \<in> set x \<Longrightarrow> \<lbrace>t\<rbrace> < n" using encode_list_lt order_less_le_trans le by blast
  then have "\<And>t. t \<in> set x \<Longrightarrow> t \<in> set (enum_prf_judgments n)" by (simp add: less_imp_le_nat prf_judgment_in_enum)
  then have "x \<in> set (List.n_lists (length x) (enum_prf_judgments n))" by (simp add: set_n_lists subset_iff)
  then show ?thesis using subset enum_prf_proofs_def by auto
qed

lemma n2pr_enum_prf_proofs: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>enum_prf_proofs (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n"
  let ?nf = "\<lambda>n m. \<lbrace>List.n_lists m (enum_prf_judgments n)\<rbrace>"
  have n2pr_nf: "n2pr ?nf" using n2pr_n_lists n2pr_enum_prf_judgments by fastforce
  have "n2pr (\<lambda>x y. \<lbrace>[0..<Suc (n x y)]\<rbrace>)" using n n2pr_SucI n2pr_const n2pr_upt by presburger
  then have "n2pr (\<lambda>x y. \<lbrace>map (\<lambda>m. List.n_lists m (enum_prf_judgments (n x y))) [0..<Suc (n x y)]\<rbrace>)"
    using n2pr_map_capture[of ?nf "\<lambda>n m. List.n_lists m (enum_prf_judgments n)"] n2pr_nf encode_nat_def n by presburger
  then have "n2pr (\<lambda>x y. \<lbrace>concat (map (\<lambda>m. List.n_lists m (enum_prf_judgments (n x y))) [0..<Suc (n x y)])\<rbrace>)" by fastforce
  then show ?thesis using enum_prf_proofs_def by presburger
qed

interpretation prf_proof: n2pr_inrange enum_prf_proofs
  using prf_proof_in_enum n2pr_enum_prf_proofs by unfold_locales


subsection "Generic primitive-recursive function on terms"

(* args passed to recursive function as \<langle>constant args, \<langle>variable args, t\<rangle>\<rangle> *)
abbreviation (input) cargs where "cargs \<equiv> cpx"
abbreviation (input) vargs where "vargs \<equiv> cpx \<circ> cpy"
abbreviation (input) targ where "targ \<equiv> cpy \<circ> cpy"
abbreviation (input) tx where "tx \<equiv> cpy"
abbreviation (input) top where "top \<equiv> cpx \<circ> cpy"
abbreviation (input) tnb where "tnb \<equiv> cpx \<circ> cpy \<circ> cpy"
abbreviation (input) tT where "tT \<equiv> cpy \<circ> cpy \<circ> cpy"

lemma top_correct: "top \<lbrace>trmOpr op nb T\<rbrace> = op" by (simp add: encode_trm_def)
lemma tnb_correct: "tnb \<lbrace>trmOpr op nb T\<rbrace> = nb" by (simp add: encode_trm_def)
lemma tT_correct: "tT \<lbrace>trmOpr op nb T\<rbrace> = \<lbrace>T\<rbrace>"
proof -
  have "cpy (cpy (cpy \<lbrace>trmOpr op nb T\<rbrace>)) = \<lbrace>map trm_encode T\<rbrace>" by (simp add: encode_trm_def)
  then show ?thesis by (metis (lifting) ext comp_apply encode_trm_def encode_list_nat)
qed

(* Compose a primitive recursive function operating on encoded terms. The
 * function is called as `f c \<langle>v, \<lbrace>t\<rbrace>\<rangle>` where c is the encoding of any constant
 * args (will not change in the recursive call) and v is the encoding of variable
 * args (will change in the recursive call)
 *
 * Parameters:
 * - var: c \<Rightarrow> v \<Rightarrow> t \<Rightarrow> output for variable
 * - va: c \<Rightarrow> v \<Rightarrow> t \<Rightarrow> new variable args for recursive call on subterm t
 * - opr: c \<Rightarrow> v \<Rightarrow> t \<Rightarrow> encoded list of recursive call on each suberm \<Rightarrow> output for operator
 *)
definition primrec_trmf where
  "primrec_trmf var va opr \<equiv> n2comp_cov (\<lambda>x y. var x 0 0)
                                        (\<lambda>x y. if cpx (targ x) = 0
                                                then var (cargs x) (vargs x) (targ x)
                                                else opr (cargs x) (vargs x) (targ x)
                                                        (map_enc_capture
                                                            (\<lambda>a t. opt_nth_enc (cpx a) (cpy (cpy a) - Suc \<langle>va (cargs (cpy a)) (vargs (cpy a)) (targ (cpy a)), \<lbrace>t\<rbrace>\<rangle>) - 1)
                                                            \<lbrace>(y, x)\<rbrace>
                                                            (tT (targ x))))
                                        (\<lambda>x y. \<langle>x, Suc y\<rangle>)"

lemma primrec_trmf_correctI [intro]: "(\<And>v x. var \<lbrace>c\<rbrace> \<lbrace>v\<rbrace> \<lbrace>trmVar x\<rbrace> = \<lbrace>f c v (trmVar x)\<rbrace>) \<Longrightarrow>
                                      (\<And>v op nb T. opr \<lbrace>c\<rbrace> \<lbrace>v\<rbrace> \<lbrace>trmOpr op nb T\<rbrace> \<lbrace>map (\<lambda>t. \<lbrace>f c (va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace> = \<lbrace>f c v (trmOpr op nb T)\<rbrace>) \<Longrightarrow>
                                      (\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>(va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>), \<lbrace>t\<rbrace>\<rangle> < \<langle>v, \<lbrace>trmOpr op nb T\<rbrace>\<rangle>) \<Longrightarrow>
                                      cpx (primrec_trmf var va opr \<lbrace>c\<rbrace> \<langle>\<lbrace>v\<rbrace>, \<lbrace>t\<rbrace>\<rangle> - 1) = \<lbrace>f c v t\<rbrace>"
proof -
  assume var_c: "\<And>v x. var \<lbrace>c\<rbrace> \<lbrace>v\<rbrace> \<lbrace>trmVar x\<rbrace> = \<lbrace>f c v (trmVar x)\<rbrace>"
    and dec: "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>(va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>), \<lbrace>t\<rbrace>\<rangle> < \<langle>v, \<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
    and opr_c: "\<And>v op nb T. opr \<lbrace>c\<rbrace> \<lbrace>v\<rbrace> \<lbrace>trmOpr op nb T\<rbrace> \<lbrace>map (\<lambda>t. \<lbrace>f c (va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace> = \<lbrace>f c v (trmOpr op nb T)\<rbrace>"
  let ?f = "primrec_trmf var va opr \<lbrace>c\<rbrace>"
  show ?thesis
  proof (induction t arbitrary: v)
    case (trmVar x)
    let ?y = "\<langle>\<lbrace>v\<rbrace>, \<lbrace>trmVar x\<rbrace>\<rangle>"
    show ?case
    proof (cases "?y = 0")
      case True
      then have v0: "\<lbrace>v\<rbrace> = 0" by (metis cpair_xle le_zero_eq)
      have "cpx (?f ?y - 1) = cpx (Suc \<lbrace>(var \<lbrace>c\<rbrace> 0 0, 0 :: nat)\<rbrace> - 1)"
        unfolding primrec_trmf_def n2comp_cov_def using True by force
      also have "... = var \<lbrace>c\<rbrace> 0 0" by (simp add: encode_prod_def)
      finally show ?thesis
        by (metis True cpair_yle encode_nat_def le_0_eq v0 var_c)
    next
      case False
      then obtain y' where ydef: "?y = Suc y'" using not0_implies_Suc by presburger
      let ?x = "\<langle>\<lbrace>c\<rbrace>, ?y\<rangle>"
      have "cpx (targ ?x) = 0" by (simp add: encode_trm_def)
      then have "cpx (?f ?y - 1) = cpx (Suc \<lbrace>(var (cargs ?x) (vargs ?x) (targ ?x), ?f y')\<rbrace> - 1)"
        unfolding primrec_trmf_def n2comp_cov_def ydef by simp
      also have "... = var \<lbrace>c\<rbrace> v \<lbrace>trmVar x\<rbrace>" by (simp add: cpair_cpzw encode_prod_def)
      finally show ?thesis using var_c by simp
    qed
  next
    case (trmOpr op nb T)
    let ?y = "\<langle>v :: nat, \<lbrace>trmOpr op nb T\<rbrace> :: nat\<rangle>"
    let ?x = "\<langle>\<lbrace>c\<rbrace>, ?y\<rangle>"
    obtain y' where ydef: "?y = Suc y'" by (metis cpair_yle linorder_not_le not0_implies_Suc opr_gt0)
    let ?a = "\<lbrace>(?f y', ?x)\<rbrace>"
    have ih: "\<And>t. t \<in> set T \<Longrightarrow> opt_nth_enc (?f y') (?y - Suc \<langle>va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>t\<rbrace>\<rangle>) - 1 = \<lbrace>f c (va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>"
    proof -
      fix t
      assume mem: "t \<in> set T"
      then have "\<langle>(va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) :: nat, \<lbrace>t\<rbrace> :: nat\<rangle> < ?y"
        using dec by auto
      then have "\<langle>(va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) :: nat, \<lbrace>t\<rbrace> :: nat\<rangle> \<le> y'"
        by (simp add: ydef)
      then have "opt_nth_enc (?f y') (?y - Suc \<langle>va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>t\<rbrace>\<rangle>) - 1 = opt_nth_enc (?f \<langle>va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>t\<rbrace>\<rangle>) 0 - 1"
        unfolding primrec_trmf_def using n2comp_cov_le[of "\<langle>va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>t\<rbrace>\<rangle>" y'] ydef by simp
      also have "... = Suc (cpx (?f \<langle>va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>t\<rbrace>\<rangle> - 1)) - 1" by (simp add: n2comp_cov_idx primrec_trmf_def)
      finally show "opt_nth_enc (?f y') (?y - Suc \<langle>va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>t\<rbrace>\<rangle>) - 1 = \<lbrace>f c (va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>" using mem trmOpr by auto
    qed
    let ?idx = "\<lambda>a t. opt_nth_enc (cpx a) (cpy (cpy a) - Suc \<langle>va (cargs (cpy a)) (vargs (cpy a)) (targ (cpy a)), \<lbrace>t\<rbrace>\<rangle>) - 1"
    have "\<forall>a t. ?idx a t = ?idx a t" by simp
    then have "map_enc_capture (\<lambda>a t. opt_nth_enc (cpx a) (cpy (cpy a) - Suc \<langle>va (cargs (cpy a)) (vargs (cpy a)) (targ (cpy a)), \<lbrace>t\<rbrace>\<rangle>) - 1) \<lbrace>(?f y', ?x)\<rbrace> (tT (targ ?x))
               = \<lbrace>map (?idx \<lbrace>(?f y', ?x)\<rbrace>) T\<rbrace>"
      using map_enc_capture_correct[of ?idx ?idx] encode_nat_def tT_correct by auto
    also have "... = \<lbrace>map (\<lambda>t. opt_nth_enc (?f y') (?y - Suc \<langle>va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>t\<rbrace>\<rangle>) - 1) T\<rbrace>" by (simp add: encode_prod_def)
    finally have m: "map_enc_capture (\<lambda>a t. opt_nth_enc (cpx a) (cpy (cpy a) - Suc \<langle>va (cargs (cpy a)) (vargs (cpy a)) (targ (cpy a)), \<lbrace>t\<rbrace>\<rangle>) - 1) \<lbrace>(?f y', ?x)\<rbrace> (tT (targ ?x))
                  = \<lbrace>map (\<lambda>t. \<lbrace>f c (va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>"
      using ih by (smt (verit, ccfv_threshold) map_eq_conv)
    have "cpx (targ ?x) \<noteq> 0" by (simp add: encode_trm_def)
    then have "cpx (?f ?y - 1) = cpx (Suc \<lbrace>(opr (cargs ?x) (vargs ?x) (targ ?x)
                                                (map_enc_capture
                                                  (\<lambda>a t. opt_nth_enc (cpx a) (cpy (cpy a) - Suc \<langle>va (cargs (cpy a)) (vargs (cpy a)) (targ (cpy a)), \<lbrace>t\<rbrace>\<rangle>) - 1)
                                                  \<lbrace>(?f y', ?x)\<rbrace>
                                                  (tT (targ ?x))), ?f y')\<rbrace> - 1)"
      unfolding primrec_trmf_def n2comp_cov_def ydef by simp
    also have "... = opr (cargs ?x) (vargs ?x) (targ ?x)
                         (map_enc_capture
                           (\<lambda>a t. opt_nth_enc (cpx a) (cpy (cpy a) - Suc \<langle>va (cargs (cpy a)) (vargs (cpy a)) (targ (cpy a)), \<lbrace>t\<rbrace>\<rangle>) - 1)
                           \<lbrace>(?f y', ?x)\<rbrace>
                           (tT (targ ?x)))" by (simp add: cpair_cpzw encode_prod_def)
    also have "... = opr \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace> \<lbrace>map (\<lambda>t. \<lbrace>f c (va \<lbrace>c\<rbrace> v \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>" using m by simp
    finally show ?case using opr_c by simp
  qed
qed

lemma n2pr_primrec_trmf [intro!]: "(\<And>p1 p2 p3. n2pr p1 \<Longrightarrow> n2pr p2 \<Longrightarrow> n2pr p3 \<Longrightarrow> n2pr (\<lambda>x y. var (p1 x y) (p2 x y) (p3 x y))) \<Longrightarrow>
  (\<And>p1 p2 p3 p4. n2pr p1 \<Longrightarrow> n2pr p2 \<Longrightarrow> n2pr p3 \<Longrightarrow> n2pr p4 \<Longrightarrow> n2pr (\<lambda>x y. opr (p1 x y) (p2 x y) (p3 x y) (p4 x y))) \<Longrightarrow>
  (\<And>p1 p2 p3. n2pr p1 \<Longrightarrow> n2pr p2 \<Longrightarrow> n2pr p3 \<Longrightarrow> n2pr (\<lambda>x y. va (p1 x y) (p2 x y) (p3 x y))) \<Longrightarrow>
  n2pr (primrec_trmf var va opr)"
proof -
  assume var: "\<And>p1 p2 p3. n2pr p1 \<Longrightarrow> n2pr p2 \<Longrightarrow> n2pr p3 \<Longrightarrow> n2pr (\<lambda>x y. var (p1 x y) (p2 x y) (p3 x y))"
    and opr: "\<And>p1 p2 p3 p4. n2pr p1 \<Longrightarrow> n2pr p2 \<Longrightarrow> n2pr p3 \<Longrightarrow> n2pr p4 \<Longrightarrow> n2pr (\<lambda>x y. opr (p1 x y) (p2 x y) (p3 x y) (p4 x y))"
    and va: "\<And>p1 p2 p3. n2pr p1 \<Longrightarrow> n2pr p2 \<Longrightarrow> n2pr p3 \<Longrightarrow> n2pr (\<lambda>x y. va (p1 x y) (p2 x y) (p3 x y))"
  show "n2pr (primrec_trmf var va opr)"
    unfolding primrec_trmf_def
  proof
    show "n2pr (\<lambda>x y. var x 0 0)" using var by auto
    show "n2pr (\<lambda>x y. if cargs (targ x) = 0 then var (cargs x) (top x) (targ x) else opr (cargs x) (top x) (targ x)
      (map_enc_capture (\<lambda>a t. opt_nth_enc (cargs a) (tx (tx a) - Suc \<langle>va (cargs (tx a)) (top (tx a)) (targ (tx a)),\<lbrace>t\<rbrace>\<rangle>) - 1)
      \<lbrace>(y, x)\<rbrace> (tT (targ x))))"
    proof (intro n2pr_if)
      show "n2pr (\<lambda>x y. \<lbrace>cargs (targ x) = 0\<rbrace>)"
        using n2pr_eqI n2pr_cpxI n2pr_cpyI by auto
      show "n2pr (\<lambda>x y. var (cargs x) (top x) (targ x))"
        using var[of "\<lambda>x y. cargs x" "\<lambda>x y. top x" "\<lambda>x y. targ x"] n2pr_cpyI n2pr_cpxI by auto
      have "n2pr (\<lambda>a t. \<langle>va (cargs (tx a)) (top (tx a)) (targ (tx a)),\<lbrace>t\<rbrace>\<rangle>)"
        using n2pr_cpairI n2pr_cpxI n2pr_cpyI va by auto
      then have "n2pr (\<lambda>a t. tx (tx a) - Suc \<langle>va (cargs (tx a)) (top (tx a)) (targ (tx a)),\<lbrace>t\<rbrace>\<rangle>)"
        using n2pr_subI n2pr_SucI n2pr_cpyI by auto
      then have nf: "n2pr (\<lambda>a t. opt_nth_enc (cargs a) (tx (tx a) - Suc \<langle>va (cargs (tx a)) (top (tx a)) (targ (tx a)),\<lbrace>t\<rbrace>\<rangle>) - 1)"
        using n2pr_cpxI n2pr_opt_nth_enc[of _ "\<lambda>x y. cargs x"] encode_nat_def n2pr_subI by simp
      have a: "n2pr (\<lambda>x y. \<lbrace>(y,x)\<rbrace>)" by auto
      have l: "n2pr (\<lambda>x y. tT (targ x))" by auto
      have "n2pr (\<lambda>x y.
        map_enc_capture (\<lambda>a t. opt_nth_enc (cargs a) (tx (tx a) - Suc \<langle>va (cargs (tx a)) (top (tx a)) (targ (tx a)),\<lbrace>t\<rbrace>\<rangle>) - 1)
        \<lbrace>(y, x)\<rbrace> (tT (targ x)))"
        using n2pr_map_enc_capture nf a l by auto
      then show "n2pr (\<lambda>x y. opr (cargs x) (top x) (targ x)
        (map_enc_capture (\<lambda>a t. opt_nth_enc (cargs a) (tx (tx a) - Suc \<langle>va (cargs (tx a)) (top (tx a)) (targ (tx a)),\<lbrace>t\<rbrace>\<rangle>) - 1)
        \<lbrace>(y, x)\<rbrace> (tT (targ x))))"
        using opr n2pr_cpxI n2pr_cpyI by auto
    qed
    show "n2pr (\<lambda>x y. \<langle>x,Suc y\<rangle>)" using n2pr_cpairI n2pr_Suc by auto
  qed
qed

lemma nb_store_dec: "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>v + tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>t :: trm\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
proof -
  fix v n op nb T
  fix t :: trm
  assume mem: "t \<in> set T"
  have "\<lbrace>t\<rbrace> + nb < \<lbrace>trmOpr op nb T\<rbrace>"
  proof (induction nb)
    case 0
    then show ?case by (simp add: arg_lt_op mem)
  next
    case (Suc nb)
    have "\<langle>Suc nb, \<lbrace>map trm_encode T\<rbrace>\<rangle> \<ge> Suc \<langle>nb, \<lbrace>map trm_encode T\<rbrace>\<rangle>" by (simp add: Suc_le_eq cpair_x_mono)
    then have "\<lbrace>trmOpr op (Suc nb) T\<rbrace> \<ge> Suc \<lbrace>trmOpr op nb T\<rbrace>"
      by (smt (verit, best) cpair_cpy_simp cpair_x_le cpair_y_le encode_trm_def lessI less_imp_le_nat not_less_eq_eq order_antisym trm_encode.simps(2))
    then show ?case using Suc.IH Suc.prems by linarith
  qed
  then have "\<langle>v + nb, \<lbrace>t\<rbrace>\<rangle> < \<langle>v, \<lbrace>trmOpr op nb T\<rbrace>\<rangle>" using cpair_sum_lt by simp
  then show "\<langle>v + tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>t\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>" using tnb_correct by presburger
qed

subsection "Specific functions on terms"

(* Replace all "leaves" of term as tree with v\<^sub>i
 * (useful for calculating upper bound in primrec proofs) *)
fun rep_vars where
  "rep_vars i (trmVar x) = trmVar i"
  | "rep_vars i (trmOpr op nb []) = trmVar i"
  | "rep_vars i (trmOpr op nb T) = trmOpr op nb (map (rep_vars (i+nb)) T)"

(* rep_vars_enc _ \<langle>i, t\<rangle> *)
definition rep_vars_enc where
  "rep_vars_enc \<equiv> primrec_trmf (\<lambda>_ i _. \<lbrace>trmVar i\<rbrace>)
                                (\<lambda>_ v t. v + tnb t)
                                (\<lambda>_ i t rec. if tT t = \<lbrace>[]::trm list\<rbrace>
                                                then \<lbrace>trmVar i\<rbrace>
                                                else \<langle>1, top t, tnb t, rec\<rangle>)"

lemma rep_vars_enc_correct: "cpx (rep_vars_enc c \<langle>i, \<lbrace>t :: trm\<rbrace>\<rangle> - 1) = \<lbrace>rep_vars i t\<rbrace>"
proof -
  have "cpx (rep_vars_enc \<lbrace>c\<rbrace> \<langle>\<lbrace>i\<rbrace>, \<lbrace>t :: trm\<rbrace>\<rangle> - 1) = \<lbrace>rep_vars i t\<rbrace>"
    unfolding rep_vars_enc_def
  proof (intro primrec_trmf_correctI, simp)
    show "\<And>v op nb T.
    (if tT \<lbrace>trmOpr op nb T\<rbrace> = \<lbrace>[]\<rbrace> then \<lbrace>trmVar \<lbrace>v\<rbrace>\<rbrace>
     else \<langle>1, top \<lbrace>trmOpr op nb T\<rbrace>, tnb \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>map (\<lambda>t. \<lbrace>rep_vars (v+tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>\<rangle>) =
    \<lbrace>rep_vars v (trmOpr op nb T)\<rbrace>"
    proof -
      fix v op nb T
      show "(if tT \<lbrace>trmOpr op nb T\<rbrace> = \<lbrace>[]\<rbrace> then \<lbrace>trmVar \<lbrace>v\<rbrace>\<rbrace>
              else \<langle>1, top \<lbrace>trmOpr op nb T\<rbrace>, tnb \<lbrace>trmOpr op nb T\<rbrace>, \<lbrace>map (\<lambda>t. \<lbrace>rep_vars (v+tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>\<rangle>) =
              \<lbrace>rep_vars v (trmOpr op nb T)\<rbrace>"
      proof (cases T)
        case Nil
        then show ?thesis using tT_correct by auto
      next
        case (Cons a list)
        have "\<lbrace>map (\<lambda>t. \<lbrace>rep_vars (v+tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace> = \<lbrace>map (\<lambda>t. rep_vars (v+nb) t) T\<rbrace>"
          using encode_map_encode tnb_correct by auto
        then have "\<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>map (\<lambda>t. \<lbrace>rep_vars (v+tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>\<rangle>
                = \<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>map (rep_vars (v+nb)) T\<rbrace>\<rangle>"
          by simp
        then have "\<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>map (\<lambda>t. \<lbrace>rep_vars (v+tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>\<rangle>
                = \<lbrace>rep_vars v (trmOpr op nb T)\<rbrace>"
          by (metis comp_apply cpair_cpy_simp encode_trm_def local.Cons rep_vars.simps(3) tT_correct tnb_correct top_correct trm_encode.simps(2))
        then show ?thesis using local.Cons tT_correct by force
      qed
    qed
    show "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>v+tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>t\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
      using nb_store_dec by auto
  qed
  then show ?thesis by simp
qed

lemma n2pr_rep_vars_enc: "n2pr rep_vars_enc"
  unfolding rep_vars_enc_def
  by (intro n2pr_primrec_trmf, auto)

lemma n2pr_rep_varsI [intro]: "n2pr i \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>rep_vars (i x y) (t x y)\<rbrace>)"
proof -
  assume i: "n2pr i" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  have "n2pr (\<lambda>x y. rep_vars_enc 0 \<langle>i x y, \<lbrace>t x y\<rbrace>\<rangle>)"
    using i t n2pr_Pair n2pr_comp_subI n2pr_rep_vars_enc by auto
  then have "n2pr (\<lambda>x y. cpx (rep_vars_enc 0 \<langle>i x y, \<lbrace>t x y\<rbrace>\<rangle> - 1))"
    using n2pr_cpxI n2pr_subI by auto
  then show ?thesis using rep_vars_enc_correct by simp
qed

lemma t_le_rep_vars_if: "\<And>i. \<lbrace>t\<rbrace> \<le> i \<Longrightarrow> \<lbrace>t\<rbrace> \<le> \<lbrace>rep_vars i t\<rbrace>"
proof (induction t)
  case (trmVar x)
  have "i \<le> \<lbrace>trmVar i\<rbrace>" unfolding encode_trm_def by simp
  then have "\<lbrace>trmVar x\<rbrace> \<le> \<lbrace>trmVar i\<rbrace>" using trmVar le_trans by auto
  then show ?case unfolding encode_trm_def by simp
next
  case (trmOpr op nb T)
  then show ?case
  proof (cases T)
    case Nil
    then have eq: "rep_vars i (trmOpr op nb T) = trmVar i" by simp
    have "i \<le> \<lbrace>trmVar i\<rbrace>" unfolding encode_trm_def by simp
    then have "\<lbrace>trmOpr op nb T\<rbrace> \<le> \<lbrace>trmVar i\<rbrace>" using trmOpr le_trans by auto
    then show ?thesis using eq by presburger
  next
    case (Cons a list)
    then have "\<And>t. t \<in> set T \<Longrightarrow> \<lbrace>t\<rbrace> \<le> \<lbrace>rep_vars (i+nb) t\<rbrace>"
    proof -
      fix t
      assume mem: "t \<in> set T"
      then have "\<lbrace>t\<rbrace> < \<lbrace>trmOpr op nb T\<rbrace>" using arg_lt_op by simp
      then have "\<lbrace>t\<rbrace> \<le> i+nb" using trmOpr.prems by fastforce
      then show "\<lbrace>t\<rbrace> \<le> \<lbrace>rep_vars (i+nb) t\<rbrace>" using trmOpr.IH mem by auto
    qed
    then have "\<lbrace>T\<rbrace> \<le> \<lbrace>map (rep_vars (i+nb)) T\<rbrace>" using encode_list_map_le by blast
    then show ?thesis by (simp add: local.Cons opr_le)
  qed
qed

(* trm_lift_enc n \<lbrace>(v, t)\<rbrace> *)
definition trm_lift_enc where
  "trm_lift_enc \<equiv> primrec_trmf (\<lambda>n v t. if tx t < v then \<lbrace>trmVar (tx t)\<rbrace> else \<lbrace>trmVar (n + tx t)\<rbrace>)
                                (\<lambda>n v t. v + tnb t)
                                (\<lambda>n v t rec. \<langle>1, top t, tnb t, rec\<rangle>)"

lemma trm_lift_enc_correct: "cpx (trm_lift_enc n \<langle>v, \<lbrace>t :: trm\<rbrace>\<rangle> - 1) = \<lbrace>lift v n t\<rbrace>"
proof -
  have "cpx (trm_lift_enc \<lbrace>n\<rbrace> \<langle>\<lbrace>v\<rbrace>, \<lbrace>t :: trm\<rbrace>\<rangle> - 1) = \<lbrace>lift v n t\<rbrace>"
    unfolding trm_lift_enc_def
  proof
    show "\<And>v x. (if tx \<lbrace>trmVar x\<rbrace> < \<lbrace>v\<rbrace> then \<lbrace>trmVar (tx \<lbrace>trmVar x\<rbrace>)\<rbrace> else \<lbrace>trmVar (\<lbrace>n\<rbrace> + tx \<lbrace>trmVar x\<rbrace>)\<rbrace>)
          = \<lbrace>lift v n (trmVar x)\<rbrace>"
      by (simp add: add.commute encode_trm_def lift_trm_eq)
    show "\<And>v op nb T. \<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>map (\<lambda>t. \<lbrace>lift (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) n t\<rbrace>) T\<rbrace>\<rangle> = \<lbrace>lift v n (trmOpr op nb T)\<rbrace>"
    proof -
      fix v op nb T
      have "\<lbrace>map (\<lambda>t. \<lbrace>lift (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) n t\<rbrace>) T\<rbrace> = \<lbrace>map (\<lambda>t. lift (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) n t) T\<rbrace>"
        using encode_map_encode by blast
      then have "\<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>map (\<lambda>t. \<lbrace>lift (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) n t\<rbrace>) T\<rbrace>\<rangle>  = \<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>map (lift (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) n) T\<rbrace>\<rangle>"
        by simp
      then show "\<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>map (\<lambda>t. \<lbrace>lift (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) n t\<rbrace>) T\<rbrace>\<rangle> = \<lbrace>lift v n (trmOpr op nb T)\<rbrace>"
        by (metis (lifting) ext encode_list_nat encode_trm_def lift_trm_eq tnb_correct top_correct trm_encode.simps(2) trm_lift.simps(2))
    qed
    show "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>v + tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>t :: trm\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
      using nb_store_dec .
  qed
  then show ?thesis by simp
qed

lemma n2pr_trm_lift_enc: "n2pr trm_lift_enc"
  unfolding trm_lift_enc_def
  by (intro n2pr_primrec_trmf, auto)

lemma n2pr_lift_trmI [intro!]: "n2pr (\<lambda>x y. \<lbrace>\<Gamma> x y :: trm\<rbrace>) \<Longrightarrow> n2pr n \<Longrightarrow> n2pr v \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>lift (v x y) (n x y) (\<Gamma> x y)\<rbrace>)"
proof -
  assume \<Gamma>: "n2pr (\<lambda>x y. \<lbrace>\<Gamma> x y :: trm\<rbrace>)" and n: "n2pr n" and v: "n2pr v"
  have "n2pr (\<lambda>x y. (trm_lift_enc (n x y) \<langle>v x y, \<lbrace>\<Gamma> x y\<rbrace>\<rangle>))"
    using \<Gamma> n v n2pr_Pair n2pr_comp_subI[of trm_lift_enc] n2pr_trm_lift_enc \<Gamma> n2pr_cpxI by auto
  then have "n2pr (\<lambda>x y. cpx (trm_lift_enc (n x y) \<langle>v x y, \<lbrace>\<Gamma> x y\<rbrace>\<rangle> - 1))"
    using n2pr_cpxI n2pr_subI by auto
  then show ?thesis using trm_lift_enc_correct by simp
qed

lemma n2pr_trm_option_lift [intro!]: "n2pr v \<Longrightarrow> n2pr n \<Longrightarrow>
                                      n2pr (\<lambda>x y. \<lbrace>\<Gamma> x y :: trm option\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>trm_option_lift (v x y) (n x y) (\<Gamma> x y)\<rbrace>)"
proof -
  assume v: "n2pr v" and n: "n2pr n" and \<Gamma>: "n2pr (\<lambda>x y. \<lbrace>\<Gamma> x y :: trm option\<rbrace>)"
  let ?f = "\<lambda>x y. if \<lbrace>\<Gamma> x y\<rbrace> = 0 then 0 else Suc (cpx (trm_lift_enc (n x y) \<langle>v x y, \<lbrace>\<Gamma> x y\<rbrace> - 1\<rangle> - 1))"
  have correct: "\<And>x y. ?f x y = \<lbrace>trm_option_lift (v x y) (n x y) (\<Gamma> x y)\<rbrace>"
  proof -
    fix x y
    show "?f x y = \<lbrace>trm_option_lift (v x y) (n x y) (\<Gamma> x y)\<rbrace>"
    proof (cases "\<Gamma> x y")
      case None
      then show ?thesis by (simp add: encode_option_def)
    next
      case (Some t)
      then have "\<lbrace>\<Gamma> x y\<rbrace> > 0" by (simp add: encode_option_def)
      then have "?f x y = Suc (cpx (trm_lift_enc (n x y) \<langle>v x y, \<lbrace>\<Gamma> x y\<rbrace> - 1\<rangle> - 1))"
        by simp
      also have "... = Suc (cpx (trm_lift_enc (n x y) \<langle>v x y, \<lbrace>t\<rbrace>\<rangle> - 1))" by (metis Some encode_option_unwrap)
      also have "... = Suc \<lbrace>lift (v x y) (n x y) t\<rbrace>" using trm_lift_enc_correct by simp
      also have "... = \<lbrace>Some (lift (v x y) (n x y) t)\<rbrace>" by (simp add: encode_option_def)
      finally show ?thesis by (simp add: Some lift_trm_eq)
    qed
  qed
  have "n2pr (\<lambda>x y. \<langle>v x y, \<lbrace>\<Gamma> x y\<rbrace> - 1\<rangle>)"
    using v \<Gamma> n2pr_Pair by auto
  then have "n2pr (\<lambda>x y. trm_lift_enc (n x y) \<langle>v x y, \<lbrace>\<Gamma> x y\<rbrace> - 1\<rangle>)"
    using n2pr_trm_lift_enc n n2pr_comp_subI by blast
  then have "n2pr (\<lambda>x y. Suc (cpx (trm_lift_enc (n x y) \<langle>v x y, \<lbrace>\<Gamma> x y\<rbrace> - 1\<rangle> - 1)))" by auto
  then have "n2pr ?f" using n2pr_if n2pr_eqI \<Gamma> by auto
  then show ?thesis using correct by simp
qed

definition trm_option_lift_enc :: n2f where
  "trm_option_lift_enc nb \<Gamma> \<equiv> if \<Gamma> = 0 then 0 else Suc (cpx (trm_lift_enc nb \<langle>0, \<Gamma> - 1\<rangle> - 1))"

lemma trm_option_lift_enc_correct: "trm_option_lift_enc nb \<lbrace>\<Gamma>\<rbrace> = \<lbrace>trm_option_lift 0 nb \<Gamma>\<rbrace>"
proof (cases \<Gamma>)
  case None
  then show ?thesis by (simp add: encode_option_def trm_option_lift_enc_def)
next
  case (Some t)
  then have "\<lbrace>\<Gamma>\<rbrace> > 0" by (simp add: encode_option_def)
  then have "trm_option_lift_enc nb \<lbrace>\<Gamma>\<rbrace> = Suc (cpx (trm_lift_enc nb \<langle>0, \<lbrace>\<Gamma>\<rbrace> - 1\<rangle> - 1))"
    unfolding trm_option_lift_enc_def by simp
  also have "... = Suc (cpx (trm_lift_enc nb \<langle>0, \<lbrace>t\<rbrace>\<rangle> - 1))" by (metis Some encode_option_unwrap)
  also have "... = Suc \<lbrace>lift 0 nb t\<rbrace>" using trm_lift_enc_correct by simp
  also have "... = \<lbrace>Some (lift 0 nb t)\<rbrace>" by (simp add: encode_option_def)
  finally show ?thesis by (simp add: Some lift_trm_eq)
qed

lemma n2pr_trm_option_lift_enc: "n2pr trm_option_lift_enc"
proof -
  have "n2pr (\<lambda>nb \<Gamma>. \<langle>0, \<Gamma> - 1\<rangle>)" by auto
  then have "n2pr (\<lambda>nb \<Gamma>. trm_lift_enc nb \<langle>0, \<Gamma> - 1\<rangle>)"
    using n2pr_trm_lift_enc n2pr_comp_subI[of trm_lift_enc] n2pr_projL by blast
  then have f: "n2pr (\<lambda>nb \<Gamma>. Suc (cpx (trm_lift_enc nb \<langle>0, \<Gamma> - 1\<rangle> - 1)))" by auto
  have t: "n2pr (\<lambda>_ _. 0)" by auto
  have "n2pr (\<lambda>nb \<Gamma>. \<lbrace>\<Gamma> = 0\<rbrace>)" using n2pr_projR n2pr_eqI by auto
  then show ?thesis unfolding trm_option_lift_enc_def using n2pr_if[of "\<lambda>nb \<Gamma>. \<Gamma> = 0"] f t by blast
qed

(* XXX fix definition *)
definition trm_subm_lift_enc :: "n2f \<Rightarrow> n2f" where
  "trm_subm_lift_enc M nb t \<equiv> if cpx t = 0
                               then if cpy t < nb then 0 else trm_option_lift_enc nb (M 0 \<lbrace>trmVar (cpy t - nb)\<rbrace>)
                               else trm_option_lift_enc nb (M 0 t)"

lemma trm_subm_lift_enc_correct: "\<forall>x. Mf 0 \<lbrace>x\<rbrace> = \<lbrace>M x\<rbrace> \<Longrightarrow> trm_subm_lift_enc Mf nb \<lbrace>t\<rbrace> = \<lbrace>subm_lift nb M t\<rbrace>"
  oops (*
proof -
  assume Mf: "\<forall>x. Mf 0 \<lbrace>x\<rbrace> = \<lbrace>M x\<rbrace>"
  show "trm_subm_lift_enc Mf nb \<lbrace>t\<rbrace> = \<lbrace>subm_lift nb M t\<rbrace>"
  proof (cases t)
    case (trmVar x)
    then have "cpx \<lbrace>t\<rbrace> = 0" by (simp add: encode_trm_def)
    then have eval: "trm_subm_lift_enc Mf nb \<lbrace>t\<rbrace> = (if cpy \<lbrace>t\<rbrace> < nb then 0 else trm_option_lift_enc nb (Mf 0 \<lbrace>trmVar (cpy \<lbrace>t\<rbrace> - nb)\<rbrace>))"
      unfolding trm_subm_lift_enc_def by simp
    show ?thesis
    proof (cases "x < nb")
      case True
      then show ?thesis by (simp add: encode_option_def encode_trm_def trmVar trm_subm_lift_enc_def)
    next
      case False
      then have "trm_subm_lift_enc Mf nb \<lbrace>t\<rbrace> = trm_option_lift_enc nb (Mf 0 \<lbrace>trmVar (x - nb)\<rbrace>)"
        using encode_trm_def eval trmVar by auto
      then show ?thesis by (simp add: False Mf trmVar trm_option_lift_enc_correct)
    qed
  next
    case (trmOpr op b T)
    then have "trm_subm_lift_enc Mf nb \<lbrace>t\<rbrace> = trm_option_lift_enc nb (Mf 0 \<lbrace>t\<rbrace>)"
      by (simp add: encode_trm_def trm_subm_lift_enc_def)
    then show ?thesis by (simp add: Mf trmOpr trm_option_lift_enc_correct)
  qed
qed
*)

lemma n2pr_trm_subm_lift_enc: "n2pr (\<lambda>x y. \<lbrace>Mf x y\<rbrace>) \<Longrightarrow> n2pr (trm_subm_lift_enc Mf)"
proof -
  assume Mf: "n2pr (\<lambda>x y. \<lbrace>Mf x y\<rbrace>)"
  have c: "n2pr (\<lambda>nb t. \<lbrace>cpy t < nb\<rbrace>)" using n2pr_ltI n2pr_cpyI by auto
  have t: "n2pr (\<lambda>nb t. 0)" by auto
  have "n2pr (\<lambda>nb t. \<lbrace>trmVar (cpy t - nb)\<rbrace>)"
    using n2pr_trmVarI n2pr_cpyI n2pr_subI n2pr_projL by auto
  then have "n2pr (\<lambda>nb t. Mf 0 \<lbrace>trmVar (cpy t - nb)\<rbrace>)"
    using Mf n2pr_comp_subI[of Mf] by auto
  then have f: "n2pr (\<lambda>nb t. trm_option_lift_enc nb (Mf 0 \<lbrace>trmVar (cpy t - nb)\<rbrace>))"
    using n2pr_trm_option_lift_enc n2pr_comp_subI[of trm_option_lift_enc] n2pr_projL by auto
  have t: "n2pr (\<lambda>nb t. if cpy t < nb then 0 else trm_option_lift_enc nb (Mf 0 \<lbrace>trmVar (cpy t - nb)\<rbrace>))"
    using c t f n2pr_if by simp
  have "n2pr (\<lambda>nb t. Mf 0 t)"
    using Mf by auto
  then have f: "n2pr (\<lambda>nb t. trm_option_lift_enc nb (Mf 0 t))"
    using n2pr_trm_option_lift_enc n2pr_comp_subI[of trm_option_lift_enc] by auto
  have c: "n2pr (\<lambda>nb t. \<lbrace>cpx t = 0\<rbrace>)" using n2pr_eqI n2pr_cpxI by auto
  show ?thesis unfolding trm_subm_lift_enc_def using n2pr_if c t f by simp
qed

lemma n2pr_trm_subm_lift [intro!]: "n2pr nb \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>Mf x y\<rbrace>) \<Longrightarrow> \<forall>x. Mf 0 \<lbrace>x\<rbrace> = \<lbrace>M x\<rbrace> \<Longrightarrow>
                                    n2pr (\<lambda>x y. \<lbrace>\<Gamma> x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>subm_lift (nb x y) M (\<Gamma> x y)\<rbrace>)"
  oops (*
proof -
  assume nb: "n2pr nb" and Mf: "n2pr (\<lambda>x y. \<lbrace>Mf x y\<rbrace>)" and Mf_correct: "\<forall>x. Mf 0 \<lbrace>x\<rbrace> = \<lbrace>M x\<rbrace>"
    and \<Gamma>: "n2pr (\<lambda>x y. \<lbrace>\<Gamma> x y\<rbrace>)"
  have correct: "\<And>x y. trm_subm_lift_enc Mf (nb x y) \<lbrace>\<Gamma> x y\<rbrace> = \<lbrace>subm_lift (nb x y) M (\<Gamma> x y)\<rbrace>"
    using trm_subm_lift_enc_correct Mf_correct by blast
  have "n2pr (\<lambda>x y. trm_subm_lift_enc Mf (nb x y) \<lbrace>\<Gamma> x y\<rbrace>)"
    using n2pr_trm_subm_lift_enc Mf n2pr_comp_subI[of "trm_subm_lift_enc Mf"] nb \<Gamma> by simp
  then show ?thesis using correct by simp
qed
*)

fun height :: "trm \<Rightarrow> nat" where
  "height (trmVar _) = 1" |
  "height (trmOpr _ _ T) = Suc (foldr max (map height T) 0)"

definition height_enc :: "nat \<Rightarrow> nat" where
  "height_enc t \<equiv> cpx (primrec_trmf (\<lambda>_ _ _. 1) (\<lambda>_ _ _. 0) (\<lambda>_ _ _ T. Suc (foldr_enc max T 0)) \<lbrace>0::nat\<rbrace> \<langle>\<lbrace>0::nat\<rbrace>, t\<rangle> - 1)"

lemma height_enc_correct: "height_enc \<lbrace>t\<rbrace> = height t"
proof -
  let ?f = "\<lambda>c v t. height t"
  have "height_enc \<lbrace>t\<rbrace> = \<lbrace>?f 0 0 t\<rbrace>"
    unfolding height_enc_def
  proof (intro primrec_trmf_correctI[of _ 0 ?f _ _ 0 t])
    show "\<And>v x. 1 = \<lbrace>height (trmVar x)\<rbrace>" by simp
    show "\<And>v op nb T. Suc (foldr_enc max \<lbrace>map (\<lambda>t. \<lbrace>height t\<rbrace>) T\<rbrace> 0) = \<lbrace>height (trmOpr op nb T)\<rbrace>"
    proof -
      fix v op nb T
      have "\<And>x y z. (max (y::nat) \<circ> max x) z = (max x \<circ> max y) z"
        by (cases "x < z", cases "y < x", auto)
      then have max_comm: "\<And>x y. (max (y::nat) \<circ> max x) = (max x \<circ> max y)" by blast
      have "foldr_enc max \<lbrace>map height T\<rbrace> 0 = foldr max (map height T) 0" by (metis encode_nat_def foldr_enc_correct)
      then show "(\<lambda>_ _ _ T. Suc (foldr_enc max T 0)) 0 v \<lbrace>trmOpr op nb T\<rbrace> \<lbrace>map (\<lambda>t. \<lbrace>height t\<rbrace>) T\<rbrace> = \<lbrace>height (trmOpr op nb T)\<rbrace>"
        by (simp add: foldr_fold max_comm)
    qed
    show "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>0,\<lbrace>t\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
      by (metis add_less_mono arg_lt_op cpair_sum_lt le_zero_eq linorder_not_le nat_add_left_cancel_less)
  qed
  then show ?thesis by simp
qed

lemma n2pr_height_enc: "n2pr t \<Longrightarrow> n2pr (\<lambda>x y. height_enc (t x y))"
proof -
  assume t: "n2pr t"
  let ?f = "primrec_trmf (\<lambda>_ _ _. 1) (\<lambda>_ _ _. 0) (\<lambda>_ _ _ T. Suc (foldr_enc max T 0))"
  have "n2pr ?f"
    by (intro n2pr_primrec_trmf, auto simp add: n2pr_foldr_enc n2pr_max)
  then have "n2pr (\<lambda>x y. ?f 0 \<langle>0, t x y\<rangle>)" using n2pr_comp_subI[of ?f] t n2pr_cpairI by auto
  then show ?thesis
    unfolding height_enc_def using n2pr_cpxI n2pr_subI by auto
qed

lemma foldr_max: "(x::nat) \<in> set xs \<Longrightarrow> x \<le> foldr max xs 0"
proof (induction xs, simp)
  fix a :: nat
  fix xs :: "nat list"
  assume ih: "x \<in> set xs \<Longrightarrow> x \<le> foldr max xs 0" and mem: "x \<in> set (a#xs)"
  then show "x \<le> foldr max (a#xs) 0"
  proof (cases "x = a")
    case True
    have "foldr max (a#xs) 0 = max a (foldr max xs 0)" by simp
    then show ?thesis using True by force
  next
    case False
    then have "x \<in> set xs" using mem by simp
    then have "x \<le> foldr max xs 0" using ih by auto
    then show ?thesis using ih by simp
  qed
qed

lemma height_child: "t \<in> set T \<Longrightarrow> height (trmOpr op nb T) > (height t)"
proof -
  assume "t \<in> set T"
  then have "height t \<in> set (map height T)"
    by auto
  then have "height t \<le> foldr max (map height T) 0" using foldr_max by blast
  then show "height (trmOpr op nb T) > height t" by simp
qed

definition trm_free_enc :: n2f where
  "trm_free_enc \<equiv> primrec_trmf (\<lambda>_ v t. \<lbrace>v = tx t\<rbrace>)
                                (\<lambda>_ v t. v + tnb t)
                                (\<lambda>c v t T. \<lbrace>foldr_enc (+) T 0 > 0\<rbrace>)"

lemma sum_gt_0: "1 \<in> set T \<Longrightarrow> foldr (+) T (0::nat) > 0"
  by (induction T, auto)
lemma sum_eq_0: "\<And>T. (set T = {0}) \<Longrightarrow> foldr (+) T (0::nat) = 0"
proof -
  fix T
  show "(set T = {0}) \<Longrightarrow> foldr (+) T (0::nat) = 0"
  proof (induction T)
    case Nil
    then show ?case by simp
  next
    case (Cons a T)
    then have "a=0" by simp
    then show ?case
      by (metis Cons.IH Cons.prems add_cancel_right_right empty_iff encode_nat_def encode_nat_id fold.simps(1) fold_plus_sum_list_rev foldr.simps(1,2) id_comp insert_absorb insert_iff list.simps(15) list_encode.cases)
  qed
qed

lemma "X \<noteq> {} \<Longrightarrow> (\<forall>x \<in> X. x = a) \<Longrightarrow> X = {a}"
  by auto

lemma trm_free_enc_correct: "cpx (trm_free_enc \<lbrace>c\<rbrace> \<langle>\<lbrace>i\<rbrace>, \<lbrace>t\<rbrace>\<rangle> - 1) = \<lbrace>trm_free i t\<rbrace>"
  unfolding trm_free_enc_def
proof (intro primrec_trmf_correctI, simp add: encode_trm_def)
  show "\<And>v op nb T. \<lbrace>0 < foldr_enc (+) \<lbrace>map (\<lambda>t. \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace> 0\<rbrace> =
                    \<lbrace>trm_free v (trmOpr op nb T)\<rbrace>"
  proof -
    fix v op nb T
    show "\<lbrace>0 < foldr_enc (+) \<lbrace>map (\<lambda>t. \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace> 0\<rbrace> =
          \<lbrace>trm_free v (trmOpr op nb T)\<rbrace>"
    proof (cases "trm_free v (trmOpr op nb T)")
      case True
      then obtain t where t: "t \<in> set T \<and> trm_free (v+nb) t" using trm_free_opr by blast
      then have "\<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace> = 1"
        using encode_bool_true tnb_correct by auto
      then have "foldr (+) (map (\<lambda>t. \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T) 0 > 0"
        by (metis mem_map sum_gt_0 t)
      then show ?thesis by (smt (verit, best) True encode_nat_id foldr_enc_correct id_def)
    next
      case False
      then have "foldr (+) (map (\<lambda>t. \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T) 0 = 0"
      proof (cases T)
        case Nil
        then show ?thesis by simp
      next
        case (Cons a list)
        then have nonempty: "set (map (\<lambda>t. \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T) \<noteq> {}"
          by blast
        have "\<And>t. t \<in> set T \<Longrightarrow> \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace> = 0"
          using False tnb_correct trm_free_opr by auto
        then have "\<And>t. t \<in> set (map (\<lambda>t. \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T) \<Longrightarrow> t = 0"
          by force
        then have "set (map (\<lambda>t. \<lbrace>trm_free (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T) = {0}"
          using nonempty by (smt (z3) equals0I insertI1 insert_absorb insert_commute mk_disjoint_insert)
        then show ?thesis using sum_eq_0 by presburger
      qed
      then show ?thesis
        by (smt (verit, ccfv_threshold) False encode_nat_def foldr_enc_correct order_less_irrefl)
    qed
  qed
  show "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>v + tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>t\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
    using nb_store_dec by blast
qed

lemma n2pr_trm_free_enc: "n2pr trm_free_enc"
  unfolding trm_free_enc_def
  by (intro n2pr_primrec_trmf, auto simp add: n2pr_foldr_enc)

lemma n2pr_trm_free: "n2pr i \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>trm_free (i x y) (t x y)\<rbrace>)"
proof -
  assume i: "n2pr i" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  have correct: "\<And>x y. cpx (trm_free_enc \<lbrace>0\<rbrace> \<langle>\<lbrace>i x y\<rbrace>, \<lbrace>t x y\<rbrace>\<rangle> - 1) = \<lbrace>trm_free (i x y) (t x y)\<rbrace>"
    using trm_free_enc_correct by simp
  have "n2pr (\<lambda>x y. cpx (trm_free_enc \<lbrace>0\<rbrace> \<langle>\<lbrace>i x y\<rbrace>, \<lbrace>t x y\<rbrace>\<rangle> - 1))"
  proof -
    have "n2pr (\<lambda>x y. trm_free_enc \<lbrace>0\<rbrace> \<langle>\<lbrace>i x y\<rbrace>, \<lbrace>t x y\<rbrace>\<rangle>)"
      using n2pr_trm_free_enc t i n2pr_cpairI n2pr_comp_subI[of trm_free_enc] by auto
    then show "n2pr (\<lambda>x y. cpx (trm_free_enc \<lbrace>0\<rbrace> \<langle>\<lbrace>i x y\<rbrace>, \<lbrace>t x y\<rbrace>\<rangle> - 1))"
      using n2pr_cpxI n2pr_subI by fastforce
  qed
  then show ?thesis using correct by (metis (no_types, lifting) ext)
qed

(* nb is a delayed lift so that we can ensure variable arguments
 * strictly decreasing *)
definition trm_subm_enc :: "n2f" where
  "trm_subm_enc \<equiv> primrec_trmf (\<lambda>c v t. if tx t = cpy c + v then cpx (trm_lift_enc v \<langle>0, cpx c\<rangle> - 1) else t)
                                (\<lambda>c v t. v + tnb t)
                                (\<lambda>c v t T. \<langle>1, top t, tnb t, T\<rangle>)"

lemma trm_subm_enc_correct: "cpx (trm_subm_enc \<langle>\<lbrace>a\<rbrace>, i\<rangle> \<langle>0, \<lbrace>t::trm\<rbrace>\<rangle> - 1) = \<lbrace>[i \<mapsto> a] \<downharpoonright> t\<rbrace>"
proof -
  let ?f = "\<lambda>c v t. [snd c + v \<mapsto> trm_lift 0 v (fst c)] \<downharpoonright> (t::trm)"
  have "\<And>nb. cpx (trm_subm_enc \<lbrace>(a,i)\<rbrace> \<langle>\<lbrace>nb\<rbrace>, \<lbrace>t\<rbrace>\<rangle> - 1) = \<lbrace>?f (a,i) nb t\<rbrace>"
  proof -
    fix nb
    show "cpx (trm_subm_enc \<lbrace>(a,i)\<rbrace> \<langle>\<lbrace>nb\<rbrace>, \<lbrace>t\<rbrace>\<rangle> - 1) = \<lbrace>?f (a,i) nb t\<rbrace>"
      unfolding trm_subm_enc_def
    proof (intro primrec_trmf_correctI[of _ "(a,i)" ?f _ _ nb t])
      show "\<And>v x. (if tx \<lbrace>trmVar x\<rbrace> = tx \<lbrace>(a, i)\<rbrace> + \<lbrace>v\<rbrace> then cargs (trm_lift_enc \<lbrace>v\<rbrace> \<langle>0,cargs \<lbrace>(a, i)\<rbrace>\<rangle> - 1) else \<lbrace>trmVar x\<rbrace>) =
        \<lbrace>[snd (a, i) + v \<mapsto> trm_lift 0 v (fst (a, i))] \<downharpoonright> (trmVar x)\<rbrace>"
      proof -
        fix v x :: nat
        have simpl: "(if tx \<lbrace>trmVar x\<rbrace> = cpy \<lbrace>(a,i)\<rbrace> + \<lbrace>v\<rbrace> then cpx (trm_lift_enc \<lbrace>v\<rbrace> \<langle>0, cpx \<lbrace>(a,i)\<rbrace>\<rangle> - 1) else \<lbrace>trmVar x\<rbrace>)
          = (if tx \<lbrace>trmVar x\<rbrace> = i + \<lbrace>v\<rbrace> then cpx (trm_lift_enc \<lbrace>v\<rbrace> \<langle>0, \<lbrace>a\<rbrace>\<rangle> - 1) else \<lbrace>trmVar x\<rbrace>)"
          by (simp add: encode_prod_def)
        show "(if tx \<lbrace>trmVar x\<rbrace> = cpy \<lbrace>(a,i)\<rbrace> + \<lbrace>v\<rbrace> then cpx (trm_lift_enc \<lbrace>v\<rbrace> \<langle>0, cpx \<lbrace>(a,i)\<rbrace>\<rangle> - 1) else \<lbrace>trmVar x\<rbrace>) = \<lbrace>?f (a,i) v (trmVar x)\<rbrace>"
        proof (cases "x = i + \<lbrace>v\<rbrace>")
          case True
          then show ?thesis using encode_trm_def lift_trm_eq trm_lift_enc_correct simpl by auto
        next
          case False
          then show ?thesis using encode_trm_def simpl subm_trm_not_free by auto
        qed
      qed
      show "\<And>v op nb T. \<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,
        \<lbrace>map (\<lambda>t. \<lbrace>[snd (a, i) + (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) \<mapsto> trm_lift 0 (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) (fst (a, i))] \<downharpoonright> t\<rbrace>) T\<rbrace>\<rangle> =
        \<lbrace>[snd (a, i) + v \<mapsto> trm_lift 0 v (fst (a, i))] \<downharpoonright> trmOpr op nb T\<rbrace>"
      proof -
        fix v op nb T
        have "?f (a,i) v (trmOpr op nb T) = trmOpr op nb (map (trm_subm (subm_lift nb [i + v \<mapsto> trm_lift 0 v a])) T)"
          by (simp add: subm_trm_def)
        also have "... = trmOpr op nb (map (trm_subm [i + v + nb \<mapsto> trm_lift 0 nb (trm_lift 0 v a)]) T)"
          using var_subm_lift using subm_trm_def by force
        finally have feval: "?f (a,i) v (trmOpr op nb T) = trmOpr op nb (map (trm_subm [i + v + nb \<mapsto> trm_lift 0 (v + nb) a]) T)"
          using trm_lift_lift by (simp add: add.commute)

        have "(\<lambda>c v t T. \<langle>1, top t, tnb t, T\<rangle>) \<langle>\<lbrace>a\<rbrace>,i\<rangle> \<lbrace>v\<rbrace> \<lbrace>trmOpr op nb T\<rbrace> \<lbrace>map (\<lambda>t. \<lbrace>?f (a,i) (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>
          = \<langle>1, op, nb, \<lbrace>map (\<lambda>t. \<lbrace>?f (a,i) (v + nb) t\<rbrace>) T\<rbrace>\<rangle>"
          using tnb_correct top_correct by force
        also have "... = \<langle>1, op, nb, \<lbrace>(map (?f (a,i) (v + nb)) T)\<rbrace>\<rangle>"
          by (simp add: encode_map_encode)
        also have "... = \<lbrace>trmOpr op nb (map (?f (a,i) (v + nb)) T)\<rbrace>"
          by (metis comp_def cpair_cpy encode_trm_def tT_correct trm_encode.simps(2))
        finally show "(\<lambda>c v t T. \<langle>1, top t, tnb t, T\<rangle>) \<langle>\<lbrace>a\<rbrace>,i\<rangle> \<lbrace>v\<rbrace> \<lbrace>trmOpr op nb T\<rbrace> \<lbrace>map (\<lambda>t. \<lbrace>?f (a,i) (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) t\<rbrace>) T\<rbrace>
          = \<lbrace>?f (a,i) v (trmOpr op nb T)\<rbrace>"
          by (smt (verit, best) add.commute map_eq_conv subm_trm_def trm_subm.simps(2) var_subm_lift subm_lift_lift)
      qed
      show "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>v + tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>t\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
        using nb_store_dec .
    qed
  qed
  then show ?thesis by (simp add: encode_prod_def)
qed

lemma n2pr_trm_subm_enc: "n2pr trm_subm_enc"
  unfolding trm_subm_enc_def
  by (intro n2pr_primrec_trmf, auto simp add: n2pr_trm_lift_enc)

lemma n2pr_subm1I [intro!]: "n2pr (\<lambda>x y. \<lbrace>i x y :: var\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y :: trm\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>b x y :: trm\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>[i x y\<mapsto>a x y] \<downharpoonright> b x y\<rbrace>)"
proof -
  assume i: "n2pr (\<lambda>x y. \<lbrace>i x y :: var\<rbrace>)" and a: "n2pr (\<lambda>x y. \<lbrace>a x y :: trm\<rbrace>)" and b: "n2pr (\<lambda>x y. \<lbrace>b x y :: trm\<rbrace>)"
  have correct: "\<And>x y. cpx (trm_subm_enc \<langle>\<lbrace>a x y\<rbrace>, i x y\<rangle> \<langle>0, \<lbrace>b x y\<rbrace>\<rangle> - 1) = \<lbrace>[i x y \<mapsto> a x y] \<downharpoonright> b x y\<rbrace>"
    using trm_subm_enc_correct by simp
  have "n2pr (\<lambda>x y. cpx (trm_subm_enc \<langle>\<lbrace>a x y\<rbrace>, i x y\<rangle> \<langle>0, \<lbrace>b x y\<rbrace>\<rangle> - 1))"
  proof -
    have "n2pr (\<lambda>x y. trm_subm_enc \<langle>\<lbrace>a x y\<rbrace>, i x y\<rangle> \<langle>0, \<lbrace>b x y\<rbrace>\<rangle>)"
      using n2pr_trm_subm_enc a i b n2pr_cpairI n2pr_comp_subI[of trm_subm_enc] by auto
    then show "n2pr (\<lambda>x y. cpx (trm_subm_enc \<langle>\<lbrace>a x y\<rbrace>, i x y\<rangle> \<langle>0, \<lbrace>b x y\<rbrace>\<rangle> - 1))"
      using n2pr_cpxI n2pr_subI by auto
  qed
  then show ?thesis using correct by simp
qed

lemma n2pr_sub1: "n2pr i \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t' x y::trm\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y::trm\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>[i x y\<Zpinj>t' x y](t x y)\<rbrace>)"
proof -
  assume i: "n2pr i" and t': "n2pr (\<lambda>x y. \<lbrace>t' x y\<rbrace>)" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  let ?f = "\<lambda>x y. \<lbrace>[i x y \<mapsto> t' x y]\<downharpoonright>t x y\<rbrace>"
  have pr: "n2pr ?f" using n2pr_subm1I i t' t by auto
  have "\<And>x y. ?f x y = \<lbrace>trm_sub1 (i x y) (t' x y) (t x y)\<rbrace>" using trm_sub1_eq_subm sub1_trm_eq by presburger
  then show ?thesis using pr trm_sub1_eq_subm by presburger
qed

lemma n2pr_subm_to_subl: "n2pr (\<lambda>x y. Mf x y) \<Longrightarrow> (\<forall>t. Mf 0 \<lbrace>t\<rbrace> = \<lbrace>M t\<rbrace>) \<Longrightarrow> n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>subm_to_subl M (n x y)\<rbrace>)"
proof -
  assume Mf: "n2pr (\<lambda>x y. Mf x y)" and Mf_correct: "\<forall>t. Mf 0 \<lbrace>t\<rbrace> = \<lbrace>M t\<rbrace>" and n: "n2pr n"
  let ?nf = "\<lambda>x _. if Mf 0 x = 0 then \<lbrace>trmVar x\<rbrace> else Mf 0 x - 1"
  show "n2pr (\<lambda>x y. \<lbrace>subm_to_subl M (n x y)\<rbrace>)"
    unfolding subm_to_subl_def
  proof (intro n2pr_map)
    have c: "n2pr (\<lambda>x _. \<lbrace>Mf 0 \<lbrace>x\<rbrace> = 0\<rbrace>)"
      unfolding encode_trm_def
      using Mf n2pr_eqI[of "\<lambda>x y. Mf 0 \<lbrace>trmVar x\<rbrace>" "\<lambda>x y. 0"] by auto
    have t: "n2pr (\<lambda>x _. \<lbrace>trmVar x\<rbrace>)" unfolding encode_trm_def by auto
    have f: "n2pr (\<lambda>x _. Mf 0 x - 1)"
      unfolding encode_trm_def
      using n2pr_subI[of "\<lambda>x y. Mf 0 \<lbrace>trmVar x\<rbrace>" "\<lambda>x y. 1"] Mf by auto
    show "n2pr ?nf" using n2pr_if c t f by auto
    show "\<forall>a. ?nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>case M a of None \<Rightarrow> trmVar a | Some t \<Rightarrow> t\<rbrace>"
    proof
      fix a
      show "?nf \<lbrace>a\<rbrace> \<lbrace>a\<rbrace> = \<lbrace>case M a of None \<Rightarrow> trmVar a | Some t \<Rightarrow> t\<rbrace>"
      proof (cases "M a")
        case None
        then have "Mf 0 \<lbrace>a\<rbrace> = \<lbrace>None::trm option\<rbrace>" using Mf_correct by auto
        then show ?thesis by (simp add: None encode_option_def)
      next
        case (Some b)
        then have "Mf 0 \<lbrace>a\<rbrace> \<noteq> 0" by (metis Mf_correct encode_option_def nat.simps(3) option.simps(5))
        then show ?thesis using Mf_correct Some encode_option_unwrap by auto
      qed
    qed
    show "n2pr (\<lambda>x y. \<lbrace>[0..<n x y]\<rbrace>)" using n2pr_upt n by auto
  qed
qed

lemma n2pr_trm_subl_lift: "n2pr (\<lambda>x y. \<lbrace>M x y\<rbrace>) \<Longrightarrow> n2pr nb \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>subl_lift (nb x y) (M x y)\<rbrace>)"
proof -
  assume M: "n2pr (\<lambda>x y. \<lbrace>M x y\<rbrace>)" and nb: "n2pr nb"
  show "n2pr (\<lambda>x y. \<lbrace>subl_lift (nb x y) (M x y)\<rbrace>)"
    unfolding subl_lift_def
  proof (intro n2pr_append)
    have "n2pr (\<lambda>x y. \<lbrace>trmVar x\<rbrace>)" unfolding encode_trm_def by auto
    have "\<forall>a. \<lbrace>trmVar \<lbrace>a\<rbrace>\<rbrace> = \<lbrace>trmVar a\<rbrace>" using encode_nat_def by auto
    then show "n2pr (\<lambda>x y. \<lbrace>subl_id (nb x y)\<rbrace>)"
      unfolding subl_id_def
      using n2pr_map[of "\<lambda>x _. \<lbrace>trmVar x\<rbrace>" trmVar "\<lambda>x y. [0..<nb x y]"] nb n2pr_upt \<open>n2pr (\<lambda>x y. \<lbrace>trmVar x\<rbrace>)\<close> n2pr_0 by presburger
    show "n2pr (\<lambda>x y. \<lbrace>map (trm_lift 0 (nb x y)) (M x y)\<rbrace>)"
    proof (intro n2pr_map_capture)
      show "n2pr (\<lambda>a x. \<lbrace>trm_lift 0 a (decode_undef x)\<rbrace>)"
        using n2pr_lift_trmI by (simp add: lift_trm_eq trm.n2pr_decode_undef)
      show "\<forall>a x. \<lbrace>trm_lift 0 \<lbrace>a\<rbrace> (decode_undef \<lbrace>x\<rbrace>)\<rbrace> = \<lbrace>trm_lift 0 a x\<rbrace>"
        by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>nb x y\<rbrace>)" using nb by simp
      show "n2pr (\<lambda>x y. \<lbrace>M x y\<rbrace>)" using M .
    qed
  qed
qed

fun decode_trm_list :: "nat \<Rightarrow> trm list" where
  "decode_trm_list 0 = []" |
  "decode_trm_list (Suc l) = decode_undef (cpx l) # decode_trm_list (cpy l)"

lemma n2pr_decode_trm_list: "n2pr l \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>decode_trm_list (l x y)\<rbrace>)"
proof -
  assume l: "n2pr l"
  let ?f = "n2comp_cov (\<lambda>_ _. \<lbrace>[]::trm list\<rbrace>)
                       (\<lambda>x y. Cons_enc (Suc \<lbrace>(decode_undef (cpx x)::trm)\<rbrace>) (opt_nth_enc y (x - cpy x) - 1))
                       (\<lambda>x y. y)"
  have correct: "\<And>a. cpx (?f 0 a - 1) = \<lbrace>decode_trm_list a\<rbrace>"
  proof -
    fix a
    show "?thesis a"
    proof (induct a rule: less_induct)
      fix x
      assume ih: "\<And>y. y < x \<Longrightarrow> cpx (?f 0 y - 1) = \<lbrace>decode_trm_list y\<rbrace>"
      then show "cpx (?f 0 x - 1) = \<lbrace>decode_trm_list x\<rbrace>"
      proof (cases x)
        case 0
        then show ?thesis unfolding n2comp_cov_def by (simp add: encode_prod_def)
      next
        case (Suc x')
        then have "cpy x' < x" by (simp add: less_Suc_eq_le)
        have "opt_nth_enc (?f 0 x') (x' - cpy x') = Suc (cpx (?f 0 (cpy x') - 1))"
          using n2comp_cov_idx by auto
        then have ih: "opt_nth_enc (?f 0 x') (x' - cpy x') = Suc \<lbrace>decode_trm_list (cpy x')\<rbrace>"
          using ih using \<open>cpy x' < x\<close> by presburger
        have "cpx (?f 0 x - 1) = cpx (Suc \<lbrace>(Cons_enc (Suc \<lbrace>(decode_undef (cpx x')::trm)\<rbrace>) (opt_nth_enc (?f 0 x') (x' - cpy x') - 1), ?f 0 x')\<rbrace> - 1)"
          unfolding n2comp_cov_def using Suc by auto
        also have "... = Cons_enc (Suc \<lbrace>(decode_undef (cpx x')::trm)\<rbrace>) (opt_nth_enc (?f 0 x') (x' - cpy x') - 1)"
          by (simp add: encode_prod_def)
        also have "... = Cons_enc \<lbrace>Some (decode_undef (cpx x')::trm)\<rbrace> \<lbrace>decode_trm_list (cpy x')\<rbrace>"
          using ih by (metis (no_types, lifting) Cons_enc_correct Cons_enc_def diff_Suc_1 encode_list.simps(2))
        finally show ?thesis using Cons_enc_correct Suc by auto
      qed
    qed
  qed
  have "n2pr ?f"
  proof
    show "n2pr (\<lambda>_ _. \<lbrace>[]\<rbrace>)" by simp
    have "n2pr (\<lambda>x y. cpx x)" by auto
    then have l: "n2pr (\<lambda>x y. Suc \<lbrace>(decode_undef (cpx x) :: trm)\<rbrace>)"
      using trm.n2pr_decode_undef by auto
    have r: "n2pr (\<lambda>x y. (opt_nth_enc y (x - cpy x) - 1))"
      using n2pr_opt_nth_enc n2pr_cpyI n2pr_subI by auto
    show "n2pr (\<lambda>x y. Cons_enc (Suc \<lbrace>(decode_undef (cpx x)::trm)\<rbrace>) (opt_nth_enc y (x - cpy x) - 1))"
      using n2pr_Cons_enc n2pr_comp_subI[of Cons_enc] l r by auto
    show "n2pr (\<lambda>x y. y)" by auto
  qed
  then have "n2pr (\<lambda>x y. cpx (?f 0 (l x y) - 1))"
    using n2pr_cpxI n2pr_subI l n2pr_comp_subI[of ?f] by auto
  then show ?thesis using correct by simp
qed

lemma decode_trm_list_inv: "decode_trm_list \<lbrace>t\<rbrace> = t"
  by (induction t, auto simp: encode_prod_def decode_undef_encode)

(* nb is a delayed lift so that we can ensure variable arguments
 * strictly decreasing *)
definition trm_subl_enc :: "n2f" where
  "trm_subl_enc \<equiv> primrec_trmf (\<lambda>c v t. if \<lbrace>opt_nth (subl_lift v (decode_trm_list c)) (tx t)\<rbrace> = 0
                                          then t
                                          else \<lbrace>opt_nth (subl_lift v (decode_trm_list c)) (tx t)\<rbrace> - 1)
                                (\<lambda>c v t. v + tnb t)
                                (\<lambda>c v t T. \<langle>1, top t, tnb t, T\<rangle>)"

lemma n2pr_trm_subl_enc: "n2pr trm_subl_enc"
  unfolding trm_subl_enc_def
  by (intro n2pr_primrec_trmf, auto simp add: n2pr_trm_subl_lift n2pr_decode_trm_list)

lemma trm_subl_enc_correct: "cpx (trm_subl_enc \<lbrace>M\<rbrace> \<langle>\<lbrace>nb\<rbrace>, \<lbrace>t\<rbrace>\<rangle> - 1) = \<lbrace>trm_subl (subl_lift nb M) t\<rbrace>"
  unfolding trm_subl_enc_def
proof (intro primrec_trmf_correctI)
  show "\<And>v x. (if \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> = 0
                then \<lbrace>trmVar x\<rbrace>
                else \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> - 1) = \<lbrace>trm_subl (subl_lift v M) (trmVar x)\<rbrace>"
  proof -
    fix v x :: nat
    have ev: "\<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> = \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> M) x\<rbrace>"
      by (simp add: decode_trm_list_inv encode_trm_def)
    show "(if \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> = 0
                then \<lbrace>trmVar x\<rbrace>
                else \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> - 1) = \<lbrace>trm_subl (subl_lift v M) (trmVar x)\<rbrace>"
    proof (cases "x < length (subl_lift \<lbrace>v\<rbrace> M)")
      case True
      then have "\<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> \<noteq> 0"
        by (metis ev linorder_not_less opt_nth_enc_correct opt_nth_enc_len_0)
      then have "(if \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> = 0
                then \<lbrace>trmVar x\<rbrace>
                else \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> - 1)
                  = \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> - 1"
        by simp
      also have "... = \<lbrace>(subl_lift \<lbrace>v\<rbrace> M) ! x\<rbrace>"
        by (metis True encode_option_unwrap ev opt_nth_def)
      finally show ?thesis using True by auto
    next
      case False
      then have "\<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> = 0"
        by (metis drop_enc_ge_len encode_nat_def ev linorder_not_less opt_hd_enc_def opt_nth_enc_correct opt_nth_enc_def)
      then have "(if \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> = 0
                then \<lbrace>trmVar x\<rbrace>
                else \<lbrace>opt_nth (subl_lift \<lbrace>v\<rbrace> (decode_trm_list \<lbrace>M\<rbrace>)) (cpy \<lbrace>trmVar x\<rbrace>)\<rbrace> - 1)
                  = \<lbrace>trmVar x\<rbrace>"
        by simp
      then show ?thesis using False by auto
    qed
  qed
  show "\<And>v op nb T. \<langle>1,top \<lbrace>trmOpr op nb T\<rbrace>,tnb \<lbrace>trmOpr op nb T\<rbrace>,
                      \<lbrace>map (\<lambda>t. \<lbrace>trm_subl (subl_lift (v + tnb \<lbrace>trmOpr op nb T\<rbrace>) M) t\<rbrace>) T\<rbrace>\<rangle>
       = \<lbrace>trm_subl (subl_lift v M) (trmOpr op nb T)\<rbrace>"
    by (smt (verit, best) add.commute comp_apply cpair_cpy_simp encode_map_encode encode_trm_def map_eq_conv subl_lift_lift tT_correct tnb_correct top_correct trm_encode.simps(2) trm_subl.simps(2))
  show "\<And>t v op nb T. t \<in> set T \<Longrightarrow> \<langle>v + tnb \<lbrace>trmOpr op nb T\<rbrace>,\<lbrace>t\<rbrace>\<rangle> < \<langle>v,\<lbrace>trmOpr op nb T\<rbrace>\<rangle>"
    using nb_store_dec by force
qed

lemma n2pr_trm_subl: "n2pr (\<lambda>x y. \<lbrace>M x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>trm_subl (M x y) (t x y)\<rbrace>)"
proof -
  assume M: "n2pr (\<lambda>x y. \<lbrace>M x y\<rbrace>)" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  let ?f = "\<lambda>x y. cpx (trm_subl_enc \<lbrace>M x y\<rbrace> \<langle>\<lbrace>0::nat\<rbrace>, \<lbrace>t x y\<rbrace>\<rangle> - 1)"
  have correct: "\<And>x y. ?f x y = \<lbrace>trm_subl (M x y) (t x y)\<rbrace>"
    using trm_subl_enc_correct subl_lift_0 by simp
  have "n2pr (\<lambda>x y. trm_subl_enc \<lbrace>M x y\<rbrace> \<langle>\<lbrace>0::nat\<rbrace>, \<lbrace>t x y\<rbrace>\<rangle>)"
    using n2pr_trm_subl_enc n2pr_cpairI M t n2pr_comp_subI[of trm_subl_enc] by auto
  then have "n2pr ?f" by auto
  then show ?thesis using correct by simp
qed

(* might not need this one anymore *)
lemma n2pr_fset_subl: "n2pr (\<lambda>x y. \<lbrace>M x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fset_subl (M x y) (t x y)\<rbrace>)"
  oops

lemma n2pr_list_subl: "n2pr (\<lambda>x y. \<lbrace>M x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>list_subl (M x y) (t x y)\<rbrace>)"
  oops

(* Generates a list of substitutions represented as lists *)
primrec gensubs :: "nat \<Rightarrow> trm list \<Rightarrow> (trm list) list" where
  "gensubs 0 l = [[]]" |
  "gensubs (Suc n) l = map (\<lambda>(M, t). t # M) (List.product (gensubs n l) l)"

lemma inset_gensubsI: "set M \<subseteq> set l \<Longrightarrow> length M = n \<Longrightarrow> M \<in> set (gensubs n l)"
proof (induction M arbitrary: n)
  case Nil
  then show ?case by auto
next
  case (Cons a M)
  then obtain n' where "n = Suc n'" by auto
  then have "M \<in> set (gensubs n' l)" using Cons.IH Cons.prems(1,2) by auto
  then have "(M, a) \<in> set (List.product (gensubs n' l) l)" using Cons.prems(1) by force
  then have "a#M \<in> (\<lambda>(M,t). t#M)`(set (List.product (gensubs n' l) l))"
    by (meson pair_imageI)
  then show ?case using set_map by (simp add: \<open>n = Suc n'\<close>)
qed

lemma inset_gensubsE: "M \<in> set (gensubs n l) \<Longrightarrow> list_all (\<lambda>x. x \<in> set l) M \<and> length M = n"
proof (induction n arbitrary: M)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then obtain M' t where M': "M = t#M' \<and> (M', t) \<in> set (List.product (gensubs n l) l)" by fastforce
  then have "list_all (\<lambda>x. x \<in> set l) M' \<and> length M' = n" by (simp add: Suc.IH)
  then show ?case using M' by auto
qed

definition gensubs_pr :: n2f where
  "gensubs_pr \<equiv> n2comp_rec (\<lambda>x y. \<lbrace>[[]::trm list]\<rbrace>)
                               (\<lambda>x y. map_enc (\<lambda>x _. Suc \<lbrace>(cpy x, cpx x)\<rbrace>) (product_enc y x))
                               (\<lambda>x y. x)"

lemma n2pr_gensubs_pr: "n2pr gensubs_pr"
  unfolding gensubs_pr_def
proof (intro n2pr_comp_primrecI)
  show "n2pr (\<lambda>x y. \<lbrace>[[]]\<rbrace>)" by auto
  have l: "n2pr (\<lambda>x y. product_enc y x)" using n2pr_product_enc by auto
  have "n2pr (\<lambda>x y. Suc \<lbrace>(cpy x, cpx x)\<rbrace>)" using n2pr_Pair by auto
  then show "n2pr (\<lambda>x y. map_enc (\<lambda>x _. (Suc \<lbrace>(cpy x, cpx x)\<rbrace>)) (product_enc y x))"
    using n2pr_map_enc l by auto
  show "n2pr (\<lambda>x y. x)" by auto
qed

lemma gensubs_pr_correct: "gensubs_pr \<lbrace>l\<rbrace> n = \<lbrace>gensubs n l\<rbrace>"
proof (induction n)
  case 0
  show ?case unfolding gensubs_pr_def by simp
next
  case (Suc n)
  have "gensubs_pr \<lbrace>l\<rbrace> (Suc n) = map_enc (\<lambda>x _. Suc \<lbrace>(cpy x, cpx x)\<rbrace>) (product_enc (gensubs_pr \<lbrace>l\<rbrace> n) (\<lbrace>l\<rbrace>))"
    unfolding gensubs_pr_def by simp
  also have "... = map_enc (\<lambda>x _. Suc \<lbrace>(cpy x, cpx x)\<rbrace>) \<lbrace>List.product (gensubs n l) l\<rbrace>"
    by (simp add: Suc product_enc_correct)
  also have "... = \<lbrace>map (\<lambda>x. snd x # fst x) (List.product (gensubs n l) l)\<rbrace>"
    using map_enc_correct[of "\<lambda>x _. Suc \<lbrace>(cpy x, cpx x)\<rbrace>" "\<lambda>x. snd x # fst x"]
    by (smt (verit, ccfv_threshold) cpair_cpx_simp cpair_cpy_simp encode_list.simps(2) encode_prod_def)
  finally show ?case by (simp add: case_prod_unfold)
qed

lemma n2pr_gensubs: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>gensubs (n x y) (l x y)\<rbrace>)"
proof -
  assume n: "n2pr n" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)"
  have "(\<lambda>x y. gensubs_pr \<lbrace>l x y\<rbrace> (n x y)) = (\<lambda>x y. \<lbrace>gensubs (n x y) (l x y)\<rbrace>)"
    using gensubs_pr_correct by blast
  then show ?thesis using n2pr_gensubs_pr n l n2pr_comp_subI by (metis (full_types))
qed

abbreviation prune_sub :: "trm \<Rightarrow> trm list \<Rightarrow> trm list" where
  "prune_sub t M \<equiv> map (\<lambda>i. if trm_free i t then M ! i else trmVar 0) [0..<length M]"

lemma prune_lift: "trm_fresh (length M + nb) t \<Longrightarrow> {x. trm_free (x+nb) t} \<subseteq> trm_free_vars t' \<Longrightarrow>
    trm_subl (prune_sub t (subl_lift nb M)) t = trm_subl (subl_lift nb (prune_sub t' M)) t"
proof (induction t arbitrary: nb t' M)
  case (trmVar x)
  then show ?case
  proof (cases "x < nb")
    case True
    then show ?thesis using subl_lift_bound trm_subl_lift_len by auto
  next
    case False
    have "length (prune_sub (trmVar x) (subl_lift nb M)) = length M + nb" by (simp add: trm_subl_lift_len)
    then have "trm_subl (prune_sub (trmVar x) (subl_lift nb M)) (trmVar x) = prune_sub (trmVar x) (subl_lift nb M) ! x"
      using trmVar.prems(1) trm_fresh_def by force
    also have "... = subl_lift nb M ! x"
      by (smt (verit, del_insts) add_0 append.right_neutral length_map linorder_not_le map_nth nth_append_right nth_map nth_upt trm_free.simps(1))
    finally have lhs: "trm_subl (prune_sub (trmVar x) (subl_lift nb M)) (trmVar x) = trm_lift 0 nb (trm_subl M (trmVar (x-nb)))"
      by (metis False add.commute linorder_not_le subl_lift_unbound trmVar.prems(1) trm_free.simps(1)
          trm_fresh_def trm_subl.simps(1) trm_subl_lift_len)
    have "x-nb \<in> {y. trm_free (y+nb) (trmVar x)}" by (simp add: False add.commute linordered_semidom_class.add_diff_inverse)
    then have "x-nb \<in> trm_free_vars t'" using trmVar.prems(2) by auto
    then have tf: "trm_free (x-nb) t'" using trm_free_vars_def by blast
    have "trm_subl (subl_lift nb (prune_sub t' M)) (trmVar x) = trm_lift 0 nb (trm_subl (prune_sub t' M) (trmVar (x-nb)))"
      using False subl_lift_unbound trmVar.prems(1) trm_fresh_def by auto
    also have "... = trm_lift 0 nb (trm_subl M (trmVar (x-nb)))"
      using False tf trmVar.prems(1) trm_fresh_def by auto
    finally show ?thesis using lhs by presburger
  qed
next
  case (trmOpr op nb' T)
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_subl (subl_lift nb' (prune_sub (trmOpr op nb' T) (subl_lift nb M))) t
                        = trm_subl (subl_lift nb' (subl_lift nb (prune_sub t' M))) t"
  proof -
    fix t
    assume "t \<in> set T"
    then have "{x. trm_free (x+nb') t} \<subseteq> trm_free_vars (trmOpr op nb' T)" using trm_free_vars_def trm_not_free_opr by fastforce
    then have trm_free_vars: "{x. trm_free (x+nb'+nb) t} \<subseteq> trm_free_vars t'"
      by (smt (verit) Collect_mono_iff add.commute add.left_commute trmOpr.prems(2)
          trm_free_vars_def)
    have fv': "{x. trm_free (x+nb') t} \<subseteq> trm_free_vars (trmOpr op nb' T)" using \<open>{x. trm_free (x + nb') t} \<subseteq> trm_free_vars (trmOpr op nb' T)\<close> by blast
    have tf: "trm_fresh (length M + nb' + nb) t" by (metis \<open>t \<in> set T\<close> add.commute add.left_commute trmOpr.prems(1) trm_fresh_opr)
    have tf': "trm_fresh (length (subl_lift nb M) + nb') t" by (metis add.commute add.left_commute tf trm_subl_lift_len)
    have "trm_subl (subl_lift nb' (subl_lift nb (prune_sub t' M))) t = trm_subl (subl_lift (nb'+nb) (prune_sub t' M)) t "
      using subl_lift_lift by presburger
    also have "... = trm_subl (prune_sub t (subl_lift (nb'+nb) M)) t"
      using trmOpr.IH tf trm_free_vars by (simp add: \<open>t \<in> set T\<close> add.assoc)
    also have "... = trm_subl (prune_sub t (subl_lift nb' (subl_lift nb M))) t"
      using subl_lift_lift by presburger
    also have "... = trm_subl (subl_lift nb' (prune_sub (trmOpr op nb' T) (subl_lift nb M))) t"
      using trmOpr.IH tf' fv' using \<open>t \<in> set T\<close> by blast
    finally show "trm_subl (subl_lift nb' (prune_sub (trmOpr op nb' T) (subl_lift nb M))) t
                        = trm_subl (subl_lift nb' (subl_lift nb (prune_sub t' M))) t"
      by order
  qed
  then show ?case by simp
qed

lemma prune_sub_same: "trm_fresh (length M) t \<Longrightarrow> trm_subl M t = trm_subl (prune_sub t M) t"
proof (induction t arbitrary: M)
  case (trmVar x)
  then show ?case
    by (smt (verit, del_insts) add.commute add.right_neutral append.right_neutral length_map length_upt linorder_not_le map_nth nth_append_right nth_map_upt trm_free.simps(1) trm_subl.simps(1))
next
  case (trmOpr op nb T)
  have "\<And>t. t \<in> set T \<Longrightarrow> trm_subl (subl_lift nb M) t = trm_subl (subl_lift nb (prune_sub (trmOpr op nb T) M)) t"
  proof -
    fix t
    assume "t \<in> set T"
    then have tf: "trm_fresh (length M + nb) t" using trmOpr.prems trm_fresh_opr by auto
    have "\<And>x. trm_free x t \<Longrightarrow> x < length (subl_lift nb M)"
    proof -
      fix x
      assume "trm_free x t"
      then show "x < length (subl_lift nb M)"
      proof (cases "x < nb")
        case True
        then show ?thesis by (simp add: trm_subl_lift_len)
      next
        case False
        then have "trm_free (x-nb) (trmOpr op nb T)"
          by (metis \<open>t \<in> set T\<close> \<open>trm_free x t\<close> le_add_diff_inverse2 linorder_not_le trm_not_free_opr)
        then have "x-nb < length M" using trmOpr.prems trm_fresh_def by blast
        then show ?thesis by (simp add: trm_subl_lift_len)
      qed
    qed
    then have "trm_subl (subl_lift nb M) t = trm_subl (prune_sub t (subl_lift nb M)) t"
      by (metis (lifting) \<open>t \<in> set T\<close> add.commute map_eq_conv tf trmOpr.IH trm_subl_lift_len)
    then show "trm_subl (subl_lift nb M) t = trm_subl (subl_lift nb (prune_sub (trmOpr op nb T) M)) t"
      using prune_lift[of M nb t "trmOpr op nb T"] tf \<open>t \<in> set T\<close> trm_free_vars_def trm_not_free_opr by fastforce
  qed
  then show ?case by simp
qed

lemma prune_idx_lt_sub: "i < length M \<Longrightarrow> \<lbrace>prune_sub t M ! i\<rbrace> \<le> \<lbrace>trm_subl M t\<rbrace>"
proof (induction t arbitrary: i M)
  case (trmVar x)
  then show ?case by (simp add: enc_v0)
next
  case (trmOpr op nb T)
  then show ?case
  proof (cases "trm_free i (trmOpr op nb T)")
    case True
    then obtain t where "t \<in> set T \<and> trm_free (i+nb) t" using trm_free_opr by blast
    then have h0: "\<lbrace>prune_sub t (subl_lift nb M) ! (i+nb)\<rbrace> \<le> \<lbrace>trm_subl (subl_lift nb M) t\<rbrace>"
      using trmOpr.IH by (metis (lifting) ext add.commute add_mono_thms_linordered_field(4) order_refl trmOpr.prems trm_subl_lift_len)
    have h1: "\<lbrace>trm_subl (subl_lift nb M) t\<rbrace> \<le> \<lbrace>trm_subl M (trmOpr op nb T)\<rbrace>" using \<open>t \<in> set T \<and> trm_free (i + nb) t\<close> arg_lt_op nat_less_le by auto
    have "prune_sub t (subl_lift nb M) ! (i+nb) = subl_lift nb M ! (i+nb)"
      by (simp add: \<open>t \<in> set T \<and> trm_free (i + nb) t\<close> trmOpr.prems trm_subl_lift_len)
    also have "... = trm_lift 0 nb (M ! i)"
      by (metis add.commute diff_zero subl_id_def length_map length_upt nth_append_length_plus nth_map
          trmOpr.prems subl_lift_def)
    also have "... = trm_lift 0 nb (prune_sub (trmOpr op nb T) M ! i)" by (simp add: True trmOpr.prems)
    finally have h2: "prune_sub t (subl_lift nb M) ! (i+nb) = (subl_lift nb (prune_sub (trmOpr op nb T) M)) ! (i+nb)"
      by (smt (verit, best) add.commute add_right_cancel diff_zero length_append length_map length_upt
          nth_append_length_plus nth_map trmOpr.prems subl_lift_def trm_subl_lift_len)
    have h3: "\<lbrace>(subl_lift nb (prune_sub (trmOpr op nb T) M)) ! (i+nb)\<rbrace> = \<lbrace>trm_lift 0 nb (prune_sub (trmOpr op nb T) M ! i)\<rbrace>"
      using \<open>prune_sub t (subl_lift nb M) ! (i + nb) = subl_lift nb M ! (i + nb)\<close>
        \<open>trm_lift 0 nb (M ! i) = trm_lift 0 nb (prune_sub (trmOpr op nb T) M ! i)\<close>
        \<open>subl_lift nb M ! (i + nb) = trm_lift 0 nb (M ! i)\<close> h2 by argo
    have h4: "\<lbrace>prune_sub (trmOpr op nb T) M ! i\<rbrace> \<le> \<lbrace>trm_lift 0 nb (prune_sub (trmOpr op nb T) M ! i)\<rbrace>"
      using trm_enc_le_lift by blast
    show ?thesis using h0 h1 h2 h3 h4 by fastforce
  next
    case False
    then show ?thesis by (simp add: enc_v0 trmOpr.prems)
  qed
qed

(* lemma elongate_sub: "m > n \<Longrightarrow> trm_fresh n t \<Longrightarrow> M \<in> set (gensubs n (enum_trms l)) \<Longrightarrow> trm_subl M t = t' \<Longrightarrow>
 *                     (\<exists>N. N \<in> set (gensubs m (enum_trms l)) \<and> trm_subl N t = t')"
 * proof
 *   assume gt: "m > n" and tf: "trm_fresh n t" and mem: "M \<in> set (gensubs n (enum_trms l))" and unif: "trm_subl M t = t'"
 *   let ?N = "M @ replicate (m-n) (trmVar 0)"
 *   have inset: "?N \<in> set (gensubs m (enum_trms l))"
 *   proof (intro inset_gensubsI)
 *     have v0: "trmVar 0 \<in> set (enum_trms l)" by (simp add: var_in_enum_trms)
 *     have "list_all (\<lambda>x. x \<in> set (enum_trms l)) M" using inset_gensubsE mem by presburger
 *     then show "set (M @ replicate (m - n) (trmVar 0)) \<subseteq> set (enum_trms l)"
 *       by (simp add: Ball_set subset_code(1) v0)
 *     show "length (M @ replicate (m - n) (trmVar 0)) = m"
 *       using gt inset_gensubsE mem by auto
 *   qed
 *   have "trm_subl ?N t = t'" using inset_gensubsE mem subl_app tf unif by presburger
 *   then show "?N \<in> set (gensubs m (enum_trms l)) \<and> trm_subl ?N t = t'"
 *     using inset by simp
 * qed *)

lemma sub_in_gensubs_trm: "(\<exists>M. M \<downharpoonright> (t::trm) = t') = (\<exists>M. M \<in> set (gensubs (Suc \<lbrace>t\<rbrace>) (enum_trms \<lbrace>t'\<rbrace>)) \<and> trm_subl M t = t')"
proof
  assume "\<exists>M. M \<downharpoonright> t = t'"
  then obtain M where unif: "M \<downharpoonright> t = t'" by blast
  let ?x = "Suc (least_fresh t)"
  have tf: "trm_fresh ?x t" using Suc_least_fresh .
  then have lu: "trm_subl (subm_to_subl M ?x) t = t'" using unif subm_to_subl_eqv by (simp add: subm_trm_def)
  then have "trm_subl (prune_sub t (subm_to_subl M ?x)) t = t'"
    by (metis (full_types) prune_sub_same subm_to_subl_len tf)
  then have unif: "trm_subl ((prune_sub t (subm_to_subl M ?x)) @ replicate (Suc \<lbrace>t\<rbrace> - ?x) (trmVar 0)) t = t'"
    by (metis (lifting) diff_zero length_map length_upt subl_app subm_to_subl_len tf)
  have "prune_sub t (subm_to_subl M ?x) @ (replicate (Suc \<lbrace>t\<rbrace>-?x) (trmVar 0)) \<in> set (gensubs (Suc \<lbrace>t\<rbrace>) (enum_trms \<lbrace>t'\<rbrace>))"
  proof (intro inset_gensubsI)
    have v0: "trmVar 0 \<in> set (enum_trms \<lbrace>t'\<rbrace>)" using var_in_enum_trms by blast
    have "list_all (\<lambda>x. x \<in> set (enum_trms \<lbrace>t'\<rbrace>)) (prune_sub t (subm_to_subl M ?x))"
      using prune_idx_lt_sub by (metis (lifting) ext length_map list_all_length lu map_nth trm_in_enum)
    then have "list_all (\<lambda>x. x \<in> set (enum_trms \<lbrace>t'\<rbrace>)) (prune_sub t (subm_to_subl M ?x) @ (replicate (Suc \<lbrace>t\<rbrace> - ?x) (trmVar 0)))"
      using Ball_set v0 by force
    then show "set (prune_sub t (subm_to_subl M ?x) @ replicate (Suc \<lbrace>t\<rbrace> - ?x) (trmVar 0)) \<subseteq> set (enum_trms \<lbrace>t'\<rbrace>)"
      by (metis (no_types, lifting) Ball_set subset_code(1))
    have "least_fresh t \<le> \<lbrace>t\<rbrace>"
    proof (cases "trm_free_vars t = {}")
      case True
      then show ?thesis by (simp add: least_fresh_def)
    next
      case False
      then show ?thesis using enc_fv fin_fv trm_free_vars_def least_fresh_def by auto
    qed
    then have "?x \<le> Suc \<lbrace>t\<rbrace>" by simp
    have "length (prune_sub t (subm_to_subl M ?x)) = ?x" by (simp add: subm_to_subl_len)
    then show "length (prune_sub t (subm_to_subl M ?x) @ replicate (Suc \<lbrace>t\<rbrace> - ?x) (trmVar 0)) = Suc \<lbrace>t\<rbrace>"
      using \<open>Suc (least_fresh t) \<le> Suc \<lbrace>t\<rbrace>\<close> by force
  qed
  then show "\<exists>M. M \<in> set (gensubs (Suc \<lbrace>t\<rbrace>) (enum_trms \<lbrace>t'\<rbrace>)) \<and> trm_subl M t = t'" using unif by blast
next
  assume "\<exists>M. M \<in> set (gensubs (Suc \<lbrace>t\<rbrace>) (enum_trms \<lbrace>t'\<rbrace>)) \<and> trm_subl M t = t'"
  then obtain M where M: "M \<in> set (gensubs (Suc \<lbrace>t\<rbrace>) (enum_trms \<lbrace>t'\<rbrace>)) \<and> trm_subl M t = t'" by blast
  then have "length M = Suc \<lbrace>t\<rbrace>" using inset_gensubsE by blast
  then have "subl_to_subm M \<downharpoonright> t = t'" by (simp add: M enc_fv less_Suc_eq_le subl_to_subm_eqv subm_trm_def trm_fresh_def)
  then show "\<exists>M. M \<downharpoonright> t = t'" by blast
qed

abbreviation trm_list_join :: "trm list \<Rightarrow> trm" where
  "trm_list_join T \<equiv> trmOpr 0 0 T"

lemma subm_trm_list_join: "trm_list_join (M \<downharpoonright> T) = M \<downharpoonright> (trm_list_join T)"
proof (induction T)
  case Nil
  then show ?case by (simp add: subm_list_def)
next
  case (Cons a T)
  then show ?case by (simp add: subm_list_def subm_opr_nb0)
qed

lemma subl_trm_list_join: "trm_list_join (list_subl M T) = trm_subl M (trm_list_join T)"
proof (induction T)
  case Nil
  then show ?case by (simp add: list_subl_def)
next
  case (Cons a T)
  then show ?case by (simp add: subl_id_def list_subl_def map_idI subl_lift_def)
qed

(* TODO: can we lower the bounds to `fold sum (map encode \<Gamma>)`? *)
lemma sub_in_gensubs_list: "(\<exists>M. M \<downharpoonright> (\<Gamma>::trm list) = \<Gamma>') =
                            (\<exists>M. M \<in> set (gensubs (Suc \<lbrace>trm_list_join \<Gamma>\<rbrace>) (enum_trms \<lbrace>trm_list_join \<Gamma>'\<rbrace>)) \<and> list_subl M \<Gamma> = \<Gamma>')"
proof
  assume "\<exists>M. M \<downharpoonright> (\<Gamma>::trm list) = \<Gamma>'"
  then obtain M where "M \<downharpoonright> (\<Gamma>::trm list) = \<Gamma>'" by blast
  then have "M \<downharpoonright> trm_list_join \<Gamma> = trm_list_join \<Gamma>'"
    using subm_trm_list_join by force
  then obtain N where N: "N \<in> set (gensubs (Suc \<lbrace>trm_list_join \<Gamma>\<rbrace>) (enum_trms \<lbrace>trm_list_join \<Gamma>'\<rbrace>)) \<and> trm_subl N (trm_list_join \<Gamma>) = trm_list_join \<Gamma>'"
    using sub_in_gensubs_trm by blast
  then have "list_subl N \<Gamma> = \<Gamma>'" using subl_trm_list_join by force
  then show "\<exists>M. M \<in> set (gensubs (Suc \<lbrace>trm_list_join \<Gamma>\<rbrace>) (enum_trms \<lbrace>trm_list_join \<Gamma>'\<rbrace>)) \<and> list_subl M \<Gamma> = \<Gamma>'"
    using N by blast
next
  assume "\<exists>M. M \<in> set (gensubs (Suc \<lbrace>trm_list_join \<Gamma>\<rbrace>) (enum_trms \<lbrace>trm_list_join \<Gamma>'\<rbrace>)) \<and> list_subl M \<Gamma> = \<Gamma>'"
  then obtain M where M: "M \<in> set (gensubs (Suc \<lbrace>trm_list_join \<Gamma>\<rbrace>) (enum_trms \<lbrace>trm_list_join \<Gamma>'\<rbrace>)) \<and> list_subl M \<Gamma> = \<Gamma>'"
    by blast
  then have "trm_subl M (trm_list_join \<Gamma>) = trm_list_join \<Gamma>'"
    by (metis subl_trm_list_join)
  then obtain N where "N \<downharpoonright> trm_list_join \<Gamma> = trm_list_join \<Gamma>'"
    using M sub_in_gensubs_trm by blast
  then show "\<exists>M. M \<downharpoonright> (\<Gamma>::trm list) = \<Gamma>'" using subm_list_def subm_opr_nb0 by auto
qed

lemma sub_in_gensubs_fset: "(\<exists>M. M \<downharpoonright> (\<Gamma>::trm fset) = \<Gamma>') =
                            (\<exists>M. M \<in> set (gensubs (Suc \<lbrace>trm_list_join (decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>) (enum_trms \<lbrace>trm_list_join (decode_undef \<lbrace>\<Gamma>'\<rbrace>)\<rbrace>))
                                     \<and> fset_subl M \<Gamma> = \<Gamma>')"
proof
  assume "\<exists>M. M \<downharpoonright> \<Gamma> = \<Gamma>'"
  then obtain M where M: "M \<downharpoonright> \<Gamma> = \<Gamma>'" by blast
  then have "fset_of_list (M \<downharpoonright> decode_undef \<lbrace>\<Gamma>\<rbrace>) = \<Gamma>'" by (simp add: decode_fset_to_list subm_fset_def subm_list_def)
  obtain N where N: "N \<in> set (gensubs (Suc \<lbrace>trm_list_join (decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>) (enum_trms \<lbrace>trm_list_join (M\<downharpoonright>decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>))
                       \<and> list_subl N (decode_undef \<lbrace>\<Gamma>\<rbrace>) = M\<downharpoonright>decode_undef \<lbrace>\<Gamma>\<rbrace>"
    using sub_in_gensubs_list by blast
  have "M\<downharpoonright>fset_of_list (decode_undef \<lbrace>\<Gamma>\<rbrace>) = fset_of_list (M\<downharpoonright>decode_undef \<lbrace>\<Gamma>\<rbrace>)" by (simp add: subm_fset_def subm_list_def)
  then have "fset_of_list (list_subl N (decode_undef \<lbrace>\<Gamma>\<rbrace>)) = M\<downharpoonright>fset_of_list (decode_undef \<lbrace>\<Gamma>\<rbrace>)" using N by auto
    oops

lemma sub_in_gensubs_fset': "(\<exists>N. N \<in> set (gensubs (Suc \<lbrace>trm_list_join (decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>) (enum_trms \<lbrace>trm_list_join (M\<downharpoonright>decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>))
                                     \<and> fset_subl N \<Gamma> = M\<downharpoonright>\<Gamma>)"
proof -
  obtain N where N: "N \<in> set (gensubs (Suc \<lbrace>trm_list_join (decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>) (enum_trms \<lbrace>trm_list_join (M\<downharpoonright>decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>))
                       \<and> list_subl N (decode_undef \<lbrace>\<Gamma>\<rbrace>) = M\<downharpoonright>decode_undef \<lbrace>\<Gamma>\<rbrace>"
    using sub_in_gensubs_list by blast
  then have "fset_of_list (list_subl N (decode_undef \<lbrace>\<Gamma>\<rbrace>)) = fset_of_list (M\<downharpoonright>decode_undef \<lbrace>\<Gamma>\<rbrace>)"
    by presburger
  then have "fset_subl N (fset_of_list (decode_undef \<lbrace>\<Gamma>\<rbrace>)) = M\<downharpoonright>fset_of_list (decode_undef \<lbrace>\<Gamma>\<rbrace>)"
    by (simp add: fset_subl_def list_subl_def subm_fset_def subm_list_def)
  then have "fset_subl N \<Gamma> = M \<downharpoonright> \<Gamma>" by (simp add: decode_fset_to_list)
  then show ?thesis using N by blast
qed
(* oh but the problem is it can't be bound in the derives rule *)

(* lemma sub_in_gensubs_fset: "(\<exists>M. M \<downharpoonright> (\<Gamma>::trm fset) = \<Gamma>') = (\<exists>M. M \<in> set (gensubs (Suc \<lbrace>\<Gamma>\<rbrace>) (enum_trms \<lbrace>\<Gamma>'\<rbrace>)) \<and> fset_subl M \<Gamma> = \<Gamma>')"
 * proof
 *   assume "\<exists>M. M \<downharpoonright> \<Gamma> = \<Gamma>'"
 *   then obtain M where "M \<downharpoonright> \<Gamma> = \<Gamma>'" by blast
 *   then have "\<And>t. t |\<in>| \<Gamma> \<Longrightarrow> trm_subl (subm_to_subl M (Suc \<lbrace>\<Gamma>\<rbrace>)) t = M \<downharpoonright> t"
 *     by (metis (no_types, opaque_lifting) enc_fv encode_fset_lt less_not_refl3 not_less_eq order_less_le_trans order_less_trans subm_to_subl_eqv subm_trm_def trm_fresh_def)
 *   (\* then have "\<And>t. t |\<in>| \<Gamma> \<Longrightarrow> (\<exists>N. N \<in> set (gensubs (Suc \<lbrace>\<Gamma>\<rbrace>) (enum_trms \<lbrace>\<Gamma>'\<rbrace>)) \<and> trm_subl N t = M \<downharpoonright> t)"
 *    * proof -
 *    *   fix t
 *    *   assume "t |\<in>| \<Gamma>"
 *    *   then obtain N where N: "N \<in> set (gensubs (Suc \<lbrace>t\<rbrace>) (enum_trms \<lbrace>M \<downharpoonright> t\<rbrace>)) \<and> trm_subl N t = M \<downharpoonright> t"
 *    *     using sub_in_gensubs_trm by blast
 *    *   have "\<lbrace>t\<rbrace> \<le> \<lbrace>\<Gamma>\<rbrace>" using \<open>t |\<in>| \<Gamma>\<close> encode_fset_lt nless_le by blast
 *    *   let ?N' = "N @ (replicate (\<lbrace>\<Gamma>\<rbrace> - \<lbrace>t\<rbrace>) (trmVar 0))"
 *    *   have inset: "?N' \<in> set (gensubs (Suc \<lbrace>\<Gamma>\<rbrace>) (enum_trms \<lbrace>\<Gamma>'\<rbrace>))"
 *    *   proof (intro inset_gensubsI)
 *    *     have v0: "trmVar 0 \<in> set (enum_trms \<lbrace>\<Gamma>'\<rbrace>)" by (simp add: var_in_enum_trms)
 *    *     have N_ins: "list_all (\<lambda>x. x \<in> set (enum_trms \<lbrace>M \<downharpoonright> t\<rbrace>)) N" using inset_gensubsE N by blast
 *    *     have "M \<downharpoonright> t |\<in>| \<Gamma>'" by (metis \<open>M \<downharpoonright> \<Gamma> = \<Gamma>'\<close> \<open>t |\<in>| \<Gamma>\<close> fimageI subm_fset_def)
 *    *     then have "set (enum_trms \<lbrace>M \<downharpoonright> t\<rbrace>) \<subseteq> set (enum_trms \<lbrace>\<Gamma>'\<rbrace>)" by (simp add: encode_fset_lt enum_trms_subset less_imp_le_nat)
 *    *     then have "list_all (\<lambda>x. x \<in> set (enum_trms \<lbrace>\<Gamma>'\<rbrace>)) N" by (metis N_ins list.pred_mono_strong subset_code(1))
 *    *     then show "set (N @ replicate (\<lbrace>\<Gamma>\<rbrace> - \<lbrace>t\<rbrace>) (trmVar 0)) \<subseteq> set (enum_trms \<lbrace>\<Gamma>'\<rbrace>)" by (simp add: Ball_set subset_code(1) v0)
 *    *     show "length (N @ replicate (\<lbrace>\<Gamma>\<rbrace> - \<lbrace>t\<rbrace>) (trmVar 0)) = Suc \<lbrace>\<Gamma>\<rbrace>"
 *    *       using N \<open>\<lbrace>t\<rbrace> \<le> \<lbrace>\<Gamma>\<rbrace>\<close> inset_gensubsE by fastforce
 *    *   qed
 *    *   have "length N = Suc \<lbrace>t\<rbrace>" using N inset_gensubsE by blast
 *    *   then have "trm_fresh (length N) t" using enc_fv by (simp add: le_imp_less_Suc trm_fresh_def)
 *    *   then have "trm_subl ?N' t = M \<downharpoonright> t" using N subl_app by presburger
 *    *   then show "\<exists>N. N \<in> set (gensubs (Suc \<lbrace>\<Gamma>\<rbrace>) (enum_trms \<lbrace>\<Gamma>'\<rbrace>)) \<and> trm_subl N t = M \<downharpoonright> t"
 *    *     using inset by blast
 *    * qed *\) *)

hide_const cargs vargs targ tx top tnb tT

end
