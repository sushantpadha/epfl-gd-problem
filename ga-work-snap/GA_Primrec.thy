section "Primitive recursiveness of the syntactic deduction rules of BGA"

theory GA_Primrec
  imports Grounded_Logic Arithmetic Syntax_Primrec BGA_Term
begin

subsection "Primitive-recursiveness of derives"

type_synonym derives_rule = "prf_proof \<Rightarrow> trm fset \<Rightarrow> trm \<Rightarrow> bool"

abbreviation try_rule :: "derives_rule \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "try_rule f x y \<equiv> f (decode_undef (cpx x)) (decode_undef (cpy x)) (decode_undef y)"

(* Could try to make these generic over the number of hypotheses but enough
 * rules are 1 or 2 that I think that's more trouble than it's worth *)
definition primrec_derives_rule1 :: "(((prf_proof \<times> trm fset) \<times> trm) \<Rightarrow> (trm fset \<times> trm) \<Rightarrow> bool) \<Rightarrow> derives_rule" where
  "primrec_derives_rule1 f P \<Gamma> c \<equiv> list_ex (\<lambda>x. f ((P, \<Gamma>), c) x) P"
definition primrec_derives_rule2 :: "((prf_proof \<times> trm fset) \<times> trm \<Rightarrow> ((trm fset \<times> trm) \<times> (trm fset \<times> trm)) \<Rightarrow> bool) \<Rightarrow> derives_rule" where
  "primrec_derives_rule2 f P \<Gamma> c \<equiv> list_ex (\<lambda>x. f ((P, \<Gamma>), c) x) (List.product P P)"
definition primrec_derives_rule3 where
  "primrec_derives_rule3 f P \<Gamma> c \<equiv> list_ex (\<lambda>x. f ((P, \<Gamma>), c) x) (List.product P (List.product P P))"

lemma n2pr_primrec_derives_rule1: "n2pr nf \<Longrightarrow> (\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (primrec_derives_rule1 f) x y\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>"
  show ?thesis unfolding primrec_derives_rule1_def
  proof (intro n2pr_list_ex_capture)
    show "n2pr nf" using nf .
    show "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" using nf_correct .
    show "n2pr (\<lambda>x y. \<lbrace>decode_undef (cpx x) :: prf_proof\<rbrace>)" by auto
    show "n2pr (\<lambda>x y. \<lbrace>((decode_undef (cpx x) :: prf_proof, decode_undef (cpy x) :: trm fset), decode_undef y :: trm)\<rbrace>)" by auto
  qed
qed
lemma primrec_derives_rule1_correct: "primrec_derives_rule1 f P \<Gamma> c \<longleftrightarrow> (\<exists>\<Gamma>' c'. f ((P, \<Gamma>), c) (\<Gamma>', c') \<and> (\<Gamma>', c') \<in> set P)"
proof
  assume "primrec_derives_rule1 f P \<Gamma> c"
  then have "Bex (set P) (\<lambda>x. f ((P, \<Gamma>), c) x)" unfolding primrec_derives_rule1_def using list_ex_iff by blast
  then obtain \<Gamma>' c' where xdef: "f ((P,\<Gamma>),c) (\<Gamma>', c') \<and> (\<Gamma>', c') \<in> set P" by auto
  then show "\<exists>\<Gamma>' c'. f ((P, \<Gamma>), c) (\<Gamma>', c') \<and> (\<Gamma>', c') \<in> set P" by blast
next
  assume "\<exists>\<Gamma>' c'. f ((P, \<Gamma>), c) (\<Gamma>', c') \<and> (\<Gamma>', c') \<in> set P"
  then obtain \<Gamma>' c' where xdef: "f ((P,\<Gamma>),c) (\<Gamma>', c') \<and> (\<Gamma>', c') \<in> set P" by auto
  then show "primrec_derives_rule1 f P \<Gamma> c" by (meson Bex_set primrec_derives_rule1_def)
qed

lemma n2pr_primrec_derives_rule2: "n2pr nf \<Longrightarrow> (\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (primrec_derives_rule2 f) x y\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>"
  show ?thesis unfolding primrec_derives_rule2_def
  proof (intro n2pr_list_ex_capture)
    show "n2pr nf" using nf .
    show "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" using nf_correct .
    have "n2pr (\<lambda>x y. \<lbrace>(decode_undef (cpx x) :: prf_proof)\<rbrace>)" using n2pr_comp_subI n2pr_cpxI by fastforce
    then show "n2pr (\<lambda>x y. \<lbrace>List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof)\<rbrace>)" using n2pr_product by fastforce
    show "n2pr (\<lambda>x y. \<lbrace>((decode_undef (cpx x) :: prf_proof, decode_undef (cpy x) :: trm fset), decode_undef y :: trm)\<rbrace>)" by auto
  qed
qed
lemma primrec_derives_rule2_correct: "primrec_derives_rule2 f P \<Gamma> c \<longleftrightarrow> (\<exists>\<Gamma>1 c1 \<Gamma>2 c2. f ((P, \<Gamma>), c) ((\<Gamma>1, c1),(\<Gamma>2,c2)) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P)"
proof
  assume "primrec_derives_rule2 f P \<Gamma> c"
  then have "Bex (set (List.product P P)) (\<lambda>x. f ((P, \<Gamma>), c) x)" unfolding primrec_derives_rule2_def using list_ex_iff by blast
  then obtain \<Gamma>1 c1 \<Gamma>2 c2 where xdef: "f ((P,\<Gamma>),c) ((\<Gamma>1,c1),(\<Gamma>2,c2)) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P" by auto
  then show "\<exists>\<Gamma>1 c1 \<Gamma>2 c2. f ((P, \<Gamma>), c) ((\<Gamma>1, c1),(\<Gamma>2,c2)) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P" by blast
next
  assume "\<exists>\<Gamma>1 c1 \<Gamma>2 c2. f ((P, \<Gamma>), c) ((\<Gamma>1, c1),(\<Gamma>2,c2)) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P"
  then obtain \<Gamma>1 c1 \<Gamma>2 c2 where xdef: "f ((P,\<Gamma>),c) ((\<Gamma>1,c1),(\<Gamma>2,c2)) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P" by auto
  then show "primrec_derives_rule2 f P \<Gamma> c"
    using Bex_set_list_ex primrec_derives_rule2_def by fastforce
qed

lemma n2pr_primrec_derives_rule3: "n2pr nf \<Longrightarrow> (\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (primrec_derives_rule3 f) x y\<rbrace>)"
proof -
  assume nf: "n2pr nf" and nf_correct: "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>"
  show ?thesis unfolding primrec_derives_rule3_def
  proof (intro n2pr_list_ex_capture)
    show "n2pr nf" using nf .
    show "\<forall>a b. nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>f a b\<rbrace>" using nf_correct .
    have "n2pr (\<lambda>x y. \<lbrace>(decode_undef (cpx x) :: prf_proof)\<rbrace>)" using n2pr_comp_subI n2pr_cpxI by fastforce
    then have "n2pr (\<lambda>x y. \<lbrace>List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof)\<rbrace>)" using n2pr_product by fastforce
    then show "n2pr (\<lambda>x y. \<lbrace>List.product (decode_undef (cpx x) :: prf_proof)
                                         (List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof))\<rbrace>)"
      using n2pr_product using \<open>n2pr (\<lambda>x y. \<lbrace>decode_undef (cpx x)\<rbrace>)\<close> by force
    show "n2pr (\<lambda>x y. \<lbrace>((decode_undef (cpx x) :: prf_proof, decode_undef (cpy x) :: trm fset), decode_undef y :: trm)\<rbrace>)" by auto
  qed
qed
lemma primrec_derives_rule3_correct: "primrec_derives_rule3 f P \<Gamma> c \<longleftrightarrow> (\<exists>\<Gamma>1 c1 \<Gamma>2 c2 \<Gamma>3 c3. f ((P, \<Gamma>), c) ((\<Gamma>1, c1),((\<Gamma>2,c2), (\<Gamma>3, c3))) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P \<and> (\<Gamma>3, c3) \<in> set P)"
proof
  assume "primrec_derives_rule3 f P \<Gamma> c"
  then have "Bex (set (List.product P (List.product P P))) (\<lambda>x. f ((P, \<Gamma>), c) x)" unfolding primrec_derives_rule3_def using list_ex_iff by blast
  then obtain \<Gamma>1 c1 \<Gamma>2 c2 \<Gamma>3 c3 where xdef: "f ((P,\<Gamma>),c) ((\<Gamma>1,c1),((\<Gamma>2,c2),(\<Gamma>3,c3))) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P \<and> (\<Gamma>3, c3) \<in> set P" by auto
  then show "\<exists>\<Gamma>1 c1 \<Gamma>2 c2 \<Gamma>3 c3. f ((P, \<Gamma>), c) ((\<Gamma>1, c1),((\<Gamma>2,c2),(\<Gamma>3,c3))) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P \<and> (\<Gamma>3,c3) \<in> set P" by blast
next
  assume "\<exists>\<Gamma>1 c1 \<Gamma>2 c2 \<Gamma>3 c3. f ((P, \<Gamma>), c) ((\<Gamma>1, c1),((\<Gamma>2,c2),(\<Gamma>3,c3))) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P \<and> (\<Gamma>3,c3) \<in> set P"
  then obtain \<Gamma>1 c1 \<Gamma>2 c2 \<Gamma>3 c3 where xdef: "f ((P,\<Gamma>),c) ((\<Gamma>1,c1),((\<Gamma>2,c2),(\<Gamma>3,c3))) \<and> (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P \<and> (\<Gamma>3,c3) \<in> set P" by auto
  then have "((\<Gamma>1,c1),((\<Gamma>2,c2),(\<Gamma>3,c3))) \<in> set (List.product P (List.product P P))" by simp
  then show "primrec_derives_rule3 f P \<Gamma> c"
    using Bex_set_list_ex primrec_derives_rule3_def xdef by force
qed

definition one_prem_one_uvar where
  "one_prem_one_uvar f \<equiv> primrec_derives_rule1 (\<lambda>x y. snd (fst x) = fst y \<and> list_ex (\<lambda>z. f z (snd x) (snd y)) (enum_trms \<lbrace>snd x\<rbrace>))"

lemma n2pr_one_prem_one_uvar: "(\<And>t1 t2 t3. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y)\<rbrace>)) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (one_prem_one_uvar f) x y\<rbrace>)"
proof -
  assume f: "\<And>t1 t2 t3. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y)\<rbrace>)"
  show "n2pr (\<lambda>x y. \<lbrace>try_rule (one_prem_one_uvar f) x y\<rbrace>)"
    unfolding one_prem_one_uvar_def
  proof (intro n2pr_primrec_derives_rule1)
    let ?nf = "\<lambda>x y. \<lbrace>cpy (cpx x) = cpx y \<and> list_ex (\<lambda>z. f z (decode_undef (cpy x)) (decode_undef (cpy y))) (enum_trms (cpy x))\<rbrace>"

    let ?f2 = "\<lambda>a z. f z (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpy a)))"
    let ?nf2 = "\<lambda>a z. \<lbrace>f (decode_undef z) (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpy a)))\<rbrace>"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f2 \<langle>x, y\<rangle>) (enum_trms (cpy x))\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      have t1: "n2pr (\<lambda>a z. \<lbrace>decode_undef z :: trm\<rbrace>)" by auto
      have t2: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx a)) :: trm\<rbrace>)" by auto
      have t3: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpy a)) :: trm\<rbrace>)" by auto
      show "n2pr ?nf2" using f t1 t2 t3 by auto
      show "\<forall>a z. ?nf2 \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f2 a z\<rbrace>" by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>enum_trms (cpy x)\<rbrace>)" by (simp add: n2pr_enum_trms n2pr_cpyI)
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr ?nf" by auto
    show "\<forall>x y. ?nf \<lbrace>x :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>y :: prf_judgment\<rbrace>
          = \<lbrace>snd (fst x) = fst y \<and> list_ex (\<lambda>z. f z (snd x) (snd y)) (enum_trms \<lbrace>snd x\<rbrace>)\<rbrace>"
    proof (intro allI)
      fix x :: "(prf_proof \<times> trm fset) \<times> trm"
      fix y :: prf_judgment
      have h1: "decode_undef (cpy \<lbrace>x\<rbrace>) = snd x" by (simp add: decode_undef_cpy)
      have h2: "decode_undef (cpy \<lbrace>y\<rbrace>) = snd y" by (simp add: decode_undef_cpy)
      have h3: "(cpy \<lbrace>x\<rbrace>) = \<lbrace>snd x\<rbrace>" by (simp add: encode_prod_def)
      have "\<lbrace>list_ex (\<lambda>z. f z (decode_undef (cpy \<lbrace>x\<rbrace>)) (decode_undef (cpy \<lbrace>y\<rbrace>))) (enum_trms (cpy \<lbrace>x\<rbrace>))\<rbrace> = \<lbrace>list_ex (\<lambda>z. f z (snd x) (snd y)) (enum_trms \<lbrace>snd x\<rbrace>)\<rbrace>"
        using h1 h2 h3 by (simp add: decode_undef_encode)
      then show "?nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>snd (fst x) = fst y \<and> list_ex (\<lambda>z. f z (snd x) (snd y)) (enum_trms \<lbrace>snd x\<rbrace>)\<rbrace>"
        by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    qed
  qed
qed

lemma one_prem_one_uvarE [elim]: "one_prem_one_uvar f P \<Gamma> c \<Longrightarrow> (\<exists>a c'. f a c c' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>)"
proof -
  assume "one_prem_one_uvar f P \<Gamma> c"
  then obtain c' where h: "list_ex (\<lambda>z. f z c c') (enum_trms \<lbrace>c\<rbrace>) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>"
    using one_prem_one_uvar_def primrec_derives_rule1_correct by fastforce
  then obtain a where "f a c c'" by (meson Bex_set)
  then show "\<exists>a c'. f a c c' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" using h by blast
qed

lemma one_prem_one_uvarI [intro]: "(\<exists>a c'. f a c c' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk> \<and> \<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>) \<Longrightarrow> one_prem_one_uvar f P \<Gamma> c"
proof -
  assume "\<exists>a c'. f a c c' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk> \<and> \<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>"
  then obtain a c' where h: "f a c c' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk> \<and> \<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" by blast
  then have "a \<in> set (enum_trms \<lbrace>c\<rbrace>)" using trm.enum_correct by blast
  then have "list_ex (\<lambda>z. f z c c') (enum_trms \<lbrace>c\<rbrace>)"
    using Bex_set h by fastforce
  then show "one_prem_one_uvar f P \<Gamma> c" using one_prem_one_uvar_def h primrec_derives_rule1_correct by auto
qed

definition two_prems_two_uvars where
  "two_prems_two_uvars f \<equiv> primrec_derives_rule2 (\<lambda>x y. snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (snd y) \<and>
                                                  list_ex (\<lambda>z. f (fst z) (snd z) (snd x) (snd (fst y)) (snd (snd y)))
                                                          (List.product (enum_trms \<lbrace>snd x\<rbrace>) (enum_trms \<lbrace>snd x\<rbrace>)))"

lemma n2pr_two_prems_two_uvars: "(\<And>t1 t2 t3 t4 t5. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y) (t5 x y)\<rbrace>)) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (two_prems_two_uvars f) x y\<rbrace>)"
proof -
  (* TODO: what is our assumption about f? *)
  assume f: "\<And>t1 t2 t3 t4 t5. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y) (t5 x y)\<rbrace>)"
  show "n2pr (\<lambda>x y. \<lbrace>try_rule (two_prems_two_uvars f) x y\<rbrace>)"
    unfolding two_prems_two_uvars_def
  proof (intro n2pr_primrec_derives_rule2)
    let ?nf = "\<lambda>x y. \<lbrace>cpy (cpx x) = cpx (cpx y) \<and> cpy (cpx x) = cpx (cpy y) \<and>
                      list_ex (\<lambda>z. f (fst z) (snd z) (decode_undef (cpy x)) (decode_undef (cpy (cpx y))) (decode_undef (cpy (cpy y))))
                              (List.product (enum_trms (cpy x)) (enum_trms (cpy x)))\<rbrace>"
    let ?f = "\<lambda>a z. f (fst z) (snd z) (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpx (cpy a)))) (decode_undef (cpy (cpy (cpy a))))"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x, y\<rangle>) (List.product (enum_trms (cpy x)) (enum_trms (cpy x)))\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      let ?nf2 = "\<lambda>a z. \<lbrace>f (decode_undef (cpx z)) (decode_undef (cpy z)) (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpx (cpy a)))) (decode_undef (cpy (cpy (cpy a))))\<rbrace>"
      have t1: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx z) :: trm\<rbrace>)" by auto
      have t2: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy z) :: trm\<rbrace>)" by auto
      have t3: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx a)) :: trm\<rbrace>)" by auto
      have t4: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx (cpy a))) :: trm\<rbrace>)" by auto
      have t5: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpy (cpy a))) :: trm\<rbrace>)" by auto
      show "n2pr ?nf2" using f t1 t2 t3 t4 t5 by auto
      show "\<forall>a z. ?nf2 \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f a z\<rbrace>" by (simp add: decode_undef_encode encode_prod_def)
      show "n2pr (\<lambda>x y. \<lbrace>List.product (enum_trms (cpy x)) (enum_trms (cpy x))\<rbrace>)"
        by (simp add: n2pr_cpyI n2pr_enum_trms n2pr_product)
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr ?nf" by auto
    show "\<forall>x y. ?nf \<lbrace>x :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>y :: prf_judgment \<times> prf_judgment\<rbrace>
                  = \<lbrace>snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (snd y) \<and> list_ex (\<lambda>z. f (fst z) (snd z) (snd x) (snd (fst y)) (snd (snd y)))
                                                                                     (List.product (enum_trms \<lbrace>snd x\<rbrace>) (enum_trms \<lbrace>snd x\<rbrace>))\<rbrace>"
    proof (intro allI)
      fix x :: "(prf_proof \<times> trm fset) \<times> trm"
      fix y :: "prf_judgment \<times> prf_judgment"
      have h1: "decode_undef (cpy (cpx \<lbrace>y\<rbrace>)) = snd (fst y)" by (metis cpair_cpx_simp decode_undef_cpy encode_prod_def)
      have h2: "decode_undef (cpy (cpy \<lbrace>y\<rbrace>)) = snd (snd y)" by (metis cpair_cpy_simp decode_undef_cpy encode_prod_def)
      have h3: "(cpy \<lbrace>x\<rbrace>) = \<lbrace>snd x\<rbrace>" by (simp add: encode_prod_def)
      have "\<lbrace>list_ex (\<lambda>z. f (fst z) (snd z) (decode_undef (cpy \<lbrace>x\<rbrace>)) (decode_undef (cpy (cpx \<lbrace>y\<rbrace>))) (decode_undef (cpy (cpy \<lbrace>y\<rbrace>)))) (List.product (enum_trms (cpy \<lbrace>x\<rbrace>)) (enum_trms (cpy \<lbrace>x\<rbrace>)))\<rbrace>
          = \<lbrace>list_ex (\<lambda>z. f (fst z) (snd z) (snd x) (snd (fst y)) (snd (snd y))) (List.product (enum_trms \<lbrace>snd x\<rbrace>) (enum_trms \<lbrace>snd x\<rbrace>))\<rbrace>"
        using h1 h2 h3 by (simp add: decode_undef_encode)
      then show "?nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (snd y) \<and> list_ex (\<lambda>z. f (fst z) (snd z) (snd x) (snd (fst y)) (snd (snd y)))
                                                                                     (List.product (enum_trms \<lbrace>snd x\<rbrace>) (enum_trms \<lbrace>snd x\<rbrace>))\<rbrace>"
        by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    qed
  qed
qed

lemma two_prems_two_uvarsE [elim]: "two_prems_two_uvars f P \<Gamma> c \<Longrightarrow> (\<exists>a b c1 c2. f a b c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>)"
proof -
  assume "two_prems_two_uvars f P \<Gamma> c"
  then obtain c1 c2 where h: "list_ex (\<lambda>z. f (fst z) (snd z) c c1 c2) (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>)) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>"
    using two_prems_two_uvars_def primrec_derives_rule2_correct by fastforce
  then obtain a b where "f a b c c1 c2" by (meson Bex_set)
  then show "\<exists>a b c1 c2. f a b c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" using h by blast
qed

lemma two_prems_two_uvarsI [intro]: "(\<exists>a b c1 c2. f a b c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> \<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace> \<and> \<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>) \<Longrightarrow>
                                   two_prems_two_uvars f P \<Gamma> c"
proof -
  assume "\<exists>a b c1 c2. f a b c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> \<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace> \<and> \<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>"
  then obtain a b c1 c2 where h: "f a b c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> \<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace> \<and> \<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" by blast
  from h have a: "a \<in> set (enum_trms \<lbrace>c\<rbrace>)" using trm.enum_correct by blast
  from h have b: "b \<in> set (enum_trms \<lbrace>c\<rbrace>)" using trm.enum_correct by blast
  from a b have "(a,b) \<in> set (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))" by simp
  then have "list_ex (\<lambda>z. f (fst z) (snd z) c c1 c2) (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))"
    using Bex_set h by fastforce
  then show "two_prems_two_uvars f P \<Gamma> c" using two_prems_two_uvars_def h primrec_derives_rule2_correct by auto
qed

definition two_prems_three_uvarsP where
  "two_prems_three_uvarsP f \<equiv> primrec_derives_rule2 (\<lambda>x y. snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (snd y) \<and>
                                                  list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y)) (snd (snd y)))
                                                  (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (List.product
                                                                (enum_trms \<lbrace>fst (fst x)\<rbrace>)
                                                                (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>)))))"

lemma n2pr_two_prems_three_uvarsP: "(\<And>t1 t2 t3 t4 t5 t6. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y) (t5 x y) (t6 x y)\<rbrace>)) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (two_prems_three_uvarsP f) x y\<rbrace>)"
proof -
  assume f: "\<And>t1 t2 t3 t4 t5 t6. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y) (t5 x y) (t6 x y)\<rbrace>)"
  show "n2pr (\<lambda>x y. \<lbrace>try_rule (two_prems_three_uvarsP f) x y\<rbrace>)"
    unfolding two_prems_three_uvarsP_def
  proof (intro n2pr_primrec_derives_rule2)
    let ?nf = "\<lambda>x y. \<lbrace>cpy (cpx x) = cpx (cpx y) \<and> cpy (cpx x) = cpx (cpy y) \<and>
                      list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (decode_undef (cpy x)) (decode_undef (cpy (cpx y))) (decode_undef (cpy (cpy y))))
                              (List.product (enum_trms (cpx (cpx x))) (List.product (enum_trms (cpx (cpx x))) (enum_trms (\<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>))))\<rbrace>"
    let ?f = "\<lambda>a z. f (fst z) (fst (snd z)) (snd (snd z)) (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpx (cpy a)))) (decode_undef (cpy (cpy (cpy a))))"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x, y\<rangle>) (List.product (enum_trms (cpx (cpx x))) (List.product (enum_trms (cpx (cpx x))) (enum_trms  (\<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>))))\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      let ?nf2 = "\<lambda>a z. \<lbrace>f (decode_undef (cpx z)) (decode_undef (cpx (cpy z))) (decode_undef (cpy (cpy z))) (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpx (cpy a)))) (decode_undef (cpy (cpy (cpy a))))\<rbrace>"
      have t1: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx z) :: trm\<rbrace>)" by auto
      have t2: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx (cpy z)) :: trm\<rbrace>)" by auto
      have t3: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpy z)) :: trm\<rbrace>)" by auto
      have t4: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx a)) :: trm\<rbrace>)" by auto
      have t5: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx (cpy a))) :: trm\<rbrace>)" by auto
      have t6: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpy (cpy a))) :: trm\<rbrace>)" by auto
      show "n2pr ?nf2" using f t1 t2 t3 t4 t5 t6 by auto
      show "\<forall>a z. ?nf2 \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f a z\<rbrace>" by (simp add: decode_undef_encode encode_prod_def)
      have l: "n2pr (\<lambda>x y. \<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace>)"
        by (intro n2pr_rep_varsI, auto)
      have r: "n2pr (\<lambda>x y. \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>)"
        by (intro n2pr_rep_varsI, auto)
      have "n2pr (\<lambda>x y. \<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>)"
        using l r by auto
      then show "n2pr (\<lambda>x y. \<lbrace>List.product (enum_trms (cpx (cpx x))) (List.product (enum_trms (cpx (cpx x))) (enum_trms (\<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>)))\<rbrace>)"
        by (simp add: n2pr_cpyI n2pr_cpxI n2pr_enum_trms n2pr_product)
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr ?nf" by auto
    show "\<forall>x y. ?nf \<lbrace>x :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>y :: prf_judgment \<times> prf_judgment\<rbrace>
                  = \<lbrace>snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (snd y) \<and> list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y)) (snd (snd y)))
                                                                                     (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>))))\<rbrace>"
    proof (intro allI)
      fix x :: "(prf_proof \<times> trm fset) \<times> trm"
      fix y :: "prf_judgment \<times> prf_judgment"
      have h1: "decode_undef (cpy (cpx \<lbrace>y\<rbrace>)) = snd (fst y)" by (metis cpair_cpx_simp decode_undef_cpy encode_prod_def)
      have h2: "decode_undef (cpy (cpy \<lbrace>y\<rbrace>)) = snd (snd y)" by (metis cpair_cpy_simp decode_undef_cpy encode_prod_def)
      have h3: "(cpy \<lbrace>x\<rbrace>) = \<lbrace>snd x\<rbrace>" by (simp add: encode_prod_def)
      have "\<lbrace>list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (decode_undef (cpy \<lbrace>x\<rbrace>)) (decode_undef (cpy (cpx \<lbrace>y\<rbrace>))) (decode_undef (cpy (cpy \<lbrace>y\<rbrace>)))) (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>))))\<rbrace>
          = \<lbrace>list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y)) (snd (snd y))) (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>))))\<rbrace>"
        using h1 h2 h3 by (simp add: decode_undef_encode)
      then show "?nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>
                  = \<lbrace>snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (snd y) \<and> list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y)) (snd (snd y)))
                                                                                     (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>))))\<rbrace>"
        by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    qed
  qed
qed

lemma two_prems_three_uvarsPE [elim]: "two_prems_three_uvarsP f P \<Gamma> c \<Longrightarrow> (\<exists>x y z c1 c2. f x y z c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>)"
proof -
  assume "two_prems_three_uvarsP f P \<Gamma> c"
  then obtain c1 c2 where h: "list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) c c1 c2) (List.product (enum_trms \<lbrace>P\<rbrace>) (List.product (enum_trms \<lbrace>P\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>)))) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>"
    using primrec_derives_rule2_correct two_prems_three_uvarsP_def by auto
  then obtain x y z where "f x y z c c1 c2" by (meson Bex_set)
  then show "\<exists>x y z c1 c2. f x y z c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" using h by blast
qed

lemma two_prems_three_uvarsPI [intro]: "(\<exists>x y z c1 c2. f x y z c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>) \<Longrightarrow>
                                   two_prems_three_uvarsP f P \<Gamma> c"
proof -
  assume "\<exists>x y z c1 c2. f x y z c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
  then obtain x y z c1 c2 where h: "f x y z c c1 c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>" by blast
  from h have x: "x \<in> set (enum_trms \<lbrace>P\<rbrace>)" using trm.enum_correct by blast
  from h have y: "y \<in> set (enum_trms \<lbrace>P\<rbrace>)" using trm.enum_correct by blast
  from h have z: "z \<in> set (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>))" using trm.enum_correct by blast
  from x y z have "(x,(y,z)) \<in> set (List.product (enum_trms \<lbrace>P\<rbrace>) (List.product (enum_trms \<lbrace>P\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>))))" by simp
  then have "list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) c c1 c2) (List.product (enum_trms \<lbrace>P\<rbrace>) (List.product (enum_trms \<lbrace>P\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>))))"
    using Bex_set h by fastforce
  then show "two_prems_three_uvarsP f P \<Gamma> c" using two_prems_three_uvarsP_def h primrec_derives_rule2_correct by auto
qed

definition three_prems_three_uvarsP where
  "three_prems_three_uvarsP f \<equiv> primrec_derives_rule3
                               (\<lambda>x y. snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (fst (snd y)) \<and> snd (fst x) = fst (snd (snd y)) \<and>
                                list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y)) (snd (fst (snd y))) (snd (snd (snd y))))
                                (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (List.product
                                              (enum_trms \<lbrace>fst (fst x)\<rbrace>)
                                              (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>)))))"

lemma n2pr_three_prems_three_uvarsP: "(\<And>t1 t2 t3 t4 t5 t6 t7. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t7 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y) (t5 x y) (t6 x y) (t7 x y)\<rbrace>)) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (three_prems_three_uvarsP f) x y\<rbrace>)"
proof -
  assume f: "\<And>t1 t2 t3 t4 t5 t6 t7. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t7 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y) (t5 x y) (t6 x y) (t7 x y) \<rbrace>)"
  show "n2pr (\<lambda>x y. \<lbrace>try_rule (three_prems_three_uvarsP f) x y\<rbrace>)"
    unfolding three_prems_three_uvarsP_def
  proof (intro n2pr_primrec_derives_rule3)
    let ?nf = "\<lambda>x y. \<lbrace>cpy (cpx x) = cpx (cpx y) \<and> cpy (cpx x) = cpx (cpx (cpy y)) \<and> cpy (cpx x) = cpx (cpy (cpy y)) \<and>
                      list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (decode_undef (cpy x)) (decode_undef (cpy (cpx y))) (decode_undef (cpy (cpx (cpy y)))) (decode_undef (cpy (cpy (cpy y)))))
                              (List.product (enum_trms (cpx (cpx x)))
                              (List.product (enum_trms (cpx (cpx x)))
                                            (enum_trms (\<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>))))\<rbrace>"
    let ?f = "\<lambda>a z. f (fst z) (fst (snd z)) (snd (snd z)) (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpx (cpy a)))) (decode_undef (cpy (cpx (cpy (cpy a))))) (decode_undef (cpy (cpy (cpy (cpy a)))))"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x, y\<rangle>) (List.product (enum_trms (cpx (cpx x)))
                              (List.product (enum_trms (cpx (cpx x)))
                                            (enum_trms (\<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>))))\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      let ?nf2 = "\<lambda>a z. \<lbrace>f (decode_undef (cpx z)) (decode_undef (cpx (cpy z))) (decode_undef (cpy (cpy z))) (decode_undef (cpy (cpx a))) (decode_undef (cpy (cpx (cpy a)))) (decode_undef (cpy (cpx (cpy (cpy a))))) (decode_undef (cpy (cpy (cpy (cpy a)))))\<rbrace>"
      have t1: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx z) :: trm\<rbrace>)" by auto
      have t2: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx (cpy z)) :: trm\<rbrace>)" by auto
      have t3: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpy z)) :: trm\<rbrace>)" by auto
      have t4: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx a)) :: trm\<rbrace>)" by auto
      have t5: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx (cpy a))) :: trm\<rbrace>)" by auto
      have t6: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx (cpy (cpy a)))) :: trm\<rbrace>)" by auto
      have t7: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpy (cpy (cpy a)))) :: trm\<rbrace>)" by auto
      show "n2pr ?nf2" using f t1 t2 t3 t4 t5 t6 t7 by auto
      show "\<forall>a z. ?nf2 \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f a z\<rbrace>" by (simp add: decode_undef_encode encode_prod_def)
      have l: "n2pr (\<lambda>x y. \<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace>)"
        by (intro n2pr_rep_varsI, auto)
      have r: "n2pr (\<lambda>x y. \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>)"
        by (intro n2pr_rep_varsI, auto)
      have "n2pr (\<lambda>x y. \<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>)"
        using l r by auto
      then show "n2pr (\<lambda>x y. \<lbrace>List.product (enum_trms (cpx (cpx x))) (List.product (enum_trms (cpx (cpx x))) (enum_trms (\<lbrace>rep_vars (Suc (cpy x)) (decode_undef (cpy x))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy x))) (decode_undef (cpy x))\<rbrace>)))\<rbrace>)"
        by (simp add: n2pr_cpyI n2pr_cpxI n2pr_enum_trms n2pr_product)
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr ?nf" by auto
    show "\<forall>a b. ?nf \<lbrace>a :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>b :: prf_judgment \<times> prf_judgment \<times> prf_judgment\<rbrace>
                  = \<lbrace>snd (fst a) = fst (fst b) \<and> snd (fst a) = fst (fst (snd b)) \<and> snd (fst a) = fst (snd (snd b)) \<and>
     list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd a) (snd (fst b)) (snd (fst (snd b))) (snd (snd (snd b))))
      (List.product (enum_trms \<lbrace>fst (fst a)\<rbrace>) (List.product (enum_trms \<lbrace>fst (fst a)\<rbrace>)
       (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd a\<rbrace>) (snd a)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd a\<rbrace>)) (snd a)\<rbrace>))))\<rbrace>"
    proof (intro allI)
      fix a :: "(prf_proof \<times> trm fset) \<times> trm"
      fix b :: "prf_judgment \<times> prf_judgment \<times> prf_judgment"
      have h1: "decode_undef (cpy (cpx \<lbrace>b\<rbrace>)) = snd (fst b)" by (metis cpair_cpx_simp decode_undef_cpy encode_prod_def)
      have h2: "decode_undef (cpy (cpx (cpy \<lbrace>b\<rbrace>))) = snd (fst (snd b))"
        by (metis cpair_cpx_simp cpair_cpy_simp decode_undef_cpy encode_prod_def)
      have h3: "decode_undef (cpy (cpy (cpy \<lbrace>b\<rbrace>))) = snd (snd (snd b))"
        by (metis cpair_cpy_simp decode_undef_cpy encode_prod_def)
      have h4: "(cpy \<lbrace>a\<rbrace>) = \<lbrace>snd a\<rbrace>" by (simp add: encode_prod_def)
      have "(((enum_trms (\<lbrace>rep_vars (Suc (cpy \<lbrace>a\<rbrace>)) (decode_undef (cpy \<lbrace>a\<rbrace>))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy \<lbrace>a\<rbrace>))) (decode_undef (cpy \<lbrace>a\<rbrace>))\<rbrace>))))
      = (((enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd a\<rbrace>) (snd a)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd a\<rbrace>)) (snd a)\<rbrace>))))"
        using decode_undef_cpy by (metis h4)
      then have "(List.product (enum_trms (cpx (cpx \<lbrace>a\<rbrace>)))
        (List.product (enum_trms (cpx (cpx \<lbrace>a\<rbrace>))) (enum_trms (\<lbrace>rep_vars (Suc (cpy \<lbrace>a\<rbrace>)) (decode_undef (cpy \<lbrace>a\<rbrace>))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy \<lbrace>a\<rbrace>))) (decode_undef (cpy \<lbrace>a\<rbrace>))\<rbrace>))))
      = (List.product (enum_trms \<lbrace>fst (fst a)\<rbrace>) (List.product (enum_trms \<lbrace>fst (fst a)\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd a\<rbrace>) (snd a)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd a\<rbrace>)) (snd a)\<rbrace>))))"
        by (metis cpair_cpx_simp encode_prod_def)
      then have "\<lbrace>list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (decode_undef (cpy \<lbrace>a\<rbrace>)) (decode_undef (cpy (cpx \<lbrace>b\<rbrace>))) (decode_undef (cpy (cpx (cpy \<lbrace>b\<rbrace>)))) (decode_undef (cpy (cpy (cpy \<lbrace>b\<rbrace>)))))
                              (List.product (enum_trms (cpx (cpx \<lbrace>a\<rbrace>)))
                              (List.product (enum_trms (cpx (cpx \<lbrace>a\<rbrace>)))
                                            (enum_trms (\<lbrace>rep_vars (Suc (cpy \<lbrace>a\<rbrace>)) (decode_undef (cpy \<lbrace>a\<rbrace>))\<rbrace> + \<lbrace>rep_vars (Suc (Suc (cpy \<lbrace>a\<rbrace>))) (decode_undef (cpy \<lbrace>a\<rbrace>))\<rbrace>))))\<rbrace>
          = \<lbrace>list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd a) (snd (fst b)) (snd (fst (snd b))) (snd (snd (snd b)))) (List.product (enum_trms \<lbrace>fst (fst a)\<rbrace>) (List.product
                                              (enum_trms \<lbrace>fst (fst a)\<rbrace>)
                                              (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd a\<rbrace>) (snd a)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd a\<rbrace>)) (snd a)\<rbrace>))))\<rbrace>"
        using h1 h2 h3 h4 decode_undef_encode by (smt (verit, best) Bex_set) 
      then show "?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace>
                  = \<lbrace>snd (fst a) = fst (fst b) \<and>
     snd (fst a) = fst (fst (snd b)) \<and>
     snd (fst a) = fst (snd (snd b)) \<and>
     list_ex
      (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd a) (snd (fst b))
         (snd (fst (snd b))) (snd (snd (snd b))))
      (List.product (enum_trms \<lbrace>fst (fst a)\<rbrace>)
        (List.product (enum_trms \<lbrace>fst (fst a)\<rbrace>)
       (enum_trms
         (\<lbrace>rep_vars (Suc \<lbrace>snd a\<rbrace>) (snd a)\<rbrace> +
          \<lbrace>rep_vars (Suc (Suc \<lbrace>snd a\<rbrace>)) (snd a)\<rbrace>))))\<rbrace>"
        by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    qed
  qed
qed

lemma three_prems_three_uvarsPE [elim]: "three_prems_three_uvarsP f P \<Gamma> c \<Longrightarrow> (\<exists>x y z c1 c2 c3. f x y z c c1 c2 c3 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk>)"
proof -
  assume "three_prems_three_uvarsP f P \<Gamma> c"
  then have "\<exists>\<Gamma>1 c1 \<Gamma>2 c2 \<Gamma>3 c3. (\<lambda>x y. snd (fst x) = fst (fst y) \<and>
      snd (fst x) = fst (fst (snd y)) \<and>
      snd (fst x) = fst (snd (snd y)) \<and>
      list_ex
       (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y))
          (snd (fst (snd y))) (snd (snd (snd y))))
       (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>)
      (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>)
        (enum_trms
          (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> +
        \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>))))) ((P, \<Gamma>), c) ((\<Gamma>1, c1),((\<Gamma>2,c2), (\<Gamma>3, c3)))
                                \<and> (\<Gamma>1,c1) \<in> set P \<and> (\<Gamma>2,c2) \<in> set P \<and> (\<Gamma>3,c3) \<in> set P"
    unfolding three_prems_three_uvarsP_def using primrec_derives_rule3_correct by (smt (z3) Bex_set)
  then obtain c1 c2 c3 where h: "list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) c c1 c2 c3)
                                (List.product (enum_trms \<lbrace>P\<rbrace>)
                                (List.product (enum_trms \<lbrace>P\<rbrace>)
                                 (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>))))
                                \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk>"
    by force
  then obtain x y z where "f x y z c c1 c2 c3" by (meson Bex_set)
  then show "\<exists>x y z c1 c2 c3. f x y z c c1 c2 c3 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk>" using h by blast
qed

lemma three_prems_three_uvarsPI [intro]: "(\<exists>x y z c1 c2 c3. f x y z c c1 c2 c3 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>) \<Longrightarrow>
                                   three_prems_three_uvarsP f P \<Gamma> c"
proof -
  assume "\<exists>x y z c1 c2 c3. f x y z c c1 c2 c3 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
  then obtain x y z c1 c2 c3 where h: "f x y z c c1 c2 c3 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>" by blast
  from h have x: "x \<in> set (enum_trms \<lbrace>P\<rbrace>)" using trm.enum_correct by blast
  from h have y: "y \<in> set (enum_trms \<lbrace>P\<rbrace>)" using trm.enum_correct by blast
  from h have z: "z \<in> set (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>))" using trm.enum_correct by blast
  from x y z have "(x,(y,z)) \<in> set (List.product (enum_trms \<lbrace>P\<rbrace>) (List.product (enum_trms \<lbrace>P\<rbrace>) (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>))))" by simp
  then have "list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) c c1 c2 c3)
                                (List.product (enum_trms \<lbrace>P\<rbrace>)
                                (List.product (enum_trms \<lbrace>P\<rbrace>)
                                 (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>))))"
    using Bex_set h by fastforce
  then have "\<exists>\<Gamma>1 c1 \<Gamma>2 c2 \<Gamma>3 c3. (\<lambda>x y. snd (fst x) = fst (fst y) \<and> snd (fst x) = fst (fst (snd y)) \<and> snd (fst x) = fst (snd (snd y)) \<and>
                                list_ex (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y)) (snd (fst (snd y))) (snd (snd (snd y))))
                                (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>) (List.product
                                              (enum_trms \<lbrace>fst (fst x)\<rbrace>)
                                              (enum_trms (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>))))) ((P, \<Gamma>), c) ((\<Gamma>1, c1), (\<Gamma>2, c2), \<Gamma>3, c3) \<and>
     (\<Gamma>1, c1) \<in> set P \<and> (\<Gamma>2, c2) \<in> set P \<and> (\<Gamma>3, c3) \<in> set P"
    using h by auto
  then show "three_prems_three_uvarsP f P \<Gamma> c"
    unfolding three_prems_three_uvarsP_def using h primrec_derives_rule3_correct[of "(\<lambda>x y. snd (fst x) = fst (fst y) \<and>
      snd (fst x) = fst (fst (snd y)) \<and>
      snd (fst x) = fst (snd (snd y)) \<and>
      list_ex
       (\<lambda>z. f (fst z) (fst (snd z)) (snd (snd z)) (snd x) (snd (fst y))
          (snd (fst (snd y))) (snd (snd (snd y))))
       (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>)
      (List.product (enum_trms \<lbrace>fst (fst x)\<rbrace>)
        (enum_trms
          (\<lbrace>rep_vars (Suc \<lbrace>snd x\<rbrace>) (snd x)\<rbrace> +
        \<lbrace>rep_vars (Suc (Suc \<lbrace>snd x\<rbrace>)) (snd x)\<rbrace>)))))"]
      by blast
qed

definition one_prem_two_uvars where
  "one_prem_two_uvars f \<equiv> one_prem_one_uvar (\<lambda>a c c'. list_ex (\<lambda>z. f a z c c') (enum_trms \<lbrace>c\<rbrace>))"

lemma n2pr_one_prem_two_uvars: "(\<And>t1 t2 t3 t4. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y)\<rbrace>)) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>try_rule (one_prem_two_uvars f) x y\<rbrace>)"
proof -
  assume f: "\<And>t1 t2 t3 t4. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow>
                                 n2pr (\<lambda>x y. \<lbrace>f (t1 x y) (t2 x y) (t3 x y) (t4 x y)\<rbrace>)"
  let ?f = "\<lambda>a z. f (decode_undef (opt_nth_enc a 0 - 1)) z (decode_undef (opt_nth_enc a 1 - 1)) (decode_undef (opt_nth_enc a 2 - 1))"
  let ?nf = "\<lambda>a z. \<lbrace>f (decode_undef (opt_nth_enc a 0 - 1)) (decode_undef z) (decode_undef (opt_nth_enc a 1 - 1)) (decode_undef (opt_nth_enc a 2 - 1))\<rbrace>"
  show "n2pr (\<lambda>x y. \<lbrace>try_rule (one_prem_two_uvars f) x y\<rbrace>)"
    unfolding one_prem_two_uvars_def
  proof (intro n2pr_one_prem_one_uvar)
    show "\<And>t1 t2 t3. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow>
            n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. f (t1 x y) z (t2 x y) (t3 x y)) (enum_trms \<lbrace>t2 x y\<rbrace>)\<rbrace>)"
    proof -
      fix t1 t2 t3 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
      assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)"
      have pr: "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<lbrace>[t1 x y, t2 x y, t3 x y]\<rbrace>) (enum_trms \<lbrace>t2 x y\<rbrace>)\<rbrace>)"
      proof (intro n2pr_list_ex_capture)
        have "\<And>n. n2pr (\<lambda>a z. \<lbrace>(opt_nth_enc a n - 1)\<rbrace>)" using n2pr_opt_nth_enc n2pr_subI by simp
        then have "\<And>n. n2pr (\<lambda>a z. \<lbrace>decode_undef (opt_nth_enc a n - 1) :: trm\<rbrace>)" using n2pr_comp_subI trm.n2pr_decode_undef by fastforce
        then show "n2pr ?nf" using f trm.n2pr_decode_undef by presburger
        show "\<forall>a z. ?nf \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f a z\<rbrace>" by (simp add: decode_undef_encode)
        show "n2pr (\<lambda>x y. \<lbrace>enum_trms \<lbrace>t2 x y\<rbrace>\<rbrace>)" using t2 n2pr_enum_trms by auto
        show "n2pr (\<lambda>x y. \<lbrace>\<lbrace>[t1 x y, t2 x y, t3 x y]\<rbrace>\<rbrace>)" using t1 t2 t3 encode_list.simps by fastforce
      qed
      have arg1: "\<And>x y. decode_undef (opt_nth_enc \<lbrace>[t1 x y, t2 x y, t3 x y]\<rbrace> 0 - 1) = t1 x y"
        by (metis (no_types, lifting) decode_undef_encode encode_option_unwrap length_greater_0_conv list.distinct(1) nth_Cons_0 opt_nth_def opt_nth_enc_correct)
      have arg2: "\<And>x y. decode_undef (opt_nth_enc \<lbrace>[t1 x y, t2 x y, t3 x y]\<rbrace> 1 - 1) = t2 x y"
        by (metis (no_types, lifting) Cons_enc_correct Cons_enc_def Suc_lessD add.right_neutral add_Suc_right decode_undef_encode diff_add_inverse encode_list.simps(2) lessI list.size(3,4) nth_Cons_0 nth_Cons_Suc opt_nth_def opt_nth_enc_correct plus_1_eq_Suc prod.sel(1))
      have arg3: "\<And>x y. decode_undef (opt_nth_enc \<lbrace>[t1 x y, t2 x y, t3 x y]\<rbrace> 2 - 1) = t3 x y"
        by (metis One_nat_def Suc_1 decode_undef_encode encode_option_unwrap length_Cons lessI list.size(3) nth_Cons_0 nth_Cons_Suc opt_nth_def opt_nth_enc_correct)
      have "(\<lambda>x y. \<lbrace>list_ex (?f \<lbrace>[t1 x y, t2 x y, t3 x y]\<rbrace>) (enum_trms \<lbrace>t2 x y\<rbrace>)\<rbrace>) = (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. f (t1 x y) z (t2 x y) (t3 x y)) (enum_trms \<lbrace>t2 x y\<rbrace>)\<rbrace>)"
        using arg1 arg2 arg3 by presburger
      then show "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. f (t1 x y) z (t2 x y) (t3 x y)) (enum_trms \<lbrace>t2 x y\<rbrace>)\<rbrace>)"
        using pr by simp
    qed
  qed
qed

lemma one_prem_two_uvarsE [elim]: "one_prem_two_uvars f P \<Gamma> c \<Longrightarrow> (\<exists>a b c'. f a b c c' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>)"
  unfolding one_prem_two_uvars_def
  using one_prem_one_uvarE by (meson Bex_set)

lemma one_prem_two_uvarsI [intro]: "(\<exists>a b c'. f a b c c' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk> \<and> \<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace> \<and> \<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>) \<Longrightarrow> one_prem_two_uvars f P \<Gamma> c"
  unfolding one_prem_two_uvars_def
  using one_prem_one_uvarI by (meson Bex_set trm.enum_correct)

lemma PC_enc: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> \<lbrace>c\<rbrace> \<le> \<lbrace>P\<rbrace>"
proof -
  assume "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>"
  then have "(\<Gamma>, c) \<in> set P" by simp
  then have "\<lbrace>(\<Gamma>, c)\<rbrace> \<le> \<lbrace>P\<rbrace>" by (simp add: encode_list_lt less_or_eq_imp_le)
  then show "\<lbrace>c\<rbrace> \<le> \<lbrace>P\<rbrace>" using encode_prod_y_le order_trans by blast
qed

lemma var_le_rep_vars: "\<And>i. i \<ge> x \<Longrightarrow> \<lbrace>trmVar x\<rbrace> \<le> \<lbrace>rep_vars i t\<rbrace>"
proof (induction t)
  case (trmVar x')
  then show ?case
    by (simp add: cpair_y_le encode_trm_def)
next
  case (trmOpr op nb T)
  then show ?case
  proof (cases T)
    case Nil
    then show ?thesis using cpair_y_le encode_trm_def nat_less_le rep_vars.simps(2) trmOpr.prems
    trm_encode.simps(1) by presburger
  next
    case (Cons t T')
    then have "\<lbrace>trmVar x\<rbrace> \<le> \<lbrace>rep_vars (i+nb) t\<rbrace>"
      by (simp add: trans_le_add1 trmOpr.IH trmOpr.prems)
    have "\<lbrace>rep_vars (i+nb) t\<rbrace> \<le> \<lbrace>rep_vars i (trmOpr op nb T)\<rbrace>"
      using arg_lt_op local.Cons nat_less_le by auto
    then show ?thesis
      using \<open>\<lbrace>trmVar x\<rbrace> \<le> \<lbrace>rep_vars (i+nb) t\<rbrace>\<close> le_trans by blast
  qed
qed

lemma ub: "\<And>i j t'. i \<ge> j \<Longrightarrow> i > \<lbrace>([j \<Zpinj> (t' :: trm)]t)\<rbrace> \<Longrightarrow> \<lbrace>t\<rbrace> \<le> \<lbrace>rep_vars i ([j \<Zpinj> t']t)\<rbrace>"
proof (induction t)
  case (trmVar x)
  show ?case
  proof (cases "j = x")
    case True
    then have "i \<ge> x" using trmVar.prems(1) by blast
    then show ?thesis
    proof (induction t')
      case (trmVar x')
      then have "rep_vars i ([j \<Zpinj> trmVar x'] trmVar x) = trmVar i" by (simp add: True)
      then show ?case by (simp add: cpair_y_le encode_trm_def trmVar)
    next
      case (trmOpr op' nb' T')
      then show ?case using var_le_rep_vars by blast
    qed
  next
    case False
    then show ?thesis
      by (metis dual_order.strict_trans enc_fv linorder_not_less sub1_trm_var_ne trmVar.prems(2) trm_free.simps(1) var_le_rep_vars)
  qed
next
  case (trmOpr op nb T)
  have ih: "\<And>t. t \<in> set T \<Longrightarrow> \<lbrace>t\<rbrace> \<le> \<lbrace>rep_vars (i+nb) ([j+nb \<Zpinj> trm_lift 0 nb t']t)\<rbrace>"
  proof -
    fix t
    assume "t \<in> set T"
    then have "\<lbrace>[j+nb \<Zpinj> trm_lift 0 nb t']t\<rbrace> < \<lbrace>[j \<Zpinj> t']trmOpr op nb T\<rbrace>"
      by (metis arg_lt_op lift_trm_eq mem_map sub1_trm_opr)
    then have "\<lbrace>[j+nb \<Zpinj> trm_lift 0 nb t']t\<rbrace> < i" using le_trans trmOpr.prems by simp
    then show "\<lbrace>t\<rbrace> \<le> \<lbrace>rep_vars (i+nb) ([j+nb \<Zpinj> trm_lift 0 nb t']t)\<rbrace>"
      by (simp add: \<open>t \<in> set T\<close> trmOpr.IH trmOpr.prems(1))
  qed
  then show ?case
  proof (cases T)
    case Nil
    then have "rep_vars i ([j \<Zpinj> t']trmOpr op nb T) = trmVar i" by (simp add: sub1_trm_opr)
    then show ?thesis
      by (metis cpair_yle encode_trm_def le_trans list.map_disc_iff local.Nil nat_less_le sub1_trm_opr trmOpr.prems(2) trm_encode.simps(1))
  next
    case (Cons a T')
    then have "rep_vars i ([j⤔t']trmOpr op nb T) = trmOpr op nb (map (rep_vars (i+nb)) (map (trm_sub1 (j+nb) (trm_lift 0 nb t')) T))"
      by (simp add: sub1_trm_eq)
    then have "rep_vars i ([j⤔t']trmOpr op nb T) = trmOpr op nb (map (rep_vars (i+nb) \<circ> (trm_sub1 (j+nb) (trm_lift 0 nb t'))) T)"
      by auto
    then show ?thesis by (metis ih comp_apply encode_list_map_le opr_le sub1_trm_eq)
  qed
qed

locale primrec_sub = trm_eq_prim + wff_primrec + well_formed_predicate_sub1 + trmVar_wft
begin

(* pr_eq_subs:     "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]p\<rbrakk> \<Longrightarrow> isfm p \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>b]p\<rbrakk>" *)
definition primrec_eq_subs :: derives_rule where
  "primrec_eq_subs \<equiv> two_prems_three_uvarsP (\<lambda>x y z c c1 c2. c1 = (x \<^bold>= y) \<and> wff z \<and>
                                                             list_ex (\<lambda>i. c = [i \<Zpinj> y]z \<and> c2 = [i \<Zpinj> x]z) [0..<Suc (Suc \<lbrace>z\<rbrace>)])"

lemma n2pr_primrec_eq_subs: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_eq_subs x y\<rbrace>)"
  unfolding primrec_eq_subs_def
proof (intro n2pr_two_prems_three_uvarsP)
  show "\<And>t1 t2 t3 t4 t5 t6. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>) \<Longrightarrow>
    n2pr (\<lambda>x y. \<lbrace>t5 x y = t1 x y \<^bold>= t2 x y \<and> wff (t3 x y) \<and>
       list_ex (\<lambda>i. t4 x y = [i\<Zpinj>t2 x y]t3 x y \<and> t6 x y = [i\<Zpinj>t1 x y]t3 x y) [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)]\<rbrace>)"
  proof -
    fix t1 t2 t3 t4 t5 t6 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)" and t4: "n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>)" and t5: "n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>)" and t6: "n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>)"
    let ?f = "\<lambda>a i. t4 (cpx a) (cpy a) = [i\<Zpinj>t2 (cpx a) (cpy a)]t3 (cpx a) (cpy a) \<and> t6 (cpx a) (cpy a) = [i\<Zpinj>t1 (cpx a) (cpy a)] t3 (cpx a) (cpy a)"
    have feq: "?f \<langle>x, y\<rangle> = (\<lambda>i. t4 x y = [i\<Zpinj>t2 x y]t3 x y \<and> t6 x y = [i\<Zpinj>t1 x y]t3 x y)"
      by simp
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x, y\<rangle>) [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)]\<rbrace>)"
    proof (intro n2pr_list_ex_capture[of "\<lambda>x y. \<lbrace>?f x y\<rbrace>" ?f])
      show "n2pr (\<lambda>x y. \<lbrace>?f x y\<rbrace>)"
      proof
        show "n2pr (\<lambda>x y. \<lbrace>t4 (cpx x) (cpy x) = [y\<Zpinj>t2 (cpx x) (cpy x)]t3 (cpx x) (cpy x)\<rbrace>)"
        proof
          show "n2pr (\<lambda>x y. \<lbrace>t4 (cpx x) (cpy x)\<rbrace>)" using t4 by auto
          show "n2pr (\<lambda>x y. \<lbrace>[y\<Zpinj>t2 (cpx x) (cpy x)]t3 (cpx x) (cpy x)\<rbrace>)"
            by (intro n2pr_sub1, auto simp add: t2 t3)
        qed
        show "n2pr (\<lambda>x y. \<lbrace>t6 (cpx x) (cpy x) = [y\<Zpinj>t1 (cpx x) (cpy x)]t3 (cpx x) (cpy x)\<rbrace>)"
        proof
          show "n2pr (\<lambda>x y. \<lbrace>t6 (cpx x) (cpy x)\<rbrace>)" using t6 by auto
          show "n2pr (\<lambda>x y. \<lbrace>[y⤔t1 (cpx x) (cpy x)]t3 (cpx x) (cpy x)\<rbrace>)"
            by (intro n2pr_sub1, auto simp add: t1 t3)
        qed
      qed
      show "\<forall>a b. \<lbrace>?f \<lbrace>a\<rbrace> \<lbrace>b\<rbrace>\<rbrace> = \<lbrace>?f a b\<rbrace>" by simp
      have "n2pr (\<lambda>x y. Suc (Suc \<lbrace>t3 x y\<rbrace>))" using t3 n2pr_Suc by auto
      then show "n2pr (\<lambda>x y. \<lbrace>[0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)]\<rbrace>)" using n2pr_upt n2pr_0 by presburger
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then have n2pr_ex: "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>i. t4 x y = [i\<Zpinj>t2 x y]t3 x y \<and> t6 x y = [i\<Zpinj>t1 x y]t3 x y) [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)]\<rbrace>)"
      using feq by auto
    then show "n2pr (\<lambda>x y. \<lbrace>t5 x y = t1 x y \<^bold>= t2 x y \<and> wff (t3 x y) \<and>
       list_ex (\<lambda>i. t4 x y = [i\<Zpinj>t2 x y]t3 x y \<and> t6 x y = [i\<Zpinj>t1 x y]t3 x y) [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)]\<rbrace>)"
    unfolding trmEq_def using t1 t2 t3 t5 n2pr_eq n2pr_wff by auto
  qed
qed

lemma primrec_eq_subsE [elim]: "primrec_eq_subs P \<Gamma> c \<Longrightarrow> (\<exists>a b i z. c = ([i\<Zpinj>b]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]z\<rbrakk> \<and> wff z)"
proof -
  assume "primrec_eq_subs P \<Gamma> c"
  then obtain x y z c1 c2 where h: "c1 = (x \<^bold>= y) \<and> wff z \<and> list_ex (\<lambda>i. c = [i \<Zpinj> y]z \<and> c2 = [i \<Zpinj> x]z) [0..<Suc (Suc \<lbrace>z\<rbrace>)] \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>"
    unfolding primrec_eq_subs_def using two_prems_three_uvarsPE by (smt (verit, best) list_ex_cong)
  then have "Bex (set [0..<Suc (Suc \<lbrace>z\<rbrace>)]) (\<lambda>i. c = [i \<Zpinj> y]z \<and> c2 = [i \<Zpinj> x]z)"
    using Bex_set by blast
  then show "\<exists>a b i z. c = ([i\<Zpinj>b]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]z\<rbrakk> \<and> wff z"
    using h by fastforce
qed

lemma primrec_eq_subsI [intro]: "(\<exists>a b i z. c = ([i\<Zpinj>b]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]z\<rbrakk> \<and> wff z) \<Longrightarrow> primrec_eq_subs P \<Gamma> c"
  unfolding primrec_eq_subs_def
proof (intro two_prems_three_uvarsPI)
  assume "\<exists>a b i z. c = ([i\<Zpinj>b]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]z\<rbrakk> \<and> wff z"
  then obtain a b i z where h: "c = ([i\<Zpinj>b]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]z\<rbrakk> \<and> wff z" by blast
  then have ab: "\<lbrace>a \<^bold>= b\<rbrace> \<le> \<lbrace>P\<rbrace>" using PC_enc by auto
  have "a \<in> set [a,b]" by auto
  then have "\<lbrace>a\<rbrace> < \<lbrace>a \<^bold>= b\<rbrace>" unfolding trmEq_def using arg_lt_op by auto
  then have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>P\<rbrace>" using ab by auto
  have "b \<in> set [a,b]" by auto
  then have "\<lbrace>b\<rbrace> < \<lbrace>a \<^bold>= b\<rbrace>" unfolding trmEq_def using arg_lt_op by auto
  then have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>P\<rbrace>" using ab by auto
  show "\<exists>x y z c1 c2.
    (c1 = x \<^bold>= y \<and> wff z \<and> list_ex (\<lambda>i. c = [i⤔y]z \<and> c2 = [i \<Zpinj> x]z) [0..<Suc (Suc \<lbrace>z\<rbrace>)]) \<and>
    P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and>
    P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
  proof (cases "free i z")
    case True
    then have ifree: "trm_free i z" by (simp add: free_trm)
    show ?thesis
    proof (cases "Suc \<lbrace>c\<rbrace> = i")
      case True
      let ?j = "Suc (Suc \<lbrace>c\<rbrace>)"
      let ?z' = "[i \<Zpinj> trmVar ?j]z"
      have jne: "?j \<noteq> i" using True n_not_Suc_n by blast
      have "\<not>free ?j c"
        by (meson Suc_enc_fresh fresh_nfreeE fresh_trm_fresh lessI nless_le)
      then have "\<not>free ?j z" using nfree_sub h jne by blast
      then have "[?j \<Zpinj> b]?z' = [i \<Zpinj> b]z" using split_sub by simp
      then have "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars ?j c\<rbrace>"
        using ub[of ?j ?j b ?z'] h by simp
      then have z_bound: "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
        using trans_le_add2 by blast
      have "trm_free ?j ?z'" using sub_var_free ifree by auto
      then have "?j < Suc (Suc \<lbrace>?z'\<rbrace>)" using enc_fv free_trm less_Suc_eq less_Suc_eq_le by auto
      then have "list_ex (\<lambda>i. c = [i\<Zpinj>b]?z' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]?z'\<rbrakk>) [0..<Suc (Suc \<lbrace>?z'\<rbrace>)]"
        by (smt (verit) Bex_set \<open>[Suc (Suc \<lbrace>c\<rbrace>)\<Zpinj>b][i\<Zpinj>trmVar (Suc (Suc \<lbrace>c\<rbrace>))]z = [i\<Zpinj>b]z\<close> \<open>\<not> free (Suc (Suc \<lbrace>c\<rbrace>)) z\<close> atLeast_upt atMost_iff enc_fv le_Suc_eq lessThan_Suc_atMost local.h order_less_irrefl split_sub subm_trm_not_free trm_sub1_eq_subm)
      then have "\<exists>c2. list_ex (\<lambda>i. c = [i\<Zpinj>b]?z' \<and> c2 = [i\<Zpinj>a]?z') [0..<Suc (Suc \<lbrace>?z'\<rbrace>)] \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>"
        by (smt (verit, best) Bex_set)
      then show ?thesis using h a b z_bound wff_sub1 wft_trmVar by blast
    next
      case False
      let ?j = "Suc \<lbrace>c\<rbrace>"
      let ?z' = "[i \<Zpinj> trmVar ?j]z"
      have "\<not>free ?j c" using Suc_enc_fresh fresh_nfreeE fresh_trm_fresh by blast
      then have "\<not>free ?j z" using nfree_sub h False by blast
      then have "[?j \<Zpinj> b]?z' = [i \<Zpinj> b]z" using split_sub by simp
      then have "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars ?j c\<rbrace>"
        using ub by (metis Suc_le_eq dual_order.refl local.h)
      then have z_bound: "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
        using trans_le_add1 by blast
      have "trm_free ?j ?z'" using ifree sub_var_free by auto
      then have "?j < Suc (Suc \<lbrace>?z'\<rbrace>)" using enc_fv free_trm less_Suc_eq less_Suc_eq_le by auto
      then have "list_ex (\<lambda>i. c = [i\<Zpinj>b]?z' \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>a]?z'\<rbrakk>) [0..<Suc (Suc \<lbrace>?z'\<rbrace>)]"
        by (smt (verit, ccfv_threshold) Bex_set \<open>\<not> free (Suc \<lbrace>c\<rbrace>) z\<close> atLeast_upt atMost_iff lessThan_Suc_atMost less_Suc_eq_le local.h split_sub)
      then have "\<exists>c2. list_ex (\<lambda>i. c = [i\<Zpinj>b]?z' \<and> c2 = [i\<Zpinj>a]?z') [0..<Suc (Suc \<lbrace>?z'\<rbrace>)] \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>"
        by (smt (verit, best) Bex_set)
      then show ?thesis using h a b z_bound wff_sub1 wft_trmVar by blast
    qed
  next
    case False
    then have cz: "c = z" using h sub1_trm_nfree_eq by auto
    have "\<not>trm_free (Suc \<lbrace>z\<rbrace>) z"
    proof (rule ccontr, simp)
      assume "trm_free (Suc \<lbrace>z\<rbrace>) z"
      then have "Suc \<lbrace>z\<rbrace> \<le> \<lbrace>z\<rbrace>" using enc_fv by simp
      then show False by simp
    qed
    then have "\<not>free (Suc \<lbrace>z\<rbrace>) z" unfolding free_def using trms_trm_membE by blast
    then have "[Suc \<lbrace>z\<rbrace> \<Zpinj> b]z = c" using sub1_trm_nfree_eq cz by auto
    then have le: "Bex (set [0..<Suc (Suc \<lbrace>z\<rbrace>)]) (\<lambda>i. c = [i \<Zpinj> b]z \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i \<Zpinj> a]z\<rbrakk>)"
      using atLeast_upt using False \<open>\<not> free (Suc \<lbrace>z\<rbrace>) z\<close> local.h sub1_trm_free_iff_ex_ne by auto
    have "\<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace>" using t_le_rep_vars_if cz by auto
    then have "\<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>" using trans_le_add1 by blast
    then show ?thesis using le h a b using list_ex_iff by blast
  qed
qed

end

(* pr_subs: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>M\<downharpoonright>\<Gamma> \<turnstile> M\<downharpoonright>c\<rbrakk>" *)
definition primrec_subs :: derives_rule where
  "primrec_subs P \<Gamma> c \<equiv> list_ex (\<lambda>x. list_ex (\<lambda>y. list_subl y (snd x # decode_undef \<lbrace>fst x\<rbrace>) = c # decode_undef \<lbrace>\<Gamma>\<rbrace>)
                                              (gensubs (Suc \<lbrace>trm_list_join (c # decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>)
                                                       (enum_trms (Suc \<lbrace>trm_list_join (snd x # decode_undef \<lbrace>fst x\<rbrace>)\<rbrace>))))
                                 P"

lemma n2pr_primrec_subs: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_subs x y\<rbrace>)"
  oops (* proof just missing a lemma:
proof -
  let ?f1 = "\<lambda>a x. list_ex (\<lambda>y. list_subl y (snd x # decode_undef \<lbrace>fst x :: trm fset\<rbrace>) = snd a # decode_undef \<lbrace>fst a :: trm fset\<rbrace>)
                          (gensubs (Suc \<lbrace>trm_list_join (decode_undef \<lbrace>snd a\<rbrace> # decode_undef \<lbrace>fst a\<rbrace>)\<rbrace>)
                                    (enum_trms (Suc \<lbrace>trm_list_join (snd x # decode_undef \<lbrace>fst x\<rbrace>)\<rbrace>)))"
  let ?nf1 = "\<lambda>a x. \<lbrace>list_ex (\<lambda>y. list_subl y (decode_undef (cpy x) # decode_undef (cpx x)) = decode_undef (cpy a) # decode_undef (cpx a))
                          (gensubs (Suc \<lbrace>trm_list_join (decode_undef (cpy a) # decode_undef (cpx a))\<rbrace>)
                                    (enum_trms (Suc \<lbrace>trm_list_join (decode_undef (cpy x) # decode_undef (cpx x))\<rbrace>)))\<rbrace>"
  have pr: "n2pr (\<lambda>x y. \<lbrace>list_ex (?f1 (decode_undef (cpy x), decode_undef y)) (decode_undef (cpx x))\<rbrace>)"
  proof (intro n2pr_list_ex_capture)
    let ?f2 = "\<lambda>a y. list_subl y (decode_undef (cpy (cpy a)) # decode_undef (cpx (cpy a))) = decode_undef (cpy (cpx a)) # decode_undef (cpx (cpx a))"
    let ?nf2 = "\<lambda>a y. \<lbrace>\<lbrace>list_subl (decode_trm_list y) (decode_undef (cpy (cpy a)) # decode_undef (cpx (cpy a)))\<rbrace>
                        = \<lbrace>decode_undef (cpy (cpx a)) # decode_undef (cpx (cpx a)) :: trm list\<rbrace>\<rbrace>"
    have pr: "n2pr (\<lambda>a x. \<lbrace>list_ex (?f2 \<langle>a, x\<rangle>) (gensubs (Suc \<lbrace>trm_list_join (decode_undef (cpy a) # decode_undef (cpx a))\<rbrace>)
                                            (enum_trms (Suc \<lbrace>trm_list_join (decode_undef (cpy x) # decode_undef (cpx x))\<rbrace>)))\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      have xx: "n2pr (\<lambda>a y. \<lbrace>(decode_undef (cpx (cpx a)) :: trm list)\<rbrace>)"
        using n2pr_comp_subI n2pr_cpxI trm_list.n2pr_decode_undef by fastforce
      have yy: "n2pr (\<lambda>a y. \<lbrace>(decode_undef (cpy (cpy a)) :: trm list)\<rbrace>)"
        using n2pr_comp_subI n2pr_cpyI trm_list.n2pr_decode_undef by fastforce
      have yx: "n2pr (\<lambda>a y. \<lbrace>(decode_undef (cpy (cpx a)) :: trm list)\<rbrace>)"
        using n2pr_comp_subI n2pr_cpyI n2pr_cpxI trm_list.n2pr_decode_undef by fastforce
      have xy: "n2pr (\<lambda>a y. \<lbrace>(decode_undef (cpx (cpy a)) :: trm list)\<rbrace>)"
        using n2pr_comp_subI n2pr_cpyI n2pr_cpxI trm_list.n2pr_decode_undef by fastforce
      have "n2pr (\<lambda>a y. \<lbrace>(decode_undef (cpy (cpy a)) # decode_undef (cpx (cpy a)) :: trm list)\<rbrace>)" using n2pr_Cons yy xy by auto
      then have lhs: "n2pr (\<lambda>a y. \<lbrace>list_subl (decode_trm_list y)
                                         (decode_undef (cpy (cpy a)) # decode_undef (cpx (cpy a)) :: trm list)\<rbrace>)"
        using n2pr_list_subl n2pr_decode_trm_list by auto
      have rhs: "n2pr (\<lambda>a y. \<lbrace>decode_undef (cpy (cpx a)) # decode_undef (cpx (cpx a)) :: trm list\<rbrace>)"
        using n2pr_Cons yx xx by auto
      show "n2pr ?nf2" using lhs rhs n2pr_eqI by auto
      show "\<forall>a y. ?nf2 \<lbrace>a\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>?f2 a y\<rbrace>"
        by (smt (verit, ccfv_threshold) decode_trm_list_inv encode_nat_def)
      have n: "n2pr (\<lambda>a x. Suc \<lbrace>trm_list_join (decode_undef (cpy a) # decode_undef (cpx a))\<rbrace>)"
        using n2pr_Cons n2pr_trmOprI n2pr_cpxI n2pr_cpyI by auto
      have "n2pr (\<lambda>a x. Suc \<lbrace>trm_list_join (decode_undef (cpy x) # decode_undef (cpx x))\<rbrace>)"
        using n2pr_Cons n2pr_trmOprI n2pr_cpxI n2pr_cpyI by auto
      then have l: "n2pr (\<lambda>a x. \<lbrace>enum_trms (Suc \<lbrace>trm_list_join (decode_undef (cpy x) # decode_undef (cpx x))\<rbrace>)\<rbrace>)"
        using n2pr_enum_trms by blast
      show "n2pr (\<lambda>a x. \<lbrace>gensubs (Suc \<lbrace>trm_list_join (decode_undef (cpy a) # decode_undef (cpx a))\<rbrace>)
                          (enum_trms (Suc \<lbrace>trm_list_join (decode_undef (cpy x) # decode_undef (cpx x))\<rbrace>))\<rbrace>)"
        using n l n2pr_gensubs by presburger
      show "n2pr (\<lambda>a x. \<lbrace>\<langle>a,x\<rangle>\<rbrace>)" by auto
    qed
    have "?nf1 = (\<lambda>a x. \<lbrace>list_ex (?f2 \<langle>a, x\<rangle>) (gensubs (Suc \<lbrace>trm_list_join (decode_undef (cpy a) # decode_undef (cpx a))\<rbrace>)
                                            (enum_trms (Suc \<lbrace>trm_list_join (decode_undef (cpy x) # decode_undef (cpx x))\<rbrace>)))\<rbrace>)"
      using cpair_cpx_simp cpair_cpy_simp by presburger
    then show "n2pr ?nf1" using pr by argo
    show "\<forall>a x. ?nf1 \<lbrace>a\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>?f1 a x\<rbrace>" by (simp add: decode_undef_encode encode_prod_def)
    show "n2pr (\<lambda>x y. \<lbrace>decode_undef (cpx x) :: prf_proof\<rbrace>)" by auto
    show "n2pr (\<lambda>x y. \<lbrace>(decode_undef (cpy x) :: trm fset, decode_undef y :: trm)\<rbrace>)" by auto
  qed
  have "(\<lambda>x y. \<lbrace>list_ex (?f1 (decode_undef (cpy x), decode_undef y)) (decode_undef (cpx x))\<rbrace>) = (\<lambda>x y. \<lbrace>try_rule primrec_subs x y\<rbrace>)"
    unfolding primrec_subs_def
    by (simp add: decode_undef_encode)
  then show ?thesis using pr by presburger
qed
*)

lemma primrec_subsI [intro]: "(\<exists>M. P \<C>\<lbrakk>\<Gamma>' \<turnstile> c'\<rbrakk> \<and> M \<downharpoonright> \<Gamma>' = \<Gamma> \<and> M \<downharpoonright> c' = c) \<Longrightarrow> primrec_subs P \<Gamma> c"
proof -
  assume "\<exists>M. P \<C>\<lbrakk>\<Gamma>' \<turnstile> c'\<rbrakk> \<and> M \<downharpoonright> \<Gamma>' = \<Gamma> \<and> M \<downharpoonright> c' = c"
  then obtain M where M: "P \<C>\<lbrakk>\<Gamma>' \<turnstile> c'\<rbrakk> \<and> M \<downharpoonright> \<Gamma>' = \<Gamma> \<and> M \<downharpoonright> c' = c" by blast
  (* let ?size = "Suc \<lbrace>trm_list_join (c # decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>"
   * have "\<And>t. t |\<in>| \<Gamma> \<Longrightarrow> trm_fresh ?size t"
   *     by (smt (verit, best) arg_lt_op decode_fset_to_list enc_fv fset_of_list_elem le_imp_less_Suc le_trans less_or_eq_imp_le list.set_intros(2) trm_fresh_def)
   * then have \<Gamma>: "fset_subl (subm_to_list M ?size) \<Gamma> = M \<downharpoonright> \<Gamma>"
   *   using subm_to_list_fset by force
   * have "\<lbrace>c\<rbrace> \<le> ?size" by (simp add: arg_lt_op le_SucI less_or_eq_imp_le)
   * then have c: "trm_subl (subm_to_list M ?size) c = M \<downharpoonright> c"
   *   by (smt (verit, ccfv_threshold) arg_lt_op enc_fv le_trans list.set_intros(1) nless_le not_less_eq_eq subm_to_list_eqv subm_trm_def trm_fresh_def)
   * have unif: "P \<C>\<lbrakk>fset_subl (subm_to_list M ?size) \<Gamma> \<turnstile> trm_subl (subm_to_list M ?size) c\<rbrakk>"
   *   using M \<GAMMA> c by argo *)
  have "M\<downharpoonright>fset_of_list (decode_undef \<lbrace>\<Gamma>'\<rbrace>) = fset_of_list (decode_undef \<lbrace>\<Gamma>\<rbrace> :: trm list)"
    by (simp add: M decode_fset_to_list)
  then have "M\<downharpoonright>(c'#decode_undef \<lbrace>\<Gamma>'\<rbrace>) = c#(decode_undef \<lbrace>\<Gamma>\<rbrace>)"
    sorry
  then obtain N where "list_subl N (c#decode_undef \<lbrace>\<Gamma>\<rbrace>) = (M\<downharpoonright>c)#M\<downharpoonright>(decode_undef \<lbrace>\<Gamma>\<rbrace>)
                \<and> N \<in> set (gensubs (Suc \<lbrace>trm_list_join (c # decode_undef \<lbrace>\<Gamma>\<rbrace>)\<rbrace>) (enum_trms \<lbrace>trm_list_join ((M\<downharpoonright>c)#M\<downharpoonright>(decode_undef \<lbrace>\<Gamma>\<rbrace>))\<rbrace>))"
    (* using sub_in_gensubs_list by blast *)
    oops

lemma primrec_subsE [elim]: "primrec_subs P \<Gamma> c \<Longrightarrow> (\<exists>M. P \<C>\<lbrakk>\<Gamma>' \<turnstile> c'\<rbrakk> \<and> M \<downharpoonright> \<Gamma>' = \<Gamma> \<and> M \<downharpoonright> c' = c)"
  oops

(* pr_hyp: "P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> a\<rbrakk>" *)
definition primrec_hyp :: derives_rule where
  "primrec_hyp P \<Gamma> c \<equiv> c |\<in>| \<Gamma>"
lemma n2pr_primrec_hyp: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_hyp x y\<rbrace>)"
  unfolding primrec_hyp_def using n2pr_fmember by auto

lemma primrec_hypI [intro]: "c |\<in>| \<Gamma> \<Longrightarrow> primrec_hyp P \<Gamma> c"
  by (simp add: primrec_hyp_def)
lemma primrec_hypE [elim]: "primrec_hyp P \<Gamma> c \<Longrightarrow> c |\<in>| \<Gamma>"
  by (simp add: primrec_hyp_def)

(* pr_wk1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" *)
definition primrec_wk1 :: derives_rule where
  (* "primrec_wk1 P \<Gamma> c \<equiv> list_ex (\<lambda>((\<Gamma>', c'), t). c = c' \<and> t \<triangleright> \<Gamma>' = \<Gamma>) (List.product P (decode_undef \<lbrace>\<Gamma>\<rbrace>))" *)
  "primrec_wk1 P \<Gamma> c \<equiv> list_ex (\<lambda>x. c = snd (fst x) \<and> snd x \<triangleright> fst (fst x) = \<Gamma>) (List.product P (decode_undef \<lbrace>\<Gamma>\<rbrace>))"

lemma n2pr_primrec_wk1: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_wk1 x y\<rbrace>)"
proof -
  let ?f = "\<lambda>a b. ((snd a)::trm) = snd (fst b) \<and> ((snd b)::trm) \<triangleright> fst (fst b) = fst a"
  let ?nf = "\<lambda>a b. \<lbrace>cpy a = cpy (cpx b) \<and> ((decode_undef (cpy b))::trm) \<triangleright> decode_undef (cpx (cpx b)) = decode_undef (cpx a)\<rbrace>"
  have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f (decode_undef (cpy x) :: trm fset, decode_undef y :: trm))
                                  (List.product (decode_undef (cpx x) :: prf_proof) (decode_undef \<lbrace>decode_undef (cpy x) :: trm fset\<rbrace> :: trm list))\<rbrace>)"
  proof (intro n2pr_list_ex_capture)
    have lhs: "n2pr (\<lambda>a b. \<lbrace>cpy a = cpy (cpx b)\<rbrace>)" by auto
    have "n2pr (\<lambda>a b. \<lbrace>((decode_undef (cpy b))::trm) \<triangleright> decode_undef (cpx (cpx b))\<rbrace>)"
      using n2pr_finsert by auto
    then have rhs: "n2pr (\<lambda>a b. \<lbrace>((decode_undef (cpy b))::trm) \<triangleright> decode_undef (cpx (cpx b)) = decode_undef (cpx a)\<rbrace>)"
      using n2pr_feq n2pr_cpxI by auto
    show "n2pr ?nf" using n2pr_eqI lhs rhs by auto
    have rhs: "\<forall>a b. \<lbrace>cpy \<lbrace>a\<rbrace> = cpy (cpx \<lbrace>b\<rbrace>)\<rbrace> = \<lbrace>((snd a)::trm) = snd (fst b)\<rbrace>"
      by (smt (verit, best) cpair_cpx_simp cpair_cpy_simp encode_prod_def decode_undef_cpy)
    have lhs: "\<forall>a b. \<lbrace>((decode_undef (cpy \<lbrace>b\<rbrace>))::trm) \<triangleright> decode_undef (cpx (cpx \<lbrace>b\<rbrace>)) = decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>((snd b)::trm) \<triangleright> (fst (fst b)::trm fset) = fst a\<rbrace>"
      by (simp add: decode_undef_encode encode_prod_def)
    then show "\<forall>a b. ?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>?f a b\<rbrace>"
      using rhs by blast
    have "n2pr (\<lambda>x y. cpy x)" by auto
    then have l: "n2pr (\<lambda>x y. \<lbrace>decode_undef \<lbrace>(decode_undef (cpy x))::trm fset\<rbrace>::trm list\<rbrace>)" by auto
    have "n2pr (\<lambda>x y. \<lbrace>(decode_undef (cpx x) :: prf_proof)\<rbrace>)" using n2pr_comp_subI n2pr_cpxI by fastforce
    then show "n2pr (\<lambda>x y. \<lbrace>List.product (decode_undef (cpx x) :: prf_proof) (decode_undef \<lbrace>decode_undef (cpy x) :: trm fset\<rbrace> :: trm list)\<rbrace>)"
      using n2pr_product l by force
    show "n2pr (\<lambda>x y. \<lbrace>(decode_undef (cpy x) :: trm fset, decode_undef y :: trm)\<rbrace>)"
      using n2pr_Pair by auto
  qed
  then show ?thesis unfolding primrec_wk1_def by simp
qed

lemma primrec_wk1E [elim]: "primrec_wk1 P \<Gamma> c \<Longrightarrow> (\<exists>\<Gamma>' a. P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>')"
proof -
  assume "primrec_wk1 P \<Gamma> c"
  then have "Bex (set (List.product P (decode_undef \<lbrace>\<Gamma>\<rbrace>))) (\<lambda>x. c = snd (fst x) \<and> snd x \<triangleright> fst (fst x) = \<Gamma>)"
    unfolding primrec_wk1_def using list_ex_iff by blast
  then obtain x where xdef: "c = snd (fst x) \<and> snd x \<triangleright> fst (fst x) = \<Gamma> \<and> x \<in> set (List.product P (decode_undef \<lbrace>\<Gamma>\<rbrace>))"
    by blast
  then have "fst x \<in> set P" by force
  then have "P \<C>\<lbrakk>fst (fst x) \<turnstile> snd (fst x)\<rbrakk>" by simp
  then show "\<exists>\<Gamma>' a. P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>'" using xdef by blast
qed

lemma primrec_wk1I [intro]: "\<exists>\<Gamma>' a. P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>' \<Longrightarrow> primrec_wk1 P \<Gamma> c"
proof -
  assume "\<exists>\<Gamma>' a. P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>'"
  then obtain \<Gamma>' a where "P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>'" by blast
  have "Bex (set (List.product P (decode_undef \<lbrace>\<Gamma>\<rbrace>))) (\<lambda>x. c = snd (fst x) \<and> snd x \<triangleright> fst (fst x) = \<Gamma>)"
  proof
    let ?x = "((\<Gamma>', c), a)"
    show "c = snd (fst ?x) \<and> snd ?x \<triangleright> fst (fst ?x) = \<Gamma>" by (simp add: \<open>P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>'\<close>)
    have "(\<Gamma>', c) \<in> set P" by (simp add: \<open>P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>'\<close>)
    have "a |\<in>| \<Gamma>" by (simp add: \<open>P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk> \<and> \<Gamma> = a \<triangleright> \<Gamma>'\<close>)
    then have "a \<in> set (decode_undef \<lbrace>\<Gamma>\<rbrace>)" using decode_fset_to_list by (metis fset_of_list.rep_eq)
    then show "?x \<in> set (List.product P (decode_undef \<lbrace>\<Gamma>\<rbrace>))" by (simp add: \<open>P \<C>\<lbrakk>\<Gamma>' \<turnstile> c\<rbrakk>\<close>)
  qed
  then show "primrec_wk1 P \<Gamma> c" by (simp add: list_ex_iff primrec_wk1_def)
qed

locale primrec_neg = trm_neg_prim
begin

(* pr_negE:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" *)
definition primrec_negE :: derives_rule where
  (* "primrec_negE P \<Gamma> c \<equiv> list_ex (\<lambda>x. fst (fst x) = \<Gamma> \<and> fst (snd x) = \<Gamma> \<and> snd (fst x) = \<^bold>\<not>snd (snd x)) (List.product P P)" *)
  "primrec_negE \<equiv> primrec_derives_rule2 (\<lambda>y x. fst (fst x) = (snd (fst y)) \<and> fst (snd x) = snd (fst y) \<and> snd (fst x) = \<^bold>\<not>snd (snd x))"
lemma n2pr_primrec_negE: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_negE x y\<rbrace>)"
  unfolding primrec_negE_def
proof (intro n2pr_primrec_derives_rule2)
  let ?nf = "\<lambda>a b. \<lbrace>(cpx (cpx b) = (cpy (cpx a)) \<and> cpx (cpy b) = cpy (cpx a)) \<and> cpy (cpx b) = \<lbrace>\<^bold>\<not>decode_undef (cpy (cpy b))\<rbrace>\<rbrace>"
  have c1: "n2pr (\<lambda>a b. \<lbrace>cpx (cpx b) = cpy (cpx a)\<rbrace>)" by auto
  have c2: "n2pr (\<lambda>a b. \<lbrace>cpx (cpy b) = cpy (cpx a)\<rbrace>)" by auto
  have c3: "n2pr (\<lambda>a b. \<lbrace>cpy (cpx b) = \<lbrace>\<^bold>\<not>decode_undef (cpy (cpy b))\<rbrace>\<rbrace>)" unfolding trmNeg_def by auto
  show "n2pr ?nf" using c1 c2 c3 n2pr_and by auto
  show "\<forall>a b. ?nf \<lbrace>a :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>b :: (trm fset \<times> trm) \<times> (trm fset \<times> trm)\<rbrace> = \<lbrace>fst (fst b) = (snd (fst a)) \<and> fst (snd b) = snd (fst a) \<and> snd (fst b) = \<^bold>\<not>snd (snd b)\<rbrace>"
  proof (intro allI)
    fix a :: "(prf_proof \<times> trm fset) \<times> trm"
    fix b :: "(trm fset \<times> trm) \<times> (trm fset \<times> trm)"
    have c1: "\<lbrace>cpx (cpx \<lbrace>b\<rbrace>) = cpy (cpx \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>(fst (fst b)) = snd (fst a)\<rbrace>"
      by (smt (verit, ccfv_SIG) cpair_eqE cpair_inv decode_undef_encode encode_prod_def)
    have c2: "\<lbrace>cpx (cpy \<lbrace>b\<rbrace>) = cpy (cpx \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>(fst (snd b)) = snd (fst a)\<rbrace>"
      by (smt (verit, ccfv_SIG) cpair_eqE cpair_inv decode_undef_encode encode_prod_def)
    have c3: "\<lbrace>cpy (cpx \<lbrace>b\<rbrace>) = \<lbrace>\<^bold>\<not>decode_undef (cpy (cpy \<lbrace>b\<rbrace>))\<rbrace>\<rbrace> = \<lbrace>(snd (fst b)) = \<^bold>\<not>snd (snd b)\<rbrace>"
      by (smt (z3) cpair_cpx_simp cpair_cpy_simp decode_undef_encode encode_prod_def)
    show "?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>fst (fst b) = (snd (fst a)) \<and> fst (snd b) = snd (fst a) \<and> snd (fst b) = \<^bold>\<not>snd (snd b)\<rbrace>"
      using c1 c2 c3 by blast
  qed
qed

lemma primrec_negEI [intro]: "\<exists>c. P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk> \<Longrightarrow> primrec_negE P \<Gamma> c"
  by (smt (verit) primrec_negE_def primrec_derives_rule2_correct prod.sel(1,2))

lemma primrec_negEE [elim]: "primrec_negE P \<Gamma> c \<Longrightarrow> \<exists>c. P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk>"
  by (smt (verit) primrec_negE_def primrec_derives_rule2_correct prod.sel(1,2))

(* pr_dnegI: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk>" *)
definition primrec_dnegI :: derives_rule where
  "primrec_dnegI \<equiv> primrec_derives_rule1 (\<lambda>x y. fst y = snd (fst x) \<and> \<^bold>\<not>\<^bold>\<not>snd y = snd x)"

lemma n2pr_primrec_dnegI: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_dnegI x y\<rbrace>)"
  unfolding primrec_dnegI_def
proof (intro n2pr_primrec_derives_rule1)
  let ?nf = "\<lambda>x y. \<lbrace>cpx y = cpy (cpx x) \<and> \<lbrace>\<^bold>\<not>\<^bold>\<not>decode_undef (cpy y)\<rbrace> = cpy x\<rbrace>"
  show "n2pr ?nf" unfolding trmNeg_def by auto
  show "\<forall>a b. ?nf \<lbrace>a :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>b :: trm fset \<times> trm\<rbrace> = \<lbrace>fst b = snd (fst a) \<and> \<^bold>\<not>\<^bold>\<not>snd b = snd a\<rbrace>"
  proof (intro allI)
    fix a :: "(prf_proof \<times> trm fset) \<times> trm"
    fix b :: "(trm fset \<times> trm)"
    have c1: "\<lbrace>cpx \<lbrace>b\<rbrace> = cpy (cpx \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>fst b = snd (fst a)\<rbrace>"
      by (smt (verit, ccfv_SIG) cpair_eqE cpair_inv decode_undef_encode encode_prod_def)
    have c2: "\<lbrace>\<lbrace>\<^bold>\<not>\<^bold>\<not>decode_undef (cpy \<lbrace>b\<rbrace>)\<rbrace> = cpy \<lbrace>a\<rbrace>\<rbrace> = \<lbrace>\<^bold>\<not>\<^bold>\<not>snd b = snd a\<rbrace>"
      by (smt (verit, ccfv_SIG) cpair_eqE cpair_inv decode_undef_encode encode_prod_def)
    show "?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>fst b = snd (fst a) \<and> \<^bold>\<not>\<^bold>\<not>snd b = snd a\<rbrace>" using c1 c2 by auto
  qed
qed

lemma primrec_dnegIE [elim]: "primrec_dnegI P \<Gamma> c \<Longrightarrow> (\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> \<^bold>\<not>\<^bold>\<not>a = c)"
  by (smt (verit, ccfv_SIG) fst_conv primrec_dnegI_def primrec_derives_rule1_correct prod.sel(2))

lemma primrec_dnegII [intro]: "(\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> \<^bold>\<not>\<^bold>\<not>a = c) \<Longrightarrow> primrec_dnegI P \<Gamma> c"
  by (smt (verit, ccfv_SIG) fst_conv primrec_dnegI_def primrec_derives_rule1_correct prod.sel(2))

(* pr_dnegE: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk>" *)
definition primrec_dnegE :: derives_rule where
  "primrec_dnegE \<equiv> primrec_derives_rule1 (\<lambda>x y. fst y = snd (fst x) \<and> \<^bold>\<not>\<^bold>\<not>snd x = snd y)"

lemma n2pr_primrec_dnegE: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_dnegE x y\<rbrace>)"
  unfolding primrec_dnegE_def
proof (intro n2pr_primrec_derives_rule1)
  let ?nf = "\<lambda>x y. \<lbrace>cpx y = cpy (cpx x) \<and> \<lbrace>\<^bold>\<not>\<^bold>\<not>decode_undef (cpy x)\<rbrace> = cpy y\<rbrace>"
  show "n2pr ?nf" unfolding trmNeg_def by auto
  show "\<forall>a b. ?nf \<lbrace>a :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>b :: trm fset \<times> trm\<rbrace> = \<lbrace>fst b = snd (fst a) \<and> \<^bold>\<not>\<^bold>\<not>snd a = snd b\<rbrace>"
  proof (intro allI)
    fix a :: "(prf_proof \<times> trm fset) \<times> trm"
    fix b :: "(trm fset \<times> trm)"
    have c1: "\<lbrace>cpx \<lbrace>b\<rbrace> = cpy (cpx \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>fst b = snd (fst a)\<rbrace>"
      by (smt (verit, ccfv_SIG) cpair_eqE cpair_inv decode_undef_encode encode_prod_def)
    have c2: "\<lbrace>\<lbrace>\<^bold>\<not>\<^bold>\<not>decode_undef (cpy \<lbrace>a\<rbrace>)\<rbrace> = cpy \<lbrace>b\<rbrace>\<rbrace> = \<lbrace>\<^bold>\<not>\<^bold>\<not>snd a = snd b\<rbrace>"
      by (smt (verit, ccfv_SIG) cpair_eqE cpair_inv decode_undef_encode encode_prod_def)
    show "?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>fst b = snd (fst a) \<and> \<^bold>\<not>\<^bold>\<not>snd a = snd b\<rbrace>" using c1 c2 by auto
  qed
qed

lemma primrec_dnegEE [elim]: "primrec_dnegE P \<Gamma> c \<Longrightarrow> (\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>c\<rbrakk>)"
  by (simp add: primrec_dnegE_def primrec_derives_rule1_correct)
lemma primrec_dnegEI [intro]: "(\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>\<^bold>\<not>c\<rbrakk>) \<Longrightarrow> primrec_dnegE P \<Gamma> c"
  by (simp add: primrec_dnegE_def primrec_derives_rule1_correct)

end

locale primrec_disj = trm_or_prim + trm_neg_prim
begin

(* pr_disjI1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>" *)
definition primrec_disjI1 :: derives_rule where
  "primrec_disjI1 \<equiv> primrec_derives_rule1 (\<lambda>x y. fst y = snd (fst x) \<and> list_ex (\<lambda>b. snd x = snd y \<^bold>\<or> b) (enum_trms \<lbrace>snd x\<rbrace>))"

lemma n2pr_primrec_disjI1: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_disjI1 x y\<rbrace>)"
  unfolding primrec_disjI1_def
proof (intro n2pr_primrec_derives_rule1)
  let ?nf = "\<lambda>x y. \<lbrace>cpx y = cpy (cpx x) \<and> list_ex (\<lambda>b. cpy x = \<lbrace>decode_undef (cpy y) \<^bold>\<or> b\<rbrace>) (enum_trms (cpy x))\<rbrace>"
  let ?g = "\<lambda>a b. cpx a = \<lbrace>decode_undef (cpy a) \<^bold>\<or> b\<rbrace>"
  have "n2pr (\<lambda>x y. \<lbrace>list_ex (?g \<langle>cpy x, cpy y\<rangle>) (enum_trms (cpy x))\<rbrace>)"
  proof (intro n2pr_list_ex_capture)
    show "n2pr (\<lambda>a b. \<lbrace>cpx a = \<lbrace>decode_undef (cpy a) \<^bold>\<or> (decode_undef b)\<rbrace>\<rbrace>)"
      unfolding trmOr_def by auto
    show "\<forall>a b. \<lbrace>cpx \<lbrace>a\<rbrace> = \<lbrace>decode_undef (cpy \<lbrace>a\<rbrace>) \<^bold>\<or> (decode_undef \<lbrace>b\<rbrace>)\<rbrace>\<rbrace> = \<lbrace>?g a b\<rbrace>" by (simp add: decode_undef_encode)
    show "n2pr (\<lambda>x y. \<lbrace>enum_trms (cpy x)\<rbrace>)" using n2pr_enum_trms n2pr_cpyI by simp
    show "n2pr (\<lambda>x y. \<lbrace>\<langle>cpy x, cpy y\<rangle>\<rbrace>)" by auto
  qed
  then show "n2pr ?nf" by auto
  show "\<forall>a b. ?nf \<lbrace>a :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>b :: trm fset \<times> trm\<rbrace> = \<lbrace>(\<lambda>x y. fst y = snd (fst x) \<and> list_ex (\<lambda>b. snd x = snd y \<^bold>\<or> b) (enum_trms \<lbrace>snd x\<rbrace>)) a b\<rbrace>"
  proof (intro allI)
    fix a :: "(prf_proof \<times> trm fset) \<times> trm"
    fix b :: "(trm fset \<times> trm)"
    have c1: "\<lbrace>cpx \<lbrace>b\<rbrace> = cpy (cpx \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>fst b = snd (fst a)\<rbrace>"
      by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    have "\<And>x. (cpy \<lbrace>a\<rbrace> = \<lbrace>decode_undef (cpy \<lbrace>b\<rbrace>) \<^bold>\<or> x\<rbrace>) = (\<lbrace>snd a\<rbrace> = \<lbrace>snd b \<^bold>\<or> x\<rbrace>)"
      by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    then have "\<And>x. (cpy \<lbrace>a\<rbrace> = \<lbrace>decode_undef (cpy \<lbrace>b\<rbrace>) \<^bold>\<or> x\<rbrace>) = (snd a = snd b \<^bold>\<or> x)"
      by force
    then have "list_ex (\<lambda>x. cpy \<lbrace>a\<rbrace> = \<lbrace>decode_undef (cpy \<lbrace>b\<rbrace>) \<^bold>\<or> x\<rbrace>) = list_ex (\<lambda>x. snd a = snd b \<^bold>\<or> x)"
      by presburger
    then have c2: "\<lbrace>list_ex (\<lambda>x. cpy \<lbrace>a\<rbrace> = \<lbrace>decode_undef (cpy \<lbrace>b\<rbrace>) \<^bold>\<or> x\<rbrace>) (enum_trms (cpy \<lbrace>a\<rbrace>))\<rbrace> = \<lbrace>list_ex (\<lambda>x. snd a = snd b \<^bold>\<or> x) (enum_trms \<lbrace>snd a\<rbrace>)\<rbrace>"
      by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    show "?nf \<lbrace>a :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>b :: trm fset \<times> trm\<rbrace> = \<lbrace>(\<lambda>x y. fst y = snd (fst x) \<and> list_ex (\<lambda>b. snd x = snd y \<^bold>\<or> b) (enum_trms \<lbrace>snd x\<rbrace>)) a b\<rbrace>"
      using c1 c2 by blast
  qed
qed

lemma primrec_disjI1E [elim]: "primrec_disjI1 P \<Gamma> c \<Longrightarrow> (\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> c = a \<^bold>\<or> b)"
proof -
  assume "primrec_disjI1 P \<Gamma> c"
  then obtain a where adef: "list_ex (\<lambda>b. c = a \<^bold>\<or> b) (enum_trms \<lbrace>c\<rbrace>) \<and> (\<Gamma>, a) \<in> set P"
    by (auto simp add: primrec_derives_rule1_correct primrec_disjI1_def)
  then have "Bex (set (enum_trms \<lbrace>c\<rbrace>)) (\<lambda>b. c = a \<^bold>\<or> b)" using list_ex_iff by blast
  then obtain b where "c = a \<^bold>\<or> b" by blast
  then show "\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> c = a \<^bold>\<or> b" using adef by blast
qed

lemma primrec_disjI1I [intro]: "(\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> c = a \<^bold>\<or> b) \<Longrightarrow> primrec_disjI1 P \<Gamma> c"
proof -
  assume "\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> c = a \<^bold>\<or> b"
  then obtain a b where "P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> c = a \<^bold>\<or> b" by blast
  then have "b \<in> set (enum_trms \<lbrace>c\<rbrace>)" unfolding trmOr_def using arg_lt_op
    by (simp add: order.strict_iff_order trm.enum_correct)
  then have "list_ex (\<lambda>b. c = a \<^bold>\<or> b) (enum_trms \<lbrace>c\<rbrace>)"
    by (meson Bex_set \<open>P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> c = a \<^bold>\<or> b\<close>)
  then show "primrec_disjI1 P \<Gamma> c"
    by (smt (verit, best) Bex_set \<open>P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> c = a \<^bold>\<or> b\<close> fst_conv primrec_derives_rule1_correct primrec_disjI1_def prod.sel(2))
qed

(* pr_disjI2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk>" *)
definition primrec_disjI2 :: derives_rule where
  "primrec_disjI2 \<equiv> primrec_derives_rule1 (\<lambda>x y. fst y = snd (fst x) \<and> list_ex (\<lambda>b. snd x = b \<^bold>\<or> snd y) (enum_trms \<lbrace>snd x\<rbrace>))"

lemma n2pr_primrec_disjI2: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_disjI2 x y\<rbrace>)"
  unfolding primrec_disjI2_def
proof (intro n2pr_primrec_derives_rule1)
  let ?nf = "\<lambda>x y. \<lbrace>cpx y = cpy (cpx x) \<and> list_ex (\<lambda>b. cpy x = \<lbrace>b \<^bold>\<or> decode_undef (cpy y)\<rbrace>) (enum_trms (cpy x))\<rbrace>"
  let ?g = "\<lambda>a b. cpx a = \<lbrace>b \<^bold>\<or> decode_undef (cpy a)\<rbrace>"
  have "n2pr (\<lambda>x y. \<lbrace>list_ex (?g \<langle>cpy x, cpy y\<rangle>) (enum_trms (cpy x))\<rbrace>)"
  proof (intro n2pr_list_ex_capture)
    show "n2pr (\<lambda>a b. \<lbrace>cpx a = \<lbrace>decode_undef b \<^bold>\<or> (decode_undef (cpy a))\<rbrace>\<rbrace>)" unfolding trmOr_def by auto
    show "\<forall>a b. \<lbrace>cpx \<lbrace>a\<rbrace> = \<lbrace>decode_undef \<lbrace>b\<rbrace> \<^bold>\<or> decode_undef (cpy \<lbrace>a\<rbrace>)\<rbrace>\<rbrace> = \<lbrace>cpx a = \<lbrace>b \<^bold>\<or> decode_undef (cpy a)\<rbrace>\<rbrace>" by (simp add: decode_undef_encode)
    show "n2pr (\<lambda>x y. \<lbrace>enum_trms (cpy x)\<rbrace>)" using n2pr_enum_trms n2pr_cpyI by simp
    show "n2pr (\<lambda>x y. \<lbrace>\<langle>cpy x, cpy y\<rangle>\<rbrace>)" by auto
  qed
  then show "n2pr ?nf" by auto
  show "\<forall>a b. ?nf \<lbrace>a :: (prf_proof \<times> trm fset) \<times> trm\<rbrace> \<lbrace>b :: trm fset \<times> trm\<rbrace> = \<lbrace>(\<lambda>x y. fst y = snd (fst x) \<and> list_ex (\<lambda>b. snd x = b \<^bold>\<or> snd y) (enum_trms \<lbrace>snd x\<rbrace>)) a b\<rbrace>"
  proof (intro allI)
    fix a :: "(prf_proof \<times> trm fset) \<times> trm"
    fix b :: "(trm fset \<times> trm)"
    have c1: "\<lbrace>cpx \<lbrace>b\<rbrace> = cpy (cpx \<lbrace>a\<rbrace>)\<rbrace> = \<lbrace>fst b = snd (fst a)\<rbrace>"
      by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    have "\<And>x. (cpy \<lbrace>a\<rbrace> = \<lbrace>x \<^bold>\<or> decode_undef (cpy \<lbrace>b\<rbrace>)\<rbrace>) = (\<lbrace>snd a\<rbrace> = \<lbrace>x \<^bold>\<or> snd b\<rbrace>)"
      by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    then have "\<And>x. (cpy \<lbrace>a\<rbrace> = \<lbrace>x \<^bold>\<or> decode_undef (cpy \<lbrace>b\<rbrace>)\<rbrace>) = (snd a = x \<^bold>\<or> snd b)"
      by force
    then have "list_ex (\<lambda>x. cpy \<lbrace>a\<rbrace> = \<lbrace>x \<^bold>\<or> decode_undef (cpy \<lbrace>b\<rbrace>)\<rbrace>) = list_ex (\<lambda>x. snd a = x \<^bold>\<or> snd b)"
      by presburger
    then have c2: "\<lbrace>list_ex (\<lambda>x. cpy \<lbrace>a\<rbrace> = \<lbrace>x \<^bold>\<or> decode_undef (cpy \<lbrace>b\<rbrace>)\<rbrace>) (enum_trms (cpy \<lbrace>a\<rbrace>))\<rbrace> = \<lbrace>list_ex (\<lambda>x. snd a = x \<^bold>\<or> snd b) (enum_trms \<lbrace>snd a\<rbrace>)\<rbrace>"
      by (smt (verit, best) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
    show "?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>(\<lambda>x y. fst y = snd (fst x) \<and> list_ex (\<lambda>b. snd x = b \<^bold>\<or> snd y) (enum_trms \<lbrace>snd x\<rbrace>)) a b\<rbrace>"
      using c1 c2 by blast
  qed
qed

lemma primrec_disjI2E [elim]: "primrec_disjI2 P \<Gamma> c \<Longrightarrow> (\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<and> c = a \<^bold>\<or> b)"
proof -
  assume "primrec_disjI2 P \<Gamma> c"
  then obtain b where bdef: "list_ex (\<lambda>a. c = a \<^bold>\<or> b) (enum_trms \<lbrace>c\<rbrace>) \<and> (\<Gamma>, b) \<in> set P"
    by (auto simp add: primrec_derives_rule1_correct primrec_disjI2_def)
  then have "Bex (set (enum_trms \<lbrace>c\<rbrace>)) (\<lambda>a. c = a \<^bold>\<or> b)" using list_ex_iff by blast
  then obtain a where "c = a \<^bold>\<or> b" by blast
  then show "\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<and> c = a \<^bold>\<or> b" using bdef by blast
qed

lemma primrec_disjI2I [intro]: "(\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<and> c = a \<^bold>\<or> b) \<Longrightarrow> primrec_disjI2 P \<Gamma> c"
proof -
  assume "\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<and> c = a \<^bold>\<or> b"
  then obtain a b where "P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<and> c = a \<^bold>\<or> b" by blast
  then have "a \<in> set (enum_trms \<lbrace>c\<rbrace>)" unfolding trmOr_def using arg_lt_op
    by (simp add: order.strict_iff_order trm.enum_correct)
  then have "list_ex (\<lambda>a. c = a \<^bold>\<or> b) (enum_trms \<lbrace>c\<rbrace>)"
    by (meson Bex_set \<open>P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<and> c = a \<^bold>\<or> b\<close>)
  then show "primrec_disjI2 P \<Gamma> c"
    by (smt (verit, best) Bex_set \<open>P \<C>\<lbrakk>\<Gamma> \<turnstile> b\<rbrakk> \<and> c = a \<^bold>\<or> b\<close> primrec_disjI2_def primrec_derives_rule1_correct prod.sel(1,2))
qed

(* pr_disjE1: "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk>" *)
definition primrec_disjE1 :: derives_rule where
  "primrec_disjE1 P \<Gamma> c \<equiv> list_ex (\<lambda>x. fst (fst x) = \<Gamma> \<and> snd (fst (snd x)) = c \<and> snd (snd (snd x)) = c
                                              \<and> list_ex
                                                   (\<lambda>y. snd (fst x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd x)) = fst y \<triangleright> \<Gamma> \<and> fst (snd (snd x)) = snd y \<triangleright> \<Gamma>)
                                                   (List.product (decode_undef \<lbrace>(fst (fst (snd x)))\<rbrace> :: trm list) (decode_undef \<lbrace>(fst (snd (snd x)))\<rbrace> :: trm list)))
                                           (List.product P (List.product P P))"

lemma n2pr_primrec_disjE1: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_disjE1 x y\<rbrace>)"
proof -
  let ?f = "\<lambda>a x. fst (fst x) = fst a \<and> snd (fst (snd x)) = (snd a :: trm) \<and> snd (snd (snd x)) = snd a
                                  \<and> list_ex
                                        (\<lambda>y. snd (fst x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd x)) = fst y \<triangleright> fst a \<and> fst (snd (snd x)) = snd y \<triangleright> fst a)
                                        (List.product (decode_undef \<lbrace>(fst (fst (snd x)))\<rbrace> :: trm list) (decode_undef \<lbrace>(fst (snd (snd x)))\<rbrace> :: trm list))"
  let ?nf = "\<lambda>a x. \<lbrace>cpx (cpx x) = cpx a \<and> cpy (cpx (cpy x)) = cpy a \<and> cpy (cpy (cpy x)) = cpy a
                                  \<and> list_ex
                                        (\<lambda>y. cpy (cpx x) = \<lbrace>fst y \<^bold>\<or> snd y\<rbrace> \<and> cpx (cpx (cpy x)) = \<lbrace>fst y \<triangleright> decode_undef (cpx a)\<rbrace> \<and> cpx (cpy (cpy x)) = \<lbrace>snd y \<triangleright> decode_undef (cpx a)\<rbrace>)
                                        (List.product (decode_undef \<lbrace>(cpx (cpx (cpy x)))\<rbrace> :: trm list) (decode_undef \<lbrace>(cpx (cpy (cpy x)))\<rbrace> :: trm list))\<rbrace>"
  have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f (decode_undef (cpy x) :: trm fset, decode_undef y :: trm))
                             (List.product (decode_undef (cpx x) :: prf_proof)
                     (List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof)))\<rbrace>)"
  proof (intro n2pr_list_ex_capture[of ?nf ?f])
    let ?f2 = "\<lambda>a y. cpy (cpx (snd a)) = \<lbrace>fst y \<^bold>\<or> snd y\<rbrace> \<and> cpx (cpx (cpy (snd a))) = \<lbrace>fst y \<triangleright> (decode_undef (cpx (fst a)) :: trm fset)\<rbrace> \<and>
                                    cpx (cpy (cpy (snd a))) = \<lbrace>snd y \<triangleright> decode_undef (cpx (fst a))\<rbrace>"
    let ?nf2 = "\<lambda>a y. \<lbrace>cpy (cpx (cpy a)) = \<lbrace>decode_undef (cpx y) \<^bold>\<or> decode_undef (cpy y)\<rbrace> \<and> cpx (cpx (cpy (cpy a))) = \<lbrace>(decode_undef (cpx y) :: trm) \<triangleright> decode_undef (cpx (cpx a))\<rbrace> \<and>
                                    cpx (cpy (cpy (cpy a))) = \<lbrace>(decode_undef (cpy y) :: trm) \<triangleright> decode_undef (cpx (cpx a))\<rbrace>\<rbrace>"
    have "n2pr (\<lambda>a x. \<lbrace>list_ex (?f2 (a,x)) (List.product (decode_undef \<lbrace>(cpx (cpx (cpy x)))\<rbrace> :: trm list) (decode_undef \<lbrace>(cpx (cpy (cpy x)))\<rbrace> :: trm list))\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      have c1: "n2pr (\<lambda>a y. \<lbrace>cpy (cpx (cpy a)) = \<lbrace>decode_undef (cpx y) \<^bold>\<or> decode_undef (cpy y)\<rbrace>\<rbrace>)" unfolding trmOr_def by auto
      have c2: "n2pr (\<lambda>a y. \<lbrace>cpx (cpx (cpy (cpy a))) = \<lbrace>(decode_undef (cpx y) :: trm) \<triangleright> decode_undef (cpx (cpx a))\<rbrace>\<rbrace>)"
        using n2pr_finsert by auto
      have c3: "n2pr (\<lambda>a y. \<lbrace>cpx (cpy (cpy (cpy a))) = \<lbrace>(decode_undef (cpy y) :: trm) \<triangleright> decode_undef (cpx (cpx a))\<rbrace>\<rbrace>)"
        using n2pr_finsert by auto
      show "n2pr ?nf2" using c1 c2 c3 by auto
      show "\<forall>a y. ?nf2 \<lbrace>a :: nat \<times> nat\<rbrace> \<lbrace>y :: trm \<times> trm\<rbrace> = \<lbrace>?f2 a y\<rbrace>"
      proof (intro allI)
        fix a :: "nat \<times> nat"
        fix y :: "trm \<times> trm"
        have c1: "\<lbrace>cpy (cpx (cpy \<lbrace>a\<rbrace>)) = \<lbrace>decode_undef (cpx \<lbrace>y\<rbrace>) \<^bold>\<or> decode_undef (cpy \<lbrace>y\<rbrace>)\<rbrace>\<rbrace> = \<lbrace>cpy (cpx (snd a)) = \<lbrace>fst y \<^bold>\<or> snd y\<rbrace>\<rbrace>"
          by (simp add: decode_undef_encode encode_prod_def)
        have "(decode_undef (cpx \<lbrace>y\<rbrace>) :: trm) = fst y" by (simp add: decode_undef_encode encode_prod_def)
        then have c2: "\<lbrace>cpx (cpx (cpy (cpy \<lbrace>a\<rbrace>))) = \<lbrace>(decode_undef (cpx \<lbrace>y\<rbrace>) :: trm) \<triangleright> decode_undef (cpx (cpx \<lbrace>a\<rbrace>))\<rbrace>\<rbrace>
                  = \<lbrace>cpx (cpx (cpy (snd a))) = \<lbrace>fst y \<triangleright> decode_undef (cpx (fst a))\<rbrace>\<rbrace>"
          by (simp add: encode_prod_def)
        have c3: "\<lbrace>cpx (cpy (cpy (cpy \<lbrace>a\<rbrace>))) = \<lbrace>(decode_undef (cpy \<lbrace>y\<rbrace>) :: trm) \<triangleright> decode_undef (cpx (cpx \<lbrace>a\<rbrace>))\<rbrace>\<rbrace>
                   = \<lbrace>cpx (cpy (cpy (snd a))) = \<lbrace>snd y \<triangleright> decode_undef (cpx (fst a))\<rbrace>\<rbrace>"
          by (metis cpair_cpx_simp cpair_cpy_simp decode_undef_cpy encode_nat_def encode_prod_def)
        show "?nf2 \<lbrace>a\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>?f2 a y\<rbrace>" using c1 c2 c3 by auto
      qed
      have "n2pr (\<lambda>n na. \<lbrace>cpx (cpx (cpy na))\<rbrace>)"
        by (simp add: n2pr_cpxI n2pr_cpyI)
      then have p1: "n2pr (\<lambda>a x. \<lbrace>decode_undef \<lbrace>cpx (cpx (cpy x))\<rbrace> :: trm list\<rbrace>)"
        using n2pr_comp_subI by blast
      have "n2pr (\<lambda>n na. \<lbrace>cpx (cpy (cpy na))\<rbrace>)"
        by (simp add: n2pr_cpxI n2pr_cpyI)
      then have p2: "n2pr (\<lambda>a x. \<lbrace>decode_undef \<lbrace>cpx (cpy (cpy x))\<rbrace> :: trm list\<rbrace>)"
        using n2pr_comp_subI by blast
      show "n2pr (\<lambda>a x. \<lbrace>List.product (decode_undef \<lbrace>cpx (cpx (cpy x))\<rbrace> :: trm list) (decode_undef \<lbrace>cpx (cpy (cpy x))\<rbrace> :: trm list)\<rbrace>)"
        using n2pr_product p1 p2 by auto
      show "n2pr (\<lambda>a x. \<lbrace>(a,x)\<rbrace>)" by auto
    qed
    then show "n2pr ?nf" by auto
    show "\<forall>a x. ?nf \<lbrace>a :: prf_judgment\<rbrace> \<lbrace>x :: prf_judgment \<times> prf_judgment \<times> prf_judgment\<rbrace> = \<lbrace>?f a x\<rbrace>"
    proof (intro allI)
      fix a :: prf_judgment
      fix x :: "prf_judgment \<times> prf_judgment \<times> prf_judgment"
      have h: "\<lbrace>cpx (cpx \<lbrace>x\<rbrace>) = cpx \<lbrace>a\<rbrace> \<and> cpy (cpx (cpy \<lbrace>x\<rbrace>)) = cpy \<lbrace>a\<rbrace> \<and> cpy (cpy (cpy \<lbrace>x\<rbrace>)) = cpy \<lbrace>a\<rbrace>\<rbrace> = \<lbrace>fst (fst x) = fst a \<and> snd (fst (snd x)) = (snd a :: trm) \<and> snd (snd (snd x)) = snd a\<rbrace>"
        by (smt (verit) cpair_eqE cpair_inv decode_undef_cpx decode_undef_cpy encode_prod_def)
      have "\<And>y. (cpy (cpx \<lbrace>x\<rbrace>) = \<lbrace>fst y \<^bold>\<or> snd y\<rbrace> \<and> cpx (cpx (cpy \<lbrace>x\<rbrace>)) = \<lbrace>fst y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace> \<and> cpx (cpy (cpy \<lbrace>x\<rbrace>)) = \<lbrace>snd y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace>) =
            (snd (fst x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd x)) = fst y \<triangleright> fst a \<and> fst (snd (snd x)) = snd y \<triangleright> fst a)"
      proof -
        fix y
        have "cpy (cpx \<lbrace>x\<rbrace>) = \<lbrace>snd (fst x)\<rbrace>" by (simp add: encode_prod_def)
        then have c1: "(cpy (cpx \<lbrace>x\<rbrace>) = \<lbrace>fst y \<^bold>\<or> snd y\<rbrace>) = (snd (fst x) = fst y \<^bold>\<or> snd y)" by force
        have "\<lbrace>cpx (cpx (cpy \<lbrace>x\<rbrace>))\<rbrace> = \<lbrace>fst (fst (snd x))\<rbrace>" by (simp add: encode_prod_def)
        then have c2: "\<lbrace>cpx (cpx (cpy \<lbrace>x\<rbrace>)) = \<lbrace>fst y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace>\<rbrace> = \<lbrace>fst (fst (snd x)) = fst y \<triangleright> fst a\<rbrace>" by (simp add: decode_undef_cpx encode_eq)
        have "\<lbrace>cpx (cpy (cpy \<lbrace>x\<rbrace>))\<rbrace> = \<lbrace>fst (snd (snd x))\<rbrace>" by (simp add: encode_prod_def)
        then have c3: "\<lbrace>cpx (cpy (cpy \<lbrace>x\<rbrace>)) = \<lbrace>snd y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace>\<rbrace> = \<lbrace>fst (snd (snd x)) = snd y \<triangleright> fst a\<rbrace>" by (simp add: decode_undef_cpx encode_eq)
        show "(cpy (cpx \<lbrace>x\<rbrace>) = \<lbrace>fst y \<^bold>\<or> snd y\<rbrace> \<and> cpx (cpx (cpy \<lbrace>x\<rbrace>)) = \<lbrace>fst y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace> \<and> cpx (cpy (cpy \<lbrace>x\<rbrace>)) = \<lbrace>snd y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace>) =
            (snd (fst x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd x)) = fst y \<triangleright> fst a \<and> fst (snd (snd x)) = snd y \<triangleright> fst a)"
          using c1 c2 c3 by blast
      qed
      then have "\<lbrace>list_ex (\<lambda>y. cpy (cpx \<lbrace>x\<rbrace>) = \<lbrace>fst y \<^bold>\<or> snd y\<rbrace> \<and> cpx (cpx (cpy \<lbrace>x\<rbrace>)) = \<lbrace>fst y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace> \<and> cpx (cpy (cpy \<lbrace>x\<rbrace>)) = \<lbrace>snd y \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)\<rbrace>)
                     (List.product (decode_undef \<lbrace>(cpx (cpx (cpy \<lbrace>x\<rbrace>)))\<rbrace> :: trm list) (decode_undef \<lbrace>(cpx (cpy (cpy \<lbrace>x\<rbrace>)))\<rbrace> :: trm list))\<rbrace>
           = \<lbrace>list_ex (\<lambda>y. snd (fst x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd x)) = fst y \<triangleright> fst a \<and> fst (snd (snd x)) = snd y \<triangleright> fst a)
                     (List.product (decode_undef \<lbrace>(fst (fst (snd x)))\<rbrace> :: trm list) (decode_undef \<lbrace>(fst (snd (snd x)))\<rbrace> :: trm list))\<rbrace>"
        by (smt (verit, ccfv_SIG) Bex_set decode_undef_cpx encode_nat_def)
      then show "?nf \<lbrace>a\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>?f a x\<rbrace>" using h by auto
    qed
    have "n2pr (\<lambda>x y. \<lbrace>decode_undef (cpx x) :: prf_proof\<rbrace>)"
      using n2pr_comp_subI n2pr_cpxI prf_proof.n2pr_decode_undef by fastforce
    then show "n2pr (\<lambda>x y. \<lbrace>List.product (decode_undef (cpx x) :: prf_proof) (List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof))\<rbrace>)"
      by (simp add: n2pr_product)
    show "n2pr (\<lambda>x y. \<lbrace>(decode_undef (cpy x) :: trm fset, decode_undef y :: trm)\<rbrace>)" by auto
  qed
  then show ?thesis unfolding primrec_disjE1_def by simp
qed

lemma primrec_disjE1E [elim]: "primrec_disjE1 P \<Gamma> c \<Longrightarrow> (\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<and> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<and> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>)"
proof -
  assume "primrec_disjE1 P \<Gamma> c"
  then have "Bex (set (List.product P (List.product P P)))
                  (\<lambda>x. fst (fst x) = \<Gamma> \<and> snd (fst (snd x)) = c \<and> snd (snd (snd x)) = c
                        \<and> list_ex (\<lambda>y. snd (fst x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd x)) = fst y \<triangleright> \<Gamma> \<and> fst (snd (snd x)) = snd y \<triangleright> \<Gamma>)
                                  (List.product (decode_undef \<lbrace>(fst (fst (snd x)))\<rbrace> :: trm list) (decode_undef \<lbrace>(fst (snd (snd x)))\<rbrace> :: trm list)))"
    using Bex_set primrec_disjE1_def by blast
  then obtain a b where "(\<Gamma>, a \<^bold>\<or> b) \<in> set P \<and> (a \<triangleright> \<Gamma>, c) \<in> set P \<and> (b \<triangleright> \<Gamma>, c) \<in> set P"
    by (smt (verit, best) Bex_set mem_Sigma_iff set_product surjective_pairing)
  then show "\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<and> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<and> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>" by auto
qed

lemma primrec_disjE1I [intro]: "(\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<and> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<and> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>) \<Longrightarrow> primrec_disjE1 P \<Gamma> c"
proof -
  assume "\<exists>a b. P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<and> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<and> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>"
  then obtain a b where "(\<Gamma>, a \<^bold>\<or> b) \<in> set P \<and> (a \<triangleright> \<Gamma>, c) \<in> set P \<and> (b \<triangleright> \<Gamma>, c) \<in> set P" by blast
  have "Bex (set (List.product P (List.product P P)))
                  (\<lambda>x. fst (fst x) = \<Gamma> \<and> snd (fst (snd x)) = c \<and> snd (snd (snd x)) = c
                        \<and> list_ex (\<lambda>y. snd (fst x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd x)) = fst y \<triangleright> \<Gamma> \<and> fst (snd (snd x)) = snd y \<triangleright> \<Gamma>)
                                  (List.product (decode_undef \<lbrace>(fst (fst (snd x)))\<rbrace> :: trm list) (decode_undef \<lbrace>(fst (snd (snd x)))\<rbrace> :: trm list)))"
  proof
    let ?x = "((\<Gamma>, a \<^bold>\<or> b), ((a \<triangleright> \<Gamma>, c), (b \<triangleright> \<Gamma>, c)))"
    have "Bex (set (List.product (decode_undef \<lbrace>fst (fst (snd ?x))\<rbrace>) (decode_undef \<lbrace>fst (snd (snd ?x))\<rbrace>)))
              (\<lambda>y. snd (fst ?x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd ?x)) = fst y \<triangleright> \<Gamma> \<and> fst (snd (snd ?x)) = snd y \<triangleright> \<Gamma>)"
    proof
      let ?y = "(a, b)"
      show "snd (fst ((\<Gamma>, a \<^bold>\<or> b), (a \<triangleright> \<Gamma>, c), b \<triangleright> \<Gamma>, c)) = fst ?y \<^bold>\<or> snd ?y \<and>
        fst (fst (snd ((\<Gamma>, a \<^bold>\<or> b), (a \<triangleright> \<Gamma>, c), b \<triangleright> \<Gamma>, c))) = fst ?y \<triangleright> \<Gamma> \<and>
        fst (snd (snd ((\<Gamma>, a \<^bold>\<or> b), (a \<triangleright> \<Gamma>, c), b \<triangleright> \<Gamma>, c))) = snd ?y \<triangleright> \<Gamma>" by simp
      have a: "a \<in> set (decode_undef \<lbrace>fst (fst (snd ((\<Gamma>, a \<^bold>\<or> b), (a \<triangleright> \<Gamma>, c), b \<triangleright> \<Gamma>, c)))\<rbrace>)"
        by (metis decode_fset_to_list finsertI1 fset_of_list.rep_eq split_pairs2)
      have b: "b \<in> set (decode_undef \<lbrace>fst (snd (snd ((\<Gamma>, a \<^bold>\<or> b), (a \<triangleright> \<Gamma>, c), b \<triangleright> \<Gamma>, c)))\<rbrace>)"
        by (metis decode_fset_to_list finsertI1 fset_of_list.rep_eq split_pairs2)
      show "?y \<in> set (List.product (decode_undef \<lbrace>fst (fst (snd ((\<Gamma>, a \<^bold>\<or> b), (a \<triangleright> \<Gamma>, c), b \<triangleright> \<Gamma>, c)))\<rbrace>)
                                   (decode_undef \<lbrace>fst (snd (snd ((\<Gamma>, a \<^bold>\<or> b), (a \<triangleright> \<Gamma>, c), b \<triangleright> \<Gamma>, c)))\<rbrace>))"
        using a b by simp
    qed
    then have "list_ex (\<lambda>y. snd (fst ?x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd ?x)) = fst y \<triangleright> \<Gamma> \<and> fst (snd (snd ?x)) = snd y \<triangleright> \<Gamma>)
          (List.product (decode_undef \<lbrace>fst (fst (snd ?x))\<rbrace>) (decode_undef \<lbrace>fst (snd (snd ?x))\<rbrace>))"
      using Bex_set by fastforce
    then show "fst (fst ?x) = \<Gamma> \<and> snd (fst (snd ?x)) = c \<and> snd (snd (snd ?x)) = c \<and>
      list_ex (\<lambda>y. snd (fst ?x) = fst y \<^bold>\<or> snd y \<and> fst (fst (snd ?x)) = fst y \<triangleright> \<Gamma> \<and> fst (snd (snd ?x)) = snd y \<triangleright> \<Gamma>)
      (List.product (decode_undef \<lbrace>fst (fst (snd ?x))\<rbrace>) (decode_undef \<lbrace>fst (snd (snd ?x))\<rbrace>))" by simp
    show "?x \<in> set (List.product P (List.product P P))" by (simp add: \<open>P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<or> b\<rbrakk> \<and> P \<C>\<lbrakk>a \<triangleright> \<Gamma> \<turnstile> c\<rbrakk> \<and> P \<C>\<lbrakk>b \<triangleright> \<Gamma> \<turnstile> c\<rbrakk>\<close>)
  qed
  then show "primrec_disjE1 P \<Gamma> c" by (simp add: list_ex_iff primrec_disjE1_def)
qed

(* pr_disjI3: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>" *)
definition primrec_disjI3 :: derives_rule where
  "primrec_disjI3 \<equiv> two_prems_two_uvars (\<lambda>a b c c1 c2. c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> c1 = \<^bold>\<not>a \<and> c2 = \<^bold>\<not>b)"

lemma n2pr_primrec_disjI3: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_disjI3 x y\<rbrace>)"
  unfolding primrec_disjI3_def
proof (intro n2pr_two_prems_two_uvars)
  show "\<And>t1 t2 t3 t4 t5. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow>
        n2pr (\<lambda>x y. \<lbrace>t3 x y = \<^bold>\<not>(t1 x y \<^bold>\<or> t2 x y) \<and> t4 x y = \<^bold>\<not>t1 x y \<and> t5 x y = \<^bold>\<not>t2 x y\<rbrace>)"
    unfolding trmNeg_def trmOr_def by auto
qed

lemma primrec_disjI3E [elim]: "primrec_disjI3 P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>)"
proof -
  assume "primrec_disjI3 P \<Gamma> c"
  then obtain a b c1 c2 where "c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> c1 = \<^bold>\<not>a \<and> c2 = \<^bold>\<not>b \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>"
    unfolding primrec_disjI3_def using two_prems_two_uvarsE by blast
  then show "\<exists>a b. c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>" by blast
qed

lemma primrec_disjI3I [intro]: "(\<exists>a b. c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>) \<Longrightarrow> primrec_disjI3 P \<Gamma> c"
proof -
  assume "\<exists>a b. c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>"
  then obtain a b c1 c2 where h: "c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> c1 = \<^bold>\<not>a \<and> c2 = \<^bold>\<not>b \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" by blast
  have "\<And>a b c1 c2. c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> c1 = \<^bold>\<not>a \<and> c2 = \<^bold>\<not>b \<Longrightarrow> (\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace> \<and> \<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>)"
  proof -
    fix a b c1 c2
    assume f: "c = \<^bold>\<not>(a \<^bold>\<or> b) \<and> c1 = \<^bold>\<not>a \<and> c2 = \<^bold>\<not>b"
    from f have a: "\<lbrace>a\<rbrace> < \<lbrace>c\<rbrace>" unfolding trmNeg_def trmOr_def using arg_lt_op by (meson list.set_intros(1) order_less_trans)
    from f have b: "\<lbrace>b\<rbrace> < \<lbrace>c\<rbrace>" unfolding trmNeg_def trmOr_def using arg_lt_op by (meson list.set_intros(1,2) order_less_trans)
    from a b show "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace> \<and> \<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" using nat_less_le by blast
  qed
  then show "primrec_disjI3 P \<Gamma> c" unfolding primrec_disjI3_def using two_prems_two_uvarsI h by (smt (verit))
qed

(* pr_disjE2: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk>" *)
definition primrec_disjE2 :: derives_rule where
  "primrec_disjE2 \<equiv> one_prem_one_uvar (\<lambda>a c c'. c = \<^bold>\<not>a \<and> list_ex (\<lambda>z. c' = \<^bold>\<not>(a \<^bold>\<or> z)) (enum_trms \<lbrace>c'\<rbrace>))"

lemma n2pr_primrec_disjE2: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_disjE2 x y\<rbrace>)"
  unfolding primrec_disjE2_def
proof (intro n2pr_one_prem_one_uvar)
  show "\<And>t1 t2 t3. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow>
    n2pr (\<lambda>x y. \<lbrace>t2 x y = \<^bold>\<not>t1 x y \<and> list_ex (\<lambda>z. t3 x y = \<^bold>\<not>(t1 x y \<^bold>\<or> z)) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
  proof -
    fix t1 t2 t3 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)"  and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)"
    let ?f = "\<lambda>a z. t3 (cpx a) (cpy a) = \<^bold>\<not>(t1 (cpx a) (cpy a) \<^bold>\<or> z)"
    let ?nf = "\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a) = \<^bold>\<not>(t1 (cpx a) (cpy a) \<^bold>\<or> decode_undef z)\<rbrace>"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x, y\<rangle>) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      show "n2pr ?nf" unfolding trmNeg_def trmOr_def using t1 t3 by auto
      show "\<forall>a z. ?nf \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f a z\<rbrace>" by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>enum_trms \<lbrace>t3 x y\<rbrace>\<rbrace>)" using n2pr_enum_trms t3 by simp
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>t2 x y = \<^bold>\<not>t1 x y \<and> list_ex (\<lambda>z. t3 x y = \<^bold>\<not>(t1 x y \<^bold>\<or> z)) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
      unfolding trmNeg_def using t1 t2 by auto
  qed
qed

lemma primrec_disjE2E [elim]: "primrec_disjE2 P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = \<^bold>\<not>a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>)"
proof -
  assume "primrec_disjE2 P \<Gamma> c"
  then show "\<exists>a b. c = \<^bold>\<not>a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>"
    by (smt (verit, best) Bex_set one_prem_one_uvarE primrec_disjE2_def)
qed

lemma primrec_disjE2I [intro]: "(\<exists>a b. c = \<^bold>\<not>a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>) \<Longrightarrow> primrec_disjE2 P \<Gamma> c"
proof -
  assume "\<exists>a b. c = \<^bold>\<not>a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>"
  then obtain a b c' where h: "c = \<^bold>\<not>a \<and> c' = \<^bold>\<not>(a \<^bold>\<or> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  then have "\<lbrace>b\<rbrace> \<le> \<lbrace>c'\<rbrace>"
    by (metis arg_lt_op dual_order.trans insert_iff less_le_not_le list.simps(15) trmNeg_def trmOr_def)
  then have zex: "list_ex (\<lambda>z. c' = \<^bold>\<not>(a \<^bold>\<or> z)) (enum_trms \<lbrace>c'\<rbrace>)" by (meson Bex_set h trm_in_enum)
  from h have "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" using arg_lt_op nat_less_le trmNeg_def by auto
  then have "a \<in> set (enum_trms \<lbrace>c\<rbrace>)" by (simp add: trm.enum_correct)
  then have "list_ex (\<lambda>z. c = \<^bold>\<not>z \<and> list_ex (\<lambda>z'. c' = \<^bold>\<not>(z \<^bold>\<or> z')) (enum_trms \<lbrace>c'\<rbrace>)) (enum_trms \<lbrace>c\<rbrace>)"
    using Bex_set h zex by fastforce
  then show "primrec_disjE2 P \<Gamma> c"
    unfolding primrec_disjE2_def using one_prem_one_uvarI by (smt (verit) Bex_set \<open>\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>\<close> \<open>\<lbrace>b\<rbrace> \<le> \<lbrace>c'\<rbrace>\<close> h trm.enum_correct)
qed

(* pr_disjE3: "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>b\<rbrakk>" *)
definition primrec_disjE3 :: derives_rule where
  "primrec_disjE3 \<equiv> one_prem_one_uvar (\<lambda>a c c'. c = \<^bold>\<not>a \<and> list_ex (\<lambda>z. c' = \<^bold>\<not>(z \<^bold>\<or> a)) (enum_trms \<lbrace>c'\<rbrace>))"

lemma n2pr_primrec_disjE3: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_disjE3 x y\<rbrace>)"
  unfolding primrec_disjE3_def
proof (intro n2pr_one_prem_one_uvar)
  show "\<And>t1 t2 t3. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow>
    n2pr (\<lambda>x y. \<lbrace>t2 x y = \<^bold>\<not>t1 x y \<and> list_ex (\<lambda>z. t3 x y = \<^bold>\<not>(z \<^bold>\<or> t1 x y)) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
  proof -
    fix t1 t2 t3 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)"  and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)"
    let ?f = "\<lambda>a z. t3 (cpx a) (cpy a) = \<^bold>\<not>(z \<^bold>\<or> t1 (cpx a) (cpy a))"
    let ?nf = "\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a) = \<^bold>\<not>(decode_undef z \<^bold>\<or> t1 (cpx a) (cpy a))\<rbrace>"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x, y\<rangle>) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      show "n2pr ?nf" unfolding trmNeg_def trmOr_def using t1 t3 by auto
      show "\<forall>a z. ?nf \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f a z\<rbrace>" by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>enum_trms \<lbrace>t3 x y\<rbrace>\<rbrace>)" using n2pr_enum_trms t3 by simp
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>t2 x y = \<^bold>\<not>t1 x y \<and> list_ex (\<lambda>z. t3 x y = \<^bold>\<not>(z \<^bold>\<or> t1 x y)) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
      unfolding trmNeg_def using t1 t2 by auto
  qed
qed

lemma primrec_disjE3E [elim]: "primrec_disjE3 P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = \<^bold>\<not>b \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>)"
proof -
  assume "primrec_disjE3 P \<Gamma> c"
  then show "\<exists>a b. c = \<^bold>\<not>b \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>"
    by (smt (verit, best) Bex_set one_prem_one_uvarE primrec_disjE3_def)
qed

lemma primrec_disjE3I [intro]: "(\<exists>a b. c = \<^bold>\<not>b \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>) \<Longrightarrow> primrec_disjE3 P \<Gamma> c"
proof -
  assume "\<exists>a b. c = \<^bold>\<not>b \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>(a \<^bold>\<or> b)\<rbrakk>"
  then obtain a b c' where h: "c = \<^bold>\<not>b \<and> c' = \<^bold>\<not>(a \<^bold>\<or> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  then have "\<lbrace>a\<rbrace> \<le> \<lbrace>c'\<rbrace>"
    by (metis arg_lt_op dual_order.trans insert_iff less_le_not_le list.simps(15) trmNeg_def trmOr_def)
  then have zex: "list_ex (\<lambda>z. c' = \<^bold>\<not>(z \<^bold>\<or> b)) (enum_trms \<lbrace>c'\<rbrace>)" by (meson Bex_set h trm_in_enum)
  from h have "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" using arg_lt_op nat_less_le trmNeg_def by auto
  then have "b \<in> set (enum_trms \<lbrace>c\<rbrace>)" by (simp add: trm.enum_correct)
  then have "list_ex (\<lambda>z. c = \<^bold>\<not>z \<and> list_ex (\<lambda>z'. c' = \<^bold>\<not>(z' \<^bold>\<or> z)) (enum_trms \<lbrace>c'\<rbrace>)) (enum_trms \<lbrace>c\<rbrace>)"
    using Bex_set h zex by fastforce
  then show "primrec_disjE3 P \<Gamma> c"
    unfolding primrec_disjE3_def using one_prem_one_uvarI by (smt (verit) Bex_set \<open>\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>\<close> \<open>\<lbrace>a\<rbrace> \<le> \<lbrace>c'\<rbrace>\<close> h trm.enum_correct)
qed

end

locale primrec_if = trm_if_prim + trm_eq_prim + trm_neg_prim
begin

(* pr_if_eqI1:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= a\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= a\<rbrakk>" *)
definition primrec_if_eqI1 :: derives_rule where
  "primrec_if_eqI1 \<equiv> two_prems_two_uvars (\<lambda>a b c c1 c2. list_ex (\<lambda>z. c = ((a \<^bold>? b \<^bold>: z) \<^bold>= b)) (enum_trms \<lbrace>c\<rbrace>) \<and> a = c1 \<and> (b \<^bold>= b) = c2)"

lemma n2pr_primrec_if_eqI1: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_if_eqI1 x y\<rbrace>)"
  unfolding primrec_if_eqI1_def
proof (intro n2pr_two_prems_two_uvars)
  show "\<And>t1 t2 t3 t4 t5. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow>
      n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y\<^bold>? t2 x y \<^bold>: z) \<^bold>= t2 x y) (enum_trms \<lbrace>t3 x y\<rbrace>) \<and> t1 x y = t4 x y \<and> t2 x y \<^bold>= t2 x y = t5 x y\<rbrace>)"
  proof -
    fix t1 t2 t3 t4 t5 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)" and t4: "n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>)" and t5: "n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>)"
    let ?f = "\<lambda>a z. t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>? t2 (cpx a) (cpy a) \<^bold>: z) \<^bold>= t2 (cpx a) (cpy a)"
    let ?nf = "\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>? t2 (cpx a) (cpy a) \<^bold>: decode_undef z) \<^bold>= t2 (cpx a) (cpy a)\<rbrace>"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x,y\<rangle>) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      have l: "n2pr (\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a)\<rbrace>)" using t3 by auto
      have r: "n2pr (\<lambda>a z. \<lbrace>(t1 (cpx a) (cpy a) \<^bold>? t2 (cpx a) (cpy a) \<^bold>: decode_undef z) \<^bold>= t2 (cpx a) (cpy a)\<rbrace>)"
        unfolding trmIf_def trmEq_def using t1 t2 by auto
      show "n2pr ?nf" using l r by auto
      show "\<forall>a b. ?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>?f a b\<rbrace>" by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>enum_trms \<lbrace>t3 x y\<rbrace>\<rbrace>)" using t3 n2pr_enum_trms by auto
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y\<^bold>? t2 x y \<^bold>: z) \<^bold>= t2 x y) (enum_trms \<lbrace>t3 x y\<rbrace>) \<and>t1 x y = t4 x y \<and> t2 x y \<^bold>= t2 x y = t5 x y\<rbrace>)"
      unfolding trmEq_def using t1 t2 t4 t5 by auto
  qed
qed

lemma primrec_if_eqI1E [elim]: "primrec_if_eqI1 P \<Gamma> c \<Longrightarrow> (\<exists>a b z. c = ((a \<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>)"
proof -
  assume "primrec_if_eqI1 P \<Gamma> c"
  then show "\<exists>a b z. c = ((a \<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>"
    by (smt (verit) Bex_set two_prems_two_uvarsE primrec_if_eqI1_def)
qed

lemma primrec_if_eqI1I [intro]: "(\<exists>a b z. c = ((a \<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>) \<Longrightarrow> primrec_if_eqI1 P \<Gamma> c"
proof -
  assume "\<exists>a b z. c = ((a \<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>"
  then obtain a b z c1 c2 where h: "c = ((a \<^bold>? b \<^bold>: z) \<^bold>= b) \<and> a = c1 \<and> (b \<^bold>= b) = c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" by blast
  from h have z: "\<lbrace>z\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIf_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIf_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIf_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from z have zex: "list_ex (\<lambda>z. c = ((a \<^bold>? b \<^bold>: z) \<^bold>= b)) (enum_trms \<lbrace>c\<rbrace>) \<and> a = c1 \<and> (b \<^bold>= b) = c2"
    by (meson Bex_set h trm_in_enum)
  from a b have "(a,b) \<in> set (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))" using trm.enum_correct by force
  then have "list_ex (\<lambda>x. list_ex (\<lambda>z. c = ((fst x \<^bold>? snd x \<^bold>: z) \<^bold>= snd x)) (enum_trms \<lbrace>c\<rbrace>) \<and> fst x = c1 \<and> (snd x \<^bold>= snd x) = c2)
                                  (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))"
    using Bex_set zex by fastforce
  then show "primrec_if_eqI1 P \<Gamma> c" unfolding primrec_if_eqI1_def two_prems_two_uvars_def using h primrec_derives_rule2_correct by auto
qed

(* pr_if_eqI2:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>c\<rbrakk> \<Longrightarrow>  P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= b\<rbrakk>" *)
definition primrec_if_eqI2 :: derives_rule where
  "primrec_if_eqI2 \<equiv> two_prems_two_uvars (\<lambda>a b c c1 c2. list_ex (\<lambda>z. c = ((a \<^bold>? z \<^bold>: b) \<^bold>= b)) (enum_trms \<lbrace>c\<rbrace>) \<and> \<^bold>\<not>a = c1 \<and> (b \<^bold>= b) = c2)"

lemma n2pr_primrec_if_eqI2: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_if_eqI2 x y\<rbrace>)"
  unfolding primrec_if_eqI2_def
proof (intro n2pr_two_prems_two_uvars)
  show "\<And>t1 t2 t3 t4 t5. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow>
      n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y\<^bold>? z \<^bold>: t2 x y) \<^bold>= t2 x y) (enum_trms \<lbrace>t3 x y\<rbrace>) \<and> \<^bold>\<not>t1 x y = t4 x y \<and> (t2 x y \<^bold>= t2 x y) = t5 x y\<rbrace>)"
  proof -
    fix t1 t2 t3 t4 t5 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)" and t4: "n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>)" and t5: "n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>)"
    let ?f = "\<lambda>a z. t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>? z \<^bold>: t2 (cpx a) (cpy a)) \<^bold>= t2 (cpx a) (cpy a)"
    let ?nf = "\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>? decode_undef z \<^bold>: t2 (cpx a) (cpy a)) \<^bold>= t2 (cpx a) (cpy a)\<rbrace>"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x,y\<rangle>) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      have l: "n2pr (\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a)\<rbrace>)" using t3 by auto
      have r: "n2pr (\<lambda>a z. \<lbrace>(t1 (cpx a) (cpy a) \<^bold>? decode_undef z \<^bold>: t2 (cpx a) (cpy a)) \<^bold>= t2 (cpx a) (cpy a)\<rbrace>)"
        unfolding trmIf_def trmEq_def using t1 t2 by auto
      show "n2pr ?nf" using l r by auto
      show "\<forall>a b. ?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>?f a b\<rbrace>" by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>enum_trms \<lbrace>t3 x y\<rbrace>\<rbrace>)" using t3 n2pr_enum_trms by auto
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y\<^bold>? z \<^bold>: t2 x y) \<^bold>= t2 x y) (enum_trms \<lbrace>t3 x y\<rbrace>) \<and> \<^bold>\<not>t1 x y = t4 x y \<and> (t2 x y \<^bold>= t2 x y) = t5 x y\<rbrace>)"
      unfolding trmNeg_def trmEq_def using t1 t2 t4 t5 by auto
  qed
qed

lemma primrec_if_eqI2E [elim]: "primrec_if_eqI2 P \<Gamma> c \<Longrightarrow> (\<exists>a b z. c = ((a \<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>)"
proof -
  assume "primrec_if_eqI2 P \<Gamma> c"
  then show "\<exists>a b z. c = ((a \<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>"
    by (smt (verit) Bex_set two_prems_two_uvarsE primrec_if_eqI2_def)
qed

lemma primrec_if_eqI2I [intro]: "(\<exists>a b z. c = ((a \<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>) \<Longrightarrow> primrec_if_eqI2 P \<Gamma> c"
proof -
  assume "\<exists>a b z. c = ((a \<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>\<not>a\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk>"
  then obtain a b z c1 c2 where h: "c = ((a \<^bold>? z \<^bold>: b) \<^bold>= b) \<and> \<^bold>\<not>a = c1 \<and> (b \<^bold>= b) = c2 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" by blast
  from h have z: "\<lbrace>z\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIf_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIf_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIf_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from z have zex: "list_ex (\<lambda>z. c = ((a \<^bold>? z \<^bold>: b) \<^bold>= b)) (enum_trms \<lbrace>c\<rbrace>) \<and> \<^bold>\<not>a = c1 \<and> (b \<^bold>= b) = c2"
    by (meson Bex_set h trm_in_enum)
  from a b have "(a,b) \<in> set (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))" using trm.enum_correct by force
  then have "list_ex (\<lambda>x. list_ex (\<lambda>z. c = ((fst x \<^bold>? z \<^bold>: snd x) \<^bold>= snd x)) (enum_trms \<lbrace>c\<rbrace>) \<and> \<^bold>\<not>(fst x) = c1 \<and> (snd x \<^bold>= snd x) = c2)
                                  (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))"
    using Bex_set zex by fastforce
  then show "primrec_if_eqI2 P \<Gamma> c" unfolding primrec_if_eqI2_def two_prems_two_uvars_def using h primrec_derives_rule2_correct by auto
qed

(* pr_if_eqE:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk>
 *                   \<Longrightarrow> P \<C>\<lbrakk>c \<triangleright>  a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright>  b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>
 *                   \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> q\<rbrakk>" *)
definition primrec_if_eqE :: derives_rule where
  "primrec_if_eqE P \<Gamma> c \<equiv> list_ex (\<lambda>x. fst (fst x) = \<Gamma> \<and> snd (fst (snd x)) = c \<and> snd (snd (snd x)) = c \<and>
                                        list_ex (\<lambda>z. snd (fst x) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> fst (fst (snd x)) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>
                                                     \<and> fst (snd (snd x)) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>)
                                                (List.product (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))))
                                   (List.product P (List.product P P))"

lemma n2pr_primrec_if_eqE: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_if_eqE x y\<rbrace>)"
proof -
  let ?f = "\<lambda>a x. fst (fst x) = fst a \<and> snd (fst (snd x)) = snd a \<and> snd (snd (snd x)) = snd a \<and>
                                        list_ex (\<lambda>z. snd (fst x) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> fst (fst (snd x)) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> fst a
                                                     \<and> fst (snd (snd x)) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> fst a)
                                                (List.product (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>)))"
  let ?nf = "\<lambda>a x. \<lbrace>cpx (cpx x) = cpx a \<and> cpy (cpx (cpy x)) = cpy a \<and> cpy (cpy (cpy x)) = cpy a \<and>
                                        list_ex (\<lambda>z. decode_undef (cpy (cpx x)) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> decode_undef (cpx (cpx (cpy x))) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx a)
                                                     \<and> decode_undef (cpx (cpy (cpy x))) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx a))
                                                (List.product (List.product (enum_trms \<lbrace>cpy (cpx x)\<rbrace>) (enum_trms \<lbrace>cpy (cpx x)\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>cpy (cpx x)\<rbrace>) (enum_trms \<lbrace>cpy (cpx x)\<rbrace>)))\<rbrace>"
  have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f (decode_undef (cpy x), decode_undef y))
                              (List.product (decode_undef (cpx x) :: prf_proof) (List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof)))\<rbrace>)"
  proof (intro n2pr_list_ex_capture)
    show "n2pr ?nf"
    proof -
      have c: "n2pr (\<lambda>a x. \<lbrace>cpx (cpx x) = cpx a \<and> cpy (cpx (cpy x)) = cpy a \<and> cpy (cpy (cpy x)) = cpy a\<rbrace>)" using n2pr_and by auto
      let ?f' = "\<lambda>a z. decode_undef (cpy (cpx (cpy a))) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> decode_undef (cpx (cpx (cpy (cpy a)))) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx (cpx a))
                                                     \<and> decode_undef (cpx (cpy (cpy (cpy a)))) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx (cpx a))"
      let ?nf' = "\<lambda>a z. \<lbrace>decode_undef (cpy (cpx (cpy a))) = ((decode_undef (cpx (cpx z)) \<^bold>? decode_undef (cpy (cpx z)) \<^bold>: decode_undef (cpx (cpy z))) \<^bold>= decode_undef (cpy (cpy z)))
                                                     \<and> decode_undef (cpx (cpx (cpy (cpy a)))) = decode_undef (cpx (cpx z)) \<triangleright> (decode_undef (cpy (cpx z)) \<^bold>= decode_undef (cpy (cpy z))) \<triangleright> decode_undef (cpx (cpx a))
                                                     \<and> decode_undef (cpx (cpy (cpy (cpy a)))) = \<^bold>\<not>(decode_undef (cpx (cpx z))) \<triangleright> (decode_undef (cpx (cpy z)) \<^bold>= decode_undef (cpy (cpy z))) \<triangleright> decode_undef (cpx (cpx a))\<rbrace>"
      have "n2pr (\<lambda>a x. \<lbrace>list_ex (?f' \<langle>a, x\<rangle>) (List.product (List.product (enum_trms \<lbrace>cpy (cpx x)\<rbrace>) (enum_trms \<lbrace>cpy (cpx x)\<rbrace>))
                                                            (List.product (enum_trms \<lbrace>cpy (cpx x)\<rbrace>) (enum_trms \<lbrace>cpy (cpx x)\<rbrace>)))\<rbrace>)"
      proof (intro n2pr_list_ex_capture)
        show "n2pr ?nf'"
        proof -
          have c1: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy (cpx (cpy a))) = ((decode_undef (cpx (cpx z)) \<^bold>? decode_undef (cpy (cpx z)) \<^bold>: decode_undef (cpx (cpy z))) \<^bold>= decode_undef (cpy (cpy z)))\<rbrace>)"
            unfolding trmIf_def trmEq_def by auto
          have c2: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx (cpx (cpy (cpy a)))) = decode_undef (cpx (cpx z)) \<triangleright> (decode_undef (cpy (cpx z)) \<^bold>= decode_undef (cpy (cpy z))) \<triangleright> decode_undef (cpx (cpx a))\<rbrace>)"
            unfolding trmEq_def using n2pr_finsert by auto
          have c3: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx (cpy (cpy (cpy a)))) = \<^bold>\<not>(decode_undef (cpx (cpx z))) \<triangleright> (decode_undef (cpx (cpy z)) \<^bold>= decode_undef (cpy (cpy z))) \<triangleright> decode_undef (cpx (cpx a))\<rbrace>)"
            unfolding trmNeg_def trmEq_def using n2pr_finsert by auto
          show "n2pr ?nf'" using c1 c2 c3 n2pr_and by auto
        qed
        show "\<forall>a z. ?nf' \<lbrace>a\<rbrace> \<lbrace>z :: (trm \<times> trm) \<times> (trm \<times> trm)\<rbrace> = \<lbrace>?f' a z\<rbrace>"
        proof (intro allI)
          fix a
          fix z :: "(trm \<times> trm) \<times> (trm \<times> trm)"
          have dxx: "(decode_undef (cpx (cpx \<lbrace>z\<rbrace>))) = fst (fst z)" by (metis cpair_cpx_simp decode_undef_cpx encode_prod_def)
          have dyx: "(decode_undef (cpy (cpx \<lbrace>z\<rbrace>))) = snd (fst z)" by (metis cpair_cpx_simp decode_undef_cpy encode_prod_def)
          have dxy: "(decode_undef (cpx (cpy \<lbrace>z\<rbrace>))) = fst (snd z)" by (metis cpair_cpy decode_undef_cpx encode_prod_def)
          have dyy: "(decode_undef (cpy (cpy \<lbrace>z\<rbrace>))) = snd (snd z)" by (metis cpair_cpy decode_undef_cpy encode_prod_def)
          show "?nf' \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f' a z\<rbrace>" using dxx dxy dyx dyy encode_nat_def by presburger
        qed
        have "n2pr (\<lambda>a x. \<lbrace>((enum_trms \<lbrace>cpy (cpx x)\<rbrace>))\<rbrace>)" using n2pr_enum_trms by (simp add: n2pr_cpxI n2pr_cpyI)
        then have "n2pr (\<lambda>a x. \<lbrace>(List.product (enum_trms \<lbrace>cpy (cpx x)\<rbrace>) (enum_trms \<lbrace>cpy (cpx x)\<rbrace>))\<rbrace>)"
          using n2pr_product by fastforce
        then show "n2pr (\<lambda>a x. \<lbrace>List.product (List.product (enum_trms \<lbrace>cpy (cpx x)\<rbrace>) (enum_trms \<lbrace>cpy (cpx x)\<rbrace>)) (List.product (enum_trms \<lbrace>cpy (cpx x)\<rbrace>) (enum_trms \<lbrace>cpy (cpx x)\<rbrace>))\<rbrace>)"
          using n2pr_enum_trms n2pr_product by fastforce
        show "n2pr (\<lambda>a x. \<lbrace>\<langle>a,x\<rangle>\<rbrace>)" by auto
      qed
      then show ?thesis using c n2pr_and by auto
    qed
    show "\<forall>a x. ?nf \<lbrace>a :: trm fset \<times> trm\<rbrace> \<lbrace>x :: prf_judgment \<times> (prf_judgment \<times> prf_judgment)\<rbrace> = \<lbrace>?f a x\<rbrace>"
    proof (intro allI)
      fix a :: "trm fset \<times> trm"
      fix x :: "prf_judgment \<times> (prf_judgment \<times> prf_judgment)"
      have c: "\<lbrace>cpx (cpx \<lbrace>x\<rbrace>) = cpx \<lbrace>a\<rbrace> \<and> cpy (cpx (cpy \<lbrace>x\<rbrace>)) = cpy \<lbrace>a\<rbrace> \<and> cpy (cpy (cpy \<lbrace>x\<rbrace>)) = cpy \<lbrace>a\<rbrace>\<rbrace>
                = \<lbrace>fst (fst x) = fst a \<and> snd (fst (snd x)) = snd a \<and> snd (snd (snd x)) = snd a\<rbrace>"
        by (simp add: encode_eq encode_prod_def)
      have dyx: "(decode_undef (cpy (cpx \<lbrace>x\<rbrace>))) = snd (fst x)" by (metis cpair_cpx_simp decode_undef_cpy encode_prod_def)
      have "cpx (cpy \<lbrace>x\<rbrace>) = \<lbrace>fst (snd x)\<rbrace>" by (simp add: encode_prod_def)
      then have dxxy: "(decode_undef (cpx (cpx (cpy \<lbrace>x\<rbrace>)))) = fst (fst (snd x))" by (simp add: decode_undef_cpx)
      have "cpy (cpy \<lbrace>x\<rbrace>) = \<lbrace>snd (snd x)\<rbrace>" by (simp add: encode_prod_def)
      then have dxyy: "(decode_undef (cpx (cpy (cpy \<lbrace>x\<rbrace>)))) = fst (snd (snd x))" by (simp add: decode_undef_cpx)
      have l: "\<lbrace>(List.product (List.product (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>) (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>))
                                                    (List.product (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>) (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>)))\<rbrace>
        = \<lbrace>List.product (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))\<rbrace>"
        by (simp add: encode_prod_def)
      have c1: "\<And>z. (decode_undef (cpy (cpx \<lbrace>x\<rbrace>)) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z)))
                 = (snd (fst x) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z)))"
        using dyx by presburger
      have c2: "\<And>z. (decode_undef (cpx (cpx (cpy \<lbrace>x\<rbrace>))) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>))
                     = (fst (fst (snd x)) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> fst a)"
        by (simp add: decode_undef_cpx dxxy)
      have c3: "\<And>z. (decode_undef (cpx (cpy (cpy \<lbrace>x\<rbrace>))) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>))
                     = (fst (snd (snd x)) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> fst a)"
        by (simp add: decode_undef_cpx dxyy)
      have "(\<lambda>z. decode_undef (cpy (cpx \<lbrace>x\<rbrace>)) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                            \<and> decode_undef (cpx (cpx (cpy \<lbrace>x\<rbrace>))) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)
                                            \<and> decode_undef (cpx (cpy (cpy \<lbrace>x\<rbrace>))) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>))
        = (\<lambda>z. snd (fst x) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> fst (fst (snd x)) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> fst a
                                                     \<and> fst (snd (snd x)) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> fst a)"
        using c1 c2 c3 by (simp add: decode_undef_cpx dxxy dxyy)
      then have "\<lbrace>list_ex (\<lambda>z. decode_undef (cpy (cpx \<lbrace>x\<rbrace>)) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                            \<and> decode_undef (cpx (cpx (cpy \<lbrace>x\<rbrace>))) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>)
                                            \<and> decode_undef (cpx (cpy (cpy \<lbrace>x\<rbrace>))) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> decode_undef (cpx \<lbrace>a\<rbrace>))
                                      (List.product (List.product (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>) (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>))
                                                    (List.product (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>) (enum_trms \<lbrace>cpy (cpx \<lbrace>x\<rbrace>)\<rbrace>)))\<rbrace>
        = \<lbrace>list_ex (\<lambda>z. snd (fst x) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> fst (fst (snd x)) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> fst a
                                                     \<and> fst (snd (snd x)) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> fst a)
                                                (List.product (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>)))\<rbrace>"
        using l by fastforce
      then show "?nf \<lbrace>a\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>?f a x\<rbrace>" using c by fastforce
    qed
    have arg: "n2pr (\<lambda>x y. \<lbrace>((decode_undef (cpx x) :: prf_proof))\<rbrace>)" by auto
    then have "n2pr (\<lambda>x y. \<lbrace>(List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof))\<rbrace>)"
      using n2pr_product by fastforce
    then show "n2pr (\<lambda>x y. \<lbrace>List.product (decode_undef (cpx x) :: prf_proof) (List.product (decode_undef (cpx x) :: prf_proof) (decode_undef (cpx x) :: prf_proof))\<rbrace>)"
      using n2pr_product arg by force
    show "n2pr (\<lambda>x y. \<lbrace>(decode_undef (cpy x) :: trm fset, decode_undef y :: trm)\<rbrace>)" using n2pr_Pair by auto
  qed
  then show ?thesis unfolding primrec_if_eqE_def by auto
qed

lemma primrec_if_eqEE [elim]: "primrec_if_eqE P \<Gamma> q \<Longrightarrow> (\<exists>c a b x. P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk> \<and> P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<and> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>)"
proof -
  assume "primrec_if_eqE P \<Gamma> q"
  then have "Bex (set (List.product P (List.product P P))) (\<lambda>x. fst (fst x) = \<Gamma> \<and> snd (fst (snd x)) = q \<and> snd (snd (snd x)) = q \<and>
                                        list_ex (\<lambda>z. snd (fst x) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> fst (fst (snd x)) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>
                                                     \<and> fst (snd (snd x)) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>)
                                                (List.product (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))))"
    unfolding primrec_if_eqE_def using list_ex_iff by blast
  then obtain \<Gamma>1 \<Gamma>2 \<Gamma>3 c1 c2 c3 where h1: "\<Gamma>1 = \<Gamma> \<and> c2 = q \<and> c3 = q \<and>
                                        list_ex (\<lambda>z. c1 = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> \<Gamma>2 = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>
                                                     \<and> \<Gamma>3 = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>)
                                                (List.product (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>))) \<and> P \<C>\<lbrakk>\<Gamma>1 \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma>2 \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma>3 \<turnstile> c3\<rbrakk>"
    by force
  then have "Bex (set (List.product (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>)) (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>))))
                 (\<lambda>z. c1 = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> \<Gamma>2 = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>
                                                     \<and> \<Gamma>3 = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>)"
    using Bex_set by blast
  then obtain a b c x where h2: "c1 = (c \<^bold>? a \<^bold>: b) \<^bold>= x \<and> \<Gamma>2 = c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<and> \<Gamma>3 = \<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma>"
    by blast
  show ?thesis using h1 h2 by blast
qed

lemma primrec_if_eqEI [intro]: "(\<exists>c a b x. P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk> \<and> P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<and> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>) \<Longrightarrow> primrec_if_eqE P \<Gamma> q"
proof -
  assume "\<exists>c a b x. P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk> \<and> P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<and> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>"
  then obtain c a b x where pc: "P \<C>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>? a \<^bold>: b) \<^bold>= x\<rbrakk> \<and> P \<C>\<lbrakk>c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk> \<and> P \<C>\<lbrakk>\<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma> \<turnstile> q\<rbrakk>"
    by blast
  then obtain \<Gamma>1 \<Gamma>2 \<Gamma>3 c1 c2 c3 where h1: "\<Gamma>1 = \<Gamma> \<and> c2 = q \<and> c3 = q \<and> c1 = (c \<^bold>? a \<^bold>: b) \<^bold>= x \<and> \<Gamma>2 = c \<triangleright> a \<^bold>= x \<triangleright> \<Gamma> \<and> \<Gamma>3 = \<^bold>\<not>c \<triangleright> b \<^bold>= x \<triangleright> \<Gamma>"
    by blast
  have c: "c \<in> set (enum_trms \<lbrace>c1\<rbrace>)" by (metis arg_lt_op h1 less_le_not_le list.set_intros(1) order_less_trans trm.enum_correct trmIf_def trmEq_def)
  have a: "a \<in> set (enum_trms \<lbrace>c1\<rbrace>)" by (metis arg_lt_op h1 list.set_intros(1) nat_less_le order_less_trans set_subset_Cons subset_code(1) trm.enum_correct trmIf_def trmEq_def)
  have b: "b \<in> set (enum_trms \<lbrace>c1\<rbrace>)" by (metis arg_lt_op h1 list.set_intros(1) nat_less_le order_less_trans set_subset_Cons subset_code(1) trm.enum_correct trmIf_def trmEq_def)
  have x: "x \<in> set (enum_trms \<lbrace>c1\<rbrace>)" using arg_lt_op h1 nat_less_le trm.enum_correct trmEq_def by auto
  from c a b x have "((c, a), (b, x)) \<in> set (List.product (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>)) (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>)))"
    by simp
  then have "Bex (set (List.product (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>)) (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>))))
                 (\<lambda>z. c1 = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> \<Gamma>2 = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>
                                                     \<and> \<Gamma>3 = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>)"
    using h1 by auto
  then have h2: "\<Gamma>1 = \<Gamma> \<and> c2 = q \<and> c3 = q \<and> list_ex (\<lambda>z. c1 = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> \<Gamma>2 = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>
                                                     \<and> \<Gamma>3 = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>)
                                                (List.product (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>c1\<rbrace>) (enum_trms \<lbrace>c1\<rbrace>))) \<and> P \<C>\<lbrakk>\<Gamma>1 \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma>2 \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma>3 \<turnstile> c3\<rbrakk>"
    by (simp add: pc h1 list_ex_iff)
  then have "((\<Gamma>1, c1), ((\<Gamma>2, c2), (\<Gamma>3, c3))) \<in> set (List.product P (List.product P P))"
    by auto
  then have "Bex (set (List.product P (List.product P P))) (\<lambda>x. fst (fst x) = \<Gamma> \<and> snd (fst (snd x)) = q \<and> snd (snd (snd x)) = q \<and>
                                        list_ex (\<lambda>z. snd (fst x) = ((fst (fst z) \<^bold>? snd (fst z) \<^bold>: fst (snd z)) \<^bold>= snd (snd z))
                                                     \<and> fst (fst (snd x)) = fst (fst z) \<triangleright> (snd (fst z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>
                                                     \<and> fst (snd (snd x)) = \<^bold>\<not>(fst (fst z)) \<triangleright> (fst (snd z) \<^bold>= snd (snd z)) \<triangleright> \<Gamma>)
                                                (List.product (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))
                                                              (List.product (enum_trms \<lbrace>snd (fst x)\<rbrace>) (enum_trms \<lbrace>snd (fst x)\<rbrace>))))"
    by (smt (verit, best) fst_conv h2 list_ex_cong snd_conv)
  then show ?thesis by (simp add: list_ex_iff primrec_if_eqE_def)
qed

end

locale primrec_ifz = trm_ifz_prim + trm_eq_prim + trm_ne_prim + trm_nat_zero_prim + wft_primrec
begin

(* pr_ifz_eqI1:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>= \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> istm b \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= a\<rbrakk>" *)
definition primrec_ifz_eqI1 :: derives_rule where
  "primrec_ifz_eqI1 \<equiv> two_prems_two_uvars (\<lambda>a b c c1 c2.
       list_ex (\<lambda>z. c = ((a \<^bold>\<zero>\<^bold>? b \<^bold>: z) \<^bold>= b) \<and> wft z) (enum_trms \<lbrace>c\<rbrace>) \<and> (a \<^bold>= \<^bold>0) = c1 \<and> (b \<^bold>= b) = c2)"

lemma n2pr_primrec_ifz_eqI1: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_ifz_eqI1 x y\<rbrace>)"
  unfolding primrec_ifz_eqI1_def
proof (intro n2pr_two_prems_two_uvars)
  show "\<And>t1 t2 t3 t4 t5. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow>
    n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y \<^bold>\<zero>\<^bold>? t2 x y \<^bold>: z) \<^bold>= t2 x y \<and> wft z)
        (enum_trms \<lbrace>t3 x y\<rbrace>) \<and> t1 x y \<^bold>= \<^bold>0 = t4 x y \<and> t2 x y \<^bold>= t2 x y = t5 x y\<rbrace>)"
  proof -
    fix t1 t2 t3 t4 t5 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)" and t4: "n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>)" and t5: "n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>)"
    let ?f = "\<lambda>a z. t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>\<zero>\<^bold>? t2 (cpx a) (cpy a) \<^bold>: z) \<^bold>= t2 (cpx a) (cpy a) \<and> wft z"
    let ?nf = "\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>\<zero>\<^bold>? t2 (cpx a) (cpy a) \<^bold>: decode_undef z) \<^bold>= t2 (cpx a) (cpy a) \<and> wft (decode_undef z)\<rbrace>"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x,y\<rangle>) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      have l: "n2pr (\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a)\<rbrace>)" using t3 by auto
      have r: "n2pr (\<lambda>a z. \<lbrace>(t1 (cpx a) (cpy a) \<^bold>\<zero>\<^bold>? t2 (cpx a) (cpy a) \<^bold>: decode_undef z) \<^bold>= t2 (cpx a) (cpy a)\<rbrace>)"
        unfolding trmIfz_def trmEq_def using t1 t2 by auto
      have tm: "n2pr (\<lambda>a z. \<lbrace>wft (decode_undef z)\<rbrace>)"
        using n2pr_wft trm.n2pr_decode_undef by presburger
      show "n2pr ?nf" using l r tm by auto
      show "\<forall>a b. ?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>?f a b\<rbrace>" by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>enum_trms \<lbrace>t3 x y\<rbrace>\<rbrace>)" using t3 n2pr_enum_trms by auto
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y \<^bold>\<zero>\<^bold>? t2 x y \<^bold>: z) \<^bold>= t2 x y \<and> wft z)
        (enum_trms \<lbrace>t3 x y\<rbrace>) \<and> t1 x y \<^bold>= \<^bold>0 = t4 x y \<and> t2 x y \<^bold>= t2 x y = t5 x y\<rbrace>)"
      unfolding trmEq_def using t1 t2 t4 t5 by auto
  qed
qed

lemma primrec_ifz_eqI1E [elim]: "primrec_ifz_eqI1 P \<Gamma> c \<Longrightarrow> (\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z)"
proof -
  assume "primrec_ifz_eqI1 P \<Gamma> c"
  then show "\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z"
    by (smt (verit) Bex_set two_prems_two_uvarsE primrec_ifz_eqI1_def)
qed

lemma primrec_ifz_eqI1I [intro]: "(\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z) \<Longrightarrow> primrec_ifz_eqI1 P \<Gamma> c"
proof -
  assume "\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? b \<^bold>: z) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z"
  then obtain a b z c1 c2 where h: "c = ((a \<^bold>\<zero>\<^bold>? b \<^bold>: z) \<^bold>= b) \<and> (a \<^bold>= \<^bold>0) = c1 \<and> (b \<^bold>= b) = c2 \<and> wft z
                                    \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" by blast
  from h have z: "\<lbrace>z\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIfz_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIfz_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIfz_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  have zex: "list_ex (\<lambda>z. c = ((a \<^bold>\<zero>\<^bold>? b \<^bold>: z) \<^bold>= b) \<and> wft z) (enum_trms \<lbrace>c\<rbrace>) \<and> (a \<^bold>= \<^bold>0) = c1 \<and> (b \<^bold>= b) = c2"
    using Bex_set local.h trm.enum_correct z by fastforce
  from a b have "(a,b) \<in> set (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))" using trm.enum_correct by force
  then have "list_ex (\<lambda>x. list_ex (\<lambda>z. c = ((fst x \<^bold>\<zero>\<^bold>? snd x \<^bold>: z) \<^bold>= snd x) \<and> wft z) (enum_trms \<lbrace>c\<rbrace>) \<and> (fst x \<^bold>= \<^bold>0) = c1 \<and> (snd x \<^bold>= snd x) = c2)
                                  (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))"
    using Bex_set zex by fastforce
  then show "primrec_ifz_eqI1 P \<Gamma> c" unfolding primrec_ifz_eqI1_def two_prems_two_uvars_def using h primrec_derives_rule2_correct by auto
qed

(* pr_ifz_eqI2:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> c \<^bold>\<noteq> \<^bold>0\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk> \<Longrightarrow> istm a \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b) \<^bold>= b\<rbrakk>" *)
definition primrec_ifz_eqI2 :: derives_rule where
  "primrec_ifz_eqI2 \<equiv> two_prems_two_uvars (\<lambda>a b c c1 c2.
           list_ex (\<lambda>z. c = ((a \<^bold>\<zero>\<^bold>? z \<^bold>: b) \<^bold>= b) \<and> wft z) (enum_trms \<lbrace>c\<rbrace>)
           \<and> (a \<^bold>\<noteq> \<^bold>0) = c1 \<and> (b \<^bold>= b) = c2)"

lemma n2pr_primrec_ifz_eqI2: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_ifz_eqI2 x y\<rbrace>)"
  unfolding primrec_ifz_eqI2_def
proof (intro n2pr_two_prems_two_uvars)
  show "\<And>t1 t2 t3 t4 t5. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow>
      n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y \<^bold>\<zero>\<^bold>? z \<^bold>: t2 x y) \<^bold>= t2 x y \<and> wft z)
        (enum_trms \<lbrace>t3 x y\<rbrace>) \<and> t1 x y \<^bold>\<noteq> \<^bold>0 = t4 x y \<and> t2 x y \<^bold>= t2 x y = t5 x y\<rbrace>)"
  proof -
    fix t1 t2 t3 t4 t5 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)" and t4: "n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>)" and t5: "n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>)"
    let ?f = "\<lambda>a z. t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>\<zero>\<^bold>? z \<^bold>: t2 (cpx a) (cpy a)) \<^bold>= t2 (cpx a) (cpy a) \<and> wft z"
    let ?nf = "\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a) = (t1 (cpx a) (cpy a) \<^bold>\<zero>\<^bold>? decode_undef z \<^bold>: t2 (cpx a) (cpy a)) \<^bold>= t2 (cpx a) (cpy a) \<and> wft (decode_undef z)\<rbrace>"
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x,y\<rangle>) (enum_trms \<lbrace>t3 x y\<rbrace>)\<rbrace>)"
    proof (intro n2pr_list_ex_capture)
      have l: "n2pr (\<lambda>a z. \<lbrace>t3 (cpx a) (cpy a)\<rbrace>)" using t3 by auto
      have r: "n2pr (\<lambda>a z. \<lbrace>(t1 (cpx a) (cpy a) \<^bold>\<zero>\<^bold>? decode_undef z \<^bold>: t2 (cpx a) (cpy a)) \<^bold>= t2 (cpx a) (cpy a)\<rbrace>)"
        unfolding trmIfz_def trmEq_def using t1 t2 by auto
      have tm: "n2pr (\<lambda>a z. \<lbrace>wft (decode_undef z)\<rbrace>)"
        using n2pr_wft trm.n2pr_decode_undef by presburger
      show "n2pr ?nf" using l r tm by auto
      show "\<forall>a b. ?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace> = \<lbrace>?f a b\<rbrace>" by (simp add: decode_undef_encode)
      show "n2pr (\<lambda>x y. \<lbrace>enum_trms \<lbrace>t3 x y\<rbrace>\<rbrace>)" using t3 n2pr_enum_trms by auto
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then show "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t3 x y = (t1 x y \<^bold>\<zero>\<^bold>? z \<^bold>: t2 x y) \<^bold>= t2 x y \<and> wft z)
        (enum_trms \<lbrace>t3 x y\<rbrace>) \<and> t1 x y \<^bold>\<noteq> \<^bold>0 = t4 x y \<and> t2 x y \<^bold>= t2 x y = t5 x y\<rbrace>)"
      unfolding trmNe_def trmEq_def using t1 t2 t4 t5 by auto
  qed
qed

lemma primrec_ifz_eqI2E [elim]: "primrec_ifz_eqI2 P \<Gamma> c \<Longrightarrow> (\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z)"
proof -
  assume "primrec_ifz_eqI2 P \<Gamma> c"
  then show "\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z"
    by (smt (verit) Bex_set two_prems_two_uvarsE primrec_ifz_eqI2_def)
qed

lemma primrec_ifz_eqI2I [intro]: "(\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z) \<Longrightarrow> primrec_ifz_eqI2 P \<Gamma> c"
proof -
  assume "\<exists>a b z. c = ((a \<^bold>\<zero>\<^bold>? z \<^bold>: b) \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> \<^bold>0\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= b\<rbrakk> \<and> wft z"
  then obtain a b z c1 c2 where h: "c = ((a \<^bold>\<zero>\<^bold>? z \<^bold>: b) \<^bold>= b) \<and> (a \<^bold>\<noteq> \<^bold>0) = c1 \<and> (b \<^bold>= b) = c2 \<and> wft z \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" by blast
  from h have z: "\<lbrace>z\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIfz_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIfz_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmIfz_def trmEq_def by (smt (verit, best) arg_lt_op less_le_not_le list.set_intros(1,2) order_trans)
  have zex: "list_ex (\<lambda>z. c = ((a \<^bold>\<zero>\<^bold>? z \<^bold>: b) \<^bold>= b) \<and> wft z) (enum_trms \<lbrace>c\<rbrace>) \<and> (a \<^bold>\<noteq> \<^bold>0) = c1 \<and> (b \<^bold>= b) = c2"
    using Bex_set local.h trm.enum_correct z by fastforce
  from a b have "(a,b) \<in> set (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))" using trm.enum_correct by force
  then have "list_ex (\<lambda>x. list_ex (\<lambda>z. c = ((fst x \<^bold>\<zero>\<^bold>? z \<^bold>: snd x) \<^bold>= snd x) \<and> wft z) (enum_trms \<lbrace>c\<rbrace>)
                             \<and> (fst x \<^bold>\<noteq> \<^bold>0) = c1 \<and> (snd x \<^bold>= snd x) = c2)
                     (List.product (enum_trms \<lbrace>c\<rbrace>) (enum_trms \<lbrace>c\<rbrace>))"
    using Bex_set zex by fastforce
  then show "primrec_ifz_eqI2 P \<Gamma> c" unfolding primrec_ifz_eqI2_def two_prems_two_uvars_def using h primrec_derives_rule2_correct by auto
qed

end

locale primrec_eq = trm_eq_prim + trm_ne_prim
begin

(* pr_eq_sym:    "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= a\<rbrakk>" *)
definition primrec_eq_sym :: derives_rule where
  "primrec_eq_sym \<equiv> one_prem_two_uvars (\<lambda>a b c c'. c' = a \<^bold>= b \<and> c = b \<^bold>= a)"

lemma n2pr_primrec_eq_sym: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_eq_sym x y\<rbrace>)"
  unfolding primrec_eq_sym_def trmEq_def
  by (intro n2pr_one_prem_two_uvars, auto)

lemma primrec_eq_symE [elim]: "primrec_eq_sym P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = (b \<^bold>= a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>)"
proof -
  assume "primrec_eq_sym P \<Gamma> c"
  then show "\<exists>a b. c = (b \<^bold>= a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
    unfolding primrec_eq_sym_def using one_prem_two_uvarsE by blast
qed

lemma primrec_eq_symI [intro]: "(\<exists>a b. c = (b \<^bold>= a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>) \<Longrightarrow> primrec_eq_sym P \<Gamma> c"
proof -
  assume "\<exists>a b. c = (b \<^bold>= a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  then obtain a b c' where h: "c = (b \<^bold>= a) \<and> c' = (a \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmEq_def using arg_lt_op nat_less_le by auto
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmEq_def using arg_lt_op nat_less_le by auto
  show "primrec_eq_sym P \<Gamma> c"
    unfolding primrec_eq_sym_def using h a b one_prem_two_uvarsI by (metis (mono_tags, lifting))
qed

(* pr_ne_sym:      "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>\<noteq> a\<rbrakk>" *)
definition primrec_ne_sym :: derives_rule where
  "primrec_ne_sym \<equiv> one_prem_two_uvars (\<lambda>a b c c'. c' = (a \<^bold>\<noteq> b) \<and> c = (b \<^bold>\<noteq> a))"

lemma n2pr_primrec_ne_sym: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_ne_sym x y\<rbrace>)"
  unfolding primrec_ne_sym_def trmNe_def
  by (intro n2pr_one_prem_two_uvars, auto)

lemma primrec_ne_symE [elim]: "primrec_ne_sym P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = (b \<^bold>\<noteq> a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>)"
proof -
  assume "primrec_ne_sym P \<Gamma> c"
  then show "\<exists>a b. c = (b \<^bold>\<noteq> a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
    unfolding primrec_ne_sym_def using one_prem_two_uvarsE by blast
qed

lemma primrec_ne_symI [intro]: "(\<exists>a b. c = (b \<^bold>\<noteq> a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>) \<Longrightarrow> primrec_ne_sym P \<Gamma> c"
proof -
  assume "\<exists>a b. c = (b \<^bold>\<noteq> a) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
  then obtain a b c' where h: "c = (b \<^bold>\<noteq> a) \<and> c' = (a \<^bold>\<noteq> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmNe_def using arg_lt_op nat_less_le by auto
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmNe_def using arg_lt_op nat_less_le by auto
  show "primrec_ne_sym P \<Gamma> c"
    unfolding primrec_ne_sym_def using h a b one_prem_two_uvarsI by (metis (mono_tags, lifting))
qed

(* pr_eq_trans:  "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>= c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= c\<rbrakk>" *)
definition primrec_eq_trans :: derives_rule where
  "primrec_eq_trans \<equiv> two_prems_two_uvars (\<lambda>a b c c1 c2. list_ex (\<lambda>z. c1 = (a \<^bold>= fst z) \<and> c2 = (fst z \<^bold>= snd z) \<and> c = (a \<^bold>= snd z))
                                                                 (List.product (enum_trms \<lbrace>c2\<rbrace>) (enum_trms \<lbrace>c2\<rbrace>)))"

lemma n2pr_primrec_eq_trans: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_eq_trans x y\<rbrace>)"
  unfolding primrec_eq_trans_def
proof (intro n2pr_two_prems_two_uvars)
  fix t1 t2 t3 t4 t5 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
  assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)" and t4: "n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>)" and t5: "n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>)"
  let ?f = "\<lambda>a z. decode_undef (opt_nth_enc a 3 - 1) = decode_undef (opt_nth_enc a 0 - 1) \<^bold>= fst z
                  \<and> decode_undef (opt_nth_enc a 4 - 1) = fst z \<^bold>= snd z
                  \<and> decode_undef (opt_nth_enc a 2 - 1) = decode_undef (opt_nth_enc a 0 - 1) \<^bold>= snd z"
  let ?nf = "\<lambda>a z. \<lbrace>decode_undef (opt_nth_enc a 3 - 1) = decode_undef (opt_nth_enc a 0 - 1) \<^bold>= decode_undef (cpx z)
                  \<and> decode_undef (opt_nth_enc a 4 - 1) = decode_undef (cpx z) \<^bold>= decode_undef (cpy z)
                  \<and> decode_undef (opt_nth_enc a 2 - 1) = decode_undef (opt_nth_enc a 0 - 1) \<^bold>= decode_undef (cpy z)\<rbrace>"
  have pr: "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<lbrace>[t1 x y, t2 x y, t3 x y, t4 x y, t5 x y]\<rbrace>) (List.product (enum_trms \<lbrace>t5 x y\<rbrace>) (enum_trms \<lbrace>t5 x y\<rbrace>))\<rbrace>)"
  proof (intro n2pr_list_ex_capture[of ?nf ?f])
    have za: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpy z) :: trm\<rbrace>)" by auto
    have zb: "n2pr (\<lambda>a z. \<lbrace>decode_undef (cpx z) :: trm\<rbrace>)" by auto
    have "\<And>n. n2pr (\<lambda>a z. \<lbrace>(opt_nth_enc a n - 1)\<rbrace>)" using n2pr_opt_nth_enc n2pr_subI by simp
    then have "\<And>n. n2pr (\<lambda>a z. \<lbrace>decode_undef (opt_nth_enc a n - 1) :: trm\<rbrace>)" using n2pr_comp_subI trm.n2pr_decode_undef by fastforce
    then show "n2pr ?nf" unfolding trmEq_def using trm.n2pr_decode_undef za zb by auto
    show "\<forall>a z. ?nf \<lbrace>a\<rbrace> \<lbrace>z\<rbrace> = \<lbrace>?f a z\<rbrace>" by (simp add: decode_undef_cpx decode_undef_cpy)
    show  "n2pr (\<lambda>x y. \<lbrace>List.product (enum_trms \<lbrace>t5 x y\<rbrace>) (enum_trms \<lbrace>t5 x y\<rbrace>)\<rbrace>)" by (simp add: n2pr_product n2pr_enum_trms t5)
    show "n2pr (\<lambda>x y. \<lbrace>\<lbrace>[t1 x y, t2 x y, t3 x y, t4 x y, t5 x y]\<rbrace>\<rbrace>)" using t1 t2 t3 t4 t5 encode_list.simps by fastforce
  qed
  let ?l = "\<lambda>x y. \<lbrace>[t1 x y, t2 x y, t3 x y, t4 x y, t5 x y]\<rbrace>"
  have arg1: "\<And>x y. decode_undef (opt_nth_enc (?l x y) 0 - 1) = t1 x y"
    by (metis decode_undef_encode encode_option_unwrap length_Cons less_Suc_eq_0_disj nth_Cons_0 opt_nth_def opt_nth_enc_correct)
  have arg2: "\<And>x y. decode_undef (opt_nth_enc (?l x y) 2 - 1) = t3 x y"
    by (metis One_nat_def Suc_1 Suc_lessD decode_undef_encode encode_option_unwrap length_Cons lessI list.size(3) nth_Cons_0 nth_Cons_Suc opt_nth_def opt_nth_enc_correct)
  have "\<And>x y. opt_nth_enc (?l x y) 3 = \<lbrace>Some (t4 x y)\<rbrace>"
    by (metis One_nat_def Suc_lessD length_Cons lessI list.size(3,4) nth_Cons_0 nth_Cons_Suc numeral_Bit1 numerals(1) opt_nth_def opt_nth_enc_correct)
  then have arg3: "\<And>x y. decode_undef (opt_nth_enc (?l x y) 3 - 1) = t4 x y"
    by (metis decode_undef_encode encode_option_unwrap)
  have "\<And>x y. opt_nth_enc (?l x y) 4 = \<lbrace>opt_nth [t1 x y, t2 x y, t3 x y, t4 x y, t5 x y] 4\<rbrace>"
    using opt_nth_enc_correct by blast
  then have "\<And>x y. opt_nth_enc (?l x y) 4 = \<lbrace>Some (t5 x y)\<rbrace>"
    by (simp add: opt_nth_def)
  then have arg4: "\<And>x y. decode_undef (opt_nth_enc (?l x y) 4 - 1) = t5 x y"
    by (metis decode_undef_encode encode_option_unwrap)
  have "(\<lambda>x y. \<lbrace>list_ex (?f \<lbrace>[t1 x y, t2 x y, t3 x y, t4 x y, t5 x y]\<rbrace>) (List.product (enum_trms \<lbrace>t5 x y\<rbrace>) (enum_trms \<lbrace>t5 x y\<rbrace>))\<rbrace>) =
        (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t4 x y = t1 x y \<^bold>= fst z \<and> t5 x y = fst z \<^bold>= snd z \<and> t3 x y = t1 x y \<^bold>= snd z) (List.product (enum_trms \<lbrace>t5 x y\<rbrace>) (enum_trms \<lbrace>t5 x y\<rbrace>))\<rbrace>)"
    using arg1 arg2 arg3 arg4 by presburger
  then show "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>z. t4 x y = t1 x y \<^bold>= fst z \<and> t5 x y = fst z \<^bold>= snd z \<and> t3 x y = t1 x y \<^bold>= snd z)
    (List.product (enum_trms \<lbrace>t5 x y\<rbrace>) (enum_trms \<lbrace>t5 x y\<rbrace>))\<rbrace>)" using pr by simp
qed

lemma primrec_eq_transE [elim]: "primrec_eq_trans P \<Gamma> c \<Longrightarrow> (\<exists>x y z. c = (x \<^bold>= z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>= y\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>= z\<rbrakk>)"
proof -
  assume "primrec_eq_trans P \<Gamma> c"
  then show "\<exists>x y z. c = (x \<^bold>= z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>= y\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>= z\<rbrakk>"
    by (smt (verit, best) Bex_set primrec_eq_trans_def two_prems_two_uvarsE)
qed

lemma primrec_eq_transI [intro]: "(\<exists>x y z. c = (x \<^bold>= z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>= y\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>= z\<rbrakk>) \<Longrightarrow> primrec_eq_trans P \<Gamma> c"
proof -
  assume "\<exists>x y z. c = (x \<^bold>= z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>= y\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>= z\<rbrakk>"
  then obtain a z1 z2 c1 c2 where h: "c = (a \<^bold>= z2) \<and> c1 = (a \<^bold>= z1) \<and> c2 = (z1 \<^bold>= z2) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk>" by blast
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" using arg_lt_op nat_less_le trmEq_def by auto
  from h have "\<lbrace>z1\<rbrace> \<le> \<lbrace>c2\<rbrace>" unfolding trmEq_def using arg_lt_op by (simp add: nat_less_le)
  then have z1: "z1 \<in> set (enum_trms \<lbrace>c2\<rbrace>)" using trm_in_enum by simp
  from h have "\<lbrace>z2\<rbrace> \<le> \<lbrace>c2\<rbrace>" unfolding trmEq_def using arg_lt_op by (simp add: nat_less_le)
  then have z2: "z2 \<in> set (enum_trms \<lbrace>c2\<rbrace>)" using trm_in_enum by simp
  from z1 z2 have "(z1,z2) \<in> set (List.product (enum_trms \<lbrace>c2\<rbrace>) (enum_trms \<lbrace>c2\<rbrace>))" by simp
  then have "list_ex (\<lambda>z. c1 = (a \<^bold>= fst z) \<and> c2 = (fst z \<^bold>= snd z) \<and> c = (a \<^bold>= snd z)) (List.product (enum_trms \<lbrace>c2\<rbrace>) (enum_trms \<lbrace>c2\<rbrace>))"
    using Bex_set h by fastforce
  then show "primrec_eq_trans P \<Gamma> c"
    unfolding primrec_eq_trans_def using two_prems_two_uvarsI by (meson a h)
qed

(* pr_eq_subs:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vx\<mapsto>a]\<downharpoonright>p\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vx\<mapsto>b]\<downharpoonright>p\<rbrakk>" *)
(* definition primrec_eq_subs :: derives_rule where
 *   "primrec_eq_subs \<equiv> two_prems_two_uvars (\<lambda>a b c c1 c2. c1 = (a \<^bold>= b) \<and>
 *                                              list_ex (\<lambda>z. [snd z \<mapsto> a]\<downharpoonright>fst z = c2 \<and> [snd z \<mapsto> b]\<downharpoonright>fst z = c)
 *                                                      (List.product (enum_trms (\<lbrace>c\<rbrace>+\<lbrace>c2\<rbrace>)) [0..<\<lbrace>c\<rbrace>+\<lbrace>c2\<rbrace>+2]))"
 *
 * (\* lemma mapI: "length T = length T' \<Longrightarrow> (\<And>i. i < length T \<Longrightarrow> T!i = f (T'!i)) \<Longrightarrow> T = map f T'"
 *  * proof (induction T arbitrary: T', auto)
 *  *   fix a T T'
 *  *   assume ih: "(\<And>T'. length T = length T' \<Longrightarrow> (\<And>i. i < length T' \<Longrightarrow> T ! i = f (T' ! i)) \<Longrightarrow> T = map f T')" and "Suc (length T) = length T'"
 *  *     and f: "(\<And>i. i < length T' \<Longrightarrow> (a # T) ! i = f (T' ! i))"
 *  *   then obtain a'' T'' where "T' = a'' # T'' \<and> a = f a''"
 *  *     by (metis Suc_length_conv bot_nat_0.extremum_strict linorder_neqE_nat nat.simps(3) nth_Cons_0)
 *  *   then have "T = map f T''" using \<open>Suc (length T) = length T'\<close> ih f by fastforce
 *  *   then show "a # T = map f T'"
 *  *     by (simp add: \<open>T' = a'' # T'' \<and> a = f a''\<close>)
 *  * qed
 *  *
 *  * lemma mapI2: "length T = length T' \<Longrightarrow> (\<And>i. i < length T \<Longrightarrow> f (T!i) = g (T'!i)) \<Longrightarrow> map f T = map g T'"
 *  *   by (simp add: map_equality_iff) *\)
 *
 * lemma subset_mono: "list_all2 (\<subseteq>) l1 l2 \<Longrightarrow> \<Union>(set l1) \<subseteq> \<Union>(set l2)"
 * proof (induction l1 arbitrary: l2, simp)
 *   fix a l1 l2
 *   assume "\<And>l2. list_all2 (\<subseteq>) l1 l2 \<Longrightarrow> \<Union>(set l1) \<subseteq> \<Union>(set l2)" and "list_all2 (\<subseteq>) (a#l1) l2"
 *   then show "\<Union>(set (a#l1)) \<subseteq> \<Union>(set l2)"
 *     by (smt (verit) Union_iff insert_iff list.set_intros(1) list.simps(15) list_all2_Cons1 subsetD subsetI)
 * qed
 *
 * lemma Un_const: "x \<noteq> [] \<Longrightarrow> \<Union>(set (map (\<lambda>s. s \<union> y) x)) = \<Union>(set x) \<union> y"
 *   by (induction x, auto)
 *
 * lemma Un_sub_const: "\<Union>(set (map (\<lambda>s. s - y) x)) = \<Union>(set x) - y"
 *   by (induction x, auto)
 *
 * lemma "c = [x \<mapsto> a]\<downharpoonright>p \<Longrightarrow> trm_free_vars c \<subseteq> (trm_free_vars p - {x}) \<union> trm_free_vars a"
 * proof (induction p arbitrary: x a c)
 *   case (trmVar y)
 *   then show ?case
 *   proof (cases "x \<in> trm_free_vars (trmVar y)")
 *     case True
 *     then have "y = x" by (simp add: trm_free_vars_def)
 *     then have "c = a" using subm_var_eq trmVar by presburger
 *     then show ?thesis by (simp add: \<open>y = x\<close> trm_free_vars_def)
 *   next
 *     case False
 *     then have "c = (trmVar y)" by (simp add: trm_free_vars_def subm_trm_def trmVar)
 *     then show ?thesis using False by force
 *   qed
 * next
 *   case (trmOpr op nb T)
 *   then show ?case
 *   proof (cases T)
 *     case Nil
 *     then show ?thesis by (simp add: trm_free_vars_def subm_trm_def trmOpr.prems)
 *   next
 *     case (Cons t list)
 *     (\* have cheating: "nb = 0" sorry *\)
 *     obtain T' where c: "c = trmOpr op nb T' \<and> T' = map (trm_subm (subm_lift nb [x \<mapsto> a])) T"
 *       using trmOpr subm_trm_def trm_subm.simps(2) by presburger
 *     then have leq: "length T = length T'" by auto
 *     have ih: "\<forall>i<length T. trm_free_vars (T'!i) \<subseteq> (trm_free_vars (T!i) - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)"
 *     proof (intro allI impI)
 *       fix i
 *       assume lt: "i < length T"
 *       from c have "T'!i = [x+nb \<mapsto> trm_lift 0 nb a]\<downharpoonright>(T!i)" using lt subm_trm_def var_subm_lift by auto
 *       then show "trm_free_vars (T'!i) \<subseteq> (trm_free_vars (T!i) - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)"
 *         using lt nth_mem trmOpr.IH by blast
 *     qed
 *     then have ub: "\<Union>(set (map trm_free_vars T')) \<subseteq> \<Union>(set (map (\<lambda>t. (trm_free_vars t - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)) T))"
 *       using subset_mono by (smt (verit, ccfv_threshold) Sup_mono c in_set_conv_nth length_map nth_map)
 *     then have ub: "{y. y+nb \<in> \<Union>(set (map trm_free_vars T'))} \<subseteq> {y. y+nb \<in> \<Union>(set (map (\<lambda>t. (trm_free_vars t - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)) T))}"
 *       by blast
 *     have "\<Union>(set (map (\<lambda>t. (trm_free_vars t - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)) T)) = \<Union>(set (map (\<lambda>t. t \<union> trm_free_vars (trm_lift 0 nb a)) (map (\<lambda>t. (trm_free_vars t - {x+nb})) T)))"
 *       using map_comp_map by simp
 *     also have "... = \<Union>(set (map (\<lambda>t. (trm_free_vars t - {x+nb})) T)) \<union> trm_free_vars (trm_lift 0 nb a)"
 *       using Un_const local.Cons by auto
 *     also have "... = \<Union>(set (map (\<lambda>t. t - {x+nb}) (map trm_free_vars T))) \<union> trm_free_vars (trm_lift 0 nb a)"
 *       using map_comp_map by simp
 *     finally have "... = (\<Union>(set (map trm_free_vars T)) - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)"
 *       using Un_sub_const by force
 *     then have "{y. y+nb \<in> \<Union>(set (map (\<lambda>t. (trm_free_vars t - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)) T))} = ({y. y+nb \<in> \<Union>(set (map trm_free_vars T))} - {y. y+nb \<in> {x+nb}}) \<union> {y. y+nb \<in> trm_free_vars (trm_lift 0 nb a)}"
 *       using
 *     \<open>\<Union> (set (map (\<lambda>t. t \<union> trm_free_vars (trm_lift 0 nb a)) (map (\<lambda>t. trm_free_vars t - {x + nb}) T))) = \<Union> (set (map (\<lambda>t. trm_free_vars t - {x + nb}) T)) \<union> trm_free_vars (trm_lift 0 nb a)\<close>
 *     by auto
 *     then have "{y. y+nb \<in> \<Union>(set (map (\<lambda>t. (trm_free_vars t - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)) T))} = (trm_free_vars (trmOpr op nb T) - {y. y+nb \<in> {x+nb}}) \<union> {y. y+nb \<in> trm_free_vars (trm_lift 0 nb a)}"
 *       using fv_opr by presburger
 *     then have "{y. y+nb \<in> \<Union>(set (map (\<lambda>t. (trm_free_vars t - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)) T))} = (trm_free_vars (trmOpr op nb T) - {x}) \<union> {y. y+nb \<in> trm_free_vars (trm_lift 0 nb a)}"
 *       by auto
 *
 *     (\* finally have "... = (trm_free_vars (trmOpr op nb T) - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a)"
 *      *   using cheating fv_opr0 by presburger *\)
 *     then show ?thesis using ub sorry
 *     (\* \<open>\<Union> (set (map (\<lambda>t. t \<union> trm_free_vars (trm_lift 0 nb a)) (map (\<lambda>t. trm_free_vars t - {x + nb}) T))) = \<Union> (set (map (\<lambda>t. trm_free_vars t - {x + nb}) T)) \<union> trm_free_vars (trm_lift 0 nb a)\<close>
 *      * c cheating fv_opr0 by auto *\)
 *   qed
 * qed
 *
 * lemma "c = [x \<mapsto> a]\<downharpoonright>p \<Longrightarrow> ((x \<in> trm_free_vars p \<longrightarrow> trm_free_vars c = (trm_free_vars p - {x}) \<union> trm_free_vars a)
 *                          \<and> (x \<notin> trm_free_vars p \<longrightarrow> trm_free_vars c = trm_free_vars p))"
 * proof (induction p arbitrary: x a c)
 *   case (trmVar y)
 *   then show ?case
 *   proof (cases "x \<in> trm_free_vars (trmVar y)")
 *     case True
 *     then have "y = x" by (simp add: trm_free_vars_def)
 *     then have "c = a" using subm_var_eq trmVar by presburger
 *     then show ?thesis by (simp add: \<open>y = x\<close> trm_free_vars_def)
 *   next
 *     case False
 *     then show ?thesis by (metis trm_free_vars_def mem_Collect_eq subm_trm_not_free trmVar)
 *   qed
 * next
 *   case (trmOpr op nb T)
 *   then obtain T' where c: "c = trmOpr op nb T' \<and> T' = map (trm_subm (subm_lift nb [x \<mapsto> a])) T"
 *     using subm_trm_def trm_subm.simps(2) by presburger
 *   then have leq: "length T = length T'" by auto
 *   have ih: "\<forall>i<length T. (x+nb \<in> trm_free_vars (T!i) \<longrightarrow> trm_free_vars (T'!i) = (trm_free_vars (T!i) - {x+nb}) \<union> trm_free_vars (trm_lift 0 nb a))
 *                        \<and> (x+nb \<notin> trm_free_vars (T!i) \<longrightarrow> trm_free_vars (T'!i) = trm_free_vars (T!i))"
 *   proof (intro allI impI)
 *     fix i
 *     assume lt: "i < length T"
 *     from c have "T'!i = [x+nb \<mapsto> trm_lift 0 nb a]\<downharpoonright>(T!i)" using lt subm_trm_def var_subm_lift by auto
 *     then show "(x + nb \<in> trm_free_vars (T ! i) \<longrightarrow> trm_free_vars (T' ! i) = trm_free_vars (T ! i) - {x + nb} \<union> trm_free_vars (trm_lift 0 nb a)) \<and>
 *                (x + nb \<notin> trm_free_vars (T ! i) \<longrightarrow> trm_free_vars (T' ! i) = trm_free_vars (T ! i))"
 *       using lt nth_mem trmOpr.IH by blast
 *   qed
 *   then have "\<forall>i<length T. trm_free_vars (T'!i) \<supseteq> trm_free_vars (T!i)-{x+nb}" by blast
 *   then show ?case sorry
 * qed
 *
 * lemma "(\<exists>x p. c1 = [x \<mapsto> a]\<downharpoonright>p \<and> c = [x \<mapsto> b]\<downharpoonright>p) \<Longrightarrow> (\<exists>x p. x \<in> {0..<\<lbrace>c\<rbrace>+\<lbrace>c1\<rbrace>+2} \<and> p \<in> set (enum_trms (\<lbrace>c\<rbrace>+\<lbrace>c1\<rbrace>)) \<and> c1 = [x \<mapsto> a]\<downharpoonright>p \<and> c = [x \<mapsto> b]\<downharpoonright>p)"
 * proof (elim exE)
 *   fix x p
 *   assume "c1 = [x \<mapsto> a]\<downharpoonright>p \<and> c = [x \<mapsto> b]\<downharpoonright>p"
 *   then show ?thesis
 *   proof (induction p arbitrary: a b x c1 c)
 *     case (trmVar x1)
 *     show ?case
 *     proof (cases "x = x1")
 *       case True
 *       then have v0: "c1 = [0 \<mapsto> a]\<downharpoonright>(\<^bold>v0) \<and> c = [0 \<mapsto> b]\<downharpoonright>(\<^bold>v0)" by (simp add: subm_trm_var_Some trmVar)
 *       have xin: "0 \<in> {0..<\<lbrace>c\<rbrace>+\<lbrace>c1\<rbrace>+2}" by simp
 *       have pin: "\<^bold>v0 \<in> set (enum_trms (\<lbrace>c\<rbrace> + \<lbrace>c1\<rbrace>))" by (simp add: var_in_enum_trms)
 *       show ?thesis using v0 xin pin by blast
 *     next
 *       case False
 *       then have peq: "\<^bold>vx1 = c1 \<and> \<^bold>vx1 = c" using subm_trm_not_free trmVar trm_free.simps(1) by presburger
 *       show ?thesis
 *       proof (cases x1)
 *         case 0
 *         then have v1: "c1 = [1 \<mapsto> a]\<downharpoonright>(\<^bold>vx1) \<and> c = [1 \<mapsto> b]\<downharpoonright>(\<^bold>vx1)" using peq subm_trm_var_None trmVar by force
 *         have xin: "1 \<in> {0..<\<lbrace>c\<rbrace>+\<lbrace>c1\<rbrace>+2}" by simp
 *         have pin: "\<^bold>vx1 \<in> set (enum_trms (\<lbrace>c\<rbrace> + \<lbrace>c1\<rbrace>))" using le_add1 n2pr_inrange.enum_correct peq trm.n2pr_inrange_axioms by blast
 *         show ?thesis using v1 xin pin by blast
 *       next
 *         case (Suc nat)
 *         then have v0: "c1 = [0 \<mapsto> a]\<downharpoonright>(\<^bold>vx1) \<and> c = [0 \<mapsto> b]\<downharpoonright>(\<^bold>vx1)" using peq subm_trm_var_None trmVar by force
 *         have xin: "0 \<in> {0..<\<lbrace>c\<rbrace>+\<lbrace>c1\<rbrace>+2}" by simp
 *         have pin: "\<^bold>vx1 \<in> set (enum_trms (\<lbrace>c\<rbrace> + \<lbrace>c1\<rbrace>))" using le_add1 n2pr_inrange.enum_correct peq trm.n2pr_inrange_axioms by blast
 *         show ?thesis using v0 xin pin by blast
 *       qed
 *     qed
 *   next
 *     case (trmOpr op nb T)
 *     then obtain T1 where c1: "c1 = trmOpr op nb T1 \<and> T1 = map (trm_subm (subm_lift nb [x \<mapsto> a])) T"
 *       using subm_trm_def trm_subm.simps(2) by presburger
 *     obtain T2 where c: "c = trmOpr op nb T2 \<and> T2 = map (trm_subm (subm_lift nb [x \<mapsto> b])) T"
 *       using subm_trm_def trmOpr.prems trm_subm.simps(2) by presburger
 *     have "\<forall>i<length T. \<exists>x' p'. x' \<in> {0..<\<lbrace>T2!i\<rbrace>+\<lbrace>T1!i\<rbrace>+2} \<and> p' \<in> set (enum_trms (\<lbrace>T2!i\<rbrace>+\<lbrace>T1!i\<rbrace>)) \<and> T1!i = [x' \<mapsto> trm_lift 0 nb a]\<downharpoonright>p'
 *                                                                                                   \<and> T2!i = [x' \<mapsto> trm_lift 0 nb b]\<downharpoonright>p'"
 *     proof (intro allI impI)
 *       fix i
 *       assume lt: "i < length T"
 *       from lt have s1: "T1!i = [x+nb \<mapsto> trm_lift 0 nb a]\<downharpoonright>(T!i)" using c1 subm_trm_def var_subm_lift by force
 *       from lt have s2: "T2!i = [x+nb \<mapsto> trm_lift 0 nb b]\<downharpoonright>(T!i)" using c subm_trm_def var_subm_lift by force
 *       from s1 s2 show "\<exists>x' p'. x' \<in> {0..<\<lbrace>T2!i\<rbrace>+\<lbrace>T1!i\<rbrace>+2} \<and> p' \<in> set (enum_trms (\<lbrace>T2!i\<rbrace>+\<lbrace>T1!i\<rbrace>)) \<and> T1!i = [x' \<mapsto> trm_lift 0 nb a]\<downharpoonright>p'
 *                                                                                                   \<and> T2!i = [x' \<mapsto> trm_lift 0 nb b]\<downharpoonright>p'"
 *         using trmOpr.IH lt nth_mem by blast
 *     qed
 *     then show ?case sorry
 *   qed
 * qed *)

end

locale primrec_nat = trm_nat_zero_prim + trm_nat_suc_prim + trm_nat_pred_prim + trm_type_nat_prim
                   + trm_eq_prim + trm_ne_prim + trm_neg_prim
begin

(* pr_0:         "P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>0 \<^bold>N\<rbrakk>" *)
definition primrec_0 :: derives_rule where
  "primrec_0 P \<Gamma> c \<equiv> c = \<^bold>0 \<^bold>N"

lemma n2pr_primrec_0: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_0 x y\<rbrace>)"
  unfolding primrec_0_def trmEq_def by auto

lemma primrec_0E [elim]: "primrec_0 P \<Gamma> c \<Longrightarrow> c = \<^bold>0 \<^bold>N" by (simp add: primrec_0_def)
lemma primrec_0I [intro]: "c = \<^bold>0 \<^bold>N \<Longrightarrow> primrec_0 P \<Gamma> c" by (simp add: primrec_0_def)

(* pr_suc_ne0:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>0\<rbrakk>" *)
definition primrec_suc_ne0 :: derives_rule where
  "primrec_suc_ne0 \<equiv> one_prem_one_uvar (\<lambda>a c c'. c' = a \<^bold>N \<and> c = \<^bold>S a \<^bold>\<noteq> \<^bold>0)"

lemma n2pr_primrec_suc_ne0: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_suc_ne0 x y\<rbrace>)"
  unfolding primrec_suc_ne0_def trmNat_def trmSuc_def trmNe_def trmEq_def
  by (intro n2pr_one_prem_one_uvar, auto)

lemma primrec_suc_ne0E [elim]: "primrec_suc_ne0 P \<Gamma> c \<Longrightarrow> (\<exists>a. c = \<^bold>S a \<^bold>\<noteq> \<^bold>0 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>)"
proof -
  assume "primrec_suc_ne0 P \<Gamma> c"
  then show "\<exists>a. c = \<^bold>S a \<^bold>\<noteq> \<^bold>0 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>"
    by (smt (verit, ccfv_threshold) one_prem_one_uvarE primrec_suc_ne0_def)
qed

lemma primrec_suc_ne0I [intro]: "(\<exists>a. c = \<^bold>S a \<^bold>\<noteq> \<^bold>0 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>) \<Longrightarrow> primrec_suc_ne0 P \<Gamma> c"
proof -
  assume "\<exists>a. c = \<^bold>S a \<^bold>\<noteq> \<^bold>0 \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>"
  then obtain a c' where h: "c = \<^bold>S a \<^bold>\<noteq> \<^bold>0 \<and> c' = a \<^bold>N \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  then have "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>"
    unfolding trmSuc_def trmNe_def trmNeg_def trmEq_def by (meson arg_lt_op less_le_not_le list.set_intros(1) order_trans)
  then show "primrec_suc_ne0 P \<Gamma> c" using h one_prem_one_uvarI by (smt (verit, best) primrec_suc_ne0_def)
qed

(* pr_suc_eqI:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>" *)
definition primrec_suc_eqI :: derives_rule where
  "primrec_suc_eqI \<equiv> one_prem_two_uvars (\<lambda>a b c c'. c' = a \<^bold>= b \<and> c = \<^bold>S a \<^bold>= \<^bold>S b)"

lemma n2pr_primrec_suc_eqI: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_suc_eqI x y\<rbrace>)"
  unfolding primrec_suc_eqI_def trmEq_def trmSuc_def
  by (intro n2pr_one_prem_two_uvars, auto)

lemma primrec_suc_eqIE [elim]: "primrec_suc_eqI P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = (\<^bold>S a \<^bold>= \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>)"
proof -
  assume "primrec_suc_eqI P \<Gamma> c"
  then show "\<exists>a b. c = (\<^bold>S a \<^bold>= \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
    unfolding primrec_suc_eqI_def using one_prem_two_uvarsE by blast
qed

lemma primrec_suc_eqII [intro]: "(\<exists>a b. c = (\<^bold>S a \<^bold>= \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>) \<Longrightarrow> primrec_suc_eqI P \<Gamma> c"
proof -
  assume "\<exists>a b. c = (\<^bold>S a \<^bold>= \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>"
  then obtain a b c' where h: "c = (\<^bold>S a \<^bold>= \<^bold>S b) \<and> c' = (a \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmEq_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1) order_less_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmEq_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1,2) order_less_trans)
  show "primrec_suc_eqI P \<Gamma> c"
    unfolding primrec_suc_eqI_def using h a b one_prem_two_uvarsI by (metis (mono_tags, lifting))
qed

(* pr_suc_eqE:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>= b\<rbrakk>" *)
definition primrec_suc_eqE :: derives_rule where
  "primrec_suc_eqE \<equiv> one_prem_two_uvars (\<lambda>a b c c'. c = a \<^bold>= b \<and> c' = \<^bold>S a \<^bold>= \<^bold>S b)"

lemma n2pr_primrec_suc_eqE: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_suc_eqE x y\<rbrace>)"
  unfolding primrec_suc_eqE_def trmEq_def trmSuc_def
  by (intro n2pr_one_prem_two_uvars, auto)

lemma primrec_suc_eqEE [elim]: "primrec_suc_eqE P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = (a \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>)"
proof -
  assume "primrec_suc_eqE P \<Gamma> c"
  then show "\<exists>a b. c = (a \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>"
    unfolding primrec_suc_eqE_def using one_prem_two_uvarsE by blast
qed

lemma primrec_suc_eqEI [intro]: "(\<exists>a b. c = (a \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>) \<Longrightarrow> primrec_suc_eqE P \<Gamma> c"
proof -
  assume "\<exists>a b. c = (a \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>= \<^bold>S b\<rbrakk>"
  then obtain a b c' where h: "c' = (\<^bold>S a \<^bold>= \<^bold>S b) \<and> c = (a \<^bold>= b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmEq_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1) order_less_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmEq_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1,2) order_less_trans)
  show "primrec_suc_eqE P \<Gamma> c"
    unfolding primrec_suc_eqE_def using h a b one_prem_two_uvarsI by (metis (mono_tags, lifting))
qed

(* pr_suc_neI:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>" *)
definition primrec_suc_neI :: derives_rule where
  "primrec_suc_neI \<equiv> one_prem_two_uvars (\<lambda>a b c c'. c' = a \<^bold>\<noteq> b \<and> c = \<^bold>S a \<^bold>\<noteq> \<^bold>S b)"

lemma n2pr_primrec_suc_neI: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_suc_neI x y\<rbrace>)"
  unfolding primrec_suc_neI_def trmNe_def trmEq_def trmNeg_def trmSuc_def
  by (intro n2pr_one_prem_two_uvars, auto)

lemma primrec_suc_neIE [elim]: "primrec_suc_neI P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = (\<^bold>S a \<^bold>\<noteq> \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>)"
proof -
  assume "primrec_suc_neI P \<Gamma> c"
  then show "\<exists>a b. c = (\<^bold>S a \<^bold>\<noteq> \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
    unfolding primrec_suc_neI_def using one_prem_two_uvarsE by blast
qed

lemma primrec_suc_neII [intro]: "(\<exists>a b. c = (\<^bold>S a \<^bold>\<noteq> \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>) \<Longrightarrow> primrec_suc_neI P \<Gamma> c"
proof -
  assume "\<exists>a b. c = (\<^bold>S a \<^bold>\<noteq> \<^bold>S b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>"
  then obtain a b c' where h: "c = (\<^bold>S a \<^bold>\<noteq> \<^bold>S b) \<and> c' = (a \<^bold>\<noteq> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmNe_def trmEq_def trmNeg_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1) order_less_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmNe_def trmEq_def trmNeg_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1,2) order_less_trans)
  show "primrec_suc_neI P \<Gamma> c"
    unfolding primrec_suc_neI_def using h a b one_prem_two_uvarsI by (metis (mono_tags, lifting))
qed

(* pr_suc_neE:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>\<noteq> b\<rbrakk>" *)
definition primrec_suc_neE :: derives_rule where
  "primrec_suc_neE \<equiv> one_prem_two_uvars (\<lambda>a b c c'. c = a \<^bold>\<noteq> b \<and> c' = \<^bold>S a \<^bold>\<noteq> \<^bold>S b)"

lemma n2pr_primrec_suc_neE: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_suc_neE x y\<rbrace>)"
  unfolding primrec_suc_neE_def trmNe_def trmEq_def trmNeg_def trmSuc_def
  by (intro n2pr_one_prem_two_uvars, auto)

lemma primrec_suc_neEE [elim]: "primrec_suc_neE P \<Gamma> c \<Longrightarrow> (\<exists>a b. c = (a \<^bold>\<noteq> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>)"
proof -
  assume "primrec_suc_neE P \<Gamma> c"
  then show "\<exists>a b. c = (a \<^bold>\<noteq> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>"
    unfolding primrec_suc_neE_def using one_prem_two_uvarsE by blast
qed

lemma primrec_suc_neEI [intro]: "(\<exists>a b. c = (a \<^bold>\<noteq> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>) \<Longrightarrow> primrec_suc_neE P \<Gamma> c"
proof -
  assume "\<exists>a b. c = (a \<^bold>\<noteq> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>S a \<^bold>\<noteq> \<^bold>S b\<rbrakk>"
  then obtain a b c' where h: "c' = (\<^bold>S a \<^bold>\<noteq> \<^bold>S b) \<and> c = (a \<^bold>\<noteq> b) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  from h have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmNe_def trmEq_def trmNeg_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1) order_less_trans)
  from h have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>c\<rbrace>" unfolding trmNe_def trmEq_def trmNeg_def trmSuc_def using arg_lt_op nat_less_le by (meson list.set_intros(1,2) order_less_trans)
  show "primrec_suc_neE P \<Gamma> c"
    unfolding primrec_suc_neE_def using h a b one_prem_two_uvarsI by (metis (mono_tags, lifting))
qed

(* pr_pred_eq:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P (\<^bold>S a) \<^bold>= a\<rbrakk>" *)
definition primrec_pred_eq :: derives_rule where
  "primrec_pred_eq \<equiv> one_prem_one_uvar (\<lambda>a c c'. c' = a \<^bold>N \<and> c = \<^bold>P (\<^bold>S a) \<^bold>= a)"

lemma n2pr_primrec_pred_eq: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_pred_eq x y\<rbrace>)"
  unfolding primrec_pred_eq_def trmNat_def trmEq_def trmSuc_def trmPred_def
  by (intro n2pr_one_prem_one_uvar, auto)

lemma primrec_pred_eqE [elim]: "primrec_pred_eq P \<Gamma> c \<Longrightarrow> (\<exists>a. c = \<^bold>P (\<^bold>S a) \<^bold>= a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>)"
proof -
  assume "primrec_pred_eq P \<Gamma> c"
  then show "\<exists>a. c = \<^bold>P (\<^bold>S a) \<^bold>= a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>"
    by (smt (verit, best) one_prem_one_uvarE primrec_pred_eq_def)
qed

lemma primrec_pred_eqI [intro]: "(\<exists>a. c = \<^bold>P (\<^bold>S a) \<^bold>= a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>) \<Longrightarrow> primrec_pred_eq P \<Gamma> c"
proof -
  assume "\<exists>a. c = \<^bold>P (\<^bold>S a) \<^bold>= a \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>"
  then obtain a c' where h: "c = \<^bold>P (\<^bold>S a) \<^bold>= a \<and> c' = a \<^bold>N \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  then have "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>"
    unfolding trmSuc_def trmNe_def trmNeg_def trmEq_def trmPred_def by (meson arg_lt_op less_le_not_le list.set_intros(1) order_trans)
  then show "primrec_pred_eq P \<Gamma> c" using h one_prem_one_uvarI by (smt (verit, best) primrec_pred_eq_def)
qed

(* | pr_pred_TI:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk>" *)
definition primrec_pred_TI :: derives_rule where
  "primrec_pred_TI \<equiv> one_prem_one_uvar (\<lambda>a c c'. c = \<^bold>P a \<^bold>N \<and> c' = a \<^bold>N)"

lemma n2pr_primrec_pred_TI: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_pred_TI x y\<rbrace>)"
  unfolding primrec_pred_TI_def trmPred_def trmEq_def trmNat_def
  by (intro n2pr_one_prem_one_uvar, auto)

lemma primrec_pred_TIE [elim]: "primrec_pred_TI P \<Gamma> c \<Longrightarrow> \<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> c = \<^bold>P a \<^bold>N"
  by (smt (verit, ccfv_threshold) one_prem_one_uvarE primrec_pred_TI_def)

lemma primrec_pred_TII [intro]: "\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> c = \<^bold>P a \<^bold>N \<Longrightarrow> primrec_pred_TI P \<Gamma> c"
proof -
  assume "\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> c = \<^bold>P a \<^bold>N"
  then obtain a c' where h: "(c = \<^bold>P a \<^bold>N \<and> c' = a \<^bold>N) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  then have "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>"
    by (metis arg_lt_op le_trans list.set_intros(1) nless_le trmNat_def trm_eq_prim.trmEq_def
        trm_nat_pred_prim.trmPred_def)
  then show "primrec_pred_TI P \<Gamma> c"
    unfolding primrec_pred_TI_def using h one_prem_one_uvarI by blast
qed

(* | pr_pred_TE:   "P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk> \<Longrightarrow> P t\<D>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk>" *)
definition primrec_pred_TE :: derives_rule where
  "primrec_pred_TE \<equiv> one_prem_one_uvar (\<lambda>a c c'. c' = \<^bold>P a \<^bold>N \<and> c = a \<^bold>N)"

lemma n2pr_primrec_pred_TE: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_pred_TE x y\<rbrace>)"
  unfolding primrec_pred_TE_def trmPred_def trmEq_def trmNat_def
  by (intro n2pr_one_prem_one_uvar, auto)

lemma primrec_pred_TEE [elim]: "primrec_pred_TE P \<Gamma> c \<Longrightarrow> \<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk> \<and> c = a \<^bold>N"
  by (smt (verit, ccfv_threshold) one_prem_one_uvarE primrec_pred_TE_def)

lemma primrec_pred_TEI [intro]: "\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk> \<and> c = a \<^bold>N \<Longrightarrow> primrec_pred_TE P \<Gamma> c"
proof -
  assume "\<exists>a. P \<C>\<lbrakk>\<Gamma> \<turnstile> \<^bold>P a \<^bold>N\<rbrakk> \<and> c = a \<^bold>N"
  then obtain a c' where h: "(c = a \<^bold>N \<and> c' = \<^bold>P a \<^bold>N) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c'\<rbrakk>" by blast
  then have "\<lbrace>a\<rbrace> \<le> \<lbrace>c\<rbrace>"
    by (metis arg_lt_op list.set_intros(1) nless_le trmNat_def trm_eq_prim.trmEq_def)
  then show "primrec_pred_TE P \<Gamma> c"
    unfolding primrec_pred_TE_def using h one_prem_one_uvarI by blast
qed

end

(* pr_nat_ind:   "hyp_not_free i \<Gamma> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vi\<mapsto>\<^bold>0]\<downharpoonright>c\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<^bold>vi \<^bold>N \<triangleright> c \<triangleright> \<Gamma> \<turnstile> [\<^bold>vi\<mapsto>\<^bold>S(\<^bold>vi)]\<downharpoonright>c\<rbrakk>
 *                                 \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [\<^bold>vi\<mapsto>a]\<downharpoonright>c\<rbrakk>" *)
(* TODO *)


locale primrec_app = trm_type_nat_prim + wff_primrec + well_formed_predicate_sub1 + trmVar_wft + trm_dfns + trm_app2_pr
begin

(* | pr_app2I:       "dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>N\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>N\<rbrakk> \<Longrightarrow> wff c \<Longrightarrow>
 *                    P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> P \<D>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" *)
definition primrec_app2I :: derives_rule where
  "primrec_app2I \<equiv> three_prems_three_uvarsP (\<lambda>x y z c c1 c2 c3. c1 = (x \<^bold>N) \<and> c2 = (y \<^bold>N) \<and> wff z \<and>
                                              list_ex (\<lambda>i. dfn_sub2p (fst i) x y (trm_subl [x,y] (dfns ! fst i)) \<and> c3 = ([snd i\<Zpinj>trm_subl [x,y] (dfns ! fst i)]z) \<and> c = ([snd i\<Zpinj>(fst i)\<^bold>[x,y\<^bold>]]z))
                                                      (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>z\<rbrace>)]))"

lemma n2pr_primrec_app2I: "n2pr (\<lambda>x y. \<lbrace>try_rule primrec_app2I x y\<rbrace>)"
  unfolding primrec_app2I_def
proof (intro n2pr_three_prems_three_uvarsP)
  show "\<And>t1 t2 t3 t4 t5 t6 t7. n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t7 x y\<rbrace>) \<Longrightarrow>
    n2pr (\<lambda>x y. \<lbrace>t5 x y = t1 x y \<^bold>N \<and> t6 x y = t2 x y \<^bold>N \<and> wff (t3 x y) \<and>
       list_ex (\<lambda>i. dfn_sub2p (fst i) (t1 x y) (t2 x y) (trm_subl [t1 x y, t2 x y] (dfns ! fst i)) \<and>
          t7 x y = [snd i\<Zpinj>trm_subl [t1 x y, t2 x y] (dfns ! fst i)]t3 x y \<and>
          t4 x y = [snd i\<Zpinj>fst i\<^bold>[t1 x y, t2 x y\<^bold>]]t3 x y)
        (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)])\<rbrace>)"
  proof -
    fix t1 t2 t3 t4 t5 t6 t7 :: "nat \<Rightarrow> nat \<Rightarrow> trm"
    assume t1: "n2pr (\<lambda>x y. \<lbrace>t1 x y\<rbrace>)" and t2: "n2pr (\<lambda>x y. \<lbrace>t2 x y\<rbrace>)" and t3: "n2pr (\<lambda>x y. \<lbrace>t3 x y\<rbrace>)" and t4: "n2pr (\<lambda>x y. \<lbrace>t4 x y\<rbrace>)" and t5: "n2pr (\<lambda>x y. \<lbrace>t5 x y\<rbrace>)" and t6: "n2pr (\<lambda>x y. \<lbrace>t6 x y\<rbrace>)" and t7: "n2pr (\<lambda>x y. \<lbrace>t7 x y\<rbrace>)"
    let ?f = "\<lambda>a i. dfn_sub2p (fst i) (t1 (cpx a) (cpy a)) (t2 (cpx a) (cpy a)) (trm_subl [t1 (cpx a) (cpy a), t2 (cpx a) (cpy a)] (dfns ! fst i)) \<and>
          t7 (cpx a) (cpy a) = [snd i\<Zpinj>trm_subl [t1 (cpx a) (cpy a), t2 (cpx a) (cpy a)] (dfns ! fst i)]t3 (cpx a) (cpy a) \<and>
          t4 (cpx a) (cpy a) = [snd i\<Zpinj>fst i\<^bold>[t1 (cpx a) (cpy a), t2 (cpx a) (cpy a)\<^bold>]]t3 (cpx a) (cpy a)"
    let ?nf = "\<lambda>a i. dfn_sub2p (cpx i) (t1 (cpx a) (cpy a)) (t2 (cpx a) (cpy a)) (trm_subl [t1 (cpx a) (cpy a), t2 (cpx a) (cpy a)] (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx i) - 1))) \<and>
          t7 (cpx a) (cpy a) = [cpy i\<Zpinj>trm_subl [t1 (cpx a) (cpy a), t2 (cpx a) (cpy a)] (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx i) - 1))]t3 (cpx a) (cpy a) \<and>
          t4 (cpx a) (cpy a) = [cpy i\<Zpinj>cpx i\<^bold>[t1 (cpx a) (cpy a), t2 (cpx a) (cpy a)\<^bold>]]t3 (cpx a) (cpy a)"
    have feq: "?f \<langle>x, y\<rangle> = (\<lambda>i. dfn_sub2p (fst i) (t1 x y) (t2 x y) (trm_subl [t1 x y, t2 x y] (dfns ! fst i)) \<and>
          t7 x y = [snd i\<Zpinj>trm_subl [t1 x y, t2 x y] (dfns ! fst i)]t3 x y \<and>
          t4 x y = [snd i\<Zpinj>fst i\<^bold>[t1 x y, t2 x y\<^bold>]]t3 x y)"
      by simp
    have "n2pr (\<lambda>x y. \<lbrace>list_ex (?f \<langle>x, y\<rangle>) (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)])\<rbrace>)"
    proof (intro n2pr_list_ex_capture_strong[of "\<lambda>x y. \<lbrace>?nf x y\<rbrace>" _ ?f])
      show "n2pr (\<lambda>x y. \<lbrace>?nf x y\<rbrace>)"
      proof
        show "n2pr (\<lambda>x y. \<lbrace>dfn_sub2p (cpx y) (t1 (cpx x) (cpy x)) (t2 (cpx x) (cpy x)) (trm_subl [t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)]
       (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - 1)))\<rbrace>)"
        proof (intro n2pr_dfn_sub2p, auto simp add: t1 t2)
          show "n2pr (\<lambda>x y. \<lbrace>trm_subl [t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)] (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - Suc 0) :: trm)\<rbrace>)"
          proof (intro n2pr_trm_subl)
            have "n2pr (\<lambda>x y. \<lbrace>t2 (cpx x) (cpy x)\<rbrace>)"
              using t2 by auto
            then have "n2pr (\<lambda>x y. \<lbrace>[t2 (cpx x) (cpy x)]\<rbrace>)"
              using encode_list.simps by auto
            then show "n2pr (\<lambda>x y. \<lbrace>[t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)]\<rbrace>)"
              using t1 by auto
            have "n2pr (\<lambda>x y. opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y))"
              using n2pr_opt_nth_enc n2pr_cpxI by auto
            then have "n2pr (\<lambda>x y. opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - Suc 0)"
              using n2pr_subI by auto
            then show "n2pr (\<lambda>x y. \<lbrace>decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - Suc 0) :: trm\<rbrace>)"
              by auto
          qed
        qed
        show "n2pr (\<lambda>x y. \<lbrace>t7 (cpx x) (cpy x) = [cpy y\<Zpinj>trm_subl [t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)]
         (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - 1))]t3 (cpx x) (cpy x) \<and> t4 (cpx x) (cpy x) =
       [cpy y⤔cpx y\<^bold>[t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)\<^bold>]]t3 (cpx x) (cpy x)\<rbrace>)"
        proof
          show "n2pr (\<lambda>x y. \<lbrace>t7 (cpx x) (cpy x) =
       [cpy y⤔trm_subl [t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)]
         (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - 1))]t3 (cpx x) (cpy x)\<rbrace>)"
          proof
            show "n2pr (\<lambda>x y. \<lbrace>t7 (cpx x) (cpy x)\<rbrace>)"
              using t7 n2pr_cpxI n2pr_cpyI n2pr_comp_subI[of "\<lambda>x y. \<lbrace>t7 x y\<rbrace>"] by auto
            show "n2pr (\<lambda>x y. \<lbrace>[cpy y\<Zpinj>trm_subl [t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)]
         (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - 1))]t3 (cpx x) (cpy x)\<rbrace>)"
            proof (intro n2pr_sub1, auto simp add: t3)
              show "n2pr (\<lambda>x y. \<lbrace>trm_subl [t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)] (decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - Suc 0))\<rbrace>)"
              proof (intro n2pr_trm_subl)
                have "n2pr (\<lambda>x y. \<lbrace>t2 (cpx x) (cpy x)\<rbrace>)"
                  using t2 by auto
                then have "n2pr (\<lambda>x y. \<lbrace>[t2 (cpx x) (cpy x)]\<rbrace>)"
                  using encode_list.simps by auto
                then show "n2pr (\<lambda>x y. \<lbrace>[t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)]\<rbrace>)"
                  using t1 by auto
                have "n2pr (\<lambda>x y. opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y))"
                  using n2pr_opt_nth_enc n2pr_cpxI by auto
                then have "n2pr (\<lambda>x y. opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - Suc 0)"
                  using n2pr_subI by auto
                then show "n2pr (\<lambda>x y. \<lbrace>decode_undef (opt_nth_enc \<lbrace>dfns\<rbrace> (cpx y) - Suc 0) :: trm\<rbrace>)"
                  by auto
              qed
            qed
          qed
          show "n2pr (\<lambda>x y. \<lbrace>t4 (cpx x) (cpy x) = [cpy y\<Zpinj>cpx y\<^bold>[t1 (cpx x)
            (cpy x), t2 (cpx x) (cpy x)\<^bold>]]t3 (cpx x) (cpy x)\<rbrace>)"
          proof
            show "n2pr (\<lambda>x y. \<lbrace>t4 (cpx x) (cpy x)\<rbrace>)"
              using t4 n2pr_cpxI n2pr_cpyI n2pr_comp_subI[of "\<lambda>x y. \<lbrace>t4 x y\<rbrace>"] by auto
            show "n2pr (\<lambda>x y. \<lbrace>[cpy y\<Zpinj>cpx y\<^bold>[t1 (cpx x)
              (cpy x), t2 (cpx x) (cpy x)\<^bold>]]t3 (cpx x) (cpy x)\<rbrace>)"
            proof (intro n2pr_sub1, auto simp add: t3)
              show "n2pr (\<lambda>x y. \<lbrace>cpx y\<^bold>[t1 (cpx x) (cpy x), t2 (cpx x) (cpy x)\<^bold>]\<rbrace>)"
                using n2pr_trmApp2 t1 t2 n2pr_cpxI n2pr_cpyI n2pr_comp_subI[of "\<lambda>x y. \<lbrace>t1 x y\<rbrace>"] n2pr_comp_subI[of "\<lambda>x y. \<lbrace>t2 x y\<rbrace>"] by auto
            qed
          qed
        qed
      qed
      show "\<forall>a b x y. b \<in> set (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)]) \<longrightarrow>
        \<lbrace>?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace>\<rbrace> = \<lbrace>?f a b\<rbrace>"
      proof (intro allI impI)
        fix a b x y
        assume "b \<in> set (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)])"
        then have "fst b \<in> set [0..<length dfns]" by auto
        then have "fst b < length dfns" using atLeast_upt by blast
        then have "opt_nth dfns (fst b) = Some (dfns ! fst b)" using opt_nth_Some by blast
        have "opt_nth_enc \<lbrace>dfns\<rbrace> (fst b) = \<lbrace>opt_nth dfns (fst b)\<rbrace>"
          using opt_nth_enc_correct by auto
        then have "opt_nth_enc \<lbrace>dfns\<rbrace> (cpx \<lbrace>b\<rbrace>) - 1 = \<lbrace>dfns ! fst b\<rbrace>"
          by (metis \<open>opt_nth dfns (fst b) = Some (dfns ! fst b)\<close> cpair_cpx_simp encode_nat_def encode_option_unwrap encode_prod_def)
        then show "\<lbrace>?nf \<lbrace>a\<rbrace> \<lbrace>b\<rbrace>\<rbrace> = \<lbrace>?f a b\<rbrace>" by (simp add: decode_undef_encode encode_prod_def)
      qed
      show "n2pr (\<lambda>x y. \<lbrace>List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)]\<rbrace>)"
        by (intro n2pr_product; intro n2pr_upt; auto simp add: n2pr_length t3)
      show "n2pr (\<lambda>x y. \<lbrace>\<langle>x,y\<rangle>\<rbrace>)" by auto
    qed
    then have n2pr_ex: "n2pr (\<lambda>x y. \<lbrace>list_ex (\<lambda>i. dfn_sub2p (fst i) (t1 x y) (t2 x y) (trm_subl [t1 x y, t2 x y] (dfns ! fst i)) \<and>
      t7 x y = [snd i\<Zpinj>trm_subl [t1 x y, t2 x y] (dfns ! fst i)]t3 x y \<and>
      t4 x y = [snd i\<Zpinj>fst i\<^bold>[t1 x y, t2 x y\<^bold>]]t3 x y)
      (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)])\<rbrace>)"
      using feq by auto
    then have "n2pr (\<lambda>x y. \<lbrace>wff (t3 x y) \<and>
       list_ex
        (\<lambda>i. dfn_sub2p (fst i) (t1 x y) (t2 x y)
        (trm_subl [t1 x y, t2 x y] (dfns ! fst i)) \<and>
          t7 x y =
          [snd i⤔trm_subl [t1 x y, t2 x y] (dfns ! fst i)]t3 x y \<and>
          t4 x y = [snd i\<Zpinj>fst i\<^bold>[t1 x y, t2 x y\<^bold>]]t3 x y)
        (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)])\<rbrace>)"
      using n2pr_wff n2pr_and t3 by auto
    then show "n2pr (\<lambda>x y. \<lbrace>t5 x y = t1 x y \<^bold>N \<and>
       t6 x y = t2 x y \<^bold>N \<and>
       wff (t3 x y) \<and>
       list_ex
        (\<lambda>i. dfn_sub2p (fst i) (t1 x y) (t2 x y)
        (trm_subl [t1 x y, t2 x y] (dfns ! fst i)) \<and>
          t7 x y =
          [snd i\<Zpinj>trm_subl [t1 x y, t2 x y] (dfns ! fst i)]t3 x y \<and>
          t4 x y = [snd i\<Zpinj>fst i\<^bold>[t1 x y, t2 x y\<^bold>]]t3 x y)
        (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>t3 x y\<rbrace>)])\<rbrace>)"
      unfolding trmNat_def using t1 t2 t5 t6 by auto
  qed
qed

lemma primrec_app2IE [elim]: "primrec_app2I P \<Gamma> c \<Longrightarrow> (\<exists>a b i d z. c = ([i\<Zpinj>d\<^bold>[a,b\<^bold>]]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk>
                                \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>trm_subl [a,b] (dfns ! d)]z\<rbrakk> \<and> wff z \<and> dfn_sub2p d a b (trm_subl [a,b] (dfns ! d)))"
proof -
  assume "primrec_app2I P \<Gamma> c"
  then obtain x y z c1 c2 c3 where h: "c1 = (x \<^bold>N) \<and> c2 = (y \<^bold>N) \<and> wff z \<and>
                                              list_ex (\<lambda>i. dfn_sub2p (fst i) x y (trm_subl [x,y] (dfns ! fst i)) \<and> c3 = ([snd i\<Zpinj>trm_subl [x,y] (dfns ! fst i)]z) \<and> c = ([snd i\<Zpinj>(fst i)\<^bold>[x,y\<^bold>]]z))
                                                      (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>z\<rbrace>)]) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk>"
    unfolding primrec_app2I_def using three_prems_three_uvarsPE by (smt (verit, best) list_ex_cong)
  then have "Bex (set (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>z\<rbrace>)]))
    (\<lambda>i. dfn_sub2p (fst i) x y (trm_subl [x,y] (dfns ! fst i)) \<and> c3 = ([snd i\<Zpinj>trm_subl [x,y] (dfns ! fst i)]z) \<and> c = ([snd i\<Zpinj>(fst i)\<^bold>[x,y\<^bold>]]z))"
    using Bex_set by blast
  then show "\<exists>a b i d z. c = ([i\<Zpinj>d\<^bold>[a,b\<^bold>]]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk>
                                \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>trm_subl [a,b] (dfns ! d)]z\<rbrakk> \<and> wff z \<and> dfn_sub2p d a b (trm_subl [a,b] (dfns ! d))"
    using h by fastforce
qed

lemma primrec_app2II [intro]: "(\<exists>a b i d z. c = ([i\<Zpinj>d\<^bold>[a,b\<^bold>]]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk>
                                \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>trm_subl [a,b] (dfns ! d)]z\<rbrakk> \<and> wff z \<and> dfn_sub2p d a b (trm_subl [a,b] (dfns ! d))) \<Longrightarrow> primrec_app2I P \<Gamma> c"
  unfolding primrec_app2I_def
proof (intro three_prems_three_uvarsPI)
  assume "\<exists>a b i d z. c = ([i\<Zpinj>d\<^bold>[a,b\<^bold>]]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk>
                                \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>trm_subl [a,b] (dfns ! d)]z\<rbrakk> \<and> wff z \<and> dfn_sub2p d a b (trm_subl [a,b] (dfns ! d))"
  then obtain a b i d z where h: "c = ([i\<Zpinj>d\<^bold>[a,b\<^bold>]]z) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> a \<^bold>N\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> b \<^bold>N\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>trm_subl [a,b] (dfns ! d)]z\<rbrakk>
                                  \<and> wff z \<and> dfn_sub2p d a b (trm_subl [a,b] (dfns ! d))" by blast
  then have a: "\<lbrace>a \<^bold>N\<rbrace> \<le> \<lbrace>P\<rbrace>" using PC_enc by auto
  have "a \<in> set [a,a]" by auto
  then have a: "\<lbrace>a\<rbrace> \<le> \<lbrace>P\<rbrace>" using trmNat_def a arg_lt_op by (metis dual_order.trans nat_less_le)
  have b: "\<lbrace>b \<^bold>N\<rbrace> \<le> \<lbrace>P\<rbrace>" using PC_enc h by auto
  have "b \<in> set [b,b]" by auto
  then have b: "\<lbrace>b\<rbrace> \<le> \<lbrace>P\<rbrace>" using trmNat_def b arg_lt_op by (metis dual_order.trans nat_less_le)
  have d: "d < length dfns" using h dfn_sub2p_def dfn_subp_def by blast
  show "\<exists>x y z c1 c2 c3. (c1 = x \<^bold>N \<and> c2 = y \<^bold>N \<and> wff z \<and>
     list_ex (\<lambda>i. dfn_sub2p (fst i) x y (trm_subl [x,y] (dfns ! fst i)) \<and> c3 = [snd i⤔(trm_subl [x,y] (dfns ! fst i))]z \<and> c = [snd i⤔fst i\<^bold>[x, y\<^bold>]]z)
      (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>z\<rbrace>)])) \<and>
    P \<C>\<lbrakk>\<Gamma> \<turnstile> c1\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c2\<rbrakk> \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk> \<and> \<lbrace>x\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>y\<rbrace> \<le> \<lbrace>P\<rbrace> \<and> \<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
  proof (cases "free i z")
    case True
    then have ifree: "trm_free i z" by (simp add: free_trm)
    show ?thesis
    proof (cases "Suc \<lbrace>c\<rbrace> = i")
      case True
      let ?j = "Suc (Suc \<lbrace>c\<rbrace>)"
      let ?z' = "[i \<Zpinj> trmVar ?j]z"
      have jne: "?j \<noteq> i" using True n_not_Suc_n by blast
      have "\<not>free ?j c"
        by (meson Suc_enc_fresh fresh_nfreeE fresh_trm_fresh lessI nless_le)
      then have nf: "\<not>free ?j z" using nfree_sub h jne by blast
      from nf have c3: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [?j\<Zpinj>trm_subl [a,b] (dfns ! d)]?z'\<rbrakk>" using h split_sub by simp
      from nf have c: "[?j \<Zpinj> d\<^bold>[a,b\<^bold>]]?z' = c" using split_sub h by simp
      then have "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars ?j c\<rbrace>"
        using ub[of ?j ?j "d\<^bold>[a,b\<^bold>]" ?z'] h by simp
      then have z_bound: "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
        using trans_le_add2 by blast
      have "trm_free ?j ?z'" using sub_var_free ifree by auto
      then have "?j < Suc (Suc \<lbrace>?z'\<rbrace>)" using enc_fv free_trm less_Suc_eq less_Suc_eq_le by auto
      then have "(d,?j) \<in> set (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>?z'\<rbrace>)])"
        using d by force
      then have "list_ex (\<lambda>i. dfn_sub2p (fst i) a b (trm_subl [a,b] (dfns ! fst i))
        \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [snd i\<Zpinj>trm_subl [a,b] (dfns ! fst i)]?z'\<rbrakk> \<and> c = [snd i\<Zpinj>fst i\<^bold>[a, b\<^bold>]]?z')
      (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>?z'\<rbrace>)])"
        using h c3 c by (smt (verit, best) fst_conv in_set_conv_nth list_ex_length snd_conv)
      then have "\<exists>c3. list_ex (\<lambda>i. dfn_sub2p (fst i) a b (trm_subl [a,b] (dfns ! fst i))
                    \<and> c3 = [snd i\<Zpinj>trm_subl [a,b] (dfns ! fst i)]?z' \<and> c = [snd i\<Zpinj>fst i\<^bold>[a, b\<^bold>]]?z')
        (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>?z'\<rbrace>)]) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk>"
        by (smt (verit, best) Bex_set)
      then show ?thesis using h a b z_bound wff_sub1 wft_trmVar by meson
    next
      case False
      let ?j = "Suc \<lbrace>c\<rbrace>"
      let ?z' = "[i \<Zpinj> trmVar ?j]z"
      have "\<not>free ?j c" using Suc_enc_fresh fresh_nfreeE fresh_trm_fresh by blast
      then have nf: "\<not>free ?j z" using nfree_sub h False by blast
      from nf have c3: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [?j\<Zpinj>trm_subl [a,b] (dfns ! d)]?z'\<rbrakk>" using h split_sub by simp
      from nf have c: "[?j \<Zpinj> d\<^bold>[a,b\<^bold>]]?z' = c" using split_sub h by simp
      then have "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars ?j c\<rbrace>" by (metis dual_order.refl lessI ub)
      then have z_bound: "\<lbrace>?z'\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>"
        using trans_le_add1 by blast
      have "trm_free ?j ?z'" using ifree sub_var_free by auto
      then have "?j < Suc (Suc \<lbrace>?z'\<rbrace>)" using enc_fv free_trm less_Suc_eq less_Suc_eq_le by auto
      then have "(d,?j) \<in> set (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>?z'\<rbrace>)])"
        using d by force
      then have "list_ex (\<lambda>i. dfn_sub2p (fst i) a b (trm_subl [a,b] (dfns ! fst i))
        \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> [snd i\<Zpinj>trm_subl [a,b] (dfns ! fst i)]?z'\<rbrakk> \<and> c = [snd i\<Zpinj>fst i\<^bold>[a, b\<^bold>]]?z')
      (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>?z'\<rbrace>)])"
        using h c3 c by (smt (verit, best) fst_conv in_set_conv_nth list_ex_length snd_conv)
      then have "\<exists>c3. list_ex (\<lambda>i. dfn_sub2p (fst i) a b (trm_subl [a,b] (dfns ! fst i))
                    \<and> c3 = [snd i\<Zpinj>trm_subl [a,b] (dfns ! fst i)]?z' \<and> c = [snd i\<Zpinj>fst i\<^bold>[a, b\<^bold>]]?z')
        (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>?z'\<rbrace>)]) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk>"
        by (smt (verit, best) Bex_set)
      then show ?thesis using h a b z_bound wff_sub1 wft_trmVar by meson
    qed
  next
    case False
    then have cz: "c = z" using h sub1_trm_nfree_eq by auto
    have "\<not>trm_free (Suc \<lbrace>z\<rbrace>) z"
    proof (rule ccontr, simp)
      assume "trm_free (Suc \<lbrace>z\<rbrace>) z"
      then have "Suc \<lbrace>z\<rbrace> \<le> \<lbrace>z\<rbrace>" using enc_fv by simp
      then show False by simp
    qed
    then have "\<not>free (Suc \<lbrace>z\<rbrace>) z" unfolding free_def using trms_trm_membE by blast
    then have "[Suc \<lbrace>z\<rbrace> \<Zpinj> trm_subl [a,b] (dfns ! d)]z = c" using sub1_trm_nfree_eq cz by auto
    have "(d,Suc \<lbrace>z\<rbrace>) \<in> set (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>z\<rbrace>)])"
      using d by force
    then have ex: "\<exists>c3. list_ex (\<lambda>i. dfn_sub2p (fst i) a b (trm_subl [a,b] (dfns ! fst i))
      \<and> c3 = [snd i\<Zpinj>trm_subl [a,b] (dfns ! fst i)]z \<and> c = [snd i\<Zpinj>fst i\<^bold>[a, b\<^bold>]]z)
      (List.product [0..<length dfns] [0..<Suc (Suc \<lbrace>z\<rbrace>)]) \<and> P \<C>\<lbrakk>\<Gamma> \<turnstile> c3\<rbrakk>"
      by (smt (verit, del_insts) Bex_set False Suc_enc_fresh dual_order.refl fresh_nfreeE fresh_trm_fresh fst_conv local.h snd_conv sub1_trm_trm_nfree_eq)
    have "\<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace>" using t_le_rep_vars_if cz by auto
    then have "\<lbrace>z\<rbrace> \<le> \<lbrace>rep_vars (Suc \<lbrace>c\<rbrace>) c\<rbrace> + \<lbrace>rep_vars (Suc (Suc \<lbrace>c\<rbrace>)) c\<rbrace>" using trans_le_add1 by blast
    then show ?thesis using h a b list_ex_iff ex by blast
  qed
qed

end

end
