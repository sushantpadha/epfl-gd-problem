section "Primitive-recursive and general-recursive definitions in BGA"

theory BGA_RecDef
  imports BGA_Semantics Step_Universal
begin

context bga
begin

(* BGA-syntax equivalents of the generic-syntax ga_recdef definitions *)
definition tm_dfn_sub :: "dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> tm" where
  "tm_dfn_sub g h1 h2 \<equiv> tmApp2 g (tmApp2 h1 (tmVar 0) (tmVar 1))
                                  (tmApp2 h2 (tmVar 0) (tmVar 1))"

definition tm_dfn_rec :: "dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> tm" where
  "tm_dfn_rec f g h h' \<equiv> tmIfz (tmVar 1) (tmApp2 g (tmVar 0) tm0)
                                (tmApp2 h (tmApp2 h' (tmVar 0) (tmPred (tmVar 1)))
                                          (tmApp2 f (tmVar 0) (tmPred (tmVar 1))))"

definition tm_dfn_sf :: "dfn \<Rightarrow> dfn \<Rightarrow> tm" where
  "tm_dfn_sf f g \<equiv> tmIfz (tmApp2 g (tmVar 0) (tmVar 1))
                          (tmApp2 f (tmVar 0) (tmSuc (tmVar 1)))
                          (tmPred (tmApp2 g (tmVar 0) (tmVar 1)))"

fun tmrep_rif :: "dfn \<Rightarrow> rifidx \<Rightarrow> bool" where
    "tmrep_rif d (rInit0) = tm_dfn_is d 2 (tm0)"
  | "tmrep_rif d (rInitS) = tm_dfn_is d 2 (tmSuc (tmVar 0))"
  | "tmrep_rif d (rInitL) = tm_dfn_is d 2 (tmVar 0)"
  | "tmrep_rif d (rInitR) = tm_dfn_is d 2 (tmVar 1)"

inductive tmrep_pri :: "dfn \<Rightarrow> pridx \<Rightarrow> bool" where
    "tmrep_pri d (prInit i)" if "tmrep_rif d i"
  | "tmrep_pri d (prSub g h1 h2)" if "tm_dfn_is d 2 (tm_dfn_sub dg dh1 dh2)" and
                      "tmrep_pri dg g" and "tmrep_pri dh1 h1" and "tmrep_pri dh2 h2"
  | "tmrep_pri d (prRec g h h')" if "tm_dfn_is d 2 (tm_dfn_rec d dg dh dh')" and
                      "tmrep_pri dg g" and "tmrep_pri dh h" and "tmrep_pri dh' h'"

(* the first n recursive function definitions structurally represent
   all corresponding primitive-recursive functions having codes less than n *)
definition tmrep_prip :: "nat \<Rightarrow> bool" where
  "tmrep_prip n \<equiv> n \<le> length tm_dfns \<and> (\<forall>i < n. is_pridx i \<longrightarrow> tmrep_pri i (decode i))"


(* tm_dfn_sub *)
lemma tm_to_trm_tm_dfn_sub: "tm_to_trm (tm_dfn_sub g h1 h2) = comp_def_sub g h1 h2"
  by (simp add: tm_dfn_sub_def trmApp2_def comp_def_sub_def)

lemma fresh_2_tm_dfn_sub: "fresh 2 (tm_dfn_sub g h1 h2)"
  by (simp add: tm_dfn_sub_def)

(* tm_dfn_rec *)
lemma tm_to_trm_tm_dfn_rec: "tm_to_trm (tm_dfn_rec f g h h') = comp_def_rec f g h h'"
  using comp_def_rec_def tm_dfn_rec_def trmApp2_def trmIfz_def trm_nat_pred_prim.trmPred_def
    trm_nat_zero_prim.trm0_def by auto

lemma fresh_2_tm_dfn_rec: "fresh 2 (tm_dfn_rec f g h h')"
  by (simp add: tm_dfn_rec_def)

(* tm_dfn_sf *)
lemma tm_to_trm_tm_dfn_sf: "tm_to_trm (tm_dfn_sf f g) = comp_def_sf f g"
  by (simp add: comp_def_sf_def tm_dfn_sf_def trm_app2_prim.trmApp2_def trm_ifz_prim.trmIfz_def
      trm_nat_pred_prim.trmPred_def trm_nat_suc_prim.trmSuc_def)

lemma fresh_2_tm_dfn_sf: "fresh 2 (tm_dfn_sf f g)"
  by (simp add: tm_dfn_sf_def)

(* tmrep_rif *)
lemma tmrep_rip_length_dfns: "tmrep_rif d i \<Longrightarrow> d < length tm_dfns"
  by (meson tm_dfn_is_def tmrep_rif.elims(2))

lemma tmrep_rif_iff: "tmrep_rif d i \<longleftrightarrow> rif_rep d i"
proof (cases i)
  show "i = rInit0 \<Longrightarrow> tmrep_rif d i = rif_rep d i"
    by (simp add: ga_recdef.rif_rep.simps(1) tm_dfn_is_dfn_is trm0_def)
  show "i = rInitS \<Longrightarrow> tmrep_rif d i = rif_rep d i"
    by (simp add: tm_dfn_is_dfn_is trmSuc_def)
  show "i = rInitL \<Longrightarrow> tmrep_rif d i = rif_rep d i"
    by (simp add: bga.tm_dfn_is_dfn_is)
  show "i = rInitR \<Longrightarrow> tmrep_rif d i = rif_rep d i"
    by (simp add: tm_dfn_is_dfn_is)
qed

(* tmrep_pri *)
lemma tmrep_pri_iff: "tmrep_pri d i \<longleftrightarrow> pri_rep d i"
proof (intro iffI)
  show "tmrep_pri d i \<Longrightarrow> pri_rep d i"
  proof (induction rule: tmrep_pri.induct)
    fix d i
    show "tmrep_rif d i \<Longrightarrow> pri_rep d (prInit i)"
      using pri_rep.intros(1) tmrep_rif_iff by blast
  next
    fix d dg dh1 dh2 g h1 h2
    show "tm_dfn_is d 2 (tm_dfn_sub dg dh1 dh2) \<Longrightarrow> pri_rep dg g \<Longrightarrow>
       pri_rep dh1 h1 \<Longrightarrow> pri_rep dh2 h2 \<Longrightarrow> pri_rep d (prSub g h1 h2)"
      using pri_rep.intros(2) tm_dfn_is_dfn_is tm_to_trm_tm_dfn_sub by force
  next
    fix d dg dh dh' g h h'
    show "tm_dfn_is d 2 (tm_dfn_rec d dg dh dh') \<Longrightarrow> pri_rep dg g \<Longrightarrow>
       pri_rep dh h \<Longrightarrow> pri_rep dh' h' \<Longrightarrow> pri_rep d (prRec g h h')"
      by (simp add: pri_rep.intros(3) tm_dfn_is_dfn_is tm_to_trm_tm_dfn_rec)
  qed
next
  show "pri_rep d i \<Longrightarrow> tmrep_pri d i"
  proof (induction rule: pri_rep.induct)
    fix d i
    show "rif_rep d i \<Longrightarrow> tmrep_pri d (prInit i)"
      using tmrep_pri.intros(1) tmrep_rif_iff by auto
  next
    fix d dg dh1 dh2 g h1 h2
    show "dfn_is d 2 (comp_def_sub dg dh1 dh2) \<Longrightarrow> tmrep_pri dg g \<Longrightarrow>
       tmrep_pri dh1 h1 \<Longrightarrow> tmrep_pri dh2 h2 \<Longrightarrow> tmrep_pri d (prSub g h1 h2)"
      using bga.tmrep_pri.intros(2) tm_dfn_is_dfn_is tm_to_trm_tm_dfn_sub by presburger
  next
    fix d dg dh dh' g h h'
    show "dfn_is d 2 (comp_def_rec d dg dh dh') \<Longrightarrow> tmrep_pri dg g \<Longrightarrow>
       tmrep_pri dh h \<Longrightarrow> tmrep_pri dh' h' \<Longrightarrow> tmrep_pri d (prRec g h h')"
      by (simp add: bga.tmrep_pri.intros(3) tm_dfn_is_dfn_is tm_to_trm_tm_dfn_rec)
  qed
qed

(* tmrep_prip *)
lemma tmrep_pripI: "n \<le> length tm_dfns \<Longrightarrow> (\<And>fi. \<lbrace>fi\<rbrace> < n \<Longrightarrow> tmrep_pri \<lbrace>fi\<rbrace> fi) \<Longrightarrow> tmrep_prip n"
  by (metis is_pridx_dec_enc tmrep_prip_def)

lemma tmrep_prip_length: "tmrep_prip n \<Longrightarrow> n \<le> length tm_dfns"
  using tmrep_prip_def by auto
lemma tmrep_prip_rep: "tmrep_prip n \<Longrightarrow> \<lbrace>fi\<rbrace> < n \<Longrightarrow> tmrep_pri \<lbrace>fi\<rbrace> fi"
  by (metis bga.tmrep_prip_def encode_eqE2 is_pridx_dec_enc)

lemma tmrep_prip_0: "tmrep_prip 0" using bga.tmrep_pripI by blast

lemma tmrep_prip_init: "tmrep_prip n \<Longrightarrow> \<lbrace>prInit i\<rbrace> < n \<Longrightarrow> tmrep_rif \<lbrace>prInit i\<rbrace> i"
  using bga.tmrep_pri_iff bga.tmrep_prip_rep bga.tmrep_rif_iff pri_rep_initE by auto

end (* locale bga *)


section "Reasoning across different lists of definitions"

(* we must do this outside of the bga locale where the tm_dfns list is an explicit parameter *)

lemma tmrep_rif_append: "bga.tmrep_rif D d i \<Longrightarrow> bga.tmrep_rif (D @ D') d i"
proof (cases i)
  show "bga.tmrep_rif D d i \<Longrightarrow> i = rInit0 \<Longrightarrow> bga.tmrep_rif (D @ D') d i"
    by (simp add: bga.tm_dfn_is_def bga.tmrep_rif.simps(1) nth_append_left)
  show "bga.tmrep_rif D d i \<Longrightarrow> i = rInitS \<Longrightarrow> bga.tmrep_rif (D @ D') d i"
    by (simp add: bga.tm_dfn_is_def bga.tmrep_rif.simps(2) nth_append_left)
  show "bga.tmrep_rif D d i \<Longrightarrow> i = rInitL \<Longrightarrow> bga.tmrep_rif (D @ D') d i"
    by (simp add: bga.tm_dfn_is_def bga.tmrep_rif.simps(3) nth_append_left)
  show "bga.tmrep_rif D d i \<Longrightarrow> i = rInitR \<Longrightarrow> bga.tmrep_rif (D @ D') d i"
    by (simp add: bga.tm_dfn_is_def bga.tmrep_rif.simps(4) nth_append_left)
qed

lemma tmrep_pri_append: "bga.tmrep_pri D d i \<Longrightarrow> bga.tmrep_pri (D @ D') d i"
proof (rule bga.tmrep_pri.induct)
  fix da ia
  show "bga.tmrep_pri D d i \<Longrightarrow> bga.tmrep_rif D da ia \<Longrightarrow> bga.tmrep_pri (D @ D') da (prInit ia)"
    by (simp add: bga.tmrep_pri.intros(1) tmrep_rif_append)
next
  fix da dg dh1 dh2 g h1 h2
  show "bga.tm_dfn_is D da 2 (bga.tm_dfn_sub dg dh1 dh2) \<Longrightarrow>
       bga.tmrep_pri (D @ D') dg g \<Longrightarrow>
       bga.tmrep_pri (D @ D') dh1 h1 \<Longrightarrow>
       bga.tmrep_pri (D @ D') dh2 h2 \<Longrightarrow> bga.tmrep_pri (D @ D') da (prSub g h1 h2)"
    by (smt (verit, ccfv_SIG) bga.tm_dfn_is_def bga.tmrep_pri.intros(2) dual_order.strict_trans1
        le_add1 length_append nth_append_left)
next
  fix da dg dh dh' g h h'
  show "bga.tm_dfn_is D da 2 (bga.tm_dfn_rec da dg dh dh') \<Longrightarrow>
       bga.tmrep_pri (D @ D') dg g \<Longrightarrow>
       bga.tmrep_pri (D @ D') dh h \<Longrightarrow>
       bga.tmrep_pri (D @ D') dh' h' \<Longrightarrow> bga.tmrep_pri (D @ D') da (prRec g h h')"
    by (smt (verit, ccfv_threshold) bga.tm_dfn_is_def bga.tmrep_pri.simps length_append
        nth_append_left trans_less_add1)
qed

lemma tmrep_prip_append: "bga.tmrep_prip D n \<Longrightarrow> bga.tmrep_prip (D @ D') n"
  by (simp add: bga.tmrep_prip_def tmrep_pri_append)


(* a BGA instance in which all n recursive function definitions in tm_dfns structurally
   represent corresponding primitive-recursive functions having codes less than n *)
locale bga_priall = bga +
  assumes "\<lbrace>f\<rbrace> < length tm_dfns \<Longrightarrow> tmrep_pri \<lbrace>f\<rbrace> f"

lemma bga_priallI: "(\<And>f. \<lbrace>f\<rbrace> < length D \<Longrightarrow> bga.tmrep_pri D \<lbrace>f\<rbrace> f) \<Longrightarrow> bga_priall D"
  by (simp add: bga_priall.intro)
lemma bga_priallE: "bga_priall D \<Longrightarrow> \<lbrace>f\<rbrace> < length D \<Longrightarrow> bga.tmrep_pri D \<lbrace>f\<rbrace> f"
  by (simp add: bga_priall_def)

lemma bga_priall_prip: "bga_priall D \<Longrightarrow> n \<le> length D \<Longrightarrow> bga.tmrep_prip D n"
  by (simp add: bga.tmrep_pripI bga_priall_def)

lemma bga_priall_Nil: "bga_priall []"
  by (simp add: bga_priall_def)

lemma bga_priall_append1: "bga_priall D \<Longrightarrow> \<lbrace>f\<rbrace> = length D \<Longrightarrow> bga.tmrep_pri (D @ [b]) \<lbrace>f\<rbrace> f
                           \<Longrightarrow> bga_priall (D @ [b])"
  by (metis bga_priall_def encode_eq length_append_singleton less_Suc_eq tmrep_pri_append)

lemma bga_priall_ex: "\<exists>D. length D = n \<and> bga_priall D"
proof (induction n)
  show "\<exists>D. length D = 0 \<and> bga_priall D"
    by (simp add: bga_priall_Nil)
next
  fix n
  assume "\<exists>D. length D = n \<and> bga_priall D"
  then obtain D where n: "length D = n" and p: "bga_priall D" by auto
  have pallE: "\<And>f. \<lbrace>f\<rbrace> < length D \<Longrightarrow> bga.tmrep_pri D \<lbrace>f\<rbrace> f"
    by (simp add: bga_priallE p)
  have app1: "\<And>f b. \<lbrace>f\<rbrace> = n \<Longrightarrow> bga.tmrep_pri (D @ [b]) n f \<Longrightarrow> bga_priall (D @ [b])"
    using bga_priall_append1 n p by auto
  show "\<exists>D. length D = Suc n \<and> bga_priall D"
  proof (cases "is_pridx n")
    show "\<not> is_pridx n \<Longrightarrow> \<exists>D. length D = Suc n \<and> bga_priall D"
      by (metis bga_priall_def decode_encode is_pridx_dec_enc length_append_singleton less_Suc_eq n p
          tmrep_pri_append)
  next
    assume "is_pridx n"
    then obtain f where f: "\<lbrace>f :: pridx\<rbrace> = n" using is_pridx_dec_enc by blast
    show "\<exists>D. length D = Suc n \<and> bga_priall D"
    proof (cases f)
      (* the initial functions *)
      fix i
      assume i: "f = prInit i"
      have "\<exists>b. bga.tmrep_rif (D @ [b]) n i"
      proof (cases i)
        assume i: "i = rInit0"
        have "bga.tm_dfn_is (D @ [bga_syntax.tm0]) n 2 bga_syntax.tm0"
        proof (intro bga.tm_dfn_isI)
          show "n < length (D @ [bga_syntax.tm0])" by (simp add: n)
          show "(D @ [bga_syntax.tm0]) ! n = bga_syntax.tm0" using n by fastforce
          show "fresh 2 bga_syntax.tm0" using bga.free_tm0 freshI by auto
        qed
        then have "bga.tmrep_rif (D @ [bga_syntax.tm0]) n i"
          by (simp add: bga.tmrep_rif.simps(1) i)
        then show "\<exists>b. bga.tmrep_rif (D @ [b]) n i" by blast
      next
        assume i: "i = rInitS"
        define b where "b \<equiv> bga_syntax.tmSuc (bga_syntax.tmVar 0)"
        have "bga.tm_dfn_is (D @ [b]) n 2 b"
        proof (intro bga.tm_dfn_isI)
          show "n < length (D @ [b])" by (simp add: n)
          show "(D @ [b]) ! n = b" using n by fastforce
          show "fresh 2 b"
            by (metis b_def bga.fresh_tmSuc bga.fresh_tm_iff bga.tm_to_trm.simps(1) fresh_trm_var
                zero_less_numeral)
        qed
        then have "bga.tmrep_rif (D @ [b]) n i"
          using b_def bga.tmrep_rif.simps(2) i by auto
        then show "\<exists>b. bga.tmrep_rif (D @ [b]) n i" by blast
      next
        assume i: "i = rInitL"
        define b where "b \<equiv> bga_syntax.tmVar 0"
        have "bga.tm_dfn_is (D @ [b]) n 2 b"
        proof (intro bga.tm_dfn_isI)
          show "n < length (D @ [b])" by (simp add: n)
          show "(D @ [b]) ! n = b" using n by fastforce
          show "fresh 2 b" by (simp add: b_def bga.fresh_tmVar)
        qed
        then have "bga.tmrep_rif (D @ [b]) n i"
          using b_def bga.tmrep_rif.simps(3) i by auto
        then show "\<exists>b. bga.tmrep_rif (D @ [b]) n i" by blast
      next
        assume i: "i = rInitR"
        define b where "b \<equiv> bga_syntax.tmVar 1"
        have "bga.tm_dfn_is (D @ [b]) n 2 b"
        proof (intro bga.tm_dfn_isI)
          show "n < length (D @ [b])" by (simp add: n)
          show "(D @ [b]) ! n = b" using n by fastforce
          show "fresh 2 b" by (simp add: b_def bga.fresh_tmVar)
        qed
        then have "bga.tmrep_rif (D @ [b]) n i"
          using b_def bga.tmrep_rif.simps(4) i by auto
        then show "\<exists>b. bga.tmrep_rif (D @ [b]) n i" by blast
      qed
      then show "\<exists>D. length D = Suc n \<and> bga_priall D"
        by (metis app1 bga.tmrep_pri.intros(1) f i length_append_singleton n)
    next
      (* function composition by substitution *)
      fix g h1 h2
      assume fp: "f = prSub g h1 h2"
      have rg: "bga.tmrep_pri D \<lbrace>g\<rbrace> g" using encode_prSub_argle_g f fp n pallE by force
      have rh1: "bga.tmrep_pri D \<lbrace>h1\<rbrace> h1" using encode_prSub_argle_h1 f fp n pallE by force
      have rh2: "bga.tmrep_pri D \<lbrace>h2\<rbrace> h2" using encode_prSub_argle_h2 f fp n pallE by force
      define b where "b \<equiv> bga.tm_dfn_sub \<lbrace>g\<rbrace> \<lbrace>h1\<rbrace> \<lbrace>h2\<rbrace>"
      have "bga.tm_dfn_is (D @ [b]) n 2 b"
      proof (intro bga.tm_dfn_isI)
        show "n < length (D @ [b])" by (simp add: n)
        show "(D @ [b]) ! n = b" using n by force
        show "fresh 2 b" by (simp add: b_def bga.fresh_2_tm_dfn_sub)
      qed
      then have "bga.tmrep_pri (D @ [b]) n f"
        using b_def bga.tmrep_pri.intros(2) fp rg rh1 rh2 tmrep_pri_append by blast
      then show "\<exists>D. length D = Suc n \<and> bga_priall D"
        by (metis bga_priall_append1 f length_append_singleton n p)
    next
      (* function composition by primitive recursion *)
      fix g h h'
      assume fp: "f = prRec g h h'"
      have rg: "bga.tmrep_pri D \<lbrace>g\<rbrace> g" using encode_prRec_argle_g f fp n pallE by force
      have rh: "bga.tmrep_pri D \<lbrace>h\<rbrace> h" using encode_prRec_argle_h f fp n pallE by force
      have rh': "bga.tmrep_pri D \<lbrace>h'\<rbrace> h'" using encode_prRec_argle_h' f fp n pallE by force
      define b where "b \<equiv> bga.tm_dfn_rec \<lbrace>f\<rbrace> \<lbrace>g\<rbrace> \<lbrace>h\<rbrace> \<lbrace>h'\<rbrace>"
      have "bga.tm_dfn_is (D @ [b]) n 2 b"
      proof (intro bga.tm_dfn_isI)
        show "n < length (D @ [b])" by (simp add: n)
        show "(D @ [b]) ! n = b" using n by force
        show "fresh 2 b" by (simp add: b_def bga.fresh_2_tm_dfn_rec)
      qed
      then have "bga.tmrep_pri (D @ [b]) n f"
        using b_def bga.tmrep_pri.intros(3) f fp rg rh rh' tmrep_pri_append by blast
      then show "\<exists>D. length D = Suc n \<and> bga_priall D"
        by (metis bga_priall_append1 f length_append_singleton n p)
    qed
  qed
qed


section "Construct a universal instance of BGA"

locale bga_universal = bga_syntax
begin

definition dfnCpair :: dfn where "dfnCpair \<equiv> \<lbrace>priof cpair\<rbrace>"
definition dfnMax :: dfn where "dfnMax = max dfnCpair \<lbrace>sfiApp\<rbrace>"
definition dfnApp :: dfn where "dfnApp \<equiv> Suc dfnMax"

definition tm_dfnsApp :: "tm list" where
  "tm_dfnsApp \<equiv> (SOME D. length D = Suc dfnMax \<and> bga_priall D)"

definition tm_dfns :: "tm list" where
  "tm_dfns \<equiv> tm_dfnsApp @ [bga.tm_dfn_sf dfnApp \<lbrace>sfiApp\<rbrace>]"

(* now import all of the BGA reasoning using this particular definitions list *)
sublocale bga tm_dfns .

definition tcCpair :: tc2 where "tcCpair x y \<equiv> dfnCpair\<^bold>[x, y\<^bold>]"
definition tcApp1 :: tc1 where "tcApp1 fa \<equiv> dfnApp\<^bold>[fa, \<^bold>0\<^bold>]"
definition tcApp2 :: tc2 where "tcApp2 f a \<equiv> tcApp1 (tcCpair f a)"
definition tcRecf :: "pridx \<Rightarrow> tc1" where "tcRecf fi \<equiv> tcApp2 (\<^bold>n\<lbrace>fi\<rbrace>)"
definition tcGrf :: "pridx \<Rightarrow> tc2" where "tcGrf fi x y \<equiv> tcRecf fi (tcCpair x y)"

(* from any step function index create a term constructor
   for the general-recursive function that the step function represents *)
definition tcAppsf :: "pridx \<Rightarrow> tc1" where "tcAppsf f a \<equiv> tcApp1 (tcCpair (\<^bold>n\<lbrace>f\<rbrace>) a)"


(* tm_dfnsApp *)
lemma length_dfnsApp: "length tm_dfnsApp = Suc dfnMax"
proof -
  have "\<exists>D. length D = Suc dfnMax \<and> bga_priall D"
    by (simp add: bga_priall_ex)
  then show ?thesis
    by (metis (mono_tags, lifting) Nitpick.Eps_psimp tm_dfnsApp_def)
qed

lemma bga_priall_dfnsApp: "bga_priall tm_dfnsApp"
proof -
  have "\<exists>D. length D = Suc dfnMax \<and> bga_priall D"
    by (simp add: bga_priall_ex)
  then show ?thesis
    by (metis (mono_tags, lifting) Nitpick.Eps_psimp tm_dfnsApp_def)
qed

lemma pri_rep_dfnCpair: "pri_rep dfnCpair (priof cpair)"
  by (metis bga_priall_dfnsApp bga_priall_prip dfnCpair_def dfnMax_def length_dfnsApp lessI
      less_Suc_eq_le max_def tm_dfns_def tmrep_pri_iff tmrep_prip_append tmrep_prip_rep)

(* the Cantor pairing function is represented in this instance of BGA *)
sublocale rep_cpair entails trm0 trmSuc trmEq tcCpair
proof (unfold_locales)
  have "pr2_rep (pr2fi (priof cpair)) (trmApp2 dfnCpair)"
    by (simp add: pri_rep_dfnCpair pri_rep_pr2fi)
  then have "pr2_rep cpair (trmApp2 dfnCpair)"
    by (simp add: n2pr_cpair pr2fi_priof)
  then show "pr2_rep cpair tcCpair"
    using tcCpair_def by presburger
qed


(* tm_dfns *)
lemma tmrep_prip_dfns: "bga.tmrep_prip tm_dfns (length tm_dfnsApp)"
  by (simp add: bga_priall_dfnsApp bga_priall_prip tm_dfns_def tmrep_prip_append)

(* the definitions represent the sfApp step function for universal function evaluation *)
lemma repApp: "rep_sfde sfApp tcApp1"
proof -
  have "tm_dfns ! dfnApp = tm_dfn_sf dfnApp \<lbrace>sfiApp\<rbrace>"
    by (metis dfnApp_def length_dfnsApp nth_append_length tm_dfns_def)
  then have "tm_dfn_is dfnApp 2 (tm_dfn_sf dfnApp \<lbrace>sfiApp\<rbrace>)"
    by (simp add: bga.tm_dfn_is_def bga_universal.tm_dfns_def dfnApp_def fresh_2_tm_dfn_sf
        length_dfnsApp)
  then have dfn: "dfn_is dfnApp 2 (comp_def_sf dfnApp \<lbrace>sfiApp\<rbrace>)"
    by (simp add: tm_dfn_is_dfn_is tm_to_trm_tm_dfn_sf)
  have "pri_rep \<lbrace>sfiApp\<rbrace> sfiApp"
    by (metis bga.tmrep_pri_iff bga.tmrep_prip_rep dfnMax_def le_imp_less_Suc length_dfnsApp
        max.cobounded2 tmrep_prip_dfns)
  then have rg: "dfn_rep_sf dfnApp \<lbrace>sfiApp\<rbrace> sfiApp"
    by (simp add: dfn ga_recdef.dfn_rep_sf_def)
  then have "rep_sfde (pr2fi sfiApp) (\<lambda>x. dfnApp\<^bold>[x, \<^bold>0\<^bold>])"
    using dfn_rep_sfde by auto
  then have "rep_sfde sfApp (\<lambda>x. dfnApp\<^bold>[x, \<^bold>0\<^bold>])"
    by (simp add: pr2fi_sfiApp_eq sfApp_def)
  then show "rep_sfde sfApp tcApp1"
    using tcApp1_def by presburger
qed

(* relate tcApp1 and tcApp2 *)
lemma tcApp1_iff_tcApp2: "\<emptyset> \<turnstile> tcApp1 (\<^bold>n\<langle>f,a\<rangle>) \<^bold>= \<^bold>nr \<longleftrightarrow> \<emptyset> \<turnstile> tcApp2 (\<^bold>nf) (\<^bold>na) \<^bold>= \<^bold>nr"
proof (intro iffI)
  assume eqr: "\<emptyset> \<turnstile> tcApp1 (\<^bold>n\<langle>f,a\<rangle>) \<^bold>= \<^bold>nr"
  from ax_tcCpair_eq and eqr have "\<emptyset> \<turnstile> tcApp1 (tcCpair (\<^bold>nf) (\<^bold>na)) \<^bold>= \<^bold>nr"
  proof (rule ir_eq_subsymE)
    show "wfp1 (\<lambda>a. tcApp1 a \<^bold>= \<^bold>nr)" by (unfold wfp1_def tcApp1_def, simp)
    show "sub1_dist1 (\<lambda>a. tcApp1 a \<^bold>= \<^bold>nr)"
      by (metis (no_types, lifting) istc1_sub1_dist1 rec_fun_rep.rep_sfdeE repApp sub1_dist1_def
          trmEq_sub1_dist trm_num_sub1)
  qed
  then show "\<emptyset> \<turnstile> tcApp2 (\<^bold>nf) (\<^bold>na) \<^bold>= \<^bold>nr"
    using tcApp2_def by presburger
next
  assume "\<emptyset> \<turnstile> tcApp2 (\<^bold>nf) (\<^bold>na) \<^bold>= \<^bold>nr"
  then have "\<emptyset> \<turnstile> tcApp1 (tcCpair (\<^bold>nf) (\<^bold>na)) \<^bold>= \<^bold>nr" using tcApp2_def by auto
  then have eqr: "\<emptyset> \<turnstile> [0\<Zpinj>tcCpair (\<^bold>nf) (\<^bold>na)] (tcApp1 (\<^bold>v\<^sub>0) \<^bold>= \<^bold>nr)" by (unfold tcApp1_def, simp)
  from ax_tcCpair_eq and eqr have "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>n\<langle>f,a\<rangle>] (tcApp1 (\<^bold>v\<^sub>0) \<^bold>= \<^bold>nr)"
    by (rule ir_eq_subs, simp add: tcApp1_def)
  then show "\<emptyset> \<turnstile> tcApp1 (\<^bold>n\<langle>f,a\<rangle>) \<^bold>= \<^bold>nr" by (unfold tcApp1_def, simp)
qed

lemma tcApp1_iff_sfde: "\<emptyset> \<turnstile> tcApp1 (\<^bold>n\<langle>\<lbrace>f\<rbrace>,a\<rangle>) \<^bold>= \<^bold>nr \<longleftrightarrow> sfde (pr2fi f) a r"
  by (meson repApp rep_sfdeE sfApp_iff_sfde)

lemma tcApp2_iff_sfde: "\<emptyset> \<turnstile> tcApp2 (\<^bold>n\<lbrace>f\<rbrace>) (\<^bold>na) \<^bold>= \<^bold>nr \<longleftrightarrow> sfde (pr2fi f) a r"
  using tcApp1_iff_sfde tcApp1_iff_tcApp2 by force

lemma istc_tcRecf: "istc1 (tcRecf i)"
proof (intro istc1I)
  show "inj (tcRecf i)"
    by (metis injI inj_eq istc1_inj istc2_injE(2) istc2_tcCpair rec_fun_rep.rep_sfde_def repApp
        tcApp2_def tcRecf_def)
next
  show "subm_dist1 (tcRecf i)"
    using tcRecf_def istc1_subm_distE repApp rep_sfde_def subm_dist1_def tcApp2_def by fastforce
qed

lemma istm_tcRecf [simp]: "istm (tcRecf i a) \<longleftrightarrow> istm a"
  by (unfold tcRecf_def tcApp2_def tcApp1_def tcCpair_def, simp)

(* every single-argument general-recursive function is represented by a term constructor *)
lemma recf_rep_tcRef: assumes rf: "spnf (pr2fi i) f" shows "recf_rep f (tcRecf i)"
proof -
  have recf: "recf f" using recf_def rf by auto
  have "\<And>a. sfde (pr2fi i) a (f a)" by (simp add: rf spnf_sfde)
  then have app2: "\<And>a. \<emptyset> \<turnstile> tcRecf i (\<^bold>na) \<^bold>= \<^bold>n(f a)" by (simp add: tcRecf_def tcApp2_iff_sfde)
  from recf and istc_tcRecf and app2 have "recf_rep f (tcRecf i)" by (rule recf_repI)
  then show ?thesis by auto
qed

lemma recf_rep_ex: assumes rf: "recf f" shows "\<exists>c. recf_rep f c"
  by (meson recf_rep_tcRef recfcodeE recfcode_ex rf)

(* the Cantor pair extraction functions are represented *)
definition tc1Cpx :: tc1 where "tc1Cpx \<equiv> SOME c. recf_rep cpx c"
definition tc1Cpy :: tc1 where "tc1Cpy \<equiv> SOME c. recf_rep cpy c"
definition tc2Cpx :: tc2 where "tc2Cpx x y \<equiv> tc1Cpx x"
definition tc2Cpy :: tc2 where "tc2Cpy x y \<equiv> tc1Cpy x"

lemma recf_rep_tc1Cpx: "recf_rep cpx tc1Cpx" by (simp add: recf_cpx recf_rep_ex someI_ex tc1Cpx_def)
lemma recf_rep_tc1Cpy: "recf_rep cpy tc1Cpy" by (simp add: recf_cpy recf_rep_ex someI_ex tc1Cpy_def)

sublocale rep_cpx_cpy entails trm0 trmSuc trmEq tc2Cpx tc2Cpy
proof (unfold_locales)
  show "pr2_rep (\<lambda>a b. cpx a) tc2Cpx"
  proof (unfold pr2_rep_def n2f_rep_def, intro conjI)
    show "n2pr (\<lambda>a b. cpx a)" by (simp add: n2pr_cpxI)
    show "istc2 tc2Cpx"
      oops (* XXX need to weaken istc2 condition to allow constant subterms... *)

(* two-argument total general-recursive functions are represented *)
lemma spnf_grf_rep:
  assumes i1: "spnf (pr2fi i1) f1"
  shows "grf_rep (\<lambda>x y. f1 \<langle>x,y\<rangle>) (tcGrf i1)"
proof -
  define f2 where "f2 \<equiv> \<lambda>x y. f1 \<langle>x,y\<rangle>"
  define c1 where "c1 \<equiv> tcRecf i1"
  have rc1: "recf_rep f1 c1" by (simp add: c1_def i1 recf_rep_tcRef)
  then have istc1: "istc1 c1" using recf_rep_def by auto
  define c2 where "c2 \<equiv> \<lambda>x y. c1 (tcCpair x y)"
  have istc2: "istc2 c2"
  proof (intro istc2I)
    fix x y x' y'
    show "c2 x y = c2 x' y' \<Longrightarrow> x = x' \<and> y = y'"
      by (metis c2_def istc1 istc1_injE istc2_injE(1,2) istc2_tcCpair)
  next
    fix M x y
    show "M \<downharpoonright> c2 x y = c2 (M \<downharpoonright> x) (M \<downharpoonright> y)"
      by (simp add: c2_def istc1 istc1_subm_distE)
  qed
  have "recf f1" using i1 recf_def by auto
  then have n2gr: "n2gr f2" by (simp add: f2_def n2gr_eq_recf)
  have "\<forall>x y. \<emptyset> \<turnstile> c2 (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f1 \<langle>x,y\<rangle>)"
  proof (intro allI)
    fix x y
    have "\<emptyset> \<turnstile> c1 (\<^bold>n\<langle>x,y\<rangle>) \<^bold>= \<^bold>n(f1 \<langle>x,y\<rangle>)"
      using rc1 recf_rep_def by blast
    then have eq: "\<emptyset> \<turnstile> [0\<Zpinj>\<^bold>n\<langle>x,y\<rangle>] (c1 \<^bold>v\<^sub>0 \<^bold>= \<^bold>n(f1 \<langle>x,y\<rangle>))"
      by (simp add: istc1 istc1_sub1_dist1 sub1_dist1E)
    from ax_tcCpair_eq and eq have "\<emptyset> \<turnstile> [0\<Zpinj>tcCpair (\<^bold>nx) (\<^bold>ny)] (c1 \<^bold>v\<^sub>0 \<^bold>= \<^bold>n(f1 \<langle>x,y\<rangle>))"
      by (rule ir_eq_subsym, simp add: c1_def)
    then have "\<emptyset> \<turnstile> c1 (tcCpair (\<^bold>nx) (\<^bold>ny)) \<^bold>= \<^bold>n(f1 \<langle>x,y\<rangle>)"
      by (simp add: istc1 istc1_sub1_dist1 sub1_dist1E)
    then show "\<emptyset> \<turnstile> c2 (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f1 \<langle>x,y\<rangle>)"
      by (simp add: c2_def)
  qed
  then have "\<forall>x y. \<emptyset> \<turnstile> c2 (\<^bold>nx) (\<^bold>ny) \<^bold>= \<^bold>n(f2 x y)"
    by (simp add: f2_def)
  then have "grf_rep f2 (tcGrf i1)"
    by (metis c1_def c2_def ext istc2 n2f_rep_def n2gr rec_fun_rep.grf_rep_def tcGrf_def)
  then show ?thesis
    by (simp add: f2_def)
qed

lemma n2gr_grf_rep: assumes gr: "n2gr f" shows "\<exists>c. grf_rep f c"
proof -
  define f1 where "f1 \<equiv> \<lambda>xy. f (cpx xy) (cpy xy)"
  have f: "f = (\<lambda>x y. f1 \<langle>x,y\<rangle>)" by (simp add: f1_def)
  have "recf f1" using f1_def gr n2gr_eq_recf n2gr_swap recf_cpx recf_cpy by blast
  then obtain i1 where i1: "spnf (pr2fi i1) f1" by (meson recfcodeE recfcode_ex)
  then have "grf_rep (\<lambda>x y. f1 \<langle>x,y\<rangle>) (tcGrf i1)" by (simp add: spnf_grf_rep)
  then show ?thesis using f by blast
qed

(* the basic arithmetic operations are represented *)
definition tcAdd :: tc2 where "tcAdd \<equiv> SOME c. grf_rep (+) c"
definition tcSub :: tc2 where "tcSub \<equiv> SOME c. grf_rep (-) c"

lemma grf_rep_tcAdd: "grf_rep (+) tcAdd" by (simp add: n2gr_grf_rep someI_ex tcAdd_def)
lemma grf_rep_tcSub: "grf_rep (-) tcSub" by (simp add: n2gr_grf_rep someI_ex tcSub_def)

(* clamping predecessor, where P(0) = 0, unlike BGA's primitive predecessor *)
definition tcPred :: tc1 where "tcPred \<equiv> SOME c. recf_rep (\<lambda>x. x-1) c"

lemma recf_rep_tcPred: "recf_rep (\<lambda>x. x-1) tcPred"
  by (simp add: n2pr_pred_x recf_primrec1 recf_rep_ex someI_ex tcPred_def)

(* the natural-number comparison operators are represented as functions yielding coded booleans *)
definition tcEq :: tc2 where "tcEq \<equiv> SOME c. grf_rep (\<lambda>a b. \<lbrace>a = b\<rbrace>) c"
definition tcNe :: tc2 where "tcNe \<equiv> SOME c. grf_rep (\<lambda>a b. \<lbrace>a \<noteq> b\<rbrace>) c"
definition tcLe :: tc2 where "tcLe \<equiv> SOME c. grf_rep (\<lambda>a b. \<lbrace>a \<le> b\<rbrace>) c"
definition tcLt :: tc2 where "tcLt \<equiv> SOME c. grf_rep (\<lambda>a b. \<lbrace>a < b\<rbrace>) c"

lemma grf_rep_tcEq: "grf_rep (\<lambda>a b. \<lbrace>a = b\<rbrace>) tcEq" by (simp add: n2gr_grf_rep someI_ex tcEq_def)
lemma grf_rep_tcNe: "grf_rep (\<lambda>a b. \<lbrace>a \<noteq> b\<rbrace>) tcNe" by (simp add: n2gr_grf_rep someI_ex tcNe_def)
lemma grf_rep_tcLe: "grf_rep (\<lambda>a b. \<lbrace>a \<le> b\<rbrace>) tcLe" by (simp add: n2gr_grf_rep someI_ex tcLe_def)
lemma grf_rep_tcLt: "grf_rep (\<lambda>a b. \<lbrace>a < b\<rbrace>) tcLt" by (simp add: n2gr_grf_rep someI_ex tcLt_def)

end



context bga
begin

(*

subsection "GA representation of primitive recursive functions"

(* XXX this was working, but then I decided to constrain ga_recdef further
   to support only 2-argument function application via trm_app2,
   which diverges from what this theory file proves.
   That simplification could be propagated here but we'll decide later
   whether and when to do that.
sublocale ga_recdef dfns trm0 trmSuc trmPred trmIf trmEq trmApp .
*)

(* GA definition patterns for 2-argument recursive function composition *)
definition comp_def_sub :: "dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_sub g h1 h2 \<equiv> trmApp g [trmApp h1 [\<^bold>v0, \<^bold>v1], trmApp h2 [\<^bold>v0, \<^bold>v1]]"

definition comp_def_rec :: "dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_rec f g h h' \<equiv> \<^bold>v1 \<^bold>= \<^bold>0 \<^bold>? trmApp g [\<^bold>v0, \<^bold>0]
                                   \<^bold>: trmApp h [trmApp h' [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp f [\<^bold>v0, \<^bold>P (\<^bold>v1)]]"

definition comp_def_mu :: "dfn \<Rightarrow> dfn \<Rightarrow> trm" where
  "comp_def_mu f g \<equiv> trmApp g [\<^bold>v0, \<^bold>v1] \<^bold>= \<^bold>0 \<^bold>? trmApp f [\<^bold>v0, \<^bold>S (\<^bold>v1)] \<^bold>: \<^bold>S (\<^bold>v1)"


(* a function returning the GA definition of a primitive recursive function *)
fun def_trmPR2 :: "pridx \<Rightarrow> trm" where
    "def_trmPR2 (prInit rInit0) = \<^bold>0"
  | "def_trmPR2 (prInit rInitS) = \<^bold>S (\<^bold>v0)"
  | "def_trmPR2 (prInit rInitL) = \<^bold>v0"
  | "def_trmPR2 (prInit rInitR) = \<^bold>v1"
  | "def_trmPR2 (prSub g h1 h2) = comp_def_sub \<lbrace>g\<rbrace> \<lbrace>h1\<rbrace> \<lbrace>h2\<rbrace>"
  | "def_trmPR2 (prRec g h h') = comp_def_rec \<lbrace>prRec g h h'\<rbrace> \<lbrace>g\<rbrace> \<lbrace>h\<rbrace> \<lbrace>h'\<rbrace>"

definition pr2_contains_definition :: "pridx \<Rightarrow> bool" where
  "pr2_contains_definition f \<equiv> \<lbrace>f\<rbrace> < length dfns \<and> dfns ! \<lbrace>f\<rbrace> = def_trmPR2 f"

(*
  `pr2_ga_defined` and `pr2_ga_expressible` are used for stating the main lemma `pr2_to_ga`

   We will likely need to adjust the definition of `pr2_ga_defined` to potentially use `dex`,
   but the proof logic should (hopefully) stay the same.
*)

inductive pr2_ga_defined :: "pridx \<Rightarrow> bool" where
    "pr2_ga_defined (prInit i)"
      if "pr2_contains_definition (prInit i)"
  | "pr2_ga_defined (prSub g h1 h2)"
    if "pr2_contains_definition (prSub g h1 h2)"
      and "pr2_ga_defined g" and "pr2_ga_defined h1" and "pr2_ga_defined h2"
  | "pr2_ga_defined (prRec g h h')"
    if "pr2_contains_definition (prRec g h h')"
      and "pr2_ga_defined g" and "pr2_ga_defined h" and "pr2_ga_defined h'"

(* a function that returns [\<^bold>v0 \<mapsto> x, \<^bold>v1 \<mapsto> y] assignment *)
definition asn_val :: "nat \<Rightarrow> nat \<Rightarrow> var \<Rightarrow> any" where
  "asn_val x y \<equiv> (\<lambda>v. if v = 0 then Suc x else if v = 1 then Suc y else 0)"

definition pr2_ga_expressible :: "pridx \<Rightarrow> bool" where
  "pr2_ga_expressible f \<equiv> (\<forall>x y. \<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>f\<rbrace>) (pr2fi f x y))"

lemma pr2_defined_app_valid: "pr2_ga_defined f \<Longrightarrow> app_valid \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]"
proof -
  assume f_defined: "pr2_ga_defined f"
  then have "dfns ! \<lbrace>f\<rbrace> = def_trmPR2 f"
    using pr2_contains_definition_def pr2_ga_defined.cases by fastforce
  moreover have "dfn_arity 2 (def_trmPR2 f)"
  proof (cases f)
    case f_init: (prInit i)
    then show ?thesis
      by (cases i) (auto simp: dfn_arity_def trm_defs(1) trm_fresh_def trmSuc_def)
  next
    case f_sub: (prSub g h1 h2)
    then show ?thesis by (simp add: dfn_arity_def trmApp_def trm_fresh_def comp_def_sub_def)
  next
    case (prRec g h h')
    then show ?thesis
      by (simp add: dfn_arity_def trmIf_def trmApp_def trm0_def trmEq_def trmPred_def trm_fresh_def
                    comp_def_rec_def)
  qed
  moreover have "\<lbrace>f\<rbrace> < length dfns"
    using f_defined pr2_contains_definition_def pr2_ga_defined.cases by blast
  ultimately show ?thesis
    using f_defined app_valid_def
    by (metis One_nat_def Suc_1 length_Cons list.size(3))
qed

lemma fv_trmPR2: "trm_free_vars (def_trmPR2 i) \<subseteq> {0,1}"
proof (cases i)
  case (prInit x)
  then show ?thesis
  proof (cases x)
    case rInit0
    show ?thesis
    proof
      fix a
      assume "a \<in> trm_free_vars (def_trmPR2 i)"
      then have False by (simp add: prInit fv_opr rInit0 trm0_def)
      then show "a \<in> {0,1}" by simp
    qed
  next
    case rInitS
    then have t: "def_trmPR2 i = \<^bold>S (\<^bold>v0)" using prInit by simp
    have "trm_free_vars (\<^bold>v0) = {0}" by (simp add: trm_free_vars_def)
    then have "trm_free_vars (def_trmPR2 i) = {0}" using fv_opr0 t by (simp add: trmSuc_def)
    then show ?thesis by blast
  next
    case rInitL
    then have t: "def_trmPR2 i = \<^bold>v0" using prInit by simp
    then have "trm_free_vars (def_trmPR2 i) = {0}" by (simp add: trm_free_vars_def)
    then show ?thesis by blast
  next
    case rInitR
    then have t: "def_trmPR2 i = \<^bold>v1" using prInit by simp
    then have "trm_free_vars (def_trmPR2 i) = {1}" by (simp add: trm_free_vars_def)
    then show ?thesis by blast
  qed
next
  case (prSub g h1 h2)
  have t: "def_trmPR2 (prSub g h1 h2) = trmApp \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]"
    by (simp add: comp_def_sub_def)
  have h1: "trm_free_vars (trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1]) = {0,1}" unfolding trmApp_def using fv_opr0 trm_free_vars_def by auto
  have h2: "trm_free_vars (trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]) = {0,1}" unfolding trmApp_def using fv_opr0 trm_free_vars_def by auto
  show ?thesis using trmApp_def fv_opr0 t h1 h2 prSub by auto
next
  case (prRec g h h')
  have t: "def_trmPR2 (prRec g h h') =
    trmIf (\<^bold>v1 \<^bold>= \<^bold>0)
    (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0])
    (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>prRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]])"
    by (simp add: comp_def_rec_def)
  have g: "trm_free_vars (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0]) = {0}" unfolding trm_defs using fv_opr0 trm_free_vars_def by auto
  have h: "trm_free_vars (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>prRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]]) = {0,1}" unfolding trm_defs using fv_opr0 trm_free_vars_def by auto
  have c: "trm_free_vars (\<^bold>v1 \<^bold>= \<^bold>0) = {1}" unfolding trm_defs using fv_opr0 trm_free_vars_def by auto
  show ?thesis using trm_defs t fv_opr0 g h c prRec by auto
qed

(* lemma "pr2_ga_defined f \<Longrightarrow> wf x bgaNat \<Longrightarrow> wf y bgaNat \<Longrightarrow> wf ([\<^bold>v0 \<mapsto> x, \<^bold>v1 \<mapsto> y]\<downharpoonright>def_trmPR2 f) bgaNat"
 * proof (induction f)
 *   case (prInit i)
 *   then show ?case
 *   proof (cases i)
 *     case rInit0
 *     then have "def_trmPR2 (prInit i) = \<^bold>0" by auto
 *     then show ?thesis by (metis trm0_def subm_opr0 wf_0I)
 *   next
 *     case rInitS
 *     then have "def_trmPR2 (prInit i) = \<^bold>S (\<^bold>v0)" by auto
 *     then show ?thesis using prInit.prems(2) subm_trm_def trmSuc_def wf_sucI by force
 *   next
 *     case rInitL
 *     then have "def_trmPR2 (prInit i) = \<^bold>v0" by auto
 *     then show ?thesis by (simp add: prInit.prems(2) subm_trm_var_Some)
 *   next
 *     case rInitR
 *     then have "def_trmPR2 (prInit i) = \<^bold>v1" by auto
 *     then show ?thesis by (simp add: prInit.prems(3) subm_trm_var_Some)
 *   qed
 * next
 *   case (prSub g h1 h2)
 *   from prSub have g: "pr2_ga_defined g" using bga.pr2_ga_defined.simps by blast
 *   from prSub have "pr2_ga_defined h1" using bga.pr2_ga_defined.simps by blast
 *   then have "app_valid \<lbrace>h1\<rbrace> [\<^bold>v0,\<^bold>v1]" using bga.pr2_defined_app_valid by blast
 *   from prSub have h2: "pr2_ga_defined h2" using bga.pr2_ga_defined.simps by blast
 *   have "def_trmPR2 (prSub g h1 h2) = trmApp \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]" by auto
 *   then show ?case sorry
 * next
 *   case (prRec f1 f2 f3)
 *   then show ?case sorry
 * qed
 *
 * (\* I don't think this is provable *\)
 * lemma pr2_defined_wf: "pr2_ga_defined f \<Longrightarrow> wf (dfns ! \<lbrace>f\<rbrace>) bgaNat"
 * proof (induction f)
 *   case (prInit i)
 *   then show ?case
 *   proof (cases i)
 *     case rInit0
 *     then have "dfns ! \<lbrace>prInit i\<rbrace> = \<^bold>0"
 *       using pr2_ga_defined.cases pr2_contains_definition_def prInit by fastforce
 *     then show ?thesis using wf_0I by presburger
 *   next
 *     case rInitS
 *     then have "dfns ! \<lbrace>prInit i\<rbrace> = \<^bold>S (\<^bold>v0)"
 *       using prInit pr2_ga_defined.cases pr2_contains_definition_def by fastforce
 *     then show ?thesis using wf_sucI wf_varI by presburger
 *   next
 *     case rInitL
 *     then have "dfns ! \<lbrace>prInit i\<rbrace> = \<^bold>v0"
 *       using prInit pr2_ga_defined.cases pr2_contains_definition_def by fastforce
 *     then show ?thesis using wf_varI by presburger
 *   next
 *     case rInitR
 *     then have "dfns ! \<lbrace>prInit i\<rbrace> = \<^bold>v1"
 *       using prInit pr2_ga_defined.cases pr2_contains_definition_def by fastforce
 *     then show ?thesis using wf_varI by presburger
 *   qed
 * next
 *   case (prSub g h1 h2)
 *   then have dfeq: "dfns ! \<lbrace>prSub g h1 h2\<rbrace> = trmApp \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]"
 *     by (metis bga.def_trmPR2.simps(5) pr2_contains_definition_def pr2_ga_defined.simps)
 *   from prSub have "pr2_ga_defined h1" using bga.pr2_ga_defined.simps by blast
 *   then have "app_valid \<lbrace>h1\<rbrace> [\<^bold>v0,\<^bold>v1]" using bga.pr2_defined_app_valid by blast
 *   then have h1: "wf (trmApp \<lbrace>h1\<rbrace> [\<^bold>v0,\<^bold>v1]) bgaNat" by (simp add: \<open>pr2_ga_defined h1\<close> prSub.IH(2) wf_appI wf_varI)
 *   from prSub have "pr2_ga_defined h2" using bga.pr2_ga_defined.simps by blast
 *   then have "app_valid \<lbrace>h2\<rbrace> [\<^bold>v0,\<^bold>v1]" using bga.pr2_defined_app_valid by blast
 *   then have h2: "wf (trmApp \<lbrace>h2\<rbrace> [\<^bold>v0,\<^bold>v1]) bgaNat" by (simp add: \<open>pr2_ga_defined h2\<close> prSub.IH(3) wf_appI wf_varI)
 *   from prSub have "pr2_ga_defined g" using bga.pr2_ga_defined.simps by blast
 *   then have "app_valid \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]"
 *     using app_valid_def pr2_defined_app_valid by force
 *   then show ?case using dfeq \<open>pr2_ga_defined g\<close> h1 h2 prSub.IH(1) wf_appI by auto
 * next
 *   case (prRec g h h')
 *   then have dfeq: "dfns ! \<lbrace>prRec g h h'\<rbrace> =
 *       trmIf (\<^bold>v1 \<^bold>= \<^bold>0)
 *       (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0])
 *       (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>prRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]])"
 *     by (metis bga.def_trmPR2.simps(6) pr2_contains_definition_def pr2_ga_defined.cases)
 *
 *   from prRec have "pr2_ga_defined g" using bga.pr2_ga_defined.simps by blast
 *   then have "app_valid \<lbrace>g\<rbrace> [\<^bold>v0,\<^bold>v1]" using bga.pr2_defined_app_valid by blast
 *   then have g: "wf (trmApp \<lbrace>g\<rbrace> [\<^bold>v0,\<^bold>v1]) bgaNat" by (simp add: \<open>pr2_ga_defined g\<close> prRec.IH(1) wf_appI wf_varI)
 *
 *   from prRec have "pr2_ga_defined h'" using bga.pr2_ga_defined.simps by blast
 *   then have "app_valid \<lbrace>h'\<rbrace> [\<^bold>v0,\<^bold>P (\<^bold>v1)]" using bga.pr2_defined_app_valid app_valid_def by (metis length_Cons)
 *   then have h': "wf (trmApp \<lbrace>h'\<rbrace> [\<^bold>v0,\<^bold>P (\<^bold>v1)]) bgaNat" by (simp add: \<open>pr2_ga_defined h'\<close> bga.wf_appI prRec.IH(3) wf_predI wf_varI)
 *
 *   from prRec have "app_valid \<lbrace>prRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]" using app_valid_def pr2_defined_app_valid by force
 *   then have rec: "wf (trmApp \<lbrace>prRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]) bgaNat" sorry
 *
 *   then show ?case sorry
 * qed *)

(* lemma "pr2_ga_defined f \<Longrightarrow> trm_free_vars (trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]) = {0,1}" *)

lemma def_expr_trm_app:
  "pr2_ga_defined f \<Longrightarrow> pr2_ga_expressible f \<Longrightarrow> \<exists>sp. os (asn_val x y) (Suc sp) (trmApp \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]) (pr2fi f x y)"
proof -
  assume f_defined: "pr2_ga_defined f"
    and f_expressible: "pr2_ga_expressible f"
  have "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>f\<rbrace>) (pr2fi f x y)"
    using f_expressible pr2_ga_expressible_def by blast
  moreover have "\<exists>sp. os (asn_val x y) sp (\<^bold>v0) x"
    using asn_val_def by (metis os.intros(1))
  moreover have "\<exists>sp. os (asn_val x y) sp (\<^bold>v1) y"
    using asn_val_def by (metis os.intros(1) zero_neq_one)
  ultimately obtain sp where "os (asn_val x y) sp (dfns ! \<lbrace>f\<rbrace>) (pr2fi f x y)
                                \<and> os (asn_val x y) sp (\<^bold>v0) x \<and> os (asn_val x y) sp (\<^bold>v1) y"
    by (metis bga.os_varE old.nat.exhaust os.intros(1) os_step0)
  moreover have "app_valid \<lbrace>f\<rbrace> [\<^bold>v0, \<^bold>v1]" using f_defined pr2_defined_app_valid by simp
  ultimately show ?thesis
    using os.intros(10)[of "\<lbrace>f\<rbrace>" "[\<^bold>v0, \<^bold>v1]" "asn_val x y" "sp" "pr2fi f x y" "asn_val x y"]
    by (metis One_nat_def length_Cons less_Suc_eq less_one list.size(3) nth_Cons_0 nth_Cons_Suc os_varE)
qed

lemma os_trmApp: "\<exists>sp. os (asn_val r1 r2) sp (dfns ! d) r
        \<Longrightarrow> \<exists>sp. os (asn_val x y) sp t1 r1
        \<Longrightarrow> \<exists>sp. os (asn_val x y) sp t2 r2
        \<Longrightarrow> app_valid d [t1, t2]
        \<Longrightarrow> \<exists>sp. os (asn_val x y) sp (trmApp d [t1, t2]) r"
proof -
  assume "\<exists>sp. os (asn_val r1 r2) sp (dfns ! d) r"
    and "\<exists>sp. os (asn_val x y) sp t1 r1"
    and "\<exists>sp. os (asn_val x y) sp t2 r2"
    and av: "app_valid d [t1, t2]"
  then obtain sp where
    "os (asn_val r1 r2) sp (dfns ! d) r
      \<and> os (asn_val x y) sp t1 r1
      \<and> os (asn_val x y) sp t2 r2"
    by (metis linorder_le_cases os_mono)
  then show ?thesis using av asn_val_def os.intros(10) by fastforce
qed

lemma pr2_to_ga: "pr2_ga_defined f \<Longrightarrow> pr2_ga_expressible f"
proof (induction f)
  case f_init: (prInit i)
  let ?f = "prInit i"
  assume f_defined: "pr2_ga_defined ?f"
  show "pr2_ga_expressible (prInit i)"
  proof (cases i)
    case i_zero: rInit0
    have "dfns ! \<lbrace>?f\<rbrace> = \<^bold>0"
      using f_init i_zero f_defined pr2_ga_defined.cases pr2_contains_definition_def by fastforce
    moreover have "\<forall>x y. pr2fi ?f x y = 0" using f_init i_zero by simp
    ultimately show ?thesis using os.intros(2) pr2_ga_expressible_def by force
  next
    case i_suc: rInitS
    have "dfns ! \<lbrace>?f\<rbrace> = \<^bold>S (\<^bold>v0)"
      using f_init i_suc f_defined pr2_ga_defined.cases pr2_contains_definition_def by fastforce
    moreover have "\<forall>x y. pr2fi ?f x y = Suc x" using f_init i_suc by simp
    ultimately show ?thesis using os.intros(1, 3) pr2_ga_expressible_def by (metis asn_val_def)
  next
    case i_left: rInitL
    have "dfns ! \<lbrace>?f\<rbrace> = \<^bold>v0"
      using f_init i_left f_defined pr2_ga_defined.cases pr2_contains_definition_def by fastforce
    moreover have "\<forall>x y. pr2fi ?f x y = x" using f_init i_left by simp
    ultimately show ?thesis using pr2_ga_expressible_def asn_val_def bga.os.intros(1) by metis
  next
    case i_right: rInitR
    have "dfns ! \<lbrace>?f\<rbrace> = \<^bold>v1"
      using f_init i_right f_defined pr2_ga_defined.cases pr2_contains_definition_def by fastforce
    moreover have "\<forall>x y. pr2fi ?f x y = y" using f_init i_right by simp
    ultimately show ?thesis
      using os.intros(1) pr2_ga_expressible_def asn_val_def
      by (metis zero_neq_one)
  qed
next
  case f_sub: (prSub g h1 h2)
  let ?f = "prSub g h1 h2"
  assume f_defined: "pr2_ga_defined ?f"
    and ih_g: "pr2_ga_defined g \<Longrightarrow> pr2_ga_expressible g"
    and ih_h1: "pr2_ga_defined h1 \<Longrightarrow> pr2_ga_expressible h1"
    and ih_h2: "pr2_ga_defined h2 \<Longrightarrow> pr2_ga_expressible h2"

  have "\<And>x y. \<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>?f\<rbrace>) (pr2fi ?f x y)"
  proof -
    fix x y
    let ?ph1 = "pr2fi h1 x y"
    let ?ph2 = "pr2fi h2 x y"

    have "pr2_ga_defined h1 \<and> pr2_ga_expressible h1"
      using f_defined ih_h1 pr2_ga_defined.cases by fastforce
    then have h1_prop: "\<exists>sp. os (asn_val x y) sp (trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1]) ?ph1"
      using pr2_ga_expressible_def def_expr_trm_app by blast

    have "pr2_ga_defined h2 \<and> pr2_ga_expressible h2"
      using f_defined ih_h2 pr2_ga_defined.cases by fastforce
    then have h2_prop: "\<exists>sp. os (asn_val x y) sp (trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]) ?ph2"
      using pr2_ga_expressible_def def_expr_trm_app by blast

    then have g_def_expr: "pr2_ga_defined g \<and> pr2_ga_expressible g"
      using f_defined ih_g pr2_ga_defined.cases by fastforce
    then have g_prop: "\<exists>sp. os (asn_val ?ph1 ?ph2) sp (dfns ! \<lbrace>g\<rbrace>) (pr2fi g ?ph1 ?ph2)"
      using pr2_ga_expressible_def by blast
    moreover have g_app_valid: "app_valid \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]"
      using g_def_expr pr2_defined_app_valid
      by (simp add: app_valid_def)
    ultimately have "\<exists>sp. os (asn_val x y) sp (trmApp \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]) (pr2fi g ?ph1 ?ph2)"
      using os_trmApp h1_prop h2_prop by simp
    then show "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>?f\<rbrace>) (pr2fi ?f x y)"
      using f_defined f_sub pr2_ga_defined.cases pr2_contains_definition_def comp_def_sub_def
      by fastforce
  qed
  then show ?case using pr2_ga_expressible_def by simp
next
  case f_rec: (prRec g h h')
  let ?f = "prRec g h h'"
  assume f_defined: "pr2_ga_defined ?f"
    and ih_g: "pr2_ga_defined g \<Longrightarrow> pr2_ga_expressible g"
    and ih_h: "pr2_ga_defined h \<Longrightarrow> pr2_ga_expressible h"
    and ih_h': "pr2_ga_defined h' \<Longrightarrow> pr2_ga_expressible h'"

  have "\<And>x y. \<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>?f\<rbrace>) (pr2fi ?f x y)"
  proof -
    fix x y
    have f_def: "dfns ! \<lbrace>?f\<rbrace> =
        trmIf (\<^bold>v1 \<^bold>= \<^bold>0)
        (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0])
        (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>?f\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]])"
      using f_rec f_defined pr2_ga_defined.cases pr2_contains_definition_def comp_def_rec_def
      by auto
    show "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>?f\<rbrace>) (pr2fi ?f x y)"
    proof (induction y)
      case 0
      have asn_v0: "os (asn_val x 0) 1 (\<^bold>v0) x"
        using asn_val_def os.intros(1) by simp
      have asn_v1: "os (asn_val x 0) 1 (\<^bold>v1) 0"
        using asn_val_def os.intros(1) by simp
      have asn_zero: "os (asn_val x 0) 1 (\<^bold>0) 0"
        using os.intros(2) by simp

      have cond_true: "\<exists>sp. os (asn_val x 0) sp (\<^bold>v1 \<^bold>= \<^bold>0) \<lbrace>True\<rbrace>"
        using asn_v1 asn_zero os.intros(6) by fastforce

      have g_val: "\<exists>sp. os (asn_val x 0) sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0]) (pr2fi g x 0)"
      proof -
        have g_def_expr: "pr2_ga_defined g \<and> pr2_ga_expressible g"
          using f_defined ih_g pr2_ga_defined.cases by fastforce
        then have "\<exists>sp. os (asn_val x 0) sp (dfns ! \<lbrace>g\<rbrace>) (pr2fi g x 0)"
          using pr2_ga_expressible_def by blast
        then obtain spg where
          "os (asn_val x 0) spg (dfns ! \<lbrace>g\<rbrace>) (pr2fi g x 0)
            \<and> os (asn_val x 0) spg (\<^bold>v0) x \<and> os (asn_val x 0) spg (\<^bold>0) 0"
          using asn_v0 asn_zero asn_val_def by (meson nle_le os_mono)
        moreover have "app_valid \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0]"
          using g_def_expr pr2_defined_app_valid app_valid_def by simp
        ultimately show ?thesis
          using os.intros(10)[of "\<lbrace>g\<rbrace>" "[\<^bold>v0, \<^bold>0]" "asn_val x 0" "spg" "pr2fi g x 0" "asn_val x 0"]
          by (metis asn_v1 length_Cons less_Suc_eq less_one list.size(3) nth_Cons_0 nth_Cons_Suc os_varE)
      qed
      obtain sp where sp_prop: "os (asn_val x 0) sp (\<^bold>v1 \<^bold>= \<^bold>0) \<lbrace>True\<rbrace>
          \<and> os (asn_val x 0) sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0]) (pr2fi g x 0)"
        using cond_true g_val by (meson nle_le os_mono)

      have pr2_g_val: "pr2fi ?f x 0 = pr2fi g x 0"
        using f_rec pr2fi.simps(3) n2comp_rec.simps(1) by simp

      show "\<exists>sp. os (asn_val x 0) sp (dfns ! \<lbrace>?f\<rbrace>) (pr2fi ?f x 0)"
        using f_def cond_true sp_prop pr2_g_val os.intros(8) by metis
    next
      case (Suc y)
      assume ih: "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>?f\<rbrace>) (pr2fi ?f x y)"

      let ?ph' = "pr2fi h' x y"
      let ?pfr = "pr2fi ?f x y"

      have cond_false: "\<exists>sp. os (asn_val x (Suc y)) sp (\<^bold>v1 \<^bold>= \<^bold>0) \<lbrace>False\<rbrace>"
      proof -
        have "os (asn_val x (Suc y)) 1 (\<^bold>v1) (Suc y)"
          using asn_val_def os.intros(1) by simp
        moreover have "os (asn_val x (Suc y)) 1 (\<^bold>0) 0"
          using os.intros(2) by simp
        ultimately show ?thesis using os.intros(6) by fastforce
      qed

      have rec_val: "\<exists>sp. os (asn_val x (Suc y)) sp
                      (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>?f\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]])
                      (pr2fi h ?ph' ?pfr)"
      proof -
        have asn_v0: "os (asn_val x (Suc y)) 1 (\<^bold>v0) x"
          using asn_val_def os.intros(1) by simp
        have asn_pv1: "os (asn_val x (Suc y)) 2 (\<^bold>P (\<^bold>v1)) y"
          using asn_val_def os.intros(1, 4) by (simp add: numeral_2_eq_2)

        then have h'_def_expr: "pr2_ga_defined h' \<and> pr2_ga_expressible h'"
          using f_defined pr2_ga_defined.cases ih_h' by fastforce
        moreover have "app_valid \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]"
          using h'_def_expr pr2_defined_app_valid app_valid_def by simp
        ultimately have h'_prop: "\<exists>sp. os (asn_val x (Suc y)) sp (trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]) ?ph'"
          using os_trmApp asn_pv1 asn_v0 pr2_ga_expressible_def by meson
        moreover have "app_valid \<lbrace>?f\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]"
          using f_defined app_valid_def pr2_defined_app_valid by simp
        ultimately have f_prop: "\<exists>sp. os (asn_val x (Suc y)) sp (trmApp \<lbrace>?f\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]) ?pfr"
          using os_trmApp asn_pv1 asn_v0 ih by blast

        then have h_def_expr: "pr2_ga_defined h \<and> pr2_ga_expressible h"
          using f_defined pr2_ga_defined.cases ih_h by fastforce
        then have h_prop: "\<exists>sp. os (asn_val ?ph' ?pfr) sp (dfns ! \<lbrace>h\<rbrace>) (pr2fi h ?ph' ?pfr)"
          using pr2_ga_expressible_def by blast
        have "app_valid \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>?f\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]]"
          using h_def_expr pr2_defined_app_valid app_valid_def by simp
        then show ?thesis using os_trmApp f_prop h'_prop h_prop by blast
      qed
      obtain sp where sp_prop: "os (asn_val x (Suc y)) sp (\<^bold>v1 \<^bold>= \<^bold>0) \<lbrace>False\<rbrace>
          \<and> os (asn_val x (Suc y)) sp
            (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>?f\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]])
            (pr2fi h ?ph' ?pfr)"
        using cond_false rec_val by (meson nle_le os_mono)

      have pr2_val: "pr2fi ?f x (Suc y) = pr2fi h (pr2fi h' x y) (pr2fi ?f x y)"
        using f_rec by auto

      show "\<exists>sp. os (asn_val x (Suc y)) sp (dfns ! \<lbrace>?f\<rbrace>) (pr2fi ?f x (Suc y))"
        using f_def sp_prop pr2_val os.intros(9) by metis
    qed
  qed
  then show ?case using pr2_ga_expressible_def by simp
qed


subsection "GA representation of general recursive functions"

definition unbounded_search_code :: "gridx \<Rightarrow> any" where
  "unbounded_search_code g = \<lbrace>(Suc (Suc (Suc (Suc 0))), \<lbrace>g\<rbrace>)\<rbrace>"

definition unbounded_search_def :: "gridx \<Rightarrow> trm" where
  "unbounded_search_def g = comp_def_mu (unbounded_search_code g) \<lbrace>g\<rbrace>"

(* a function returning the GA definition of a primitive recursive function *)
fun def_trmGR2 :: "gridx \<Rightarrow> trm" where
    "def_trmGR2 (grInit rInit0) = \<^bold>0"
  | "def_trmGR2 (grInit rInitS) = \<^bold>S (\<^bold>v0)"
  | "def_trmGR2 (grInit rInitL) = \<^bold>v0"
  | "def_trmGR2 (grInit rInitD) = \<^bold>v1"
  | "def_trmGR2 (grSub g h1 h2) = trmApp \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]"
  | "def_trmGR2 (grRec g h h') =
      trmIf (\<^bold>v1 \<^bold>= \<^bold>0)
      (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0])
      (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>grRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]])"
  | "def_trmGR2 (grMu g) = trmApp (unbounded_search_code g) [\<^bold>v0, \<^bold>0]"

lemma fv_trmGR2: "trm_free_vars (def_trmGR2 i) \<subseteq> {0,1}"
proof (cases i)
  case (grInit x)
  then show ?thesis
  proof (cases x)
    case rInit0
    show ?thesis
    proof
      fix a
      assume "a \<in> trm_free_vars (def_trmGR2 i)"
      then have False by (simp add: grInit fv_opr rInit0 trm0_def)
      then show "a \<in> {0,1}" by simp
    qed
  next
    case rInitS
    then have t: "def_trmGR2 i = \<^bold>S (\<^bold>v0)" using grInit by simp
    have "trm_free_vars (\<^bold>v0) = {0}" by (simp add: trm_free_vars_def)
    then have "trm_free_vars (def_trmGR2 i) = {0}" using fv_opr0 t by (simp add: trmSuc_def)
    then show ?thesis by blast
  next
    case rInitL
    then have t: "def_trmGR2 i = \<^bold>v0" using grInit by simp
    then have "trm_free_vars (def_trmGR2 i) = {0}" by (simp add: trm_free_vars_def)
    then show ?thesis by blast
  next
    case rInitR
    then have t: "def_trmGR2 i = \<^bold>v1" using grInit by simp
    then have "trm_free_vars (def_trmGR2 i) = {1}" by (simp add: trm_free_vars_def)
    then show ?thesis by blast
  qed
next
  case (grSub g h1 h2)
  have t: "def_trmGR2 (grSub g h1 h2) = trmApp \<lbrace>g\<rbrace> [trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1], trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]]" by simp
  have h1: "trm_free_vars (trmApp \<lbrace>h1\<rbrace> [\<^bold>v0, \<^bold>v1]) = {0,1}" unfolding trmApp_def using fv_opr0 trm_free_vars_def by auto
  have h2: "trm_free_vars (trmApp \<lbrace>h2\<rbrace> [\<^bold>v0, \<^bold>v1]) = {0,1}" unfolding trmApp_def using fv_opr0 trm_free_vars_def by auto
  show ?thesis using trmApp_def fv_opr0 t h1 h2 grSub by auto
next
  case (grRec g h h')
  have t: "def_trmGR2 (grRec g h h') =
    trmIf (\<^bold>v1 \<^bold>= \<^bold>0)
    (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0])
    (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>grRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]])"
    by simp
  have g: "trm_free_vars (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>0]) = {0}" unfolding trm_defs using fv_opr0 trm_free_vars_def by auto
  have h: "trm_free_vars (trmApp \<lbrace>h\<rbrace> [trmApp \<lbrace>h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)], trmApp \<lbrace>grRec g h h'\<rbrace> [\<^bold>v0, \<^bold>P (\<^bold>v1)]]) = {0,1}" unfolding trm_defs using fv_opr0 trm_free_vars_def by auto
  have c: "trm_free_vars (\<^bold>v1 \<^bold>= \<^bold>0) = {1}" unfolding trm_defs using fv_opr0 trm_free_vars_def by auto
  show ?thesis using trm_defs t fv_opr0 g h c grRec by auto
next
  case (grMu g)
  have t: "def_trmGR2 (grMu g) = trmApp (unbounded_search_code g) [\<^bold>v0, \<^bold>0]" by simp
  then have "trm_free_vars (def_trmGR2 (grMu g)) = {0}" unfolding trm_defs using fv_opr0 trm_free_vars_def by auto
  then show ?thesis using grMu by simp
qed

definition gr2_contains_definition :: "gridx \<Rightarrow> bool" where
  "gr2_contains_definition f \<equiv> \<lbrace>f\<rbrace> < length dfns \<and> dfns ! \<lbrace>f\<rbrace> = def_trmGR2 f"

inductive gr2_ga_defined :: "gridx \<Rightarrow> bool" where
    "gr2_ga_defined (grInit i)"
      if "gr2_contains_definition (grInit i)"
  | "gr2_ga_defined (grSub g h1 h2)"
    if "gr2_contains_definition (grSub g h1 h2)"
      and "gr2_ga_defined g" and "gr2_ga_defined h1" and "gr2_ga_defined h2"
  | "gr2_ga_defined (grRec g h h')"
    if "gr2_contains_definition (grRec g h h')"
      and "gr2_ga_defined g" and "gr2_ga_defined h" and "gr2_ga_defined h'"
  | "gr2_ga_defined (grMu g)"
    if "gr2_contains_definition (grMu g)" and "gr2_ga_defined g"
      and "unbounded_search_code g < length dfns \<and> dfns ! (unbounded_search_code g) = unbounded_search_def g"

lemma def_trmGR2_def_trmPR2: "def_trmGR2 (pridx_gridx f) = def_trmPR2 f"
proof (cases f)
  case (prInit i)
  then show ?thesis by (cases i, auto)
next
  case (prSub g h1 h2)
  then show ?thesis using encode_pridx_gridx by (simp add: comp_def_sub_def)
next
  case (prRec g h h')
  then show ?thesis
    using encode_pridx_gridx
    by (metis bga.def_trmGR2.simps(6) bga.def_trmPR2.simps(6) pridx_gridx.simps(3) comp_def_rec_def)
qed

lemma defined_pridx_gridx: "gr2_ga_defined (pridx_gridx f) \<longleftrightarrow> pr2_ga_defined f"
proof (induction f)
  case (prInit i)
  then show ?case
    using bga.gr2_ga_defined.intros(1) bga.pr2_ga_defined.cases bga.pr2_ga_defined.intros(1)
      pridx_gridx.simps(1) def_trmGR2_def_trmPR2 encode_pridx_gridx gr2_contains_definition_def
    by (smt (verit, del_insts) bga.gr2_ga_defined.cases pr2_contains_definition_def)
next
  case (prSub g h1 h2)
  let ?f = "prSub g h1 h2"
  assume ih_g: "gr2_ga_defined (pridx_gridx g) \<longleftrightarrow> pr2_ga_defined g"
    and ih_h1: "gr2_ga_defined (pridx_gridx h1) \<longleftrightarrow> pr2_ga_defined h1"
    and ih_h2: "gr2_ga_defined (pridx_gridx h2) \<longleftrightarrow> pr2_ga_defined h2"

  show "gr2_ga_defined (pridx_gridx ?f) \<longleftrightarrow> pr2_ga_defined ?f"
  proof
    assume gr2_def_f: "gr2_ga_defined (pridx_gridx ?f)"

    have "\<lbrace>?f\<rbrace> < length dfns"
      using gr2_def_f encode_pridx_gridx gr2_contains_definition_def
      by (smt (verit) gr2_ga_defined.cases)
    have "gr2_ga_defined (pridx_gridx g)"
      using gr2_def_f pridx_gridx.simps(2) gr2_ga_defined.cases by fastforce
    moreover have "gr2_ga_defined (pridx_gridx h1)"
      using gr2_def_f pridx_gridx.simps(2) gr2_ga_defined.cases by fastforce
    moreover have "gr2_ga_defined (pridx_gridx h2)"
      using gr2_def_f pridx_gridx.simps(2) gr2_ga_defined.cases by fastforce

    ultimately show "pr2_ga_defined ?f"
      using ih_g ih_h1 ih_h2 pr2_ga_defined.intros(2) def_trmGR2_def_trmPR2 encode_pridx_gridx
        gr2_contains_definition_def pr2_contains_definition_def
      by (smt (verit, ccfv_threshold) gr2_def_f gr2_ga_defined.simps)
  next
    assume pr2_def_f: "pr2_ga_defined ?f"

    have "\<lbrace>pridx_gridx ?f\<rbrace> < length dfns"
      using pr2_def_f encode_pridx_gridx pr2_contains_definition_def
      by (smt (verit) pr2_ga_defined.cases)
    have "pr2_ga_defined g"
      using pr2_def_f pridx_gridx.simps(2) pr2_ga_defined.cases by fastforce
    moreover have "pr2_ga_defined h1"
      using pr2_def_f pridx_gridx.simps(2) pr2_ga_defined.cases by fastforce
    moreover have "pr2_ga_defined h2"
      using pr2_def_f pridx_gridx.simps(2) pr2_ga_defined.cases by fastforce

    ultimately show "gr2_ga_defined (pridx_gridx ?f)"
      using ih_g ih_h1 ih_h2 gr2_ga_defined.intros(2) def_trmGR2_def_trmPR2 encode_pridx_gridx
        gr2_contains_definition_def pr2_contains_definition_def
      by (metis pr2_def_f pr2_ga_defined.simps pridx_gridx.simps(2))
  qed
next
  case (prRec g h h')
  let ?f = "prRec g h h'"
  assume ih_g: "gr2_ga_defined (pridx_gridx g) \<longleftrightarrow> pr2_ga_defined g"
    and ih_h: "gr2_ga_defined (pridx_gridx h) \<longleftrightarrow> pr2_ga_defined h"
    and ih_h': "gr2_ga_defined (pridx_gridx h') \<longleftrightarrow> pr2_ga_defined h'"

  show "gr2_ga_defined (pridx_gridx ?f) \<longleftrightarrow> pr2_ga_defined ?f"
  proof
    assume gr2_def_f: "gr2_ga_defined (pridx_gridx ?f)"

    have "\<lbrace>?f\<rbrace> < length dfns"
      using gr2_def_f encode_pridx_gridx gr2_contains_definition_def
      by (smt (verit) gr2_ga_defined.cases)
    have "gr2_ga_defined (pridx_gridx g)"
      using gr2_def_f pridx_gridx.simps(2) gr2_ga_defined.cases by fastforce
    moreover have "gr2_ga_defined (pridx_gridx h)"
      using gr2_def_f pridx_gridx.simps(2) gr2_ga_defined.cases by fastforce
    moreover have "gr2_ga_defined (pridx_gridx h')"
      using gr2_def_f pridx_gridx.simps(2) gr2_ga_defined.cases by fastforce

    ultimately show "pr2_ga_defined ?f"
      using ih_g ih_h ih_h' pr2_ga_defined.intros(2) def_trmGR2_def_trmPR2 encode_pridx_gridx
        gr2_contains_definition_def pr2_contains_definition_def
      by (smt (verit, ccfv_threshold) bga.gr2_ga_defined.cases bga.pr2_ga_defined.intros(3) gr2_def_f)
  next
    assume pr2_def_f: "pr2_ga_defined ?f"

    have "\<lbrace>pridx_gridx ?f\<rbrace> < length dfns"
      using pr2_def_f encode_pridx_gridx pr2_contains_definition_def
      by (smt (verit) pr2_ga_defined.cases)
    have "pr2_ga_defined g"
      using pr2_def_f pridx_gridx.simps(2) pr2_ga_defined.cases by fastforce
    moreover have "pr2_ga_defined h"
      using pr2_def_f pridx_gridx.simps(2) pr2_ga_defined.cases by fastforce
    moreover have "pr2_ga_defined h'"
      using pr2_def_f pridx_gridx.simps(2) pr2_ga_defined.cases by fastforce

    ultimately show "gr2_ga_defined (pridx_gridx ?f)"
      using ih_g ih_h ih_h' gr2_ga_defined.intros(2) def_trmGR2_def_trmPR2 encode_pridx_gridx
        gr2_contains_definition_def pr2_contains_definition_def
      by (metis bga.gr2_ga_defined.intros(3) bga.pr2_ga_defined.cases pr2_def_f pridx_gridx.simps(3))
  qed
qed

lemma gr2_defined_app_valid:
  "gr2_ga_defined (grMu g) \<Longrightarrow> app_valid (unbounded_search_code g) [\<^bold>v0, \<^bold>v1]"
proof -
  assume g_defined: "gr2_ga_defined (grMu g)"
  then have "dfns ! (unbounded_search_code g) = unbounded_search_def g"
    using gr2_ga_defined.cases by auto
  moreover have "dfn_arity 2 (unbounded_search_def g)"
    unfolding unbounded_search_def_def comp_def_mu_def
    by (simp add: dfn_arity_def trm0_def trmApp_def trmEq_def trm_fresh_def trmSuc_def trmIf_def)
  moreover have "unbounded_search_code g < length dfns"
    using g_defined gr2_ga_defined.cases by auto
  ultimately show ?thesis
    using g_defined app_valid_def
    by (metis One_nat_def Suc_1 length_Cons list.size(3))
qed

lemma os_app_inversion: "os (asn_val x y) (Suc sp) (trmApp d [t1, t2]) r
        \<Longrightarrow> os (asn_val x y) sp t1 r1
        \<Longrightarrow> os (asn_val x y) sp t2 r2
        \<Longrightarrow> os (asn_val r1 r2) sp (dfns ! d) r"
proof -
  assume app_d: "os (asn_val x y) (Suc sp) (trmApp d [t1, t2]) r"
    and a1: "os (asn_val x y) sp t1 r1"
    and a2: "os (asn_val x y) sp t2 r2"
  then obtain A where
    "app_valid d [t1, t2] \<and> A 0 = Suc r1 \<and> A 1 = Suc r2 \<and> os A sp (dfns ! d) r"
    by (metis (no_types, lifting) ext One_nat_def Suc_1 length_Cons less_2_cases_iff list.size(3)
        nat.inject nth_Cons_0 nth_Cons_Suc os_appE val_eq_nzI)
  then have "os (asn_val r1 r2) sp (dfns ! d) r"
    using asn_val_def
    by (smt (verit, best) One_nat_def Suc_1 length_Cons less_2_cases_iff list.size(3) os_equiv_asn trm_free_app_valid)
  then show ?thesis by simp
qed

lemma os_if_inversion: "os (asn_val x y) (Suc sp) (trmIf c t f) r
        \<Longrightarrow> \<exists>sc. os (asn_val x y) sc c \<lbrace>True\<rbrace>
        \<Longrightarrow> os (asn_val x y) sp t r"
  using os_ifE
  by (smt (verit, best) One_nat_def encode_boolE old.nat.inject val_eq_nzI val_eq_zE)

(*
  each general-recursive function can be represented with at most one use of unbounded search;
  having that in mind, the following lemma should be sufficient for expressing an arbitrary GR
  function in GA
*)
definition mu_pridx :: "pridx \<Rightarrow> gridx" where
  "mu_pridx g \<equiv> grMu (pridx_gridx g)"

definition gr2_ga_expressible :: "gridx \<Rightarrow> bool" where
  "gr2_ga_expressible f \<equiv> \<forall>x y z. gr2fi f x y = Suc z \<longleftrightarrow> (\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>f\<rbrace>) (Suc z))"

lemma mu_pridx_expressible: "gr2_ga_defined (mu_pridx g) \<Longrightarrow> gr2_ga_expressible (mu_pridx g)"
  unfolding gr2_ga_expressible_def
proof -
  assume gr2_def_g: "gr2_ga_defined (mu_pridx g)"
  show "\<forall>x y z. gr2fi (mu_pridx g) x y = Suc z \<longleftrightarrow> (\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z))"
  proof (rule allI)+
    fix x y z
    have dfns_g:
      "dfns ! \<lbrace>mu_pridx g\<rbrace> = trmApp (unbounded_search_code (pridx_gridx g)) [\<^bold>v0, \<^bold>0]"
      using gr2_def_g encode_pridx_gridx def_trmGR2.simps(7) gr2_ga_defined.cases mu_pridx_def
      by (smt (verit) gr2_contains_definition_def)
    have dfns_usc: "dfns ! (unbounded_search_code (pridx_gridx g)) = unbounded_search_def (pridx_gridx g)"
      using gr2_def_g gr2_ga_defined.cases mu_pridx_def unbounded_search_def_def by fastforce
    have pr2_def_g: "pr2_ga_defined g"
      using gr2_def_g mu_pridx_def gr2_ga_defined.cases defined_pridx_gridx by fastforce

    have first_direction:
      "\<And>z'. gr2fi (mu_pridx g) x y = Suc z' \<Longrightarrow> \<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z')"
    proof -
      fix z'
      assume mu_g_terminates: "gr2fi (mu_pridx g) x y = Suc z'"

      have "gr2fi (pridx_gridx g) x z' \<noteq> 0 \<and> (\<forall>i < z'. gr2fi (pridx_gridx g) x i = 0)"
      proof -
        have gxz_n_zero: "gr2fi (pridx_gridx g) x z' \<noteq> 0"
          using mu_g_terminates mu_pridx_def[of "g"]
            n2comp_mu_def[of "gr2fi (pridx_gridx g)" "x"]
            gr2fi.simps(4)[of "pridx_gridx g"]
          by (metis (mono_tags, lifting) LeastI Zero_neq_Suc nat.sel(2))
        have "Suc z' = Suc (LEAST y. gr2fi (pridx_gridx g) x y \<noteq> 0)"
          using mu_g_terminates mu_pridx_def n2comp_mu_def by (metis Zero_neq_Suc gr2fi.simps(4))
        then have "z' = (LEAST y. gr2fi (pridx_gridx g) x y \<noteq> 0)" by simp
        then show ?thesis using gxz_n_zero not_less_Least by auto
      qed
      then have pr2_val_g: "pr2fi g x z' \<noteq> 0 \<and> (\<forall>i < z'. pr2fi g x i = 0)"
        using gr2fi_pr2fi by simp

      have "\<forall>i < z'. \<exists>sp. os (asn_val x i) sp (dfns ! \<lbrace>g\<rbrace>) 0"
        using pr2_def_g pr2_to_ga pr2_ga_expressible_def pr2_val_g by metis

      have "\<forall>i \<le> z'. \<exists>sp. os (asn_val x i) sp (unbounded_search_def (pridx_gridx g)) (Suc z')"
      proof -
        have "\<And>i. i \<le> z' \<Longrightarrow> \<exists>sp. os (asn_val x (z' - i)) sp (unbounded_search_def (pridx_gridx g)) (Suc z')"
        proof -
          fix i
          show "i \<le> z' \<Longrightarrow> \<exists>sp. os (asn_val x (z' - i)) sp (unbounded_search_def (pridx_gridx g)) (Suc z')"
          proof (induction i)
            case 0
            have "\<exists>sp. os (asn_val x z') sp (trmApp \<lbrace>pridx_gridx g\<rbrace> [\<^bold>v0, \<^bold>v1] \<^bold>= \<^bold>0) \<lbrace>False\<rbrace>"
            proof -
              have "\<exists>sp. os (asn_val x z') sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]) (pr2fi g x z')"
                using def_expr_trm_app pr2_def_g pr2_to_ga by blast
              moreover have "os (asn_val x z') 1 \<^bold>0 0"
                using os.intros(2) by simp
              ultimately obtain sp where
                "os (asn_val x z') sp (trmApp \<lbrace>pridx_gridx g\<rbrace> [\<^bold>v0, \<^bold>v1]) (pr2fi g x z') \<and> os (asn_val x z') sp \<^bold>0 0"
                using encode_pridx_gridx by (metis os_mono nle_le)
              then have "os (asn_val x z') (Suc sp) (trmApp \<lbrace>pridx_gridx g\<rbrace> [\<^bold>v0, \<^bold>v1] \<^bold>= \<^bold>0) \<lbrace>False\<rbrace>"
                using pr2_val_g os.intros(6) by fastforce
              then show ?thesis by auto
            qed
            moreover have "\<exists>sp. os (asn_val x z') sp (\<^bold>S (\<^bold>v1)) (Suc z')"
              using os.intros(1, 3) by (metis asn_val_def zero_neq_one)
            ultimately have "\<exists>sp. os (asn_val x z') sp (unbounded_search_def (pridx_gridx g)) (Suc z')"
              unfolding unbounded_search_def_def comp_def_mu_def
              using os.intros(9) by (meson nle_le os_mono)
            then show ?case by simp
          next
            case (Suc i)
            assume ih: "i \<le> z' \<Longrightarrow> \<exists>sp. os (asn_val x (z' - i)) sp (unbounded_search_def (pridx_gridx g)) (Suc z')"
              and i_ineq: "Suc i \<le> z'"

            have ih_stmt: "\<exists>sp. os (asn_val x (z' - i)) sp (unbounded_search_def (pridx_gridx g)) (Suc z')"
              using ih i_ineq by simp

            have "\<exists>sp. os (asn_val x (z' - Suc i)) sp (trmApp \<lbrace>pridx_gridx g\<rbrace> [\<^bold>v0, \<^bold>v1] \<^bold>= \<^bold>0) \<lbrace>True\<rbrace>"
            proof -
              have "\<exists>sp. os (asn_val x (z' - Suc i)) sp (trmApp \<lbrace>pridx_gridx g\<rbrace> [\<^bold>v0, \<^bold>v1]) 0"
                using def_expr_trm_app[of "g" "x" "z' - Suc i"]
                  pr2_def_g pr2_to_ga[of "g"] pr2_val_g i_ineq encode_pridx_gridx
                by auto
              moreover have "os (asn_val x (z' - Suc i)) 1 \<^bold>0 0"
                using os.intros(2) by simp
              ultimately obtain sp where
                "os (asn_val x (z' - Suc i)) sp (trmApp \<lbrace>pridx_gridx g\<rbrace> [\<^bold>v0, \<^bold>v1]) 0 \<and> os (asn_val x (z' - Suc i)) sp \<^bold>0 0"
                using encode_pridx_gridx by (metis os_mono nle_le)
              then have "os (asn_val x (z' - Suc i)) (Suc sp) (trmApp \<lbrace>pridx_gridx g\<rbrace> [\<^bold>v0, \<^bold>v1] \<^bold>= \<^bold>0) \<lbrace>True\<rbrace>"
                using pr2_val_g os.intros(6) by (smt (verit, best))
              then show ?thesis by auto
            qed
            moreover have
              "\<exists>sp. os (asn_val x (z' - Suc i)) sp (trmApp (unbounded_search_code (pridx_gridx g)) [\<^bold>v\<^sub>0, \<^bold>S (\<^bold>v1)]) (Suc z')"
            proof -
              have "os (asn_val x (z' - Suc i)) 1 (\<^bold>v0) x"
                using os.intros(1) asn_val_def by simp
              moreover have "os (asn_val x (z' - Suc i)) 2 (\<^bold>S (\<^bold>v1)) (z' - i)"
                using os.intros(1, 3) asn_val_def
                by (metis (lifting) One_nat_def Suc_1 Suc_diff_le diff_Suc_Suc i_ineq old.nat.distinct(1))
              moreover have "app_valid (unbounded_search_code (pridx_gridx g)) [\<^bold>v0, \<^bold>S (\<^bold>v1)]"
                using gr2_defined_app_valid app_valid_def gr2_def_g mu_pridx_def by simp
              ultimately show ?thesis using dfns_usc os_trmApp ih_stmt by metis
            qed
            ultimately have "\<exists>sp. os (asn_val x (z' - (Suc i))) sp (unbounded_search_def (pridx_gridx g)) (Suc z')"
              unfolding unbounded_search_def_def comp_def_mu_def
              using os.intros(8) by (meson nle_le os_mono)
            then show ?case by simp
          qed
        qed
        then show ?thesis by (metis diff_diff_cancel diff_le_self)
      qed
      then have "\<exists>sp. os (asn_val x 0) sp (dfns ! (unbounded_search_code (pridx_gridx g))) (Suc z')"
        using dfns_usc by simp
      moreover have "os (asn_val x y) 1 (\<^bold>v0) x"
        using asn_val_def os.intros(1) by simp
      moreover have "os (asn_val x y) 1 (\<^bold>0) 0"
        using asn_val_def os.intros(2) by simp
      moreover have "app_valid (unbounded_search_code (pridx_gridx g)) [\<^bold>v0, \<^bold>0]"
        using gr2_defined_app_valid app_valid_def gr2_def_g mu_pridx_def by simp
      ultimately show "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z')"
        using dfns_g os_trmApp by metis
    qed

    show "gr2fi (mu_pridx g) x y = Suc z \<longleftrightarrow> (\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z))"
    proof
      show "gr2fi (mu_pridx g) x y = Suc z \<Longrightarrow> (\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z))"
        using first_direction by simp
    next
      show second_direction:
        "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z) \<Longrightarrow> gr2fi (mu_pridx g) x y = Suc z"
      proof -
        assume os_terminates: "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z)"
        then obtain sp_mu where
          "os (asn_val x y) (Suc sp_mu) (trmApp (unbounded_search_code (pridx_gridx g)) [\<^bold>v0, \<^bold>0]) (Suc z)"
          using dfns_g by (metis os_mono_Suc)
        moreover have "os (asn_val x y) sp_mu (\<^bold>v0) x"
        proof -
          have "os (asn_val x y) 1 (\<^bold>v0) x"
            using asn_val_def os.intros(1) by simp
          then show ?thesis
            by (metis One_nat_def calculation not_less_eq_eq os_appE os_mono os_step0)
        qed
        moreover have "os (asn_val x y) sp_mu \<^bold>0 0"
          using asn_val_def os.intros(2)
          by (metis calculation(2) bga.os_varE)
        ultimately have sp_mu_prop:
          "os (asn_val x 0) sp_mu (unbounded_search_def (pridx_gridx g)) (Suc z)"
          using os_app_inversion dfns_usc by fastforce

        have "\<exists>y. pr2fi g x y \<noteq> 0"
        proof (rule ccontr)
          assume "\<nexists>y. pr2fi g x y \<noteq> 0"
          then have "\<forall>y. \<exists>sp. os (asn_val x y) sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1]) 0"
            using pr2_def_g pr2_to_ga def_expr_trm_app by metis
          then have zero_true: "\<forall>y. \<exists>sp. os (asn_val x y) sp (trmApp \<lbrace>g\<rbrace> [\<^bold>v0, \<^bold>v1] \<^bold>= \<^bold>0) \<lbrace>True\<rbrace>"
            using os.intros(6)
            by (metis bga.tcmp_os bga.val_0 bga.val_eq_nzI tbool_eq tsat_eq tsat_osE)
          have "\<forall>i \<le> sp_mu. os (asn_val x i) (sp_mu - i) (unbounded_search_def (pridx_gridx g)) (Suc z)"
          proof (rule allI, rule impI)
            fix i
            show "i \<le> sp_mu \<Longrightarrow> os (asn_val x i) (sp_mu - i) (unbounded_search_def (pridx_gridx g)) (Suc z)"
            proof (induction i)
              case 0
              then show ?case using sp_mu_prop by simp
            next
              case (Suc i)
              assume ih: "i \<le> sp_mu \<Longrightarrow> os (asn_val x i) (sp_mu - i) (unbounded_search_def (pridx_gridx g)) (Suc z)"
                and i_ineq: "Suc i \<le> sp_mu"
              then have ih_stmt: "os (asn_val x i) (sp_mu - i) (unbounded_search_def (pridx_gridx g)) (Suc z)"
                by simp
              then have os_sp_mu_suci:
                "os (asn_val x i) (sp_mu - Suc i) (trmApp (unbounded_search_code (pridx_gridx g)) [\<^bold>v0, \<^bold>S (\<^bold>v1)]) (Suc z)"
                unfolding unbounded_search_def_def comp_def_mu_def
                using zero_true os_if_inversion
                by (metis Suc_diff_le diff_Suc_Suc encode_pridx_gridx i_ineq)
              then have "os (asn_val x i) (sp_mu - i) (trmApp (unbounded_search_code (pridx_gridx g)) [\<^bold>v0, \<^bold>S (\<^bold>v1)]) (Suc z)"
                using os_mono by simp
              moreover have "os (asn_val x i) (sp_mu - Suc i) (\<^bold>v0) x"
                using asn_val_def os_sp_mu_suci by (metis os.intros(1) os_appE)
              moreover have "os (asn_val x i) (sp_mu - Suc i) (\<^bold>S (\<^bold>v1)) (Suc i)"
                using asn_val_def os.intros(3)
                by (metis (lifting) length_Cons nth_Cons_0 os.intros(1) os_appE os_sp_mu_suci os_varE zero_less_Suc zero_neq_one)
              ultimately show "os (asn_val x (Suc i)) (sp_mu - Suc i) (unbounded_search_def (pridx_gridx g)) (Suc z)"
                using dfns_usc os_app_inversion bga.os_mono_Suc os_sp_mu_suci by fastforce
            qed
          qed
          then have "os (asn_val x sp_mu) 0 (unbounded_search_def (pridx_gridx g)) (Suc z)"
            by auto
          then show "False" by simp
        qed
        then obtain z' where z'_prop: "gr2fi (mu_pridx g) x y = Suc z'"
          by (simp add: gr2fi_pr2fi mu_pridx_def n2comp_mu_def)
        then have "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>mu_pridx g\<rbrace>) (Suc z')"
          using first_direction by simp
        then have "z = z'"
          using os_terminates os_single_valued
          by (metis nat.inject val_eq_nzI)
        then show "gr2fi (mu_pridx g) x y = Suc z"
          using z'_prop by simp
      qed
    qed
  qed
qed

lemma metacircular_cond:
  "pr2fi et_enc_pred_i = pr_eval.et_enc_pred \<Longrightarrow> gr2_ga_defined (mu_pridx et_enc_pred_i)
      \<Longrightarrow> pr2fi cpair_i = cpair \<Longrightarrow> pr2_ga_defined cpair_i
      \<Longrightarrow> pr2fi ei_i = (\<lambda>x y. cpy (pr_eval.ei_enc x y)) \<Longrightarrow> pr2_ga_defined ei_i
      \<Longrightarrow> \<forall>f::pridx. \<exists>t::trm. \<forall>x y. \<exists>sp. os (asn_val x y) sp t (pr2fi f x y)"
proof
  fix f :: pridx
  show "pr2fi et_enc_pred_i = pr_eval.et_enc_pred \<Longrightarrow> gr2_ga_defined (mu_pridx et_enc_pred_i)
      \<Longrightarrow> pr2fi cpair_i = cpair \<Longrightarrow> pr2_ga_defined cpair_i
      \<Longrightarrow> pr2fi ei_i = (\<lambda>x y. cpy (pr_eval.ei_enc x y)) \<Longrightarrow> pr2_ga_defined ei_i
      \<Longrightarrow> \<exists>t::trm. \<forall>x y. \<exists>sp. os (asn_val x y) sp t (pr2fi f x y)"
  proof -
    assume et_enc_pred_i_prop:"pr2fi et_enc_pred_i = pr_eval.et_enc_pred"
      and mu_et_enc_pred_i_def: "gr2_ga_defined (mu_pridx et_enc_pred_i)"
      and cpair_i_prop: "pr2fi cpair_i = cpair"
      and cpair_i_def: "pr2_ga_defined cpair_i"
      and ei_i_prop: "pr2fi ei_i = (\<lambda>x y. cpy (pr_eval.ei_enc x y))"
      and ei_i_def: "pr2_ga_defined ei_i"

    have eq_find_step: "gr2fi (mu_pridx et_enc_pred_i) = pr_eval.find_step"
      by (simp add: mu_pridx_def gr2fi_pr2fi n2comp_mu_def pr_eval.find_step_def et_enc_pred_i_prop)

    have mu_et_enc_pred_os: "\<And>(x::nat) (y::nat).
      \<exists>sp. os (asn_val \<lbrace>(f, x, y)\<rbrace> 0) sp (dfns ! \<lbrace>mu_pridx et_enc_pred_i\<rbrace>) (pr_eval.find_step \<lbrace>(f, x, y)\<rbrace> 0)"
    proof -
      fix x :: nat
      fix y :: nat
      obtain z where z_prop: "gr2fi (mu_pridx et_enc_pred_i) \<lbrace>(f, x, y)\<rbrace> 0 = Suc z"
        using eq_find_step pr_eval.find_step_not_0 not0_implies_Suc by presburger
      then have "\<exists>sp. os (asn_val \<lbrace>(f, x, y)\<rbrace> 0) sp (dfns ! \<lbrace>mu_pridx et_enc_pred_i\<rbrace>) (Suc z)"
        using mu_pridx_expressible mu_et_enc_pred_i_def
        by (simp add: gr2_ga_expressible_def)
      then show
        "\<exists>sp. bga.os dfns (asn_val \<lbrace>(f, x, y)\<rbrace> 0) sp (dfns ! \<lbrace>mu_pridx et_enc_pred_i\<rbrace>) (pr_eval.find_step \<lbrace>(f, x, y)\<rbrace> 0)"
        using z_prop eq_find_step by simp
    qed
    have cpair_os: "\<And>x y. \<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>cpair_i\<rbrace>) \<lbrace>(x, y)\<rbrace>"
    proof -
      fix x y
      have "\<lbrace>(x, y)\<rbrace> = pr2fi cpair_i x y"
        by (simp add: cpair_i_prop encode_prod_def)
      then show "\<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>cpair_i\<rbrace>) \<lbrace>(x, y)\<rbrace>"
        using bga.pr2_to_ga cpair_i_def unfolding bga.pr2_ga_expressible_def by fastforce
    qed
    have ei_i_os: "\<And>x y. \<exists>sp. os (asn_val x y) sp (dfns ! \<lbrace>ei_i\<rbrace>) (cpy (pr_eval.ei_enc x y))"
      using pr2_to_ga ei_i_def ei_i_prop
      unfolding pr2_ga_expressible_def
      by fastforce

    show "\<exists>t::trm. \<forall>x y. \<exists>sp. bga.os dfns (asn_val x y) sp t (pr2fi f x y)"
    proof
      (* the following term should be evaluate to the function f *)
      define t :: trm where
        "t \<equiv> trmApp \<lbrace>ei_i\<rbrace> [
            trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>n\<lbrace>f\<rbrace>, trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>v0, \<^bold>v1]],
            trmApp \<lbrace>mu_pridx et_enc_pred_i\<rbrace> [trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>n\<lbrace>f\<rbrace>, trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>v0, \<^bold>v1]], \<^bold>0]
          ]"
      show "\<forall>x y. \<exists>sp. os (asn_val x y) sp t (pr2fi f x y)"
      proof (rule allI)+
        fix x y
        have encode_fxy:
          "\<exists>sp. os (asn_val x y) sp (trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>n\<lbrace>f\<rbrace>, trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>v0, \<^bold>v1]]) \<lbrace>(f, x, y)\<rbrace>"
        proof -
          have "\<exists>sp. os (asn_val x y) sp (trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>v0, \<^bold>v1]) \<lbrace>(x, y)\<rbrace>"
            using cpair_os os_trmApp
            by (metis asn_val_def cpair_i_def bga.os.intros(1) bga.pr2_defined_app_valid zero_neq_one)
          moreover have "\<exists>sp. os (asn_val x y) sp (\<^bold>n\<lbrace>f\<rbrace>) \<lbrace>f\<rbrace>"
            by (meson bga.val_eq_nzE bga.val_num)
          moreover have "\<lbrace>(\<lbrace>f\<rbrace>, \<lbrace>(x, y)\<rbrace>)\<rbrace> = \<lbrace>(f, x, y)\<rbrace>"
            by (metis encode_prod_enc)
          moreover have "app_valid \<lbrace>cpair_i\<rbrace> [\<^bold>n\<lbrace>f\<rbrace>, trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>v0, \<^bold>v1]]"
            by (metis app_valid_def cpair_i_def pr2_defined_app_valid length_Cons)
          ultimately show ?thesis
            using cpair_os bga.os_trmApp by metis
        qed
        moreover have "\<exists>sp. bga.os dfns (asn_val x y) sp
          (trmApp \<lbrace>mu_pridx et_enc_pred_i\<rbrace> [trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>n\<lbrace>f\<rbrace>, trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>v0, \<^bold>v1]], \<^bold>0])
          (pr_eval.find_step \<lbrace>(f, x, y)\<rbrace> 0)"
        proof -
          have "dfns ! \<lbrace>mu_pridx et_enc_pred_i\<rbrace> =
            trmApp (unbounded_search_code (pridx_gridx et_enc_pred_i)) [\<^bold>v0, \<^bold>0]"
            using mu_et_enc_pred_i_def bga.gr2_ga_defined.simps
            unfolding mu_pridx_def
            by (smt (verit) bga.def_trmGR2.simps(7) bga.gr2_contains_definition_def)
          then have "dfn_arity 2 (dfns ! \<lbrace>mu_pridx et_enc_pred_i\<rbrace>)"
            by (simp add: dfn_arity_def trm0_def trmApp_def trm_fresh_def)
          then have "app_valid \<lbrace>mu_pridx et_enc_pred_i\<rbrace>
              [trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>n\<lbrace>f\<rbrace>, trmApp \<lbrace>cpair_i\<rbrace> [\<^bold>v\<^sub>0, \<^bold>v1]], \<^bold>0]"
            unfolding app_valid_def
            using mu_et_enc_pred_i_def gr2_ga_defined.simps gr2_contains_definition_def
            by (smt (verit) One_nat_def Suc_1 length_Cons list.size(3))
          then show ?thesis
            using mu_et_enc_pred_os encode_fxy bga.os_trmApp bga.os.intros(2) by blast
        qed
        ultimately show "\<exists>sp. os (asn_val x y) sp t (pr2fi f x y)"
          unfolding t_def
          using pr_eval.ei_find_step_eq ei_i_os os_trmApp
          by (metis app_valid_def ei_i_def bga.pr2_defined_app_valid length_Cons)
      qed
    qed
  qed
qed

*)

end (* context bga *)

end