section "Semantic completeness of basic grounded arithmetic (BGA)"

theory BGA_Complete
  imports BGA_Semantics
begin

context bga
begin


subsection "Substitution maps from assignments"

(* a substitution map derived from an assignment yields substitutions in BGA syntax *)
lemma subm_istm_asn_subm: "subm_istm (asn_subm A)"
  by (simp add: asn_subm_def subm_istm_def)

lemma asn_subm_asn2: "asn_subm (asn2 (Suc i) (Suc j)) = [0 \<mapsto> \<^bold>ni, 1 \<mapsto> \<^bold>nj]"
proof -
  have "\<And>v. asn_subm (asn2 (Suc i) (Suc j)) v = [0 \<mapsto> \<^bold>ni, 1 \<mapsto> \<^bold>nj] v"
    by (simp add: asn0_def asn2_def asn_subm_nvnat asn_subm_vnat vnatn_natv)
  then show ?thesis by auto
qed

lemma asn_subm_asn0: "asn_subm A\<^sub>0 = empty"
  using asn0_def asn_subm_nvnat by auto


subsection "From operational-semantic valuation to unconditional provability"

(* XXX in retrospect, this proof could be simplified by abstracting from 'pui'
   to a provability predicate that hides the proof length *)

(* any term t that semantically reduces to result r under assignment A
   may be proven equal to the numeral for r under a substution derived from A. *)
lemma os_istm_pui: "os A s t r \<Longrightarrow> istm t
                      \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> t)) (tmNum r))"
proof (induction rule: os.induct)
  (* variables: can never reduce under the null assignment *)
  fix A i r sp
  show "A i = Suc r \<Longrightarrow>
       istm (trmVar i) \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> trmVar i)) (tmNum r))"
    using asn_subm_def fmNat_def pui_nat_num subm_trm_var_Some tm_of_trm_num vnatn_natv
    by force
next
  (* the constant zero *)
  fix A sp
  show "istm \<^bold>0 \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> \<^bold>0)) (tmNum 0))"
    using bga.pui_0I fmNat_def by auto
next
  (* successor *)
  fix A sp a ra
  show "(istm a \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum ra))) \<Longrightarrow>
       istm (\<^bold>S a) \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> (\<^bold>S a))) (tmNum (Suc ra)))"
    by (metis tmNum.simps(2) istm_subm istm_suc pui_suc_eqI subm_istm_asn_subm tm_of_trm_suc
        trmSuc_subm)
next
  (* predecessor *)
  fix A sp a ra
  show "(istm a \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum (Suc ra)))) \<Longrightarrow>
       istm (\<^bold>P a) \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> (\<^bold>P a))) (tmNum ra))"
    using istm_pred istm_subm pui_predI subm_istm_asn_subm tm_of_trm_pred by fastforce
next
  (* equals: not a BGA term *)
  fix A sp a na b nb
  show "istm (a \<^bold>= b) \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> (a \<^bold>= b))) (tmNum \<lbrace>(na::nat) = nb\<rbrace>))"
    by (metis bga.fm_to_trm.simps(1) fm_to_trm_oprtp tm_to_of_trm tm_to_trm_oprtp tp.simps(1)
        trmEq_def)
next
  (* equals: not a BGA term *)
  fix A sp a na b nb
  show "istm (a \<^bold>\<noteq> b) \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> (a \<^bold>\<noteq> b))) (tmNum \<lbrace>(na::nat) \<noteq> nb\<rbrace>))"
    by (metis fm_to_trm.simps(2) tp.distinct(1) fm_to_trm_oprtp tm_to_of_trm tm_to_trm_oprtp
        trmNe_def)
next
  (* if-zero-else: zero case *)
  fix A sp c a ra b
  assume ihc: "istm c \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c)) (tmNum 0))" and
         iha: "istm a \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum ra))" and
         i: "istm (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
  have "istm c" using i istm_ifz by auto
  then obtain lc where "pui lc (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c)) (tmNum 0))"
    using ihc by blast
  then have pc: "pui lc (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c)) tm0)" by simp
  have "istm a" using i istm_ifz by auto
  then obtain la where pa: "pui la (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum ra))"
    using iha by blast
  then obtain ln where pn: "pui ln (fmNat (tm_of_trm (asn_subm A \<downharpoonright> a)))"
    using pui_eq_nat by blast

  define l where "l \<equiv> max lc ln"
  have pc: "pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c)) tm0)"
    using bga.pui_mono l_def max.cobounded1 pc by blast
  have pn: "pui l (fmNat (tm_of_trm (asn_subm A \<downharpoonright> a)))"
    using bga.pui_mono l_def max.cobounded2 pn by blast
  have pi: "pui (Suc l) (fmEq (tmIfz (tm_of_trm (asn_subm A \<downharpoonright> c))
                                      (tm_of_trm (asn_subm A \<downharpoonright> a)) (tm_of_trm (asn_subm A \<downharpoonright> b)))
                               (tm_of_trm (asn_subm A \<downharpoonright> a)))"
    by (simp add: pui_ifzI1 pc pn)

  define l' where "l' \<equiv> max (Suc l) la"
  have pi: "pui l' (fmEq (tmIfz (tm_of_trm (asn_subm A \<downharpoonright> c))
                                 (tm_of_trm (asn_subm A \<downharpoonright> a)) (tm_of_trm (asn_subm A \<downharpoonright> b)))
                          (tm_of_trm (asn_subm A \<downharpoonright> a)))"
    using bga.pui_mono l'_def max.cobounded1 pi by blast
  have pa: "pui l' (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum ra))"
    using bga.pui_mono l'_def max.cobounded2 pa by blast
  then have "pui (Suc l') (fmEq (tmIfz (tm_of_trm (asn_subm A \<downharpoonright> c))
                                        (tm_of_trm (asn_subm A \<downharpoonright> a)) (tm_of_trm (asn_subm A \<downharpoonright> b)))
                                 (tmNum ra))"
    using pi pui_eq_trans by auto
  then have "pui (Suc l') (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c \<^bold>\<zero>\<^bold>? asn_subm A \<downharpoonright> a \<^bold>: asn_subm A \<downharpoonright> b)) (tmNum ra))"
    using i istm_ifz istm_subm subm_istm_asn_subm tm_of_trm_ifz by force
  then show "\<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b))) (tmNum ra))" by auto
next
  (* if-zero-else: nonzero case *)
  fix A sp c a ra b rb n
  assume ihc: "istm c \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c)) (tmNum (Suc n)))" and
         ihb: "istm b \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> b)) (tmNum rb))" and
         i: "istm (c \<^bold>\<zero>\<^bold>? a \<^bold>: b)"
  have "istm c" using i istm_ifz by auto
  then obtain lc where "pui lc (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c)) (tmNum (Suc n)))"
    using ihc by blast
  then obtain lc' where lc': "pui lc' (fmNe (tm_of_trm (asn_subm A \<downharpoonright> c)) tm0)"
    using bga.pui_eq_suc_ne0 by force
  have "istm b" using i istm_ifz by auto
  then obtain lb where pa: "pui lb (fmEq (tm_of_trm (asn_subm A \<downharpoonright> b)) (tmNum rb))"
    using ihb by blast
  then obtain ln where pn: "pui ln (fmNat (tm_of_trm (asn_subm A \<downharpoonright> b)))"
    using pui_eq_nat by blast

  define l where "l \<equiv> max lc' ln"
  have pc: "pui l (fmNe (tm_of_trm (asn_subm A \<downharpoonright> c)) tm0)"
    using lc' bga.pui_mono l_def max.cobounded1 by blast
  have pn: "pui l (fmNat (tm_of_trm (asn_subm A \<downharpoonright> b)))"
    using bga.pui_mono l_def max.cobounded2 pn by blast
  have pi: "pui (Suc l) (fmEq (tmIfz (tm_of_trm (asn_subm A \<downharpoonright> c))
                                      (tm_of_trm (asn_subm A \<downharpoonright> a)) (tm_of_trm (asn_subm A \<downharpoonright> b)))
                               (tm_of_trm (asn_subm A \<downharpoonright> b)))"
    by (simp add: pui_ifzI2 pc pn)

  define l' where "l' \<equiv> max (Suc l) lb"
  have pi: "pui l' (fmEq (tmIfz (tm_of_trm (asn_subm A \<downharpoonright> c))
                                 (tm_of_trm (asn_subm A \<downharpoonright> a)) (tm_of_trm (asn_subm A \<downharpoonright> b)))
                          (tm_of_trm (asn_subm A \<downharpoonright> b)))"
    using bga.pui_mono l'_def max.cobounded1 pi by blast
  have pb: "pui l' (fmEq (tm_of_trm (asn_subm A \<downharpoonright> b)) (tmNum rb))"
    using bga.pui_mono l'_def max.cobounded2 pa by blast
  then have "pui (Suc l') (fmEq (tmIfz (tm_of_trm (asn_subm A \<downharpoonright> c))
                                        (tm_of_trm (asn_subm A \<downharpoonright> a)) (tm_of_trm (asn_subm A \<downharpoonright> b)))
                                 (tmNum rb))"
    using pi pui_eq_trans by auto
  then have "pui (Suc l') (fmEq (tm_of_trm (asn_subm A \<downharpoonright> c \<^bold>\<zero>\<^bold>? asn_subm A \<downharpoonright> a \<^bold>: asn_subm A \<downharpoonright> b)) (tmNum rb))"
    using i istm_ifz istm_subm subm_istm_asn_subm tm_of_trm_ifz by force
  then show "\<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> (c \<^bold>\<zero>\<^bold>? a \<^bold>: b))) (tmNum rb))" by auto
next
  (* function application *)
  fix d c A sp a ra b rb r
  assume d: "dfn_is d 2 c" and 
         iha: "istm a \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum ra))" and
         ihb: "istm b \<Longrightarrow> \<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> b)) (tmNum rb))" and
         ihc: "istm c \<Longrightarrow>
               \<exists>l. pui l (fmEq (tm_of_trm (asn_subm (asn2 (Suc ra) (Suc rb)) \<downharpoonright> c)) (tmNum r))" and
         i: "istm (d\<^bold>[a, b\<^bold>])"
  have ia: "istm a" using bga.istm_app2 i by auto
  then obtain la where pa: "pui la (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum ra))"
    using iha by blast
  have ib: "istm b" using bga.istm_app2 i by auto
  then obtain lb where pb: "pui lb (fmEq (tm_of_trm (asn_subm A \<downharpoonright> b)) (tmNum rb))"
    using ihb by blast
  have ic: "istm c" using d bga.dfn_is_istm by auto
  then obtain lr where pr: "pui lr (fmEq (tm_of_trm ([0 \<mapsto> \<^bold>nra, 1 \<mapsto> \<^bold>nrb] \<downharpoonright> c)) (tmNum r))"
    using asn_subm_asn2 ihc by presburger

  (* apply the function on concrete numerals *)
  from d have ds: "dfn_sub2p d (\<^bold>nra) (\<^bold>nrb) ([0 \<mapsto> \<^bold>nra, 1 \<mapsto> \<^bold>nrb] \<downharpoonright> c)"
    using dfn_sub2pI by force
  then have td: "tm_dfn_sub2p d (tmNum ra) (tmNum rb) (tm_of_trm ([0 \<mapsto> \<^bold>nra, 1 \<mapsto> \<^bold>nrb] \<downharpoonright> c))"
    by (metis ic asn_subm_asn2 bga.tm_dfn_sub2p_def istmE istm_subm subm_istm_asn_subm
        tm_of_to_trm tm_to_trm_num)
  obtain lan where pan: "pui lan (fmNat (tmNum ra))" using pui_nat_num by auto
  obtain lbn where pbn: "pui lbn (fmNat (tmNum rb))" using pui_nat_num by auto
  define l' where "l' \<equiv> max lr (max lan lbn)"
  have pr': "pui l' (fmEq (tm_of_trm ([0 \<mapsto> \<^bold>nra, 1 \<mapsto> \<^bold>nrb] \<downharpoonright> c)) (tmNum r))"
    using l'_def max.cobounded1 pr pui_mono by blast
  have pan': "pui l' (fmNat (tmNum ra))"
    by (metis l'_def max.cobounded1 max.cobounded2 pan pui_mono)
  have pbn': "pui l' (fmNat (tmNum rb))"
    by (metis l'_def max.cobounded2 pbn pui_mono)
  have pr': "pui (Suc l') (fmEq (tmApp2 d (tmNum ra) (tmNum rb)) (tmNum r))"
    using pan' pbn' pui_app2I pr' td by blast

  (* substitute the first argument *)
  define la' where "la' \<equiv> max la (Suc l')"
  obtain ia where fa: "fresh ia (tm_of_trm (asn_subm A \<downharpoonright> a))"
    using fresh_tm_iff fresh_trm_ex by blast
  have pa': "pui la' (fmEq (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum ra))"
    using bga.pui_mono la'_def max.cobounded1 pa by blast
  have "pui la' (fmEq (tmApp2 d (tmNum ra) (tmNum rb)) (tmNum r))"
    by (metis la'_def max.cobounded2 pr' pui_mono)
  then have "pui la' ([ia\<Zpinj>tmNum ra] fmEq (tmApp2 d (tmVar ia) (tmNum rb)) (tmNum r))"
    by (simp add: fresh_tmNum sub1_tmVar_eq sub1_tm_fresh_eq)
  then have pra: "pui (Suc (Suc la')) ([ia\<Zpinj>tm_of_trm (asn_subm A \<downharpoonright> a)] 
                                        fmEq (tmApp2 d (tmVar ia) (tmNum rb)) (tmNum r))"
    using pa' pui_eq_subsym by blast
  then have pra: "pui (Suc (Suc la')) (fmEq (tmApp2 d (tm_of_trm (asn_subm A \<downharpoonright> a)) 
                                             (tmNum rb)) (tmNum r))"
    by (simp add: fresh_tmNum sub1_tmVar_eq sub1_tm_fresh_eq)

  (* substitute the second argument *)
  define lb' where "lb' \<equiv> max lb (Suc (Suc la'))"
  obtain ib where fa: "fresh ib (tm_of_trm (asn_subm A \<downharpoonright> a))" and
                  fb: "fresh ib (tm_of_trm (asn_subm A \<downharpoonright> b))"
    using fresh_tm_iff fresh_trm_ex2 by blast
  have pb': "pui lb' (fmEq (tm_of_trm (asn_subm A \<downharpoonright> b)) (tmNum rb))"
    using bga.pui_mono lb'_def max.cobounded1 pb by blast
  have "pui lb' (fmEq (tmApp2 d (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmNum rb)) (tmNum r))"
    using bga.pui_mono lb'_def max.cobounded2 pra by blast
  then have "pui lb' ([ib\<Zpinj>tmNum rb] fmEq (tmApp2 d (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmVar ib)) (tmNum r))"
    by (simp add: fa fresh_tmNum sub1_tmVar_eq sub1_tm_fresh_eq)
  then have "pui (Suc (Suc lb')) ([ib\<Zpinj>tm_of_trm (asn_subm A \<downharpoonright> b)]
                                   fmEq (tmApp2 d (tm_of_trm (asn_subm A \<downharpoonright> a)) (tmVar ib)) (tmNum r))"
    using bga.pui_eq_subsym pb' by blast
  then have "pui (Suc (Suc lb')) (fmEq (tmApp2 d (tm_of_trm (asn_subm A \<downharpoonright> a)) (tm_of_trm (asn_subm A \<downharpoonright> b))) (tmNum r))"
    by (simp add: fa fresh_tmNum sub1_tmVar_eq sub1_tm_fresh_eq)
  then have "pui (Suc (Suc lb')) (fmEq (tm_of_trm (asn_subm A \<downharpoonright> d\<^bold>[a, b\<^bold>])) (tmNum r))"
    by (simp add: ia ib istm_subm subm_istm_asn_subm tm_of_trm_app2)
  then show "\<exists>l. pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> d\<^bold>[a, b\<^bold>])) (tmNum r))" by auto
qed

(* semantic completeness of BGA:
   any formula f that is semantically true is provably true in the BGA proof system *)
lemma os_isfm_pui: "os A s t \<lbrace>True\<rbrace> \<Longrightarrow> isfm t \<Longrightarrow> \<exists>l. pui l (fm_of_trm (asn_subm A \<downharpoonright> t))"
proof (elim isfmE)
  fix f
  assume os: "os A s t \<lbrace>True\<rbrace>" and f: "t = fm_to_trm f"
  have sat: "tsat A t" using os tsat_os by auto
  show "\<exists>l. pui l (fm_of_trm (asn_subm A \<downharpoonright> t))"
  proof (cases f)
    fix x y
    assume eq: "f = fmEq x y"
    then have "tsat A (tm_to_trm x \<^bold>= tm_to_trm y)" using f sat trmEq_def by auto
    then obtain r sx sy where sx: "os A sx (tm_to_trm x) r" and sy: "os A sy (tm_to_trm y) r"
      by (meson tbool_eqE tcmp_osE tsat_eqE val_eqE)

    obtain lx where px: "pui lx (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x)) (tmNum r))"
      using istmI os_istm_pui sx by presburger
    obtain ly where py: "pui ly (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm y)) (tmNum r))"
      using istmI os_istm_pui sy by presburger
    define l where "l \<equiv> max lx ly"
    have px': "pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x)) (tmNum r))"
      using bga.pui_mono l_def max.cobounded1 px by blast
    have py': "pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm y)) (tmNum r))"
      using bga.pui_mono l_def max.cobounded2 py by blast
    have "pui (Suc (Suc l)) (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x)) (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm y)))"
      by (meson pui_eq_sym pui_eq_trans pui_mono_suc px' py')
    then have "pui (Suc (Suc l)) (fm_of_trm (asn_subm A \<downharpoonright> t))"
      using eq f subm_fmEq subm_fm_def subm_istm_asn_subm subm_tm_def by force
    then show "\<exists>l. pui l (fm_of_trm (asn_subm A \<downharpoonright> t))" by auto
  next
    fix x y
    assume ne: "f = fmNe x y"
    then have sat: "tsat A (tm_to_trm x \<^bold>\<noteq> tm_to_trm y)" using f sat trmNe_def by auto
    obtain rx sx where sx: "os A sx (tm_to_trm x) rx"
      by (meson sat tbool_neE tbool_or tcmp_osE)
    obtain ry sy where sy: "os A sy (tm_to_trm y) ry"
      by (meson sat tbool_neE tbool_or tcmp_osE)
    have rne: "rx \<noteq> ry"
      by (metis sat sx sy tsat_neE val_eq_nzI)

    obtain ln where pn: "pui ln (fmNe (tmNum rx) (tmNum ry))"
      using pui_ne_num rne by blast
    obtain lx where px: "pui lx (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x)) (tmNum rx))"
      using istmI os_istm_pui sx by presburger
    obtain ly where py: "pui ly (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm y)) (tmNum ry))"
      using istmI os_istm_pui sy by presburger
    define l where "l \<equiv> max ln (max lx ly)"
    have pn': "pui l (fmNe (tmNum rx) (tmNum ry))"
      using bga.pui_mono l_def max.cobounded1 pn by blast
    have px': "pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x)) (tmNum rx))"
      by (metis bga.pui_mono l_def max.cobounded2 max_def px)
    have py': "pui (Suc (Suc l)) (fmEq (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm y)) (tmNum ry))"
      by (metis bga.pui_eq_sym bga.pui_mono l_def max.cobounded2 py)

    obtain i where fa: "fresh i (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x))" and
                   fb: "fresh i (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm y))"
      using fresh_tm_iff fresh_trm_ex2 by blast
    have "pui l ([i\<Zpinj>tmNum rx] fmNe (tmVar i) (tmNum ry))"
      by (simp add: fresh_tmNum pn' sub1_tmVar_eq sub1_tm_fresh_eq)
    then have "pui (Suc (Suc l)) ([i\<Zpinj>tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x)] fmNe (tmVar i) (tmNum ry))"
      using bga.pui_eq_subsym px' by blast
    then have "pui (Suc (Suc l)) (fmNe (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x)) (tmNum ry))"
      by (simp add: fresh_tmNum sub1_tmVar_eq sub1_tm_fresh_eq)
    then have "pui (Suc (Suc (Suc (Suc l)))) (fmNe (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm x))
                                                    (tm_of_trm (asn_subm A \<downharpoonright> tm_to_trm y)))"
      using pui_eq_sym pui_ne_trans pui_mono_suc py' by blast
    then show "\<exists>l. pui l (fm_of_trm (asn_subm A \<downharpoonright> t))"
      using f ne subm_fmNe subm_fm_def subm_istm_asn_subm subm_tm_def by auto
  qed
qed


subsection "Completeness in terms of BGA inferences in the generic syntax"

lemma os_istm_entails:
  assumes os: "os A s t r" and t: "istm t"
  shows "\<emptyset> \<turnstile> (asn_subm A \<downharpoonright> t) \<^bold>= \<^bold>nr"
proof -
  obtain l where "pui l (fmEq (tm_of_trm (asn_subm A \<downharpoonright> t)) (tmNum r))"
    using os os_istm_pui t by blast
  then have "\<emptyset> \<turnstile> fm_to_trm (fmEq (tm_of_trm (asn_subm A \<downharpoonright> t)) (tmNum r))"
    by (metis bga.pui_entails emptyset_fset_def)
  then show "\<emptyset> \<turnstile> (asn_subm A \<downharpoonright> t) \<^bold>= \<^bold>nr"
    by (simp add: istm_subm subm_istm_asn_subm t tm_to_of_trm tm_to_trm_num
        trm_eq_prim.trmEq_def)
qed

lemma os_isfm_entails:
  assumes os: "os A s t \<lbrace>True\<rbrace>" and t: "isfm t"
  shows "\<emptyset> \<turnstile> (asn_subm A \<downharpoonright> t)"
proof -
  obtain l where "pui l (fm_of_trm (asn_subm A \<downharpoonright> t))"
    using os os_isfm_pui t by blast
  then show "\<emptyset> \<turnstile> (asn_subm A \<downharpoonright> t)"
    by (metis emptyset_fset_def fm_to_of_trm isfm_subm pui_entails subm_istm_asn_subm t)
qed

(* BGA is semantically complete *)
sublocale model_complete isfm entails val vtrue
proof (unfold_locales)
  fix c
  assume sat: "\<forall>A. tsat A c" and wf: "isfm c"
  then have "tsat A\<^sub>0 c" by simp
  then have "\<emptyset> \<turnstile> asn_subm A\<^sub>0 \<downharpoonright> c"
    using bga.tsat_os local.wf os_isfm_entails by blast
  then show "\<emptyset> \<turnstile> c"
    by (simp add: asn_subm_asn0 subm_trm_empty)
qed

(* completeness makes it easy to discharge sets of true hypotheses *)
sublocale entails_dishyps entails
proof (unfold_locales)
  fix \<Gamma> c
  assume c: "\<Gamma> \<turnstile> c" and h: "\<forall>h|\<in>|\<Gamma>. \<emptyset> \<turnstile> h"
  have "\<forall>h|\<in>|\<Gamma>. tsat A\<^sub>0 h" using entails_tsat_asn0 h by blast
  then have "tsat A\<^sub>0 c"
    by (meson c hsatI jt_def prf_derives.entails_containsE pt.valid_preserves_truth ptE)
  then show "\<emptyset> \<turnstile> c"
    using c model_complete pd.entails_wff tsat_asn0 by blast
qed

end

end