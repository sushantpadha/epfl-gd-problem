(* Recursive enumerability formulated in terms of step functions *)
theory Step_Enumerable
  imports Step_Recursion
begin


subsection "Step function enumeration definitions"

(* step function enumeration: whether function f(x,y) yields Suc r
   for some value of step count y, possibly enumerating many results r *)
definition sfe :: "n2f \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sfe f x r \<equiv> \<exists>y. f x y = Suc r"

(* the set of results enumerated by a step function over all step counts y *)
definition sfes :: "n2f \<Rightarrow> nat \<Rightarrow> nat set" where
  "sfes f x \<equiv> {r. sfe f x r}"

(* the parallel composition of two step enumeration functions g and h,
   which enumerates all results that either g or h enumerates and only those *)
definition sfepar :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "sfepar g h x y \<equiv> if y mod 2 = 0 then g x (y div 2) else h x (y div 2)"

(* sfOnly f yields result r only when f returns r, otherwise yielding nothing *)
definition sfeonly :: "n2f \<Rightarrow> nat \<Rightarrow> n2f" where
  "sfeonly f r x y \<equiv> if f x y = Suc r then Suc r else 0"

(* sfeonly2 f g similarly returns r only if both f and g ever terminate with result r *)
definition sfeonly2 :: "n2f \<Rightarrow> n2f \<Rightarrow> nat \<Rightarrow> n2f" where
  "sfeonly2 f g r x y \<equiv> if f x (cpx y) = Suc r \<and> g x (cpy y) = Suc r then Suc r else 0"


subsection "Step function enumeration"

lemma sfeI: "f x y = Suc r \<Longrightarrow> sfe f x r" using sfe_def by blast
lemma sfeE: "sfe f x r \<Longrightarrow> (\<And>y. f x y = Suc r \<Longrightarrow> P) \<Longrightarrow> P" using sfe_def by blast

lemma sfes_memb: "r \<in> sfes f x \<longleftrightarrow> sfe f x r" using sfes_def by force

lemma sfes_empty_sfe: "sfes f x = {} \<longleftrightarrow> (\<nexists>r. sfe f x r)"
  by (simp add: sfes_def)

lemma sfes_empty_sfnt: "sfes f x = {} \<longleftrightarrow> sfnt f x"
  using not0_implies_Suc sfe_def sfes_def sfnt_def by fastforce

lemma sfes_subset_sng: "sfes f x \<subseteq> {a} \<longleftrightarrow> (\<forall>r. sfe f x r \<longrightarrow> r = a)"
  using sfes_memb by auto

lemma sfes_subset_upair: "sfes f x \<subseteq> {a,b} \<longleftrightarrow> (\<forall>r. sfe f x r \<longrightarrow> r = a \<or> r = b)"
  by (simp add: sfes_memb subset_iff)

lemma sfes_subset_binary: "sfes f x \<subseteq> {0,1} \<longleftrightarrow> (\<forall>r. sfe f x r \<longrightarrow> r \<le> 1)"
  by (simp add: le_Suc_eq sfes_subset_upair)

lemma sfes_sng_sfde: assumes r: "sfes f x = {r}" shows "sfde f x r"
proof -
  define y where "y \<equiv> LEAST y. f x y \<noteq> 0"
  have yne0: "f x y \<noteq> 0"
    by (metis (mono_tags, lifting) LeastI insert_not_empty r sfes_empty_sfnt sfnt_def y_def)
  then have "f x y = Suc r"
    by (metis not0_implies_Suc r sfeI sfes_memb singleton_iff)
  then have "sfd f x y r"
    using not_less_Least sfd_def y_def by auto
  then show ?thesis
    using sfde_def by auto
qed

lemma sfde_subset_sfes: "sfde f x r \<Longrightarrow> {r} \<subseteq> sfes f x"
  by (meson empty_subsetI insert_subset sfdeE sfeI sfes_memb)

lemma sfde_sflocked_sfes_sng: "sfde f x r \<Longrightarrow> sflocked f \<Longrightarrow> sfes f x = {r}"
  by (metis sfdeE sfe_def sfes_empty_sfnt sfes_subset_sng sflocked_unique sfnt_nex_sfde
      subset_singletonD)

(* XXX relate sfe to renp/rens *)


subsection "Parallel composition of step enumeration functions"

lemma sfepar_eq_g: "y = s*2 \<Longrightarrow> sfepar g h x y = g x s" by (simp add: sfepar_def)
lemma sfepar_eq_h: "y = Suc (s*2) \<Longrightarrow> sfepar g h x y = h x s" using sfepar_def by fastforce

lemma sfe_sfeparI1: "sfe g x r \<Longrightarrow> sfe (sfepar g h) x r" by (metis sfeE sfeI sfepar_eq_g)
lemma sfe_sfeparI2: "sfe h x r \<Longrightarrow> sfe (sfepar g h) x r" by (metis sfe_def sfepar_eq_h)

lemma sfe_sfepar_or: "sfe (sfepar g h) x r \<longleftrightarrow> sfe g x r \<or> sfe h x r"
  by (metis sfe_def sfe_sfeparI1 sfe_sfeparI2 sfepar_def)

lemma sfe_sfeparE: "sfe (sfepar g h) x r \<Longrightarrow> (sfe g x r \<Longrightarrow> P) \<Longrightarrow> (sfe h x r \<Longrightarrow> P) \<Longrightarrow> P"
  using sfe_sfepar_or by blast

(* key property: if either input function is nonterminating on parameter x,
   the parallel composition behaves like the other input function. *)
lemma sfepar_sfnt_sfdI1: "sfnt g x \<Longrightarrow> sfe (sfepar g h) x r \<longleftrightarrow> sfe h x r"
  using sfe_def sfe_sfepar_or sfnt_def by force
lemma sfepar_sfnt_sfdI2: "sfnt h x \<Longrightarrow> sfe (sfepar g h) x r \<longleftrightarrow> sfe g x r"
  by (metis sfe_sfeparE sfe_sfeparI1 sfepar_sfnt_sfdI1)

(* enumerated set relationships *)
lemma sfes_sfepar_subset1: "sfes g x \<subseteq> sfes (sfepar g h) x" using sfe_sfepar_or sfes_def by auto
lemma sfes_sfepar_subset2: "sfes h x \<subseteq> sfes (sfepar g h) x" using sfe_sfepar_or sfes_def by auto

lemma sfes_sfepar_membI1: "r \<in> sfes g x \<Longrightarrow> r \<in> sfes (sfepar g h) x" using sfes_sfepar_subset1 by auto
lemma sfes_sfepar_membI2: "r \<in> sfes h x \<Longrightarrow> r \<in> sfes (sfepar g h) x" using sfes_sfepar_subset2 by auto
lemma sfes_sfepar_memb_or: "r \<in> sfes (sfepar g h) x \<Longrightarrow> r \<in> sfes g x \<or> r \<in> sfes h x"
  by (simp add: sfe_sfepar_or sfes_memb)

(* the enumerated set of a parallel composition is the union of that of the input functions *)
lemma sfepar_sfes: "sfes (sfepar g h) x = sfes g x \<union> sfes h x"
proof (intro set_eqI)
  fix r
  show "(r \<in> sfes (sfepar g h) x) = (r \<in> sfes g x \<union> sfes h x)"
    by (simp add: sfe_sfepar_or sfes_def)
qed

lemma sfes_sfepar_subset_union: "sfes g x \<subseteq> G \<Longrightarrow> sfes h x \<subseteq> H \<Longrightarrow> sfes (sfepar g h) x \<subseteq> G \<union> H"
  using sfepar_sfes by blast


subsection "Constraining a step function to a particular result: sfeonly"

lemma sfe_sfeonlyI: "sfe f x r \<Longrightarrow> sfe (sfeonly f r) x r"
  by (simp add: sfe_def sfeonly_def)

lemma sfe_sfeonly_eq: "sfe (sfeonly f r) x r' \<Longrightarrow> r' = r"
  by (metis Zero_not_Suc nat.inject sfeE sfeonly_def)

lemma sfes_sfeonly_sng: "sfes (sfeonly f r) x = {r} \<longleftrightarrow> sfe f x r"
proof (intro iffI)
  show "sfes (sfeonly f r) x = {r} \<Longrightarrow> sfe f x r"
    by (metis Zero_not_Suc sfe_def sfes_memb sfeonly_def singletonI)
next
  show "sfe f x r \<Longrightarrow> sfes (sfeonly f r) x = {r}"
    using sfe_sfeonlyI sfe_sfeonly_eq sfes_memb by auto
qed

lemma sfes_sfeonly_empty: "sfes (sfeonly f r) x = {} \<longleftrightarrow> \<not>sfe f x r"
  by (simp add: sfe_def sfes_def sfeonly_def)

lemma sfes_sfeonly_subset: "sfes (sfeonly f r) x \<subseteq> {r}"
  by (simp add: sfes_sfeonly_empty sfes_sfeonly_sng subset_singleton_iff)

lemma sfd_sfeonly_r: "sfd (sfeonly f r) x y r' \<Longrightarrow> r = r'"
  by (metis nat.sel(2) nat.simps(3) sfd_def sfeonly_def)

lemma sfde_sfeonly_r: "sfde (sfeonly f r) x r' \<Longrightarrow> r = r'"
  using sfd_sfeonly_r sfde_def by blast

lemma sfde_sfeonly_iff: "sfde (sfeonly f r) x r \<longleftrightarrow> sfe f x r"
  using sfde_sfeonly_r sfes_empty_sfnt sfes_sfeonly_empty sfnt_nex_sfde by blast


subsection "Jointly result-constraining a pair of step functions: sfeonly2"

lemma sfe_sfeonly2I: assumes f: "sfe f x r" and g: "sfe g x r" shows "sfe (sfeonly2 f g r) x r"
proof -
  obtain fy where fy: "f x fy = Suc r" using f sfe_def by auto
  obtain gy where gy: "g x gy = Suc r" using g sfe_def by auto
  have "sfeonly2 f g r x \<langle>fy,gy\<rangle> = Suc r" by (simp add: sfeonly2_def fy gy)
  then show "sfe (sfeonly2 f g r) x r" by (simp add: sfeI)
qed

lemma sfe_sfeonly2_iff: "sfe (sfeonly2 f g r) x r \<longleftrightarrow> sfe f x r \<and> sfe g x r"
  by (metis Zero_not_Suc sfe_def sfe_sfeonly2I sfeonly2_def)

lemma sfe_sfeonly2_eq: "sfe (sfeonly2 f g r) x r' \<Longrightarrow> r' = r"
  by (metis Zero_not_Suc nat.inject sfeE sfeonly2_def)

lemma sfes_sfeonly2_sng: "sfes (sfeonly2 f g r) x = {r} \<longleftrightarrow> sfe f x r \<and> sfe g x r"
proof (intro iffI)
  show "sfes (sfeonly2 f g r) x = {r} \<Longrightarrow> sfe f x r \<and> sfe g x r"
    by (metis sfe_sfeonly2_iff sfes_memb singletonI)
next
  show "sfe f x r \<and> sfe g x r \<Longrightarrow> sfes (sfeonly2 f g r) x = {r}"
    using sfe_sfeonly2I sfe_sfeonly2_eq sfes_memb by auto
qed

lemma sfes_sfeonly2_empty: "sfes (sfeonly2 f g r) x = {} \<longleftrightarrow> \<not>(sfe f x r \<and> sfe g x r)"
  by (metis sfe_sfeonly2_eq sfe_sfeonly2_iff sfes_empty_sfe)

lemma sfes_sfeonly2_subset: "sfes (sfeonly2 f g r) x \<subseteq> {r}"
  by (simp add: sfe_sfeonly2_eq sfes_subset_sng)

lemma sfd_sfeonly2_r: "sfd (sfeonly2 f g r) x y r' \<Longrightarrow> r = r'"
  by (metis sfd_def sfeI sfe_sfeonly2_eq)

lemma sfde_sfeonly2_r: "sfde (sfeonly2 f g r) x r' \<Longrightarrow> r = r'"
  using sfd_sfeonly2_r sfde_def by blast

lemma sfde_sfeonly2_iff: "sfde (sfeonly2 f g r) x r \<longleftrightarrow> sfe f x r \<and> sfe g x r"
  by (meson sfdeE sfe_def sfe_sfeonly2_iff sfes_sfeonly2_sng sfes_sng_sfde)



subsection "Recursively enumerable predicates"

lemma renpI: "n2pr sf \<Longrightarrow> p = sfdomp sf \<Longrightarrow> renp p"
  using renp_def by auto

lemma renpE: "renp p \<Longrightarrow> (\<And>sf. n2pr sf \<Longrightarrow> p = sfdomp sf \<Longrightarrow> P) \<Longrightarrow> P"
  using renp_def by auto

lemma renp_exI: "n2pr sf \<Longrightarrow> \<forall>x. p x \<longleftrightarrow> (\<exists>y. sf x y \<noteq> 0) \<Longrightarrow> renp p"
proof -
  assume a1: "\<forall>x. p x = (\<exists>y. sf x y \<noteq> 0)"
  assume a2: "n2pr sf"
  have "\<forall>n. sfdomp sf n = p n"
    using a1 sfdomp_def by presburger
  then show ?thesis
    using a2 renpI by blast
qed

lemma renp_exE: "renp p \<Longrightarrow> (\<And>sf. n2pr sf \<Longrightarrow> \<forall>x. p x \<longleftrightarrow> (\<exists>y. sf x y \<noteq> 0) \<Longrightarrow> P) \<Longrightarrow> P"
  using renp_def sfdomp_def by force

(* introduction from a recursive enumeration function *)
lemma renp_recfI: "recf f \<Longrightarrow> \<forall>z. p z \<longleftrightarrow> Suc z \<in> range f \<Longrightarrow> renp p"
proof (elim recf_sfdE)
  fix sf
  assume p: "\<forall>z. p z = (Suc z \<in> range f)" and 
         pr: "n2pr sf" and sfl: "sflocked sf" and sfd: "\<forall>x. \<exists>y. sfd sf x y (f x)"
  define sf' where "sf' \<equiv> \<lambda>x y. \<lbrace>sf (cpx y) (cpy y) = Suc (Suc x)\<rbrace>"
  have pr': "n2pr sf'" by (auto simp: sf'_def pr)
  thm sfdomp_def
  have "\<And>x. p x = sfdomp sf' x"
  proof (intro iffI)
    fix x
    assume "p x"
    then obtain i where i: "f i = Suc x" using p by auto
    then obtain s where s: "sfd sf i s (Suc x)" by (metis sfd)
    then have "sf i s = Suc (Suc x)" by (simp add: sfd_def)
    then have "sf' x \<langle>i,s\<rangle> \<noteq> 0" using encode_bool_ne0 sf'_def by auto
    then show "sfdomp sf' x" using sfdomp_def by blast
  next
    fix x
    assume "sfdomp sf' x"
    then obtain i s where "sf' x \<langle>i,s\<rangle> \<noteq> 0" by (metis sfdomp_def cpair_inv)
    then have sfis: "sf i s = Suc (Suc x)" using encode_bool_ne0 sf'_def by force
    obtain y where "sfd sf i y (f i)" using sfd by auto
    then have "sf i y = Suc (f i)" by (simp add: sfd_def)
    then have "Suc x = f i" using sfis sfl sflocked_unique by blast
    then show "p x" by (simp add: p)
  qed
  then show "renp p"
    using pr' renpI by presburger
qed

(* elimination to a recursive enumeration function *)
lemma renp_recfE: "renp p \<Longrightarrow> (\<And>f. recf f \<Longrightarrow> \<forall>z. p z \<longleftrightarrow> Suc z \<in> range f \<Longrightarrow> P) \<Longrightarrow> P"
proof (elim renpE)
  fix sf
  assume h: "\<And>f. recf f \<Longrightarrow> \<forall>z. p z = (Suc z \<in> range f) \<Longrightarrow> P" and
         pr: "n2pr sf" and "p = sfdomp sf"
  then have p: "\<And>x. p x = (\<exists>y. sf x y \<noteq> 0)" using sfdomp_def by blast 
  define f where "f \<equiv> \<lambda>i. if sf (cpx i) (cpy i) \<noteq> 0 then Suc (cpx i) else 0"
  have rf: "recf f" by (intro recf_primrec1, unfold f_def, auto simp: pr)
  have pz: "\<forall>z. p z = (Suc z \<in> range f)"
  proof (intro allI iffI)
    fix z
    show "p z \<Longrightarrow> Suc z \<in> range f"
      by (metis cpair_cpx_simp cpair_cpy_simp f_def p rangeI)
  next
    fix z
    show "Suc z \<in> range f \<Longrightarrow> p z"
      using f_def p by auto
  qed
  from rf pz show "P" by (rule h)
qed

(* any recursive predicate is a recursively-enumerable predicate *)
lemma recp_renp: "recp p \<Longrightarrow> renp p"
proof (elim recp_sfdE)
  fix sf
  assume pr: "n2pr sf" and sfd: "\<forall>x. \<exists>y. sfd sf x y \<lbrace>p x\<rbrace>"
  define sf' where "sf' \<equiv> \<lambda>x y. \<lbrace>sflock sf x y = Suc \<lbrace>True\<rbrace>\<rbrace>"
  have pr': "n2pr sf'" using sf'_def pr by auto
  have "\<forall>x. p x = sfdomp sf' x"
  proof (intro allI iffI)
    fix x
    assume "p x"
    then obtain y where "sflock sf x y = Suc \<lbrace>True\<rbrace>"
      by (metis (full_types) sfd sfd_def sfd_sflock)
    then have "\<exists>y. sf' x y \<noteq> 0" using encode_bool_ne0 sf'_def by auto
    then show "sfdomp sf' x" using sfdompI by force
  next
    fix x
    assume "sfdomp sf' x"
    then obtain y where "sflock sf x y = Suc \<lbrace>True\<rbrace>"
      using encode_bool_ne0 sf'_def sfdomp_def by fastforce
    then show "p x"
      by (metis encode_eqE2 sfd sfd_mono_sfr sfr_def sfr_unique verit_comp_simplify1(2))
  qed
  then show "renp p"
    using pr' renp_def by auto
qed

(* recursively-enumerable predicates are closed under conjunction *)
lemma renp_conjI: "renp p \<Longrightarrow> renp q \<Longrightarrow> renp (\<lambda>n. p n \<and> q n)"
proof (elim renp_exE)
  fix sfp sfq
  assume prp: "n2pr sfp" and sfp: "\<forall>x. p x = (\<exists>y. sfp x y \<noteq> 0)" and 
         prq: "n2pr sfq" and sfq: "\<forall>x. q x = (\<exists>y. sfq x y \<noteq> 0)"
  define sf where "sf \<equiv> \<lambda>x y. \<lbrace>sflock sfp x y \<noteq> 0 \<and> sflock sfq x y \<noteq> 0\<rbrace>"
  have pr: "n2pr sf" using sf_def prp prq by auto
  have "\<forall>x. (p x \<and> q x) = sfdomp sf x"
  proof (intro allI iffI)
    fix x
    assume "p x \<and> q x"
    then obtain yp yq where yp: "sfp x yp \<noteq> 0" and yq: "sfq x yq \<noteq> 0" using sfp sfq by blast
    then have "sflock sfp x (max yp yq) \<noteq> 0 \<and> sflock sfq x (max yp yq) \<noteq> 0"
      by (meson max.cobounded1 max.cobounded2 sflock_mono_ne0 sflock_ne0)
    then have "sf x (max yp yq) \<noteq> 0"
      using encode_bool_ne0 sf_def by blast
    then show "sfdomp sf x" using sfdomp_def by auto
  next
    fix x
    assume "sfdomp sf x"
    then obtain y where "sflock sfp x y \<noteq> 0 \<and> sflock sfq x y \<noteq> 0"
      using encode_bool_ne0 sf_def sfdomp_def by auto
    then show "p x \<and> q x"
      by (metis sflock_pred0 sfp sfq)
  qed
  then show "renp (\<lambda>n. p n \<and> q n)"
    using pr renpI by auto
qed

(* recursively-enumerable predicates are closed under disjunction *)
lemma renp_disjI: "renp p \<Longrightarrow> renp q \<Longrightarrow> renp (\<lambda>n. p n \<or> q n)"
proof (elim renp_exE)
  fix sfp sfq
  assume prp: "n2pr sfp" and sfp: "\<forall>x. p x = (\<exists>y. sfp x y \<noteq> 0)" and 
         prq: "n2pr sfq" and sfq: "\<forall>x. q x = (\<exists>y. sfq x y \<noteq> 0)"
  define sf where "sf \<equiv> \<lambda>x y. \<lbrace>sflock sfp x y \<noteq> 0 \<or> sflock sfq x y \<noteq> 0\<rbrace>"
  have pr: "n2pr sf" using sf_def prp prq by auto
  have "\<forall>x. (p x \<or> q x) = (\<exists>y. sf x y \<noteq> 0)"
  proof (intro allI iffI)
    fix x
    show "p x \<or> q x \<Longrightarrow> \<exists>y. sf x y \<noteq> 0"
    proof (elim disjE)
      assume "p x"
      then obtain y where "sfp x y \<noteq> 0" using sfp by blast
      then show "\<exists>y. sf x y \<noteq> 0"  using encode_bool_ne0 sf_def sflock_ne0 by blast
    next
      assume "q x"
      then obtain y where "sfq x y \<noteq> 0" using sfq by blast
      then show "\<exists>y. sf x y \<noteq> 0"  using encode_bool_ne0 sf_def sflock_ne0 by blast
    qed
  next
    fix x
    assume "\<exists>y. sf x y \<noteq> 0"
    then obtain y where "sflock sfp x y \<noteq> 0 \<or> sflock sfq x y \<noteq> 0"
      using encode_bool_ne0 sf_def by blast
    then show "p x \<or> q x"
      by (metis sflock_pred0 sfp sfq)
  qed
  then show "renp (\<lambda>n. p n \<or> q n)"
    using pr renp_exI by auto
qed

(* recursively-enumerable predicates are closed under ordered pairing *)


subsection "Recursively-enumerable sets of natural numbers"

lemma rensI: "n2pr sf \<Longrightarrow> \<forall>x. x \<in> S \<longleftrightarrow> (\<exists>y. sf x y \<noteq> 0) \<Longrightarrow> rens S"
  by (simp add: renp_exI rens_def)

lemma rensE: "rens S \<Longrightarrow> (\<And>sf. n2pr sf \<Longrightarrow> \<forall>x. x \<in> S \<longleftrightarrow> (\<exists>y. sf x y \<noteq> 0) \<Longrightarrow> P) \<Longrightarrow> P"
  using renp_exE rens_def by auto

lemma recs_rens: "recs S \<Longrightarrow> rens S"
  by (simp add: recp_renp recs_def rens_def)

(* recursively-enumerable predicates are closed under intersection *)
lemma rens_inter: "rens A \<Longrightarrow> rens B \<Longrightarrow> rens (A \<inter> B)"
proof -
  assume A: "rens A" and B: "rens B"
  then have "renp (\<lambda>n. n \<in> A \<and> n \<in> B)" by (intro renp_conjI, auto simp: rens_def)
  then show "rens (A \<inter> B)" by (simp add: rens_def)
qed

(* recursively-enumerable predicates are closed under union *)
lemma rens_union: "rens A \<Longrightarrow> rens B \<Longrightarrow> rens (A \<union> B)"
proof -
  assume A: "rens A" and B: "rens B"
  then have "renp (\<lambda>n. n \<in> A \<or> n \<in> B)" by (intro renp_disjI, auto simp: rens_def)
  then show "rens (A \<union> B)" by (simp add: rens_def)
qed


end