(* Universal recursive computation via step functions using metacircular evaluation *)
theory Step_Universal
  imports Step_Recursion Metacircular
begin

subsection "Universal function evaluators"

(* a 1-argument general-recursive evaluator for primitive-recursive functions *)
definition pr2fi1 :: "nat \<Rightarrow> nat" where
  "pr2fi1 fxy \<equiv> pr2fi (decode (pridxcode (cpx fxy)) :: pridx) (cpx (cpy fxy)) (cpy (cpy fxy))"

lemma pr2fi1_pr2fi: "pr2fi1 \<langle>\<lbrace>f :: pridx\<rbrace>,x,y\<rangle> = pr2fi f x y"
  by (simp add: decode_encode pr2fi1_def pridxcode_def)

lemma pr2fi1_niscode: "\<not> iscode (f::pridx) fc \<Longrightarrow> pr2fi1 \<langle>fc,x,y\<rangle> = 0"
proof -
  assume "\<not> iscode (f::pridx) fc"
  then have "pridxcode fc = \<lbrace>prInit rInit0\<rbrace>" by (simp add: pridxcode_eq_niscode)
  then show "pr2fi1 \<langle>fc,x,y\<rangle> = 0" by (simp add: decode_encode pr2fi1_def)
qed

lemma recf_pr2fi1: "recf pr2fi1"
proof -
  define g where "g \<equiv> \<lambda>f x y s. if pr_eval.et f x y s then Suc (pr_eval.er f x y s) else 0"
  define sg where "sg \<equiv> \<lambda>fxy s. g (decode (pridxcode (cpx fxy))) (cpx (cpy fxy)) (cpy (cpy fxy)) s"
  have prsg: "n2pr sg"
    by (auto simp: g_def sg_def encode_decode
             intro!: pr_eval.n2pr_etI pr_eval.n2pr_er_encI pr_eval.n2pr_erI)
  have "\<forall>fxy. \<exists>s. sfd sg fxy s (pr2fi1 fxy)"
  proof (intro allI)
    fix fxy
    define f where "f \<equiv> decode (pridxcode (cpx fxy)) :: pridx"
    define x where "x \<equiv> cpx (cpy fxy)"
    define y where "y \<equiv> cpy (cpy fxy)"
    obtain s where s_et: "pr_eval.et f x y s" and s_least: "s = (LEAST s. pr_eval.et f x y s)"
      by (metis LeastI pr_eval.et_live)
    then have "g f x y s = Suc (pr2fi f x y)"
      using g_def pr_eval.er_safe by auto
    then have eqs: "sg fxy s = Suc (pr2fi1 fxy)"
      by (simp add: f_def pr2fi1_def sg_def x_def y_def)
    have lts: "\<forall>s'<s. sg fxy s' = 0"
      using f_def g_def not_less_Least s_least sg_def x_def y_def by auto
    have "sfd sg fxy s (pr2fi1 fxy)"
      by (simp add: eqs lts prsg sfd_def)
    then show "\<exists>s. sfd sg fxy s (pr2fi1 fxy)"
      by auto
  qed
  then show "recf pr2fi1"
    using prsg recf_sfdI by auto
qed

(* the evaluation of arbitrary primitive-recursive function (f x) is general recursive *)
lemma recf_pr2fiI [intro!]:
  assumes rf: "recf (\<lambda>x. \<lbrace>f x\<rbrace>)" and ra: "recf a" and rb: "recf b"
  shows "recf (\<lambda>x. pr2fi (f x) (a x) (b x))"
proof -
  have "recf (\<lambda>x. pr2fi1 \<langle>\<lbrace>f x\<rbrace>,a x,b x\<rangle>)"
    by (metis n2pr_cpair ra rb recf_compI recf_comp_subs recf_pr2fi1 rf)
  then show "recf (\<lambda>x. pr2fi (f x) (a x) (b x))"
    by (simp add: pr2fi1_pr2fi)
qed


(* step function function application condition: a primitive-recursive predicate that tests
   whether step count s is large enough to verify that f(x) decides eventually on result r *)
definition sfappc :: "pridx \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sfappc f x r ys \<equiv> (\<forall>z\<le>cpx ys. pr_eval.et f x z (cpy ys)) \<and>
                     (\<forall>z<cpx ys. pr_eval.er f x z (cpy ys) = 0) \<and> 
                     pr_eval.er f x (cpx ys) (cpy ys) = Suc r"

lemma n2pr_sfappcI [intro!]: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr a \<Longrightarrow> n2pr r \<Longrightarrow> n2pr s
                              \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>sfappc (f x y) (a x y) (r x y) (s x y)\<rbrace>)"
  by (unfold sfappc_def, auto intro!: pr_eval.n2pr_etI pr_eval.n2pr_erI)

lemma sfappcI: "\<forall>z\<le>y. pr_eval.et f x z s \<Longrightarrow> \<forall>z<y. pr_eval.er f x z s = 0 \<Longrightarrow>
                pr_eval.er f x y s = Suc r \<Longrightarrow> sfappc f x r \<langle>y,s\<rangle>" by (simp add: sfappc_def)

lemma sfappc_etE: "sfappc f x r ys \<Longrightarrow> z \<le> cpx ys \<Longrightarrow> pr_eval.et f x z (cpy ys)"
  by (simp add: sfappc_def)
lemma sfappc_erltE: "sfappc f x r ys \<Longrightarrow> z < cpx ys \<Longrightarrow> pr_eval.er f x z (cpy ys) = 0"
  by (simp add: sfappc_def)
lemma sfappc_ereqE: "sfappc f x r ys \<Longrightarrow> pr_eval.er f x (cpx ys) (cpy ys) = Suc r"
  by (simp add: sfappc_def)

lemma sfappc_pr2fi_eqE: "sfappc f x r ys \<Longrightarrow> z < cpx ys \<Longrightarrow> pr2fi f x z = 0"
  using pr_eval.er_safe sfappc_def by auto

lemma sfappc_pr2fi_ltE: "sfappc f x r ys \<Longrightarrow> pr2fi f x (cpx ys) = Suc r"
  using pr_eval.er_safe sfappc_ereqE sfappc_etE by force

(* if step function f decides on a result, there is a step count at which sfappc validates it *)
lemma sfappc_sfdI: "sfdi f x y r \<Longrightarrow> \<exists>ys. sfappc f x r ys"
proof -
  assume sfd: "sfdi f x y r"
  have eqy: "pr2fi f x y = Suc r" using sfd sfd_def by auto
  have lty: "\<forall>z<y. pr2fi f x z = 0" using sfd sfd_def by auto
  have "\<exists>s. \<forall>z\<le>y. pr_eval.et f x z s"
  proof (induction y)
    show "\<exists>s. \<forall>z\<le>0. pr_eval.et f x z s"
      by (simp add: pr_eval.et_live)
  next
    fix y
    show "\<exists>s. \<forall>z\<le>y. pr_eval.et f x z s \<Longrightarrow> \<exists>s. \<forall>z\<le>Suc y. pr_eval.et f x z s"
      by (metis le_SucE nle_le pr_eval.et_live pr_eval.et_mono)
  qed
  then obtain s where s: "\<forall>z\<le>y. pr_eval.et f x z s" by auto
  have eqy': "pr_eval.er f x y s = Suc r" by (simp add: eqy pr_eval.er_safe s)
  have lty': "\<forall>z<y. pr_eval.er f x z s = 0" by (simp add: lty pr_eval.er_safe s)
  have "sfappc f x r \<langle>y,s\<rangle>" by (simp add: eqy' lty' sfappc_def s)
  then show "\<exists>ys. sfappc f x r ys" by (intro exI)
qed

lemma sfappc_sfdE: "sfappc f x r ys \<Longrightarrow> sfdi f x (cpx ys) r"
  by (simp add: pr2fi_n2pr sfappc_pr2fi_eqE sfappc_pr2fi_ltE sfd_def)

lemma sfappc_sfd_y: "sfdi f x y r \<Longrightarrow> sfappc f x r ys \<Longrightarrow> y = cpx ys"
  by (metis Zero_not_Suc linorder_neqE_nat sfappc_sfdE sfd_def)

lemma sfappc_sfdeI: "sfde (pr2fi f) x r \<Longrightarrow> \<exists>ys. sfappc f x r ys"
  using sfappc_sfdI sfde_def by auto

lemma sfappc_sfdeE: "sfappc f x r s \<Longrightarrow> sfde (pr2fi f) x r"
  using sfappc_sfdE sfde_def by blast


(* step function application: given step functions computing a function f and an argument a,
   produce a step function representing the recursive application of f to argument a *)
(* XXX change to build on sfappc? not sure *)
definition sfApp_impl :: "pridx \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sfApp_impl f x y s \<equiv> if (\<forall>z\<le>y. pr_eval.et f x z s) \<and> (\<forall>z<y. pr_eval.er f x z s = 0)
                            then pr_eval.er f x y s else 0"
definition sfApp_n2f :: n2f where
  "sfApp_n2f fx ys \<equiv> sfApp_impl (decode (pridxcode (cpx fx))) (cpy fx) (cpx ys) (cpy ys)"
definition sfApp :: n2f where
  "sfApp \<equiv> sflock sfApp_n2f"
definition sfiApp :: pridx where
  "sfiApp \<equiv> priof sfApp"

lemma n2pr_sfApp_n2f: "n2pr sfApp_n2f"
  by (unfold sfApp_n2f_def sfApp_impl_def, auto intro!: pr_eval.n2pr_etI pr_eval.n2pr_erI)

lemma n2pr_sfApp: "n2pr sfApp"
  by (unfold sfApp_def sfApp_n2f_def sfApp_impl_def, auto intro!: pr_eval.n2pr_etI pr_eval.n2pr_erI)

lemma n2pr_sfAppI [intro!]: "n2pr a \<Longrightarrow> n2pr s \<Longrightarrow> n2pr (\<lambda>x y. sfApp (a x y) (s x y))"
  by (simp add: n2pr_comp_subI n2pr_sfApp)

lemma pr2fi_sfiApp_eq: "pr2fi sfiApp = sflock sfApp_n2f"
  by (simp add: n2pr_sfApp_n2f pr2fi_priof sfApp_def sfiApp_def sflock_primrec)

lemma sfApp_mono: "sfApp fx ys = Suc r \<Longrightarrow> ys \<le> ys' \<Longrightarrow> sfApp fx ys' = Suc r"
  by (metis sfApp_def sflock_mono)

(* sfApp treats any invalid function code as a non-terminating function *)
lemma sfApp_niscode: "\<not> iscode (ft::pridx) fn \<Longrightarrow> sfApp \<langle>fn,a\<rangle> ys = 0"
proof -
  assume "\<not> iscode (ft::pridx) fn"
  then have "pridxcode fn = \<lbrace>prInit rInit0\<rbrace>"
    by (simp add: pridxcode_eq_niscode)
  then show "sfApp \<langle>fn,a\<rangle> ys = 0"
    by (simp add: decode_encode pr_eval.er_safe sfApp_def sfApp_impl_def sfApp_n2f_def sflock_pred0)
qed

(* if sfApp terminates with result r, then the underlying f terminates with result r *)
lemma sfd_sfApp_sfd_pr2fi: "sfd sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys r \<Longrightarrow> sfdi f a (cpx ys) r"
proof (elim sfdE)
  define y where "y \<equiv> cpx ys"
  define s where "s \<equiv> cpy ys"
  assume eq: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys = Suc r" and lt: "\<forall>z<ys. sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> z = 0"
  then have "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys = Suc r"
    by (metis sfApp_def sflock_ne0 sflock_pred0)
  then have impl: "sfApp_impl f a y s = Suc r"
    by (simp add: decode_encode pridxcode_def s_def sfApp_n2f_def y_def)
  have et: "\<forall>z\<le>y. pr_eval.et f a z s" by (metis Zero_not_Suc impl sfApp_impl_def)
  have erlt: "\<forall>z<y. pr_eval.er f a z s = 0" by (metis Zero_not_Suc impl sfApp_impl_def)
  then have prlt: "\<forall>z<y. pr2fi f a z = 0" by (simp add: et pr_eval.er_safe)
  have "pr_eval.er f a y s = Suc r" using erlt et impl sfApp_impl_def by auto
  then have preq: "pr2fi f a y = Suc r" by (simp add: et pr_eval.er_safe)
  show "sfdi f a y r" by (simp add: pr2fi_n2pr preq prlt sfd_def)
qed

(* elimination rule that obtains a function index variable for a terminating function *)
lemma sfd_sfAppE:
  assumes r: "sfd sfApp \<langle>fn,a\<rangle> ys r" and h: "\<And>f. fn = \<lbrace>f\<rbrace> \<Longrightarrow> sfdi f a (cpx ys) r \<Longrightarrow> P"
  shows "P"
proof -
  have "sfApp \<langle>fn,a\<rangle> ys = Suc r" using r sfd_def by blast
  then obtain f::pridx where f: "fn = \<lbrace>f\<rbrace>"
    by (metis iscode_encode_decode nat.discI sfApp_niscode)
  then have "sfdi f a (cpx ys) r"
    using r sfd_sfApp_sfd_pr2fi by auto
  then show "P"
    by (simp add: f h)
qed

(* if sfApp_n2f ever yields a result with any step count, it only yields a correct result *)
lemma sfApp_n2f_safe:
  assumes yd: "sfdi f a yd r" and ys: "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys \<noteq> 0"
  shows "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys = Suc r" and "yd = cpx ys"
proof -
  thm sfApp_n2f_def
  have "sfApp_impl (decode (pridxcode \<lbrace>f\<rbrace>)) a (cpx ys) (cpy ys) \<noteq> 0"
    using sfApp_n2f_def ys by force
  then have impl: "sfApp_impl f a (cpx ys) (cpy ys) \<noteq> 0"
    by (simp add: decode_encode pridxcode_def)
  define y where "y \<equiv> cpx ys"
  define s where "s \<equiv> cpy ys"
  have etle: "\<forall>z\<le>y. pr_eval.et f a z s"
    by (metis impl s_def sfApp_impl_def y_def)
  have erlt: "\<forall>z<y. pr_eval.er f a z s = 0"
    by (metis impl s_def sfApp_impl_def y_def)
  have prlt: "\<forall>z<y. pr2fi f a z = 0" using erlt etle pr_eval.er_safe by auto
  have preq: "pr2fi f a y \<noteq> 0"
    by (metis impl le_refl pr_eval.er_safe sfApp_impl_def y_def)
  show ydeq: "yd = cpx ys"
    by (metis Zero_not_Suc le_eq_less_or_eq linorder_not_le preq prlt sfd_def y_def yd)
  have ereq: "pr_eval.er f a y s = Suc r"
    using etle pr_eval.er_safe sfd_def y_def yd ydeq by auto
  have "sfApp_impl f a (cpx ys) (cpy ys) = Suc r"
    by (metis ereq impl s_def sfApp_impl_def y_def)
  then show "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys = Suc r"
    by (simp add: decode_encode pridxcode_def sfApp_n2f_def)
qed

(* if the underlying function f decides on result r, then so does sfiApp *)
lemma sfd_sfApp_live: "sfdi f a y r \<Longrightarrow> \<exists>ys. sfdi sfiApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys r"
proof -
  assume sfd: "sfdi f a y r"
  have preq: "pr2fi f a y = Suc r" using sfd sfd_def by blast
  have prlt: "\<forall>z<y. pr2fi f a z = 0" using sfd sfd_def by blast

  (* there is a step count at which sfApp_n2f yields a result *)
  have "\<exists>s. \<forall>z\<le>y. pr_eval.et f a z s"
  proof (induction y)
    have "\<exists>s. pr_eval.et f a 0 s" by (simp add: pr_eval.et_live)
    then show "\<exists>s. \<forall>z\<le>0. pr_eval.et f a z s" by simp
  next
    fix y
    assume "\<exists>s. \<forall>z\<le>y. pr_eval.et f a z s"
    then obtain sp where le: "\<forall>z\<le>y. pr_eval.et f a z sp" by blast
    obtain ss where eq: "pr_eval.et f a (Suc y) ss" using pr_eval.et_live by blast
    then have "\<forall>z\<le>Suc y. pr_eval.et f a z (max sp ss)"
      by (metis le le_SucE max.cobounded1 max.cobounded2 pr_eval.et_mono)
    then show "\<exists>s. \<forall>z\<le>Suc y. pr_eval.et f a z s" by auto
  qed
  then obtain s where et: "\<forall>z\<le>y. pr_eval.et f a z s" by blast
  have erlt: "\<forall>z<y. pr_eval.er f a z s = 0" by (simp add: et pr_eval.er_safe prlt)
  have ereq: "pr_eval.er f a y s = Suc r" by (simp add: et pr_eval.er_safe preq)
  have "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> \<langle>y,s\<rangle> = Suc r"
    by (simp add: decode_encode ereq erlt et pridxcode_def sfApp_impl_def sfApp_n2f_def)

  (* then there is a least pair ys=<y,s> such that sfApp_n2f yields a (correct) result *)
  then obtain ys where ysnz: "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys \<noteq> 0" and
                       ysls: "ys = (LEAST ys. sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys \<noteq> 0)"
    by (metis (mono_tags, lifting) LeastI Zero_not_Suc)
  have "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> \<langle>cpx ys,cpy ys\<rangle> \<noteq> 0" by (simp add: ysnz)
  then have "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> \<langle>cpx ys,cpy ys\<rangle> = Suc r"
    using sfApp_n2f_safe(1) sfd by blast
  then have sleq: "sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys = Suc r" by simp
  then have "sfd sfApp_n2f \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys r"
    using n2pr_sfApp_n2f not_less_Least sfd_def ysls by auto
  then show "\<exists>ys. sfdi sfiApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> ys r"
    using n2pr_sfApp_n2f pr2fi_sfiApp_eq by auto
qed

lemma sfApp_sfdeI: "sfde (pr2fi f) a r \<Longrightarrow> sfde sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> r"
  using pr2fi_sfiApp_eq sfApp_def sfd_sfApp_live sfde_def by force

lemma sfApp_sfdeE: "sfde sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> r \<Longrightarrow> sfde (pr2fi f) a r"
  by (meson sfd_sfApp_sfd_pr2fi sfde_def)

lemma sfApp_iff_sfde: "sfde sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> r \<longleftrightarrow> sfde (pr2fi f) a r"
  using sfApp_sfdeE sfApp_sfdeI by blast

lemma sflocked_sfApp: "sflocked sfApp"
  by (simp add: sfApp_def sflocked_lock)

lemma sfApp_eq_sfdeE: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s = Suc r \<Longrightarrow> sfde (pr2fi f) a r"
proof -
  assume r: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s = Suc r"
  then obtain sl where ne0: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> sl \<noteq> 0" and
                       lst: "sl = (LEAST sl. sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> sl \<noteq> 0)"
    by (metis (mono_tags, lifting) LeastI Zero_not_Suc)
  have eqsl: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> sl = Suc r"
    by (metis ne0 list_decode.cases max.cobounded2 max_def r sfApp_mono)
  have ltsl: "\<forall>z<sl. sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> z = 0"
    using lst not_less_Least by blast
  then have "sfd sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> sl r"
    by (simp add: eqsl n2pr_sfApp sfd_def)
  then have "sfdi f a (cpx sl) r"
    by (simp add: sfd_sfApp_sfd_pr2fi)
  then show "sfde (pr2fi f) a r"
    using sfde_def by auto
qed

lemma sfiApp_sfdeI: "sfde (pr2fi f) a r \<Longrightarrow> sfde (pr2fi sfiApp) \<langle>\<lbrace>f\<rbrace>,a\<rangle> r"
  using sfd_sfApp_live sfde_def by fastforce

lemma sfiApp_sfdeE: "sfde (pr2fi sfiApp) \<langle>\<lbrace>f\<rbrace>,a\<rangle> r \<Longrightarrow> sfde (pr2fi f) a r"
  by (simp add: pr2fi_sfiApp_eq sfApp_def sfApp_sfdeE)

lemma sfiApp_iff_sfde: "sfde (pr2fi sfiApp) \<langle>\<lbrace>f\<rbrace>,a\<rangle> r \<longleftrightarrow> sfde (pr2fi f) a r"
  using sfiApp_sfdeE sfiApp_sfdeI by blast


(* XXX probably-obsolete formulation below *)
(* XXX probably overcomplicated since we only seem to need sfapp1 below *)
(* XXX also this might be much shorter/easier to prove using the recf logic above *)
definition sfapp :: "n2f \<Rightarrow> n2f \<Rightarrow> n2f" where
  "sfapp f a x ys \<equiv> if sflock f x (cpx ys) \<noteq> 0 \<and> sflock a x (cpx ys) \<noteq> 0 \<and>
                       pr_eval.et (sflockfi (decode (sflock f x (cpx ys) - 1))) 
                                  (sflock a x (cpx ys) - 1) (cpx ys) (cpy ys)
                    then pr_eval.er (sflockfi (decode (sflock f x (cpx ys) - 1))) 
                                    (sflock a x (cpx ys) - 1) (cpx ys) (cpy ys)
                    else 0"

lemma n2pr_sfappI: "n2pr f \<Longrightarrow> n2pr a \<Longrightarrow> n2pr (\<lambda>x y. sfapp f a x y)"
  by (unfold sfapp_def, auto intro!: pr_eval.n2pr_etI pr_eval.n2pr_erI)

lemma sfapp_sfde:
  assumes f: "sfde f x \<lbrace>fi\<rbrace>" and a: "sfde a x an" and r: "sfde (pr2fi fi) an rn"
  shows "sfde (sfapp f a) x rn"
proof -
  obtain fy where eqf: "f x fy = Suc \<lbrace>fi\<rbrace>" and lf: "\<forall>z<fy. f x z = 0"
    using f sfdeE by blast
  obtain ay where eqa: "a x ay = Suc an" and la: "\<forall>z<ay. a x z = 0"
    using a sfdeE by blast
  obtain ry where eqr: "pr2fi fi an ry = Suc rn" and lr: "\<forall>z<ry. pr2fi fi an z = 0"
    using r sfdeE by blast

  (* termination conditions *)
  define ftc where "ftc \<equiv> \<lambda>ys. sflock f x (cpx ys) \<noteq> 0"
  define atc where "atc \<equiv> \<lambda>ys. sflock a x (cpx ys) \<noteq> 0"
  define etc where "etc \<equiv> \<lambda>ys. pr_eval.et (sflockfi (decode (sflock f x (cpx ys) - 1)))
                                          (sflock a x (cpx ys) - 1) (cpx ys) (cpy ys)"
  define tc where "tc \<equiv> \<lambda>ys. ftc ys \<and> atc ys \<and> etc ys"

  (* if y is big enough that the function and argument calculations terminate,
     then the result of sfapp depends purely on the result calculation *)
  have feq: "\<And>ys. ftc ys \<Longrightarrow> decode (sflock f x (cpx ys) - 1) = fi"
  proof -
    fix ys
    assume "ftc ys"
    then have "sflock f x (cpx ys) = Suc \<lbrace>fi\<rbrace>"
      by (metis eqf ftc_def lf linorder_not_le sfd_def sfd_sflock sflock_mono)
    then show "decode (sflock f x (cpx ys) - 1) = fi"
      by (simp add: decode_encode)
  qed
  have aeq: "\<And>ys. atc ys \<Longrightarrow> sflock a x (cpx ys) - 1 = an"
  proof -
    fix ys
    assume "atc ys"
    then have "sflock a x (cpx ys) = Suc an"
      by (metis atc_def eqa la linorder_not_le sfd_def sfd_sflock sflock_mono)
    then show "sflock a x (cpx ys) - 1 = an"
      by (simp add: decode_encode)
  qed
  have fat: "\<And>ys. tc ys \<Longrightarrow> sfapp f a x ys = sflock (pr2fi fi) an (cpx ys)"
  proof -
    fix ys
    assume tc: "tc ys"
    have eqfi: "decode (sflock f x (cpx ys) - 1) = fi"
      using feq tc tc_def by blast
    then have eqan: "sflock a x (cpx ys) - 1 = an"
      using aeq tc tc_def by blast
    have "pr_eval.er (sflockfi fi) an (cpx ys) (cpy ys) = pr2fi (sflockfi fi) an (cpx ys)"
      using eqan eqfi etc_def pr_eval.er_safe tc tc_def by blast
    then have "sfapp f a x ys = pr2fi (sflockfi fi) an (cpx ys)"
      by (metis atc_def eqan eqfi etc_def ftc_def sfapp_def tc tc_def)
    then show "sfapp f a x ys = sflock (pr2fi fi) an (cpx ys)"
      by (simp add: pr2fi_sflockfi)
  qed

  define my where "my = max (max fy ay) ry"
  obtain ms where etr: "pr_eval.et (sflockfi fi) an my ms" and 
                  "ms = (LEAST s. pr_eval.et (sflockfi fi) an my s)"
    by (simp add: LeastI_ex pr_eval.et_live)
  then have lms: "\<forall>s<ms. \<not> pr_eval.et (sflockfi fi) an my s"
    using not_less_Least by blast

  have fmy: "ftc \<langle>my,ms\<rangle>"
    by (metis cpair_cpx eqf ftc_def max_less_iff_conj my_def nat.simps(3) not_le_imp_less
        not_less_iff_gr_or_eq sflock_mono_ne0 sflock_ne0)
  then have feqmy: "decode (sflock f x my - 1) = fi"
    using feq by force
  have amy: "atc \<langle>my,ms\<rangle>"
    by (metis Zero_not_Suc atc_def cpair_cpx eqa max.cobounded1 max.commute my_def sflock_mono_ne0
        sflock_ne0)
  then have aeqmy: "sflock a x my - 1 = an"
    by (metis aeq cpair_cpx_simp)
  have emy: "etc \<langle>my,ms\<rangle>"
    using aeqmy cpair_cpx cpair_cpy_simp etc_def etr feqmy by presburger
  have req: "sflock (pr2fi fi) an my = Suc rn"
    by (metis eqr lr max.cobounded2 my_def sflock_mono sflock_pred0)
  have r: "sfapp f a x \<langle>my,ms\<rangle> = sflock (pr2fi fi) an my"
    by (simp add: amy emy fat fmy tc_def)
  then have mne0: "sfapp f a x \<langle>my,ms\<rangle> \<noteq> 0"
    by (simp add: req)

  (* on any ys pair for which sfapp halts, it yields the correct answer *)
  have yseqrn: "\<And>ys. sfapp f a x ys \<noteq> 0 \<Longrightarrow> sfapp f a x ys = Suc rn"
  proof -
    fix ys
    assume ne0: "sfapp f a x ys \<noteq> 0"
    then have tc: "tc ys"
      by (meson atc_def etc_def ftc_def sfapp_def tc_def)
    have feqys: "decode (sflock f x (cpx ys) - 1) = fi"
      using feq tc tc_def by blast
    have aeqys: "sflock a x (cpx ys) - 1 = an"
      using aeq tc tc_def by blast
    have "sflock (pr2fi fi) an (cpx ys) = Suc rn"
      by (metis fat gr0I gr0_conv_Suc nat_le_linear ne0 req sflock_mono tc)
    then show "sfapp f a x ys = Suc rn"
      using fat tc by force
  qed

  obtain ysl where ysl: "sfapp f a x ysl \<noteq> 0" and lysl: "ysl = (LEAST ys. sfapp f a x ys \<noteq> 0)"
    by (metis (mono_tags, lifting) LeastI_ex mne0)
  then have "sfapp f a x ysl = Suc rn"
    using yseqrn by blast
  then show ?thesis
    by (metis (mono_tags, lifting) lysl not_less_Least sfdeI)
qed

(* a standalone partial recursive step function taking a pair \<langle>f,a\<rangle> and applying f to a *)
(* XXX not sure this is useful *)
definition sfapp1 :: "n2f" where
  "sfapp1 \<equiv> sflock (sfapp (\<lambda>x y. Suc (cpx x)) (\<lambda>x y. Suc (cpy x)))"

lemma n2pr_sfapp1: "n2pr sfapp1"
  by (unfold sfapp1_def, auto intro!: n2pr_sfappI)

lemma n2pr_sfapp1I [intro!]: "n2pr a \<Longrightarrow> n2pr b \<Longrightarrow> n2pr (\<lambda>x y. sfapp1 (a x y) (b x y))"
  using n2pr_sfapp1 by auto

lemma sflocked_sfapp1: "sflocked sfapp1"
  by (simp add: sfapp1_def sflocked_lock)

lemma sfapp1_sfde: "sfde (pr2fi fi) an rn \<Longrightarrow> sfde sfapp1 \<langle>\<lbrace>fi\<rbrace>,an\<rangle> rn"
proof -
  assume fi: "sfde (pr2fi fi) an rn"
  define x where "x \<equiv> \<langle>\<lbrace>fi\<rbrace>,an\<rangle>"

  define f where "f::n2f \<equiv> \<lambda>x y. Suc (cpx x)"
  have pf: "n2pr f" using f_def by auto
  have "f x 0 = Suc (cpx x)" by (simp add: f_def)
  then have "sfde f x \<lbrace>fi\<rbrace>" by (simp add: pf sfdeI x_def)
  then have fd: "sfde (\<lambda>x y. Suc (cpx x)) \<langle>\<lbrace>fi\<rbrace>,an\<rangle> \<lbrace>fi\<rbrace>" by (simp add: f_def x_def)

  define a where "a::n2f \<equiv> \<lambda>x y. Suc (cpy x)"
  have pa: "n2pr a" using a_def by auto
  have "a x 0 = Suc (cpy x)" by (simp add: a_def)
  then have "sfde a x an" by (simp add: pa sfdeI x_def)
  then have ad: "sfde (\<lambda>x y. Suc (cpy x)) \<langle>\<lbrace>fi\<rbrace>,an\<rangle> an" by (simp add: a_def x_def)

  have "sfde (sfapp (\<lambda>x y. Suc (cpx x)) (\<lambda>x y. Suc (cpy x))) \<langle>\<lbrace>fi\<rbrace>,an\<rangle> rn"
    using fd ad fi sfapp_sfde by presburger
  then show "sfde sfapp1 \<langle>\<lbrace>fi\<rbrace>,an\<rangle> rn"
    by (metis sfapp1_def sfde_sflock)
qed

(*
thm sfapp_def

lemma "sfde sfapp1 \<langle>\<lbrace>fi\<rbrace>,an\<rangle> rn \<Longrightarrow> sfde (pr2fi fi) an rn"
proof -
  assume "sfde sfapp1 \<langle>\<lbrace>fi\<rbrace>,an\<rangle> rn"
  then obtain s where "sfapp1 \<langle>\<lbrace>fi\<rbrace>,an\<rangle> s = Suc rn" and "\<forall>s'<s. sfapp1 \<langle>\<lbrace>fi\<rbrace>,an\<rangle> s' = 0"
    by (meson sfdeE)
  then have app: "sfapp (\<lambda>x y. Suc (cpx x)) (\<lambda>x y. Suc (cpy x)) \<langle>\<lbrace>fi\<rbrace>,an\<rangle> s = Suc rn"
    by (metis (lifting) sfapp1_def sflock_ne0 sflock_pred0)
  have f: "sflock (\<lambda>x y. Suc (cpx x)) \<langle>\<lbrace>fi\<rbrace>,an\<rangle> (cpx s) \<noteq> 0" by (simp add: sflock_ne0)
  have a: "sflock (\<lambda>x y. Suc (cpy x)) \<langle>\<lbrace>fi\<rbrace>,an\<rangle> (cpx s) \<noteq> 0" by (simp add: sflock_ne0)
qed
*)

(* step function index constructor for partial-recursive function application 
definition prApp :: pridx where
  "prApp \<equiv> priof (\<lambda>x y. ...)"
*)


(* partial recursive function application: taking f as the code for a step function,
   use metacircular evaluation to apply this function f to argument x 
definition recfapp :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "recfapp f x \<equiv> sflock (decode f) ..."*)


(* a 1-argument general-recursive evaluator for general-recursive functions *)
(* XXX would recfapp be a better name, since it's higher-order function application? *)
definition recfev :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "recfev n x \<equiv> SOME r. \<exists>f. recfcode n f \<and> f x = r"

lemma recfev_eq: "recfcode n f \<Longrightarrow> recfev n x = f x"
proof -
  assume "recfcode n f"
  then show "recfev n x = f x"
    by (smt (verit, best) decode_encode exE_some recfcode_def recfev_def spnf_unique)
qed

lemma recfcode_recfev_recf: "recfcode n f \<Longrightarrow> recf (recfev n)"
  using recfcode_recf recfev_eq by presburger


(* lambda abstraction: convert a recursive HOL function to a natural-number function code *)
definition recflam :: "(nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "recflam f \<equiv> SOME n. recfcode n f"

lemma recfev_recflam: "recf f \<Longrightarrow> recfev (recflam f) = f"
  by (metis (lifting) ext recfcode_ex recfev_eq recflam_def someI_ex)

lemma recf_recflamI: "recf (\<lambda>x. recflam (f x))"
proof (intro recfI)
  have "\<exists>n. recfcode n (\<lambda>x. recflam (f x))"
  thm recflam_def
  thm recfcode_ex
  oops


subsection "Application of higher-order functions expecting two curried arguments"

definition sfApp2_impl :: "pridx \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sfApp2_impl f a b s \<equiv> if sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s \<noteq> 0 then sfApp \<langle>sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s - 1,b\<rangle> s else 0"
definition sfApp2 :: n2f where
  "sfApp2 fab s \<equiv> sfApp2_impl (decode (cpx fab)) (cpx (cpy fab)) (cpy (cpy fab)) s"
definition sfiApp2 :: pridx where
  "sfiApp2 \<equiv> priof sfApp2"

lemma n2pr_sfApp2_implI: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr a \<Longrightarrow> n2pr b \<Longrightarrow> n2pr s
                          \<Longrightarrow> n2pr (\<lambda>x y. sfApp2_impl (f x y) (a x y) (b x y) (s x y))"
  by (unfold sfApp2_impl_def, auto)

lemma n2pr_sfApp2: "n2pr sfApp2"
  by (unfold sfApp2_def, intro n2pr_sfApp2_implI, auto)

lemma n2pr_sfApp2I [intro!]: "n2pr fab \<Longrightarrow> n2pr s \<Longrightarrow> n2pr (\<lambda>x y. sfApp2 (fab x y) (s x y))"
  by (simp add: n2pr_comp_subI n2pr_sfApp2)

lemma pr2fi_sfiApp2: "pr2fi sfiApp2 = sfApp2"
  by (simp add: n2pr_sfApp2 pr2fi_priof sfiApp2_def)

lemma sfApp2_impl_sfApp_a: "sfApp2_impl f a b s \<noteq> 0 \<Longrightarrow> sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s \<noteq> 0"
  by (metis sfApp2_impl_def)

lemma sfApp2_impl_sfApp_b: "sfApp2_impl f a b s \<noteq> 0 \<Longrightarrow> sfApp \<langle>sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s - 1,b\<rangle> s \<noteq> 0"
  by (metis sfApp2_impl_def)

lemma sfApp2_implE: 
  assumes r: "sfApp2_impl f a b s = Suc r" and
          h: "\<And>c::pridx. sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s = Suc \<lbrace>c\<rbrace> \<Longrightarrow> sfApp \<langle>\<lbrace>c\<rbrace>,b\<rangle> s = Suc r \<Longrightarrow> P"
  shows "P"
proof -
  obtain cn where cn: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s = Suc cn"
    by (metis nat.collapse r sfApp2_impl_def)
  then have "sfApp \<langle>cn,b\<rangle> s \<noteq> 0"
    using r sfApp2_impl_def by force
  then obtain c::pridx where c: "cn = \<lbrace>c\<rbrace>"
    by (metis iscode_encode_decode sfApp_niscode)
  then show "P"
    using cn h r sfApp2_impl_def by fastforce
qed

lemma sfApp2_impl_mono: "sfApp2_impl f a b s = Suc r \<Longrightarrow> s \<le> s' \<Longrightarrow> sfApp2_impl f a b s' = Suc r"
  by (smt (verit, best) Suc_pred bot_nat_0.not_eq_extremum sfApp2_impl_def sfApp_mono)

lemma sfApp2_mono: "sfApp2 \<langle>f,a,b\<rangle> s = Suc r \<Longrightarrow> s \<le> s' \<Longrightarrow> sfApp2 \<langle>f,a,b\<rangle> s' = Suc r"
  by (metis sfApp2_def sfApp2_impl_mono)

lemma sfApp2_zero: "sfApp \<langle>\<lbrace>f::pridx\<rbrace>,a\<rangle> s = 0 \<or> sfApp \<langle>sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s - 1,b\<rangle> s = 0
                    \<Longrightarrow> sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s = 0"
  by (metis cpair_cpx_simp cpair_cpy_simp decode_encode sfApp2_def sfApp2_impl_def)

lemma sfApp2_sfde:
  assumes da: "sfde (pr2fi f) a \<lbrace>c\<rbrace>" and db: "sfde (pr2fi c) b r"
  shows "sfde sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> r"
proof -
  obtain sa where sa: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> sa = Suc \<lbrace>c\<rbrace>" and ltsa: "\<forall>z<sa. sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> z = 0"
    by (metis da sfApp_sfdeI sfdeE)
  obtain sb where sb: "sfApp \<langle>\<lbrace>c\<rbrace>,b\<rangle> sb = Suc r" and ltsb: "\<forall>z<sb. sfApp \<langle>\<lbrace>c\<rbrace>,b\<rangle> z = 0"
    by (metis db sfApp_sfdeI sfdeE)
  define s where "s \<equiv> max sa sb"
  have "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s - 1 = \<lbrace>c\<rbrace>"
    by (metis diff_Suc_1 max.cobounded1 s_def sa sfApp_mono)
  then have "sfApp \<langle>sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s - 1,b\<rangle> s = Suc r"
    by (metis max.cobounded2 s_def sb sfApp_mono)
  then have "sfApp2_impl f a b s = Suc r"
    by (metis Zero_not_Suc max_def s_def sa sfApp2_impl_def sfApp_def sflock_mono)
  then have eqs: "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s = Suc r"
    by (simp add: sfApp2_def decode_encode)
  have "\<forall>z<s. sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z = 0"
  proof (intro allI impI)
    fix z
    assume z: "z < s"
    have z': "z < sa \<or> z < sb"
      using s_def z by presburger
    show "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z = 0"
    proof (cases "z < sa")
      show "z < sa \<Longrightarrow> sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z = 0"
        by (simp add: ltsa sfApp2_zero)
    next
      assume z: "\<not> z < sa"
      then have z': "z < sb" using z' by blast
      have da: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> z = Suc \<lbrace>c\<rbrace>" by (metis z linorder_not_le sa sfApp_mono)
      have "sfApp \<langle>sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> z - 1,b\<rangle> z = 0" by (simp add: da ltsb z')
      then have "sfApp2_impl f a b z = 0" using sfApp2_impl_sfApp_b by blast
      then show "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z = 0"
        by (simp add: decode_encode sfApp2_def)
    qed
  qed
  then have "sfd sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s r"
    by (simp add: eqs n2pr_sfApp2 sfd_def)
  then show "sfde sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> r"
    using sfde_def by auto
qed

lemma sfApp2_sfdeE:
  assumes sfde: "sfde sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> r" and
          h: "\<And>c. sfde (pr2fi f) a \<lbrace>c\<rbrace> \<Longrightarrow> sfde (pr2fi c) b r \<Longrightarrow> P"
  shows "P"
proof -
  obtain s where eqs: "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s = Suc r" and lts: "\<forall>z<s. sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z = 0"
    by (metis sfde sfdeE)
  then have "sfApp2_impl f a b s = Suc r"
    by (simp add: decode_encode sfApp2_def)
  then obtain c where ac: "sfApp \<langle>\<lbrace>f\<rbrace>,a\<rangle> s = Suc \<lbrace>c::pridx\<rbrace>" and cr: "sfApp \<langle>\<lbrace>c\<rbrace>,b\<rangle> s = Suc r"
    using sfApp2_implE by blast
  have sfdac: "sfde (pr2fi f) a \<lbrace>c\<rbrace>" using ac sfApp_eq_sfdeE by blast
  have sfdcr: "sfde (pr2fi c) b r" using cr sfApp_eq_sfdeE by blast
  show "P" using h sfdac sfdcr by auto
qed


subsection "Application of higher-order functions expecting three curried arguments"

definition sfApp3_impl :: "pridx \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sfApp3_impl f a b c s \<equiv> if sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s \<noteq> 0 then sfApp \<langle>sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s - 1,c\<rangle> s else 0"
definition sfApp3 :: n2f where
  "sfApp3 fabc s \<equiv> sfApp3_impl (decode (cpx fabc)) (cpx (cpy fabc))
                                (cpx (cpy (cpy fabc))) (cpy (cpy (cpy fabc))) s"
definition sfiApp3 :: pridx where
  "sfiApp3 \<equiv> priof sfApp3"

lemma n2pr_sfApp3_implI: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr a \<Longrightarrow> n2pr b \<Longrightarrow> n2pr c \<Longrightarrow> n2pr s
                          \<Longrightarrow> n2pr (\<lambda>x y. sfApp3_impl (f x y) (a x y) (b x y) (c x y) (s x y))"
  by (unfold sfApp3_impl_def, auto)

lemma n2pr_sfApp3: "n2pr sfApp3"
  by (unfold sfApp3_def, intro n2pr_sfApp3_implI, auto)

lemma n2pr_sfApp3I [intro!]: "n2pr fabc \<Longrightarrow> n2pr s \<Longrightarrow> n2pr (\<lambda>x y. sfApp3 (fabc x y) (s x y))"
  by (simp add: n2pr_comp_subI n2pr_sfApp3)

lemma pr2fi_sfiApp3: "pr2fi sfiApp3 = sfApp3"
  by (simp add: n2pr_sfApp3 pr2fi_priof sfiApp3_def)

lemma sfApp3_impl_sfApp2_ab: "sfApp3_impl f a b c s \<noteq> 0 \<Longrightarrow> sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s \<noteq> 0"
  by (metis sfApp3_impl_def)

lemma sfApp3_impl_sfApp_c: "sfApp3_impl f a b c s \<noteq> 0 \<Longrightarrow> sfApp \<langle>sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s - 1,c\<rangle> s \<noteq> 0"
  by (metis sfApp3_impl_def)

lemma sfApp3_implE: 
  assumes r: "sfApp3_impl f a b c s = Suc r" and
          h: "\<And>ct::pridx. sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s = Suc \<lbrace>ct\<rbrace> \<Longrightarrow> sfApp \<langle>\<lbrace>ct\<rbrace>,c\<rangle> s = Suc r \<Longrightarrow> P"
  shows "P"
proof -
  obtain cn where cn: "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s = Suc cn"
    by (metis nat.collapse r sfApp3_impl_def)
  then have "sfApp \<langle>cn,c\<rangle> s \<noteq> 0"
    using r sfApp3_impl_def by force
  then obtain ct::pridx where ct: "cn = \<lbrace>ct\<rbrace>"
    by (metis iscode_encode_decode sfApp_niscode)
  then show "P"
    using cn h r sfApp3_impl_def by fastforce
qed

lemma sfApp3_impl_mono: "sfApp3_impl f a b c s = Suc r \<Longrightarrow> s \<le> s'
                         \<Longrightarrow> sfApp3_impl f a b c s' = Suc r"
  by (smt (verit, best) Suc_pred bot_nat_0.not_eq_extremum sfApp2_def sfApp2_impl_mono
      sfApp3_impl_def sfApp_mono)

lemma sfApp3_mono: "sfApp3 \<langle>f,a,b,c\<rangle> s = Suc r \<Longrightarrow> s \<le> s' \<Longrightarrow> sfApp3 \<langle>f,a,b,c\<rangle> s' = Suc r"
  by (metis sfApp3_def sfApp3_impl_mono)

thm sfApp3_impl_def
lemma sfApp3_zero: "sfApp2 \<langle>\<lbrace>f::pridx\<rbrace>,a,b\<rangle> s = 0 \<or> sfApp \<langle>sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s - 1,c\<rangle> s = 0
                    \<Longrightarrow> sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> s = 0"
proof (elim disjE)
  show "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s = 0 \<Longrightarrow> sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> s = 0"
    by (metis cpair_cpx_simp cpair_cpy_simp decode_encode sfApp3_def sfApp3_impl_sfApp2_ab)
next
  show "sfApp \<langle>sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s - 1,c\<rangle> s = 0 \<Longrightarrow> sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> s = 0"
    by (metis cpair_cpx_simp cpair_cpy_simp decode_encode sfApp3_def sfApp3_impl_sfApp_c)
qed

lemma sfApp3_sfde:
  assumes da: "sfde (pr2fi f) a \<lbrace>cb\<rbrace>" and db: "sfde (pr2fi cb) b \<lbrace>cc\<rbrace>" and
          dc: "sfde (pr2fi cc) c r"
  shows "sfde sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> r"
proof -
  obtain sab where sa: "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> sab = Suc \<lbrace>cc\<rbrace>" and ltsa: "\<forall>z<sab. sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z = 0"
    by (metis da db sfApp2_sfde sfdeE)
  obtain sc where sb: "sfApp \<langle>\<lbrace>cc\<rbrace>,c\<rangle> sc = Suc r" and ltsb: "\<forall>z<sc. sfApp \<langle>\<lbrace>cc\<rbrace>,c\<rangle> z = 0"
    by (metis dc sfApp_sfdeI sfdeE)
  define s where "s \<equiv> max sab sc"
  have "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s - 1 = \<lbrace>cc\<rbrace>"
    by (metis add_diff_cancel_left' max.cobounded1 plus_1_eq_Suc s_def sa sfApp2_mono)
  then have "sfApp \<langle>sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s - 1,c\<rangle> s = Suc r"
    by (metis max.cobounded2 s_def sb sfApp_mono)
  then have "sfApp3_impl f a b c s = Suc r"
    by (metis Zero_not_Suc max_def s_def sa sfApp2_mono sfApp3_impl_def)
  then have eqs: "sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> s = Suc r"
    by (simp add: sfApp3_def decode_encode)
  have "\<forall>z<s. sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> z = 0"
  proof (intro allI impI)
    fix z
    assume z: "z < s"
    have z': "z < sab \<or> z < sc"
      using s_def z by presburger
    show "sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> z = 0"
    proof (cases "z < sab")
      show "z < sab \<Longrightarrow> sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> z = 0"
        by (simp add: ltsa sfApp3_zero)
    next
      assume z: "\<not> z < sab"
      then have z': "z < sc" using z' by blast
      have da: "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z = Suc \<lbrace>cc\<rbrace>"
        by (meson linorder_not_le sa sfApp2_mono z)
      have "sfApp \<langle>sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> z - 1,c\<rangle> z = 0" by (simp add: da ltsb z')
      then have "sfApp3_impl f a b c z = 0" using sfApp3_impl_sfApp_c by blast
      then show "sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> z = 0"
        by (simp add: decode_encode sfApp3_def)
    qed
  qed
  then have "sfd sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> s r"
    by (simp add: eqs n2pr_sfApp3 sfd_def)
  then show "sfde sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> r"
    using sfde_def by auto
qed

lemma sfApp3_sfdeE:
  assumes sfde: "sfde sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> r" and
          h: "\<And>cb cc. sfde (pr2fi f) a \<lbrace>cb\<rbrace> \<Longrightarrow> sfde (pr2fi cb) b \<lbrace>cc\<rbrace> \<Longrightarrow> sfde (pr2fi cc) c r \<Longrightarrow> P"
  shows "P"
proof -
  obtain s where eqs: "sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> s = Suc r" and lts: "\<forall>z<s. sfApp3 \<langle>\<lbrace>f\<rbrace>,a,b,c\<rangle> z = 0"
    by (metis sfde sfdeE)
  then have "sfApp3_impl f a b c s = Suc r"
    by (simp add: decode_encode sfApp3_def)
  then obtain cc where ac: "sfApp2 \<langle>\<lbrace>f\<rbrace>,a,b\<rangle> s = Suc \<lbrace>cc::pridx\<rbrace>" and cr: "sfApp \<langle>\<lbrace>cc\<rbrace>,c\<rangle> s = Suc r"
    using sfApp3_implE by blast
  obtain cb where sfdcb: "sfde (pr2fi f) a \<lbrace>cb\<rbrace>" and sfdcc: "sfde (pr2fi cb) b \<lbrace>cc\<rbrace>"
    by (metis ac cpair_cpx_simp cpair_cpy_simp decode_encode sfApp2_def sfApp2_implE
        sfApp_eq_sfdeE)
  have sfdcr: "sfde (pr2fi cc) c r" using cr sfApp_eq_sfdeE by blast
  show "P" using h sfdcb sfdcc sfdcr by blast
qed


end