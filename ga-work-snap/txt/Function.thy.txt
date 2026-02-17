section "Functional computation syntax and inference rules"

theory Function
  imports Syntax_Logic Syntax_Substitution Model
begin


section "Syntax definitions"

subsection "Application of functions from a fixed list of definitions"

(* definitions are natural-number indices into a list of definitions *)
type_synonym dfn = nat

(* application of an operator-coded function to a variable-length list of argument terms *)
(* XXX trm_dfn_app? *)
locale trm_dap = fixes trmApp :: "dfn \<Rightarrow> trm list \<Rightarrow> trm" (* XXX k-ary convenience syntax? *)

(* target-logic syntax for application of fixed-arity functions *)
(* XXX trm_dap1/2? *)
locale trm_app1 = fixes trmApp1 :: "dfn \<Rightarrow> tc1" ("_\<^bold>[_\<^bold>]" [196,0] 195)
locale trm_app2 = fixes trmApp2 :: "dfn \<Rightarrow> tc2" ("_\<^bold>[_, _\<^bold>]" [196,0] 195)

locale trm_app2_istc = trm_app2 + assumes trmApp2_istc: "istc2 (trmApp2 d)"
begin
lemma trmApp2_sub1_dist [simp]: "[i\<Zpinj>s]d\<^bold>[a,b\<^bold>] = d\<^bold>[[i\<Zpinj>s]a,[i\<Zpinj>s]b\<^bold>]" by (simp add: istc2_sub1_distE trmApp2_istc)
lemma trmApp2_subm_dist [simp]: "M\<downharpoonright>d\<^bold>[a,b\<^bold>] = d\<^bold>[M\<downharpoonright>a,M\<downharpoonright>b\<^bold>]" by (simp add: istc2_subm_distE trmApp2_istc)
lemma trmApp2_free_dist [simp]: "free v (d\<^bold>[a,b\<^bold>]) \<longleftrightarrow> free v a \<or> free v b" by (simp add: istc2_free_distE trmApp2_istc)
lemma trmApp2_fresh_dist [simp]: "fresh v (d\<^bold>[a,b\<^bold>]) \<longleftrightarrow> fresh v a \<and> fresh v b" by (simp add: istc2_fresh_distE trmApp2_istc)
end

(* predicate determining whether argument list A is valid (sufficiently long)
   for function body b and, when substituted into b, yields result term t *)
definition fun_body_subp :: "trm \<Rightarrow> trm list \<Rightarrow> trm \<Rightarrow> bool" where
  "fun_body_subp b A t \<equiv> fresh (length A) b \<and> trm_subl A b = t"
definition fun_body_sub2p :: "trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> bool" where
  "fun_body_sub2p b x y t \<equiv> fun_body_subp b [x,y] t"


subsection "Application of higher-order functions"

(* higher-order application:
   invoke the function object computed by the first operand
   on the function argument computed by the second operand *)
locale trm_app = fixes trmApp :: tc2 ("_\<^bold>[_\<^bold>]" [196,0] 195)

locale trm_app_istc = trm_app + assumes trmApp_istc: "istc2 trmApp"
begin
lemma trmApp_sub1_dist [simp]: "[i\<Zpinj>s]f\<^bold>[a\<^bold>] = ([i\<Zpinj>s]f)\<^bold>[[i\<Zpinj>s]a\<^bold>]" by (simp add: istc2_sub1_distE trmApp_istc)
lemma trmApp_subm_dist [simp]: "M\<downharpoonright>f\<^bold>[a\<^bold>] = (M\<downharpoonright>f)\<^bold>[M\<downharpoonright>a\<^bold>]" by (simp add: istc2_subm_distE trmApp_istc)
lemma trmApp_free_dist [simp]: "free v (f\<^bold>[a\<^bold>]) \<longleftrightarrow> free v f \<or> free v a" by (simp add: istc2_free_distE trmApp_istc)
lemma trmApp_fresh_dist [simp]: "fresh v (f\<^bold>[a\<^bold>]) \<longleftrightarrow> fresh v f \<and> fresh v a" by (simp add: istc2_fresh_distE trmApp_istc)
end


subsection "Conditional evaluation"

(* if-then-else: conditional evaluation *)
locale trm_if = fixes trmIf :: "trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("_ \<^bold>? _ \<^bold>: _" [101,100,100] 100)

locale trm_if_istc = trm_if + assumes trmIf_istc: "istc3 trmIf"
begin
lemma trmIf_sub1_dist [simp]: "[i\<Zpinj>s](c\<^bold>? a \<^bold>: b) = ([i\<Zpinj>s]c\<^bold>? [i\<Zpinj>s]a \<^bold>: [i\<Zpinj>s]b)" by (simp add: istc3_sub1_distE trmIf_istc)
lemma trmIf_subm_dist [simp]: "M \<downharpoonright> (c\<^bold>? a \<^bold>: b) = (M\<downharpoonright>c\<^bold>? M\<downharpoonright>a \<^bold>: M\<downharpoonright>b)" by (simp add: istc3_subm_distE trmIf_istc)
lemma trmIf_free_dist [simp]: "free v (c\<^bold>? a \<^bold>: b) \<longleftrightarrow> free v c \<or> free v a \<or> free v b" by (simp add: istc3_free_distE trmIf_istc)
lemma trmIf_fresh_dist [simp]: "fresh v (c\<^bold>? a \<^bold>: b) \<longleftrightarrow> fresh v c \<and> fresh v a \<and> fresh v b" by (simp add: istc3_fresh_distE trmIf_istc)
end

(* computation primitives *)
locale trm_if_subm = trm_if + assumes trmIf_subm [simp]: "M\<downharpoonright>(c\<^bold>? a \<^bold>: b) = M\<downharpoonright>c\<^bold>? M\<downharpoonright>a \<^bold>: M\<downharpoonright>b"
locale trm_app_subm = trm_dap +
  assumes trmApp_subm [simp]: "M\<downharpoonright>trmApp f T = trmApp f (map (\<lambda>t. M\<downharpoonright>t) T)"

(* a model of conditional statements, based on substitution or equality respectively *)
locale model_if = model_bool + trm_if +
  assumes tsat_if: "tbool A c \<Longrightarrow>
      (if tsat A c then tsat A ([x\<mapsto>a]\<downharpoonright>p) else tsat A ([x\<mapsto>b]\<downharpoonright>p)) = tsat A ([x\<mapsto>c \<^bold>? a \<^bold>: b]\<downharpoonright>p)"

(* XXX model_if_cmp a better name? *)
locale model_if_eq = model_bool + model_neg + model_eq + trm_if +
  assumes vcmp_if_eq: "tcmp A (c \<^bold>? a \<^bold>: b) \<longleftrightarrow> tbool A c \<and> (if tsat A c then vcmp (val A a) else vcmp (val A b))"
    and   tsat_if_eq: "tcmp A (c \<^bold>? a \<^bold>: b) \<Longrightarrow> (if tsat A c then val A a else val A b) = val A (c \<^bold>? a \<^bold>: b)"

(* XXX realizing here that the "no value in" formulation of nontermination reasoning
   is probably not as clean and useful as the descending-step reasoning approach,
   because this way we have to work hard to define and get strong no-value-in results
   like "if the condition hasn't produced a value *or* has produced a value but not boolean true
         *or* the the true case hasn't produced a value then the if doesn't produce a value..."
   whereas with descent reasoning we seem to get maximum-strength properties more readily.
locale model_if_nvi = model_if + model_nvi +
  assumes nvi_if_nc: "nvi A c i \<Longrightarrow> nvi A (c \<^bold>? a \<^bold>: b) (Suc i)"
    and   nvi_if_na: "..."
*)

(* a step model of conditional evaluation that can deduce both evaluation and non-evaluation *)
locale model_cmpin_if = model_boolin + model_cmpin + trm_if +
  assumes tcmpin_if: "tcmpin A (c \<^bold>? a \<^bold>: b) (Suc i)
                      \<Longrightarrow> tboolin A c i \<and> (if tsat A c then tcmpin A a i else tcmpin A b i)"
begin

lemma tcmpin_if_ex: "tcmpin A (c \<^bold>? a \<^bold>: b) i
                     \<Longrightarrow> \<exists>j<i. tboolin A c j \<and> (if tsat A c then tcmpin A a j else tcmpin A b j)"
  by (metis ex_least_nat_less tcmpin_0 tcmpin_if)

end


subsection "Functional operators as primitives"

(* If-then-else conditional evaluation as a primitive *)
locale trm_if_prim =
  fixes oprIf :: opr
begin
definition trmIf :: "trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" ("_\<^bold>? _ \<^bold>: _" [101,100,100] 100)
  where "c\<^bold>? a \<^bold>: b \<equiv> trmOpr oprIf 0 [c,a,b]"
sublocale trm_if_istc trmIf by (unfold_locales, unfold trmIf_def, simp)
end

(* Application of a function encoded as a definition number *)
locale trm_dap_prim =
  fixes oprApp :: "any \<Rightarrow> opr"
begin
definition trmApp :: "any \<Rightarrow> trm list \<Rightarrow> trm" where "trmApp d T \<equiv> trmOpr (oprApp d) 0 T"
sublocale trm_app_subm trmApp by (simp add: trmApp_def subm_opr_nb0 trm_app_subm_def)
end

locale trm_app2_prim =
  fixes oprApp2 :: "any \<Rightarrow> opr"
begin
definition trmApp2 :: "any \<Rightarrow> tc2" where "trmApp2 d a b \<equiv> trmOpr (oprApp2 d) 0 [a,b]"
sublocale trm_app2_istc trmApp2
  using istc2_trmOpr trm_app2_istc.intro trm_app2_prim.trmApp2_def by presburger
end

(* Application of a higher-order function *)
locale trm_app_prim =
  fixes oprApp :: opr
begin
definition trmApp :: tc2 where "trmApp f a \<equiv> trmOpr oprApp 0 [f,a]"
sublocale trm_app_istc trmApp
  using istc2_trmOpr trm_app_istc.intro trm_app_prim.trmApp_def by presburger
end


subsection "Functional operators defined in terms of other operators"

(* define 2-argument function application as a special case of k-ary function application *)
locale trm_app2_def = trm_dap
begin
definition trmApp2 :: "dfn \<Rightarrow> tc2" ("_\<^bold>[_, _\<^bold>]" [196,0] 195) where "d\<^bold>[a,b\<^bold>] \<equiv> trmApp d [a,b]"
sublocale trm_app2 trmApp2 .
end

locale trm_app2_pr = trm_app2_def +
  assumes n2pr_trmApp2: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>) \<Longrightarrow>
    n2pr (\<lambda>x y. \<lbrace>t x y\<^bold>[a x y, b x y\<^bold>]\<rbrace>)"

section "Definitions for resolving function applications"

(* a system with an arbitrary-but-fixed list of background definitions *)
locale trm_dfns =
  fixes dfns :: "trm list"
begin

(* determine whether d is the number of a valid k-argument definition with body term b *)
definition dfn_is :: "dfn \<Rightarrow> nat \<Rightarrow> trm \<Rightarrow> bool" where
  "dfn_is d k b \<equiv> d < length dfns \<and> dfns ! d = b \<and> fresh k b"

(* determine whether d is a valid definition, A is a valid arguments list for it,
   and the result of substituting these arguments into the definition is result term t *)
definition dfn_subp :: "dfn \<Rightarrow> trm list \<Rightarrow> trm \<Rightarrow> bool" where
  "dfn_subp d A t \<equiv> d < length dfns \<and> fun_body_subp (dfns ! d) A t"
definition dfn_sub2p :: "dfn \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> bool" where
  "dfn_sub2p d x y t \<equiv> dfn_subp d [x,y] t"

(* a definition number for an undefined function *)
definition dfn_bot :: "dfn" where "dfn_bot \<equiv> length dfns"


lemma dfn_isI: "d < length dfns \<Longrightarrow> dfns ! d = b \<Longrightarrow> fresh k b \<Longrightarrow> dfn_is d k b"
  by (simp add: trm_dfns.dfn_is_def)
lemma dfn_isE: "dfn_is d k b \<Longrightarrow> (d < length dfns \<Longrightarrow> dfns ! d = b \<Longrightarrow> fresh k b \<Longrightarrow> P) \<Longrightarrow> P"
  by (simp add: trm_dfns.dfn_is_def)

lemma dfn_is_bot: "dfn_is dfn_bot k b \<longleftrightarrow> False"
  by (simp add: dfn_is_def dfn_bot_def)


lemma dfn_subpI: "dfn_is d (length A) b \<Longrightarrow> trm_subl A b = t \<Longrightarrow> dfn_subp d A t"
  by (simp add: fun_body_subp_def trm_dfns.dfn_is_def trm_dfns.dfn_subp_def)

lemma dfn_subpE: "dfn_subp d A t \<Longrightarrow>
                  (\<And>b. dfn_is d (length A) b \<Longrightarrow> trm_subl A b = t \<Longrightarrow> P) \<Longrightarrow> P"
  by (simp add: fun_body_subp_def trm_dfns.dfn_is_def trm_dfns.dfn_subp_def)

(* useful special cases for particular function arities *)
lemma dfn_subpI2: "dfn_is d 2 b \<Longrightarrow> [0\<mapsto>x,1\<mapsto>y]\<downharpoonright>b = t \<Longrightarrow> dfn_subp d [x,y] t"
proof -
  assume d: "dfn_is d 2 b" and t: "[0\<mapsto>x,1\<mapsto>y]\<downharpoonright>b = t"
  then have "trm_subl [x,y] b = t" using subl_eqv_subm_2 by fastforce
  then show ?thesis
    by (metis d length_Cons list.size(3) nat_2 nat_numeral trm_dfns.dfn_subpI)
qed

lemma dfn_sub2pI: "dfn_is d 2 b \<Longrightarrow> [0\<mapsto>x,1\<mapsto>y]\<downharpoonright>b = t \<Longrightarrow> dfn_sub2p d x y t"
  using dfn_subpI2 subl_eqv_subm_2 trm_dfns.dfn_sub2p_def by blast

lemma dfn_sub2pE: "dfn_sub2p d x y t \<Longrightarrow>
                  (\<And>b. dfn_is d 2 b \<Longrightarrow> [0\<mapsto>x,1\<mapsto>y]\<downharpoonright>b = t \<Longrightarrow> P) \<Longrightarrow> P"
  by (metis One_nat_def Suc_1 dfn_sub2p_def length_Cons list.size(3) subl_eqv_subm_2
      trm_dfns.dfn_subpE)

(* Primitive-recursiveness proofs. These can't go in Syntax_Primrec
 * because it would introduce a circular dependency. *)
lemma n2pr_trm_fresh: "n2pr i \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y :: trm\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>fresh (i x y) (t x y)\<rbrace>)"
proof -
  assume i: "n2pr i" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  let ?f = "\<lambda>x y. \<not>list_ex (\<lambda>i'. free i' (t x y)) [i x y..<Suc \<lbrace>t x y\<rbrace>]"
  have correct: "\<And>x y. ?f x y = fresh (i x y) (t x y)"
  proof -
    fix x y
    show "?f x y = fresh (i x y) (t x y)"
    proof (cases "fresh (i x y) (t x y)")
      case True
      then show ?thesis by (metis Bex_set atLeastLessThan_iff fresh_nfreeE set_upt)
    next
      case False
      then obtain i' where "free i' (t x y) \<and> i' \<ge> i x y" unfolding fresh_def using linorder_not_less by blast
      then have "i' \<le> \<lbrace>t x y\<rbrace>" by (simp add: enc_fv free_trm)
      then have "\<exists>i' \<in> set [i x y..<Suc \<lbrace>t x y\<rbrace>]. free i' (t x y)"
        by (metis \<open>free i' (t x y) \<and> i x y \<le> i'\<close> atLeastAtMost_iff atLeastAtMost_upt)
      then show ?thesis by (meson Bex_set False)
    qed
  qed
  have "n2pr (\<lambda>x y. \<lbrace>?f x y\<rbrace>)"
  proof (intro n2pr_not n2pr_list_ex_capture)
    show "n2pr (\<lambda>t i. \<lbrace>cpx (trm_free_enc \<lbrace>0\<rbrace> \<langle>i, t\<rangle> - 1)\<rbrace>)"
    proof -
      have "n2pr (\<lambda>t i. trm_free_enc \<lbrace>0\<rbrace> \<langle>i, t\<rangle>)"
        using n2pr_trm_free_enc n2pr_cpairI n2pr_comp_subI[of trm_free_enc] by auto
      then show "n2pr (\<lambda>t i. \<lbrace>cpx (trm_free_enc \<lbrace>0\<rbrace> \<langle>i, t\<rangle> - 1)\<rbrace>)"
        using n2pr_cpxI n2pr_subI by fastforce
    qed
    show "\<forall>(a::trm) b. \<lbrace>cpx (trm_free_enc \<lbrace>0\<rbrace> \<langle>\<lbrace>b\<rbrace>,\<lbrace>a\<rbrace>\<rangle> - 1)\<rbrace> = \<lbrace>free b a\<rbrace>"
      using trm_free_enc_correct free_trm by auto
    show "n2pr (\<lambda>x y. \<lbrace>[i x y..<Suc \<lbrace>t x y\<rbrace>]\<rbrace>)"
      using n2pr_upt i t n2pr_SucI by presburger
    show "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)" using t .
  qed
  then show ?thesis using correct by simp
qed

lemma n2pr_fun_body_subp: "n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>A x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow>
                       n2pr (\<lambda>x y. \<lbrace>fun_body_subp (b x y) (A x y) (t x y)\<rbrace>)"
proof -
  assume b: "n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>)" and A: "n2pr (\<lambda>x y. \<lbrace>A x y\<rbrace>)" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  have "n2pr (\<lambda>x y. \<lbrace>fresh (length (A x y)) (b x y)\<rbrace>)"
    using n2pr_trm_fresh n2pr_length A b by auto
  then show "n2pr (\<lambda>x y. \<lbrace>fun_body_subp (b x y) (A x y) (t x y)\<rbrace>)"
    unfolding fun_body_subp_def using n2pr_trm_subl A b t by auto
qed

lemma n2pr_dfn_subp: "n2pr d \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow>
                       n2pr (\<lambda>x y. \<lbrace>dfn_subp (d x y) (l x y) (t x y)\<rbrace>)"
proof -
  assume d: "n2pr d" and l: "n2pr (\<lambda>x y. \<lbrace>l x y\<rbrace>)" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  let ?f = "\<lambda>x y. if d x y < length dfns then \<lbrace>fun_body_subp (dfns ! d x y) (l x y) (t x y)\<rbrace> else \<lbrace>False\<rbrace>"
  have pr: "n2pr ?f"
  proof (intro n2pr_if_strong)
    show "n2pr (\<lambda>x y. \<lbrace>d x y < length dfns\<rbrace>)"
      using n2pr_lt n2pr_length d by auto
    show "n2prc (\<lambda>x y. d x y < length dfns) (\<lambda>x y. \<lbrace>fun_body_subp (dfns ! d x y) (l x y) (t x y)\<rbrace>)"
    proof -
      let ?nf = "\<lambda>x y. \<lbrace>fun_body_subp (decode_undef (\<lbrace>opt_nth dfns (d x y)\<rbrace> - 1)) (l x y) (t x y)\<rbrace>"
      have "n2pr (\<lambda>x y. \<lbrace>decode_undef (\<lbrace>opt_nth dfns (d x y)\<rbrace> - 1) :: trm\<rbrace>)"
        using trm.n2pr_decode_undef d by auto
      then have pr: "n2pr ?nf"
        using n2pr_fun_body_subp d l t by auto
      have "\<forall>x y. d x y < length dfns \<longrightarrow> ?nf x y = ?f x y"
        by (metis decode_undef_encode encode_option_unwrap opt_nth_def)
      then show ?thesis using pr n2prc_def by auto
    qed
    show "n2prc (\<lambda>x y. \<not> d x y < length dfns) (\<lambda>x y. \<lbrace>False\<rbrace>)"
      by (simp add: n2prc_if_n2pr)
  qed
  have "\<And>x y. ?f x y = \<lbrace>dfn_subp (d x y) (l x y) (t x y)\<rbrace>" using dfn_subp_def by presburger
  then show ?thesis using pr by simp
qed

lemma n2pr_dfn_sub2p: "n2pr d \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>) \<Longrightarrow>
                       n2pr (\<lambda>x y. \<lbrace>dfn_sub2p (d x y) (a x y) (b x y) (t x y)\<rbrace>)"
proof -
  assume d: "n2pr d" and a: "n2pr (\<lambda>x y. \<lbrace>a x y\<rbrace>)" and b: "n2pr (\<lambda>x y. \<lbrace>b x y\<rbrace>)" and t: "n2pr (\<lambda>x y. \<lbrace>t x y\<rbrace>)"
  let ?f = "\<lambda>x y. \<lbrace>dfn_subp (d x y) [a x y, b x y] (t x y)\<rbrace>"
  have "n2pr (\<lambda>x y. \<lbrace>[a x y, b x y]\<rbrace>)" using a b by auto
  then have "n2pr ?f" using n2pr_dfn_subp d t by auto
  then show ?thesis unfolding dfn_sub2p_def by simp
qed

end

subsection "Inference rules for function application"

(* weak substitution rules suitable for any standard evaluation semantics,
   leaving it undefined whether functions of unevaluated arguments ever reduce *)
locale fun_appI = entails + trm_dfns + trm_dap + trm_type_obj +
  assumes ir_appI: "dfn_subp d A t \<Longrightarrow> \<forall>i<length A. \<Gamma> \<turnstile> (A!i) \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c 
                    \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>trmApp d A]c"
locale fun_appE = entails + trm_dfns + trm_dap + trm_type_obj +
  assumes ir_appE: "dfn_subp d A t \<Longrightarrow> \<forall>i<length A. \<Gamma> \<turnstile> (A!i) \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>trmApp d A]c
                    \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c"

locale fun_app2I = entails + trm_dfns + trm_app2 + trm_type_obj +
  assumes ir_app2I: "dfn_sub2p d x y t \<Longrightarrow> \<Gamma> \<turnstile> x \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> y \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c 
                     \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c"
locale fun_app2E = entails + trm_dfns + trm_app2 + trm_type_obj +
  assumes ir_app2E: "dfn_sub2p d x y t \<Longrightarrow> \<Gamma> \<turnstile> x \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> y \<^bold>O \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c 
                     \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c"

(* strong beta substitution suitable only for lazy evaluation semantics,
   which always works regardless of how the arguments evaluate if at all *)
locale fun_appsI = entails + trm_dfns + trm_dap +
  assumes ir_appsI: "dfn_subp d A t \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>trmApp d A]c"
locale fun_appsE = entails + trm_dfns + trm_dap +
  assumes ir_appsE: "dfn_subp d A t \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>trmApp d A]c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c"

locale fun_apps2I = entails + trm_dfns + trm_app2 +
  assumes ir_apps2I: "dfn_sub2p d x y t \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c"
locale fun_apps2E = entails + trm_dfns + trm_app2 +
  assumes ir_apps2E: "dfn_sub2p d x y t \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c \<Longrightarrow> \<Gamma> \<turnstile> [i\<Zpinj>t]c"


subsection "Modeling and truth preservation of function-application inference rules"

(* a model of strong function application where beta substitution works
   regardless of whether the arguments ever evaluate to anything *)
locale model_apps2 = model_subm + trm_dfns + trm_app2 +
  assumes tsat_apps2: "dfn_sub2p d x y t \<Longrightarrow> val A (d\<^bold>[x,y\<^bold>]) = val A t"
begin

lemma jt_apps2I [intro]: "pt P \<Longrightarrow> dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<Zpinj>d\<^bold>[x,y\<^bold>]]c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and d: "dfn_sub2p d x y t" and h: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have "tsat A ([i\<Zpinj>t]c)" by (elim pjtE)
  then show "tsat A ([i\<Zpinj>d\<^bold>[x, y\<^bold>]]c)"
    by (metis d subm_same_val trm_sub1_eq_subm tsat_apps2 val_subm_asn_trm)
qed

lemma jt_apps2E [intro]: "pt P \<Longrightarrow> dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<Zpinj>t]c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and d: "dfn_sub2p d x y t" and h: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have "tsat A ([i\<Zpinj>d\<^bold>[x,y\<^bold>]]c)" by (elim pjtE)
  then show "tsat A ([i\<Zpinj>t]c)"
    by (metis d subm_same_val trm_sub1_eq_subm tsat_apps2 val_subm_asn_trm)
qed

end

(* a model of weak function application where beta substitution is guaranteed to work
   only provided the function's arguments evaluate to a comparable object *)
(* these rules aren't strong enough to define a particular evaluation semantics precisely,
   so we'll need more precise evaluation-semantics-specific locales if we need that *)
(* XXX this "model" relies on syntactic substitution via dfn_sub2p, which is not quite right;
   a better more "semantic" approach would be to rely only on dfn_is
   and require the body to evaluate to the right value under the right asn2 assignment. *)
locale model_app2 = model_subm + model_cmp + model_type_obj + trm_dfns + trm_app2 +
  assumes tsat_app2: "dfn_sub2p d x y t \<Longrightarrow> tcmp A x \<Longrightarrow> tcmp A y \<Longrightarrow> val A (d\<^bold>[x,y\<^bold>]) = val A t"
begin

lemma jt_app2I [intro]: "pt P \<Longrightarrow> dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>O\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>O\<rbrakk> \<Longrightarrow>
                         P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<Zpinj>d\<^bold>[x,y\<^bold>]]c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and d: "dfn_sub2p d x y t" and hx: "P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>O\<rbrakk>" and hy: "P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>O\<rbrakk>" and
         h: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>t]c\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sc: "tsat A ([i\<Zpinj>t]c)" by (elim pjtE)
  have cx: "tcmp A x" by (meson hs hx pjtE pt tsat_type_obj)
  have cy: "tcmp A y" by (meson hs hy pjtE pt tsat_type_obj)
  show "tsat A ([i\<Zpinj>d\<^bold>[x, y\<^bold>]]c)"
    by (metis cx cy d sc subm_same_val trm_sub1_eq_subm tsat_app2 val_subm_asn_trm)
qed

lemma jt_app2E [intro]: "pt P \<Longrightarrow> dfn_sub2p d x y t \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>O\<rbrakk> \<Longrightarrow> P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>O\<rbrakk> \<Longrightarrow>
                         P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk> \<Longrightarrow> jt \<Gamma> ([i\<Zpinj>t]c)"
proof (intro jtI)
  fix A
  assume pt: "pt P" and d: "dfn_sub2p d x y t" and hx: "P \<C>\<lbrakk>\<Gamma> \<turnstile> x \<^bold>O\<rbrakk>" and hy: "P \<C>\<lbrakk>\<Gamma> \<turnstile> y \<^bold>O\<rbrakk>" and
         h: "P \<C>\<lbrakk>\<Gamma> \<turnstile> [i\<Zpinj>d\<^bold>[x,y\<^bold>]]c\<rbrakk>" and hs: "hsat A \<Gamma>"
  then have sc: "tsat A ([i\<Zpinj>d\<^bold>[x,y\<^bold>]]c)" by (elim pjtE)
  have cx: "tcmp A x" by (meson hs hx pjtE pt tsat_type_obj)
  have cy: "tcmp A y" by (meson hs hy pjtE pt tsat_type_obj)
  show "tsat A ([i\<Zpinj>t]c)"
    by (metis cx cy d sc subm_same_val trm_sub1_eq_subm tsat_app2 val_subm_asn_trm)
qed

end

(* a step model of conditional evaluation that can deduce both evaluation and non-evaluation.
   The last meta-implication could be a biconditional whenever app2 is primitive,
   but we avoid assuming this since non-primitive application could require multiple steps. *)
locale model_cmpin_app2 = trm_dfns + model_cmpin + trm_app2 +
  assumes tcmpin_app2: "dfn_is d 2 b \<Longrightarrow> tcmpin A (d\<^bold>[x,y\<^bold>]) (Suc i)
                        \<Longrightarrow> tcmpin A x i \<and> tcmpin A y i \<and> tcmpin (asn2 (val A x) (val A y)) b i"
begin

lemma tcmpin_app2_x: "dfn_is d 2 b \<Longrightarrow> tcmpin A (d\<^bold>[x,y\<^bold>]) (Suc i) \<Longrightarrow> tcmpin A x i"
  using tcmpin_app2 by blast
lemma tcmpin_app2_y: "dfn_is d 2 b \<Longrightarrow> tcmpin A (d\<^bold>[x,y\<^bold>]) (Suc i) \<Longrightarrow> tcmpin A y i"
  using tcmpin_app2 by blast
lemma tcmpin_app2_r: "dfn_is d 2 b \<Longrightarrow> tcmpin A (d\<^bold>[x,y\<^bold>]) (Suc i) \<Longrightarrow> tcmpin (asn2 (val A x) (val A y)) b i"
  using tcmpin_app2 by blast

lemma tcmpin_app2_ex: "dfn_is d 2 b \<Longrightarrow> tcmpin A (d\<^bold>[x,y\<^bold>]) i
                       \<Longrightarrow> \<exists>j<i. tcmpin A x j \<and> tcmpin A y j \<and>
                                 tcmpin (asn2 (val A x) (val A y)) b j"
  by (metis Suc_n_not_le_n le_neq_implies_less nle_le old.nat.exhaust tcmpin_0 tcmpin_app2_r
      tcmpin_app2_x tcmpin_app2_y)

end


subsection "Recursive definitions as operators in the generic syntax"

(* function definition and application syntax, assuming a background list of definitions *)
locale trm_dfn =
  fixes oprDfn :: "nat \<Rightarrow> opr"     (* encode a definition number into an operator *)
  assumes oprDfn_inj: "inj oprDfn"
begin

(* XXX can definition numbers just be operators?  No need for oprDfn?
   then dfnMap maps directly (some) operators to definitions? 
   Or maybe best to have a separate infinite definition space
   for reasoning about composition of definition sets/lists... 
   should definition maps actually just be lists? *)

(* a defining function is a HOL function taking a definition number
   and yielding the defined operator's body. *)
type_synonym dff = "dfn \<Rightarrow> trm"


(* Test whether a definition body represents a valid function of arity k,
   meaning that only variables (serving as parameters) strictly less than k are free in tb. *)
definition dfn_arity :: "nat \<Rightarrow> trm \<Rightarrow> bool" where
  "dfn_arity k tb \<equiv> trm_fresh k tb"


(* construct a defining function for use as a k-ary operator for typical small k *)
definition dff_cons0 :: "(trm \<Rightarrow> trm) \<Rightarrow> dff" (binder "\<^bold>D\<^sup>0" 110) where
    "dff_cons0 t d \<equiv> t (trmOpr (oprDfn d) 0 [])"
definition dff_cons1 :: "(dfn \<Rightarrow> (trm \<Rightarrow> trm) \<Rightarrow> trm \<Rightarrow> trm) \<Rightarrow> dff" (binder "\<^bold>D\<^sup>1" 110) where
    "dff_cons1 t d \<equiv> t d (\<lambda>ta. trmOpr (oprDfn d) 0 [ta]) (\<^bold>v\<^sub>0)"
definition dff_cons2 :: "(dfn \<Rightarrow> (trm \<Rightarrow> trm \<Rightarrow> trm) \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm) \<Rightarrow> dff" (binder "\<^bold>D\<^sup>2" 110) where
    "dff_cons2 t d \<equiv> t d (\<lambda>ta tb. trmOpr (oprDfn d) 0 [ta,tb]) (\<^bold>v\<^sub>0) (\<^bold>v\<^sub>1)"


(* inductive expansions of a definition *)

end

(* this locale expresses reasoning about a particular fixed definition list *)
locale trm_dfn_dfns = trm_dfn + trm_dfns
begin

(* a definition index is just a natural number 
type_synonym dfn = nat*)

(* convert a list of arguments to a defined function into a substitution map for its body *)
fun argmap :: "trm list \<Rightarrow> (var \<rightharpoonup> trm)" where
    "argmap [] = \<emptyset>\<^sub>m"
  | "argmap (a#A) = (argmap A)(length A\<mapsto>a)"

(* existence of a definition corresponding to a particular defining function *)
definition dex :: "dff \<Rightarrow> bool" where
  "dex f \<equiv> \<exists>d < length dfns. dfns!d = f d"

(* a definition number for a particular dff if one exists *)
definition some_dfn :: "dff \<Rightarrow> dfn" where
  "some_dfn f \<equiv> SOME d. d < length dfns \<and> dfns!d = f d"

abbreviation oprDff :: "dff \<Rightarrow> opr" where
  "oprDff f \<equiv> oprDfn (some_dfn f)"

(* shorthands for invoking a dff for a particular small number of arguments *)
definition trmDff0 :: "dff \<Rightarrow> trm" where 
  "trmDff0 f \<equiv> trmOpr (oprDff f) 0 []"
definition trmDff1 :: "dff \<Rightarrow> trm \<Rightarrow> trm" where 
  "trmDff1 f a \<equiv> trmOpr (oprDff f) 0 [a]"
definition trmDff2 :: "dff \<Rightarrow> trm \<Rightarrow> trm \<Rightarrow> trm" where 
  "trmDff2 f a b \<equiv> trmOpr (oprDff f) 0 [a,b]"

(* test whether an application is syntactically valid for some existent definition *)
(* XXX obsoleted by dfn_is? *)
definition app_valid :: "nat \<Rightarrow> trm list \<Rightarrow> bool" where
  "app_valid d T \<equiv> d < length dfns \<and> dfn_arity (length T) (dfns!d)"

(* test whether ty is the direct result of applying a function-operator invocation in tx *)
definition trm_dap :: "nat \<Rightarrow> trm list \<Rightarrow> trm \<Rightarrow> bool" where
  "trm_dap d T b \<equiv> app_valid d T \<and> b = argmap T \<downharpoonright> dfns!d"

lemma trm_appE: "trm_dap d T b \<Longrightarrow> (app_valid d T \<Longrightarrow> b = argmap T \<downharpoonright> dfns!d \<Longrightarrow> P) \<Longrightarrow> P"
  by (simp add: trm_dap_def)

(* there is at most one valid direct expansion of a function application operator *)
lemma trm_app_inj: "trm_dap d T b \<Longrightarrow> trm_dap d T b' \<Longrightarrow> b = b'"
  by (simp add: trm_dap_def)

(* all free variables in a valid function call are less than the argument count *)
lemma trm_free_app_valid: "trm_free v (dfns!d) \<Longrightarrow> app_valid d T \<Longrightarrow> v < length T"
  by (simp add: app_valid_def dfn_arity_def trm_fresh_def)

(* old, probably obsolete
(* test whether ty is the direct result of applying a function-operator invocation in tx *)
inductive trm_dap :: "trm \<Rightarrow> trm \<Rightarrow> bool" where
    "trm_dap tx ty" if "tx = trmOpr op 0 A" and "ty = argmap A \<downharpoonright> tb" and
                       "op = oprDfn d" and "d < length dfns" and "dfns!d = tb" and 
                       "dfn_arity (length A) tb"


(* there is at most one valid direct expansion of a function application operator *)
lemma trm_app_inj: "trm_dap tx ty \<Longrightarrow> trm_dap tx ty' \<Longrightarrow> ty = ty'"
proof (cases rule: trm_dap.cases, simp)
  fix op A tb d
  assume tx: "tx = trmOpr op 0 A" and ty: "ty = argmap A \<downharpoonright> tb" and 
         op: "op = oprDfn d" and tb: "dfns ! d = tb"
  show "trm_dap tx ty' \<Longrightarrow> ty = ty'"
  proof (cases rule: trm_dap.cases, simp)
    fix op' A' tb' d'
    assume tx': "tx = trmOpr op' 0 A'" and ty': "ty' = argmap A' \<downharpoonright> tb'" and 
           op': "op' = oprDfn d'" and tb': "dfns ! d' = tb'"
    from tx and tx' have "op = op'" by (simp)
    then have "oprDfn d = oprDfn d'" by (simp add: op op')
    with oprDfn_inj have d: "d = d'" by (elim injD)
    with tb and tb' have tb: "tb = tb'" by (simp)
    from tx and tx' have A: "A = A'" by (simp)
    show "ty = ty'" by (simp add: ty ty' A tb)
  qed
qed
*)

end

context trm_dfn
begin

(* for any finite set of defining functions there is a definition list in which all of them exist *)
(* closed under union of dff sets etc *)

(* equivalence-preserving transformations: e.g., renumbering, union of definition lists *)
(* we can express these in terms of defining function dff sets *)

end

(* example: the Liar paradox as a recursive definition *)
locale trm_dfn_liar = trm_dfn + trm_neg
begin

definition Liar :: dff where
  "Liar \<equiv> \<^bold>D\<^sup>0L. \<^bold>\<not>L"

lemma "Liar d = \<^bold>\<not>trmOpr (oprDfn d) 0 []"
  by (simp add: Liar_def dff_cons0_def)

end

(* example: recursive definition of addition 
locale trm_dfn_add = trm_dfn + trm_nat
begin
(* XXX need more syntax to do this right... *)

definition Add :: dff where
  "Add \<equiv> \<^bold>D\<^sup>2A. (\<lambda>a b. A \<^bold>0 (\<^bold>S b))"  (* definition is wrong, the point for now is the recursion *)

(* we could probably set up fancier syntax rewriting so that this would be just:
  "Add \<equiv> \<^bold>D\<^sup>2A a b. A ..." or maybe "Add \<equiv> \<^bold>D\<^sup>2A(a,b). A ..." *)

end
*)


subsection "Lambda calculus-style recursive higher-order functions"

(* function definition and application syntax, higher-order lambda calculus style *)
locale trm_fun_app_prim =
  fixes oprFun :: opr
    and oprApp :: opr
begin

(* Recursive function taking na arguments and binding nb=1+na variables in the body.
   Free variable 0 in the body names the function being defined for recursive calls. *)
definition trmFun :: "nat \<Rightarrow> trm \<Rightarrow> trm" where
  "trmFun na tb \<equiv> trmOpr oprFun (Suc na) [tb]"

(* Application operator taking any number of arguments: invoke function f on argument list A *)
definition trmApp :: "trm \<Rightarrow> trm list \<Rightarrow> trm" where
  "trmApp f A \<equiv> trmOpr oprApp 0 (f # A)"

(* XXX would be nice to have pretty bold-variant syntax for this, for example:
    \<^bold>\<lambda>f\<^bold>(x1,...,xn\<^bold>)   means trmOpr (Suc n) [f,x1,...,xn]
    f\<^bold>(x1,...,xn\<^bold>)    means trmApp 0 [x1,...,xn] *)

(* XXX this multi-argument support appears easy in principle but may be unnecessary,
   as we could in principle do everything with currying as per lambda calculus.
   But that approach might make other things like fixed-points a bit more complex.  To be seen. *)


(* substitution function for function for argument substitution during function application *)
fun trm_subs_app :: "nat \<Rightarrow> trm \<Rightarrow> trm list \<Rightarrow> (var \<Rightarrow> trm)" where
    "trm_subs_app na tb A (0) = trmFun na tb"
  | "trm_subs_app na tb A (Suc v) = A!v"

(* test whether ty is the direct result of applying a function in tx *)
inductive trm_dap :: "trm \<Rightarrow> trm \<Rightarrow> bool" where
    "trm_dap tx ty" if "tx = trmApp (trmFun na tb) A" and "trm_fresh na tb" and 
                       "ty = trm_subs (trm_subs_app na tb A) tb"

(* Inductively perform beta expansion of function invocations in a term *)
(*
inductive trm_fix :: "trm \<Rightarrow> trm \<Rightarrow> bool" where
    "trm_fix tx tx"
  | "trm_fix tx tz" if "trm_fix tx ty" and "trm_fix ty tz"
  | "trm_fix tx ty" if "tx = trm_subs1 vs tax tv" and "ty = trm_subs1 vs tay tv" and "trm_dap tax tay"
*)

end


end
