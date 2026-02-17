(* Cantor pairings: a standard function injecting pairs of natural numbers into natural numbers.
   Authors (alphabetical): Elliot Bobrow, Bryan Ford, Sascha Kehrli, Stefan Milenković *)

theory CantorPairing
  imports Main "HOL-Library.Discrete_Functions"
begin

subsection "Cantor's pairing function"

(* Cantor's pairing function embedding natural numbers x and y into a natural number z *)
definition cpair :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cpair x y = ((x + y) * Suc (x + y)) div 2 + y"

subsubsection "Cantor Tuple Syntax"

nonterminal cpair_args

syntax
  "_cpair"      :: "nat => cpair_args => nat"        ("\<langle>_,_\<rangle>")
  "_cpair_arg"  :: "nat => cpair_args"               ("_")
  "_cpair_args" :: "nat => cpair_args => cpair_args" ("_,_")
translations
  "\<langle>x, y\<rangle>" == "CONST cpair x y"
  "_cpair x (_cpair_args y z)" == "_cpair x (_cpair_arg (_cpair y z))"

subsubsection "Cantor pair definitions and lemmas"

(* recover w=x+y from the pair z *)
definition cpzw :: "nat \<Rightarrow> nat" where
  "cpzw z \<equiv> (floor_sqrt (8 * z + 1) - 1) div 2"

(* recover t from w *)
definition cpwt :: "nat \<Rightarrow> nat" where
  "cpwt w \<equiv> (w * Suc w) div 2"

(* recover y from a pair z *)
definition cpy :: "nat \<Rightarrow> nat" where
  "cpy z \<equiv> z - cpwt (cpzw z)"

(* recover x from a pair z *)
definition cpx :: "nat \<Rightarrow> nat" where
  "cpx z \<equiv> cpzw z - cpy z"


lemma cpyI: "cpzw z = w \<Longrightarrow> z - cpwt w = y \<Longrightarrow> cpy z = y"
  unfolding cpy_def
  by (simp)

lemma cpair_y_le_z: "\<langle>x,y\<rangle> = z \<Longrightarrow> y \<le> z"
  unfolding cpair_def
  by (auto)


lemma cpwtI: "8*t+1 = (2*w+1)\<^sup>2 \<Longrightarrow> cpwt w = t"
  unfolding cpwt_def
proof -
  assume "8*t+1 = (2*w+1)\<^sup>2"
  then have "8*t+1 = (2*w+1)*(2*w+1)" by (simp add: power2_eq_square)
  then have "8*t+1 = 4*w*w + 4*w + 1" by (simp)
  then have "8*t = 4*w*w + 4*w" by (simp)
  then have "2*t = w*w + w" by (simp)
  then have "t = (w*w + w) div 2" by (simp)
  then show "(w * Suc w) div 2 = t" by (simp)
qed


lemma cpzwI: "(2*w+1)\<^sup>2 \<le> 8*z+1 \<Longrightarrow> 8*z+1 < (2*w+3)\<^sup>2 \<Longrightarrow> cpzw z = w"
proof -
  assume zlo: "(2*w+1)\<^sup>2 \<le> 8*z+1" and zhi: "8*z+1 < (2*w+3)\<^sup>2"

  (* we need to deal with a lower and an upper range of z *)
  have "8*z+1 < (Suc (2*w+1))\<^sup>2 \<or> (2*w+2)\<^sup>2 \<le> 8*z+1" by (auto)
  then show "cpzw z = w"
  proof (rule disjE)

    (* lower range of z *)
    assume zmid: "8*z+1 < (Suc (2*w+1))\<^sup>2"
    from zlo and zmid have "floor_sqrt (8*z+1) = 2*w+1" by (rule floor_sqrt_unique)
    then have "floor_sqrt (8*z+1)-1 = 2*w" by (simp)
    then have "(floor_sqrt (8*z+1)-1) div 2 = w" by (simp)
    then show "cpzw z = w" 
      unfolding cpzw_def by (simp)

  next

    (* upper range of z *)
    assume zmid: "(2*w+2)\<^sup>2 \<le> 8*z+1"
    have s2: "2*w+3 = Suc (2*w+2)" by (simp)
    from s2 and zhi have zhi': "8*z+1 < (Suc (2*w+2))\<^sup>2" by (rule subst)
    from zmid and zhi' have "floor_sqrt (8*z+1) = 2*w+2" by (rule floor_sqrt_unique)
    then have "floor_sqrt (8*z+1)-1 = 2*w+1" by (simp)
    then have "(floor_sqrt (8*z+1)-1) div 2 = w" by (simp)
    then show "cpzw z = w" 
      unfolding cpzw_def by (simp)

  qed
qed

lemma cpzw_xy: "w = x+y \<Longrightarrow> (2*w+1)\<^sup>2 + 8*y = 8*z+1 \<Longrightarrow> cpzw z = w"
proof -
  assume pw: "w = x+y" and pz: "(2*w+1)\<^sup>2 + 8*y = 8*z+1"

  (* prove the lower bound on z *)
  from pz have zlo: "(2*w+1)\<^sup>2 \<le> 8*z+1" by (simp)

  have s1: "Suc (2*w+2) = 2*w+3" by (auto)
  have s2: "4*w*w + 12*w + 9 = (Suc (2*w+2))\<^sup>2" by (simp add: power2_eq_square)
  from s1 and s2 have s3: "4*w*w + 12*w + 9 = (2*w+3)\<^sup>2" by (rule subst)

  (* prove the upper bound on z *)
  from pw and pz have "8*z+1 \<le> (2*w+1)\<^sup>2 + 8*w" by (simp)
  then have "8*z+1 \<le> 4*w*w + 12*w + 1" by (simp add: power2_eq_square)
  then have "8*z+1 < 4*w*w + 12*w + 9" by (simp)
  then have zhi: "8*z+1 < (2*w+3)\<^sup>2" by (simp add: s3)

  from zlo and zhi show "cpzw z = w" by (rule cpzwI)
qed

lemma cpair_xyw: "\<langle>x,y\<rangle> = z \<Longrightarrow> w = x+y \<Longrightarrow> (2*w+1)\<^sup>2 + 8*y = 8*z+1"
proof -
  assume z: "\<langle>x,y\<rangle> = z" and w: "w = x+y"
  from z have "(w * Suc w) div 2 + y = z" unfolding cpair_def by (simp add: w)
  then have "(w * Suc w) + 2*y = 2*z" by (auto)
  then have "w*w + w + 2*y = 2*z" by (simp)
  then have "4*w*w + 4*w + 1 + 8*y = 8*z+1" by (simp)
  then show "(2*w+1)\<^sup>2 + 8*y = 8*z+1" by (simp add: power2_eq_square)
qed

lemma cpairE: "\<langle>x,y\<rangle> = z \<Longrightarrow> (\<And>w t. x+y = w \<Longrightarrow> (2*w+1)\<^sup>2 = 8*t+1 \<Longrightarrow> t+y = z \<Longrightarrow> P) \<Longrightarrow> P"
proof -
  assume p: "\<langle>x,y\<rangle> = z" and h: "\<And>w t. x+y = w \<Longrightarrow> (2*w+1)\<^sup>2 = 8*t+1 \<Longrightarrow> t+y = z \<Longrightarrow> P"
  show P
  proof -
    have xy: "x+y = x+y" by (simp)
    from p and xy have xyz: "(2*(x+y)+1)\<^sup>2 + 8*y = 8*z+1" by (rule cpair_xyw)
    from xyz have wt: "(2*(x+y)+1)\<^sup>2 = 8*(z-y)+1" by (simp)
    from p have ylez: "y \<le> z" by (rule cpair_y_le_z)
    from ylez have tyz: "(z-y)+y = z" by (auto)
    from xy and wt and tyz show "P" by (rule h)
  qed
qed


lemma cpair_cpzw: "\<langle>x,y\<rangle> = z \<Longrightarrow> w = x+y \<Longrightarrow> cpzw z = w"
proof -
  assume z: "\<langle>x,y\<rangle> = z" and w: "w = x+y"
  from z and w have wz: "(2*w+1)\<^sup>2 + 8*y = 8*z+1" by (rule cpair_xyw)
  from w and wz show "cpzw z = w" by (rule cpzw_xy)
qed


(* extraction of the second element y from a pair z *)
lemma cpair_cpy: "\<langle>x,y\<rangle> = z \<Longrightarrow> cpy z = y"
proof -
  assume p: "\<langle>x,y\<rangle> = z"
  from p show "cpy z = y"
  proof (elim cpairE)
    fix w t
    assume w: "x + y = w" and wt: "(2 * w + 1)\<^sup>2 = 8 * t + 1" and tyz: "t + y = z"

    from wt have wt': "8 * t + 1 = (2 * w + 1)\<^sup>2" by (simp)
    from wt' have cpwt: "cpwt w = t" by (rule cpwtI)
    
    from w have w': "w = x + y" by (simp)
    from wt and tyz have wyz: "(2*w+1)\<^sup>2+8*y = 8*z+1" by (simp)
    from w' and wyz have zw: "cpzw z = w" by (rule cpzw_xy)

    from zw show "cpy z = y"
    proof (intro cpyI)
      from tyz and cpwt show "z - cpwt w = y"
        by (simp)
    qed
  qed
qed

(* extraction of the first element x from a pair z  *)
lemma cpair_cpx: "\<langle>x,y\<rangle> = z \<Longrightarrow> cpx z = x"
proof -
  assume p: "\<langle>x,y\<rangle> = z"
  from p show "cpx z = x"
  proof (elim cpairE)
    fix w t
    assume w: "x + y = w" and wt: "(2 * w + 1)\<^sup>2 = 8 * t + 1" and tyz: "t + y = z"
    from w have w': "w = x + y" by (simp)
    from p and w' have cpzw: "cpzw z = w" by (rule cpair_cpzw)
    from p have cpy: "cpy z = y" by (rule cpair_cpy)
    from w and cpzw and cpy show "cpx z = x"
      unfolding cpx_def
      by (simp)
  qed
qed

(* simplification rules *)
lemma cpair_cpx_simp [simp]: "cpx \<langle>x,y\<rangle> = x"
  by (rule cpair_cpx, simp)

lemma cpair_cpy_simp [simp]: "cpy \<langle>x,y\<rangle> = y"
  by (rule cpair_cpy, simp)

(* elimination rule for reasoning about disjointness *)
lemma cpair_eqE [elim]: "\<langle>x,y\<rangle> = \<langle>x',y'\<rangle> \<Longrightarrow> (x' = x \<Longrightarrow> y' = y \<Longrightarrow> P) \<Longrightarrow> P"
proof -
  assume eq: "\<langle>x,y\<rangle> = \<langle>x',y'\<rangle>" and p: "x' = x \<Longrightarrow> y' = y \<Longrightarrow> P"
  from eq have "cpx (\<langle>x',y'\<rangle>) = x" by (rule cpair_cpx)
  then have xeq: "x' = x" by (simp)
  from eq have "cpy (\<langle>x',y'\<rangle>) = y" by (rule cpair_cpy)
  then have yeq: "y' = y" by (simp)
  from xeq and yeq show "P" by (rule p)
qed

(* inequalities *)
lemma cpair_xle [simp]: "x \<le> \<langle>x,y\<rangle>"
proof -
  have "\<And>w. 2*w \<le> w*Suc w" by (simp)
  then have "2*(x+y) \<le> (x+y)*Suc (x+y)" .
  then have "x+y \<le> ((x+y)*Suc(x+y)) div 2" by (simp)
  then have "x \<le> ((x+y)*Suc(x+y)) div 2 + y" by (simp)
  then show "x \<le> \<langle>x,y\<rangle>" unfolding cpair_def .
qed

lemma cpair_xlt: "y \<noteq> 0 \<Longrightarrow> x < \<langle>x,y\<rangle>"
  by (metis add_diff_cancel_right' cpair_def cpair_eqE cpair_xle diff_le_self dual_order.strict_trans
      linorder_neqE_nat linorder_not_less nat_arith.rule0)

lemma cpair_yle [simp]: "y \<le> \<langle>x,y\<rangle>"
  unfolding cpair_def by (simp)

lemma cpair_ylt: "x \<noteq> 0 \<Longrightarrow> y < \<langle>x,y\<rangle>"
  by (metis add.commute add_0 cpair_cpy_simp cpair_def cpair_xle dual_order.strict_trans1
      le_eq_less_or_eq linorder_not_le not_add_less2)

lemma div_le: "2 * (y :: nat) < (Suc x) * (Suc (Suc x)) \<Longrightarrow> y < ((Suc x) * (Suc (Suc x))) div 2"
proof -
  assume "2 * y < (Suc x) * (Suc (Suc x))"
  then show "y < ((Suc x) * (Suc (Suc x))) div 2"
    by (metis Suc_1 Suc_mult_less_cancel1 dvd_mult_div_cancel even_Suc even_mult_iff)
qed

lemma z_le_ineq: "z < (Suc (cpzw z) * Suc (Suc (cpzw z))) div 2"
proof -
  let ?w = "cpzw z"
  have "?w = (floor_sqrt (8 * z + 1) - 1) div 2" unfolding cpzw_def by (simp)
  then have "2 * ?w + 3 > floor_sqrt (8 * z + 1)" by (simp)
  then have "(2 * ?w + 3)\<^sup>2 > 8 * z + 1" using le_floor_sqrt_iff linorder_not_le by blast
  then have "8 * z < 4 * ?w\<^sup>2 + 12 * ?w + 9 - 1" by (simp add: power2_eq_square algebra_simps)
  then have "8 * z < 4 * (?w + 1) * (?w + 2)" by (simp add: power2_eq_square add_mult_distrib)
  then show ?thesis using div_le by (simp add: algebra_simps)
qed

lemma yw_ineq: "cpy z \<le> cpzw z"
proof (rule ccontr)
  let ?y = "cpy z"
  let ?w = "cpzw z"

  assume "\<not> ?y \<le> ?w"
  then have "?y \<ge> Suc ?w" by (simp)
  then have "z - (?w * Suc ?w) div 2 \<ge> Suc ?w"
    unfolding cpy_def cpwt_def
    by (simp)
  then have "z \<ge> (?w * Suc ?w + 2 * Suc ?w) div 2" by (simp)
  then have "z \<ge> (Suc ?w * Suc (Suc ?w)) div 2" by (simp)
  from this and z_le_ineq show False
    using linorder_not_less by (blast)
qed

lemma zw_ineq: "z \<ge> (cpzw z * Suc (cpzw z)) div 2"
proof -
  let ?w = "cpzw z"

 have "2 * ?w \<le> floor_sqrt (8 * z + 1) - 1" unfolding cpzw_def by (simp)
  then have ineq1: "2 * ?w + 1 \<le> floor_sqrt (8 * z + 1) - 1 + 1" by (linarith)
  have "1 \<le> 8 * z + 1" by (simp add: power2_eq_square)
  then have ineq2: "floor_sqrt (8 * z + 1) \<ge> 1"
    using le_floor_sqrtI by simp
  have "2 * ?w + 1 \<le> floor_sqrt (8 * z + 1)"
    using ineq1 ineq2 by (simp)
  then have "(2 * ?w + 1)\<^sup>2 \<le> 8 * z + 1"
    using le_floor_sqrt_iff by (simp)
  then have "8 * z \<ge> 4 * ?w\<^sup>2 + 4 * ?w"
    by (simp add: power2_eq_square)
  then have "z \<ge> (?w\<^sup>2 + ?w) div 2" by (simp)
  then show ?thesis by (simp add: power2_eq_square)
qed

lemma xyw_eq: "cpx z + cpy z = cpzw z"
  unfolding cpx_def
  using yw_ineq
  by (simp)

lemma cpair_inv[simp]: "\<langle>cpx z, cpy z\<rangle> = z"
proof -
  let ?x = "cpx z"
  let ?y = "cpy z"
  let ?w = "cpzw z"

  have "\<langle>?x,?y\<rangle> = ((?x + ?y) * Suc (?x + ?y)) div 2 + ?y"
    unfolding cpair_def by (simp)
  also have "... = (?w * Suc ?w) div 2 + ?y" using xyw_eq by (simp)
  also have "... = z"
    unfolding cpy_def cpwt_def
    using zw_ineq
    by auto
  finally show ?thesis by (simp)
qed

lemma cpair_surj: "\<exists> x y. z = \<langle>x,y\<rangle>"
proof -
  have "z = \<langle>(cpx z),(cpy z)\<rangle>" by (simp)
  then show ?thesis by blast
qed

lemma cpx_le [simp]: "cpx z \<le> z"
proof -
  from cpair_surj obtain x y where "z = \<langle>x,y\<rangle>" by blast
  then show ?thesis by simp
qed

lemma cpy_le [simp]: "cpy z \<le> z"
  unfolding cpy_def by (simp)

(* monotonicity *)
lemma cpair_y_le: "y \<le> y' \<Longrightarrow> \<langle>x,y\<rangle> \<le> \<langle>x,y'\<rangle>"
proof -
  assume "y \<le> y'"
  then have "(x+y)*(x+y+1)+2*y \<le> (x+y')*(x+y'+1)+2*y'"
    by (simp add: add_mono mult_le_mono)
  then show ?thesis unfolding cpair_def by (simp add: Euclidean_Rings.div_le_mono)
qed

lemma cpair_y_mono: "y < y' \<Longrightarrow> \<langle>x,y\<rangle> < \<langle>x,y'\<rangle>"
  using cpair_y_le le_eq_less_or_eq by auto

lemma cpair_x_le: "x \<le> x' \<Longrightarrow> \<langle>x,y\<rangle> \<le> \<langle>x',y\<rangle>"
proof -
  assume "x \<le> x'"
  then have "(x+y)*(x+y+1)+2*y \<le> (x'+y)*(x'+y+1)+2*y"
    by (meson add_right_mono mult_le_mono)
  then show ?thesis unfolding cpair_def by (simp add: Euclidean_Rings.div_le_mono)
qed

lemma cpair_x_mono: "x < x' \<Longrightarrow> \<langle>x,y\<rangle> < \<langle>x',y\<rangle>"
  by (metis cpair_eqE cpair_x_le nless_le)

lemma cpair_sum_lt: "x1 + y1 < x2 + y2 \<Longrightarrow> y1 < y2 \<Longrightarrow> \<langle>x1, y1\<rangle> < \<langle>x2, y2\<rangle>"
  by (metis add_less_mono cpair_def cpair_x_mono nat_arith.rule0)

lemma "a < b \<Longrightarrow> \<langle>a, b, c\<rangle> > \<langle>b, a, c\<rangle>"
proof -
  assume "a < b"
  then have "\<langle>b, c\<rangle> > \<langle>a, c\<rangle>" by (simp add: cpair_x_mono)
  then show ?thesis
    oops

(* special case: the zero pair *)
lemma cpair_zero: "\<langle>0,0\<rangle> = 0"
  by (metis cpair_inv cpair_xle cpair_yle le_zero_eq)


subsection "Triples"

definition ctriple :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ctriple x y z = \<langle>x, y, z\<rangle>"

definition ctx :: "nat \<Rightarrow> nat" where
  "ctx t = cpx t"

definition cty :: "nat \<Rightarrow> nat" where
  "cty t = cpx (cpy t)"

definition ctz :: "nat \<Rightarrow> nat" where
  "ctz t = cpy (cpy t)"


lemma ctriple_ctx: "\<langle>x,y,z\<rangle> = t \<Longrightarrow> ctx t = x"
  unfolding ctriple_def ctx_def by (auto)

lemma ctriple_cty: "\<langle>x,y,z\<rangle> = t \<Longrightarrow> cty t = y"
  unfolding ctriple_def cty_def by (auto)

lemma ctriple_ctz: "\<langle>x,y,z\<rangle> = t \<Longrightarrow> ctz t = z"
  unfolding ctriple_def ctz_def by (auto)

(* simplification rules *)
lemma ctriple_ctx_simp [simp]: "ctx (\<langle>x,y,z\<rangle>) = x"
  unfolding ctriple_def ctx_def by (simp)

lemma ctriple_cty_simp [simp]: "cty (\<langle>x,y,z\<rangle>) = y"
  unfolding ctriple_def cty_def by (simp)

lemma ctriple_ctz_simp [simp]: "ctz (\<langle>x,y,z\<rangle>) = z"
  unfolding ctriple_def ctz_def by (simp)

(* elimination rule for reasoning about disjointness *)
lemma ctriple_eqE [elim]: "\<langle>x,y,z\<rangle> = \<langle>x',y',z'\<rangle> \<Longrightarrow> 
                           (x' = x \<Longrightarrow> y' = y \<Longrightarrow> z' = z \<Longrightarrow> P) \<Longrightarrow> P"
proof -
  assume eq: "\<langle>x,y,z\<rangle> = \<langle>x',y',z'\<rangle>" and p: "x' = x \<Longrightarrow> y' = y \<Longrightarrow> z' = z \<Longrightarrow> P"
  from eq have "ctx (\<langle>x',y',z'\<rangle>) = x" by (rule ctriple_ctx)
  then have xeq: "x' = x" by (simp)
  from eq have "cty (\<langle>x',y',z'\<rangle>) = y" by (rule ctriple_cty)
  then have yeq: "y' = y" by (simp)
  from eq have "ctz (\<langle>x',y',z'\<rangle>) = z" by (rule ctriple_ctz)
  then have zeq: "z' = z" by (simp)
  from xeq and yeq and zeq show "P" by (rule p)
qed


subsection "Encoding lists of natural numbers"

fun lenc :: "nat list \<Rightarrow> nat" where
  "lenc ([]) = 0" |
  "lenc (n # l) = Suc (\<langle>n,(lenc l)\<rangle>)"

fun ldec :: "nat \<Rightarrow> nat list" where
  "ldec (0) = []" |
  "ldec (Suc e) = cpx e # ldec (cpy e)"

(* basic theorem: an encoded list may be decoded to the same list *)
lemma ldec_lenc [simp]: "ldec (lenc l) = l"
  by (induction l, auto)



subsection "Vectors of arbitrary but known fixed length"

(* Encode a vector represented by a list into a natural number (but doesn't encode the length) *)
fun venc :: "nat list \<Rightarrow> nat" where
  "venc ([]) = 0" |
  "venc (n # v) = \<langle>n,(venc v)\<rangle>"

(* Decode a vector of a known length into a HOL list of natural numbers *)
fun vdec :: "nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "vdec (0) e = []" |
  "vdec (Suc lp) e = cpx e # vdec lp (cpy e)"

(*
lemma "l = length v \<Longrightarrow> vdec l (venc v) = v"
proof (induction l arbitrary: v, auto)
  fix l v
  assume "\<And>v. l = length v \<Longrightarrow> vdec (length v) (venc v) = v" and "Suc l = length (v :: nat list)"
  show "vdec (length v) (venc v) = v"
  proof (cases v, auto)
  qed
qed
*)


end
