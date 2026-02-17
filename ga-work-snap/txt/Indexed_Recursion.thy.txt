(* Codable HOL datatypes that index the partial- and general-recursive functions *)
(* XXX rename Recursion_Index.thy or somesuch? *)
theory Indexed_Recursion
  imports Recursion List_Recursion
begin


subsection "The four standard initial functions"

(* the four standard recursive initial function indices *)
datatype rifidx =
  rInit0 |
  rInitS |
  rInitL |
  rInitR

(* give the standard initial functions a Gödel coding *)
instantiation rifidx :: coding
begin

(* make the standard initial functions codable *)
fun rifcode :: "rifidx \<Rightarrow> nat" where
    "rifcode rInit0 = 0"
  | "rifcode rInitS = 1"
  | "rifcode rInitL = 2"
  | "rifcode rInitR = 3"

definition
  encode_grifc_def: "encode (x::rifidx) \<equiv> rifcode x"

lemma encode_grifc_inj: "inj (encode::rifidx \<Rightarrow> any)"
proof (intro injI)
  fix x y
  show "\<lbrace>x::rifidx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y"
    unfolding encode_grifc_def
  proof (cases x, auto)
    show "rifcode y = 0 \<Longrightarrow> rInit0 = y" by (cases y, auto)
  next
    show "Suc 0 = rifcode y \<Longrightarrow> rInitS = y" by (cases y, auto)
  next
    show "rifcode y = 2 \<Longrightarrow> rInitL = y" by (cases y, auto)
  next
    show "rifcode y = 3 \<Longrightarrow> rInitR = y" by (cases y, auto)
  qed
qed

instance proof qed (rule encode_grifc_inj)
end

(* the four standard recursive initial functions indexed by their codes *)
definition rifstd :: "rifidx \<Rightarrow> n2f" where
  "rifstd i \<equiv> [(\<lambda>x y. 0), (\<lambda>x y. Suc x), (\<lambda>x y. x), (\<lambda>x y. y)] ! \<lbrace>i\<rbrace>"

(* testing whether a natural number is a valid initial function code *)
definition is_rifidx :: "nat \<Rightarrow> bool" where
  "is_rifidx n \<equiv> n \<in> range (encode :: rifidx \<Rightarrow> nat)"

lemma rifidx_range: "is_rifidx n \<longleftrightarrow> (n < 4)"
proof (intro iffI)
  assume "is_rifidx n"
  then obtain i where eq: "n = \<lbrace>i :: rifidx\<rbrace>"
    using is_rifidx_def by blast
  have "\<lbrace>i\<rbrace> < 4"
    by (cases i, auto simp: encode_grifc_def)
  then show "n < 4"
    by (simp add: eq)
next
  assume lt: "n < 4"
  show "is_rifidx n"
  proof (cases "n = 0")
    show "n = 0 \<Longrightarrow> is_rifidx n"
      by (metis is_rifidx_def encode_grifc_def rangeI rifcode.simps(1))
  next
    assume n0: "n \<noteq> 0"
    show "is_rifidx n"
    proof (cases "n = 1")
      show "n = 1 \<Longrightarrow> is_rifidx n"
        by (metis is_rifidx_def encode_grifc_def rangeI rifcode.simps(2))
    next
      assume n1: "n \<noteq> 1"
      show "is_rifidx n"
      proof (cases "n = 2")
        show "n = 2 \<Longrightarrow> is_rifidx n"
          by (metis is_rifidx_def encode_grifc_def rangeI rifcode.simps(3))
      next
        assume "n \<noteq> 2"
        then have "n = 3"
          using lt n0 n1 by linarith
        then show "is_rifidx n"
          by (metis is_rifidx_def encode_grifc_def rangeI rifcode.simps(4))
      qed
    qed
  qed
qed

(* testing whether a natural number encodes a rifidx is primitve recursive *)
lemma n2pr_is_rifidx [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>is_rifidx (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n"
  then have "n2pr (\<lambda>x y. \<lbrace>n x y < 4\<rbrace>)" by auto
  then show "n2pr (\<lambda>x y. \<lbrace>is_rifidx (n x y)\<rbrace>)" by (simp add: rifidx_range)
qed


subsection "An arbitrary selection of initial functions expressed as a type-class"

class rifsel = coding +
  fixes rif :: "'a \<Rightarrow> n2f"

instantiation rifidx :: rifsel
begin

definition
  rif_rifidx_def: "rif \<equiv> rifstd"

instance proof qed

lemma rif_rifidx_0 [simp]: "rif rInit0 = (\<lambda>x y. 0)"     
  unfolding rif_rifidx_def rifstd_def encode_grifc_def by (simp)
lemma rif_rifidx_S [simp]: "rif rInitS = (\<lambda>x y. Suc x)" 
  unfolding rif_rifidx_def rifstd_def encode_grifc_def by (simp)
lemma rif_rifidx_L [simp]: "rif rInitL = (\<lambda>x y. x)"     
  unfolding rif_rifidx_def rifstd_def encode_grifc_def by (simp)
lemma rif_rifidx_R [simp]: "rif rInitR = (\<lambda>x y. y)"     
  unfolding rif_rifidx_def rifstd_def encode_grifc_def by (simp)

end


subsection "Define datatypes to index the composition of recursive functions"

(* a datatype indexing the primitive-recursive (total) functions *)
datatype pridx =
  prInit rifidx |
  prSub pridx pridx pridx |
  prRec pridx pridx pridx


(* a datatype indexing the general-recursive (partial) functions *)
(* XXX could make this type-parameterized as above... *)
datatype gridx =
  grInit rifidx |
  grSub gridx gridx gridx |
  grRec gridx gridx gridx |
  grMu gridx

(* For flexibility, we parameterize these formulations with a HOL function
   determining the initial functions to be made available for composition. *)
(*
locale recursion =
  fixes rif :: "'i::coding \<Rightarrow> n2f"
begin
*)

(* use a primitive-recursive function index to compose a HOL native total function *)
(* XXX rename pr2f perhaps since it's so heavily used? *)
fun pr2fi :: "pridx \<Rightarrow> n2f" where
    "pr2fi (prInit ifc) = rif ifc"
  | "pr2fi (prSub g h1 h2) = n2comp_sub (pr2fi g) (pr2fi h1) (pr2fi h2)"
  | "pr2fi (prRec g h h') = n2comp_rec (pr2fi g) (pr2fi h) (pr2fi h')"

(* choose any pridx representing a given function f, if f is primitive recursive *)
definition priof :: "n2f \<Rightarrow> pridx" where
  "priof f \<equiv> SOME i. pr2fi i = f"

(* use a general-recursive function index to compose a HOL native total function *)
fun gr2fi :: "gridx \<Rightarrow> n2f" where
    "gr2fi (grInit ifc) = rif ifc"
  | "gr2fi (grSub g h1 h2) = n2comp_sub (gr2fi g) (gr2fi h1) (gr2fi h2)"
  | "gr2fi (grRec g h h') = n2comp_rec (gr2fi g) (gr2fi h) (gr2fi h')"
  | "gr2fi (grMu g) = n2comp_mu (gr2fi g)"

(* convert any primitive-recursive function index to a general-recurive function index *)
fun pridx_gridx :: "pridx \<Rightarrow> gridx" where
    "pridx_gridx (prInit ifc) = grInit ifc"
  | "pridx_gridx (prSub g h1 h2) = grSub (pridx_gridx g) (pridx_gridx h1) (pridx_gridx h2)"
  | "pridx_gridx (prRec g h h') = grRec (pridx_gridx g) (pridx_gridx h) (pridx_gridx h')"


subsection "Gödel coding of primitive recursive function indices"

instantiation pridx :: coding
begin

(* primitive-recursive Gödel coding for general recursive function indices *)
fun pric :: "pridx \<Rightarrow> nat" where
    "pric (prInit i) = \<langle>0,\<lbrace>i\<rbrace>\<rangle>"
  | "pric (prSub g h1 h2) = \<langle>Suc 0,pric g,pric h1,pric h2\<rangle>"
  | "pric (prRec g h h') = \<langle>Suc (Suc 0),pric g,pric h,pric h'\<rangle>"

definition
  encode_pridx_def: "encode (x::pridx) \<equiv> \<lbrace>pric x\<rbrace>"

(* proving injectiveness is a bit of a beast but well *)
lemma encode_pridx_inj: "inj (encode::pridx \<Rightarrow> any)"
proof (intro injI)
  fix x y
  show "\<lbrace>x::pridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y"
  proof (induction x arbitrary: y)
    fix x y
    show "\<lbrace>prInit x\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> prInit x = y"
      unfolding encode_pridx_def
      by (cases y, auto)
  next
    fix x1 x2 x3 y
    assume i1: "(\<And>y. \<lbrace>x1::pridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x1 = y)" and
           i2: "(\<And>y. \<lbrace>x2::pridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x2 = y)" and
           i3: "(\<And>y. \<lbrace>x3::pridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x3 = y)"
    from i1 have g1: "\<And>y. pric x1 = pric y \<Longrightarrow> x1 = y" unfolding encode_pridx_def by (simp)
    from i2 have g2: "\<And>y. pric x2 = pric y \<Longrightarrow> x2 = y" unfolding encode_pridx_def by (simp)
    from i3 have g3: "\<And>y. pric x3 = pric y \<Longrightarrow> x3 = y" unfolding encode_pridx_def by (simp)
    from g1 g2 g3 have "\<And>y1 y2 y3.
                        \<langle>pric x1, pric x2, pric x3\<rangle> = \<langle>pric y1, pric y2, pric y3\<rangle>
                        \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3" by (auto)
    then have "\<And>y1 y2 y3.
               \<langle>Suc 0, pric x1, pric x2, pric x3\<rangle> = \<langle>Suc 0, pric y1, pric y2, pric y3\<rangle>
               \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3"
      by (metis cpair_cpy_simp)
    then have [elim]: "\<And>y1 y2 y3 P.
               \<langle>Suc 0, pric x1, pric x2, pric x3\<rangle> = \<langle>Suc 0, pric y1, pric y2, pric y3\<rangle>
               \<Longrightarrow> (x1 = y1 \<Longrightarrow> x2 = y2 \<Longrightarrow> x3 = y3 \<Longrightarrow> P) \<Longrightarrow> P" by (auto)
    show "\<lbrace>prSub x1 x2 x3\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> prSub x1 x2 x3 = y"
      unfolding encode_pridx_def
      by (cases y, auto)
  next
    fix x1 x2 x3 y
    assume i1: "(\<And>y. \<lbrace>x1::pridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x1 = y)" and
           i2: "(\<And>y. \<lbrace>x2::pridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x2 = y)" and
           i3: "(\<And>y. \<lbrace>x3::pridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x3 = y)"
    from i1 have g1: "\<And>y. pric x1 = pric y \<Longrightarrow> x1 = y" unfolding encode_pridx_def by (simp)
    from i2 have g2: "\<And>y. pric x2 = pric y \<Longrightarrow> x2 = y" unfolding encode_pridx_def by (simp)
    from i3 have g3: "\<And>y. pric x3 = pric y \<Longrightarrow> x3 = y" unfolding encode_pridx_def by (simp)
    from g1 g2 g3 have "\<And>y1 y2 y3.
                        \<langle>pric x1, pric x2, pric x3\<rangle> = \<langle>pric y1, pric y2, pric y3\<rangle>
                        \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3" by (auto)
    then have "\<And>y1 y2 y3.
               \<langle>Suc (Suc 0), pric x1, pric x2, pric x3\<rangle> = \<langle>Suc (Suc 0), pric y1, pric y2, pric y3\<rangle>
               \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3"
      by (metis cpair_cpy_simp)
    then have [elim]: "\<And>y1 y2 y3 P.
               \<langle>Suc (Suc 0), pric x1, pric x2, pric x3\<rangle> = \<langle>Suc (Suc 0), pric y1, pric y2, pric y3\<rangle>
               \<Longrightarrow> (x1 = y1 \<Longrightarrow> x2 = y2 \<Longrightarrow> x3 = y3 \<Longrightarrow> P) \<Longrightarrow> P" by (auto)
    show "\<lbrace>prRec x1 x2 x3\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> prRec x1 x2 x3 = y"
      unfolding encode_pridx_def
      by (cases y, auto)
  qed
qed

instance proof qed (rule encode_pridx_inj)
end

lemma encode_prInit_argle: "\<lbrace>i\<rbrace> \<le> \<lbrace>prInit i\<rbrace>"
  by (simp add: encode_pridx_def)

lemma encode_prSub_argle_g: "\<lbrace>g\<rbrace> < \<lbrace>prSub g h1 h2\<rbrace>"
  by (metis Suc_neq_Zero cpair_xle cpair_ylt encode_nat_def encode_pridx_def order_le_less_trans
      pric.simps(2))

lemma encode_prSub_argle_h1: "\<lbrace>h1\<rbrace> < \<lbrace>prSub g h1 h2\<rbrace>"
  by (metis Suc_neq_Zero cpair_xle cpair_yle cpair_ylt encode_nat_def encode_pridx_def
      order_le_less_trans pric.simps(2))

lemma encode_prSub_argle_h2: "\<lbrace>h2\<rbrace> < \<lbrace>prSub g h1 h2\<rbrace>"
  by (metis Suc_neq_Zero cpair_yle cpair_ylt encode_nat_def encode_pridx_def order_le_less_trans
      pric.simps(2))

lemma encode_prRec_argle_g: "\<lbrace>g\<rbrace> < \<lbrace>prRec g h h'\<rbrace>"
  by (metis Suc_neq_Zero cpair_xle cpair_ylt encode_nat_def encode_pridx_def order_le_less_trans
      pric.simps(3))

lemma encode_prRec_argle_h: "\<lbrace>h\<rbrace> < \<lbrace>prRec g h h'\<rbrace>"
  by (metis Suc_neq_Zero cpair_xle cpair_yle cpair_ylt encode_nat_def encode_pridx_def
      order_le_less_trans pric.simps(3))

lemma encode_prRec_argle_h': "\<lbrace>h'\<rbrace> < \<lbrace>prRec g h h'\<rbrace>"
  by (metis Suc_neq_Zero cpair_yle cpair_ylt encode_nat_def encode_pridx_def order_le_less_trans
      pric.simps(3))


instantiation pridx :: n2pr_coding
begin

(* determining whether a natural number encodes a PR function is primitive recursive *)
definition is_pridx :: "nat \<Rightarrow> bool" where
  "is_pridx n \<equiv> n \<in> range (encode :: pridx \<Rightarrow> nat)"

lemma is_pridx_dec_enc: "is_pridx n \<longleftrightarrow> (\<lbrace>decode n :: pridx\<rbrace> = n)"
  by (metis encode_decode is_pridx_def range_eqI)

(* a pridx vector contains the correct answers to is_pridx for all numbers less than its length *)
definition is_pridx_vec :: "bool list \<Rightarrow> bool" where
  "is_pridx_vec v \<equiv> \<forall>i<length v. v!i = is_pridx i"

(* build a pridx vector one element at a time *)
definition is_pridx_nxt :: "bool list \<Rightarrow> nat \<Rightarrow> bool list" where
  "is_pridx_nxt v n \<equiv>
      v @ [(\<exists>i\<le>n. is_rifidx i \<and> n = \<langle>0,\<lbrace>i\<rbrace>\<rangle>) \<or>
           (\<exists>g<n. \<exists>h1<n. \<exists>h2<n. nthu v g \<and> nthu v h1 \<and> nthu v h2 \<and> n = \<langle>Suc 0,g,h1,h2\<rangle>) \<or>
           (\<exists>g<n. \<exists>h<n. \<exists>h'<n. nthu v g \<and> nthu v h \<and> nthu v h' \<and> n = \<langle>Suc (Suc 0),g,h,h'\<rangle>)]"

definition is_pridx_nv :: "bool list \<Rightarrow> bool list" where
  "is_pridx_nv v \<equiv> is_pridx_nxt v (length v)"

definition is_pridx_pow :: "nat \<Rightarrow> bool list" where
  "is_pridx_pow n \<equiv> (is_pridx_nv ^^ n) []"

lemma is_pridx_nxt_len: "length v = n \<Longrightarrow> length (is_pridx_nxt v (length v)) = Suc n"
  by (simp add: is_pridx_nxt_def)

lemma n2pr_is_pridx_nxt: "n2pr (\<lambda>x y. \<lbrace>v x y\<rbrace>) \<Longrightarrow> n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>is_pridx_nxt (v x y) (n x y)\<rbrace>)"
  by (unfold is_pridx_nxt_def, auto)

lemma n2pr_is_pridx_nv: "n2pr (\<lambda>x y. \<lbrace>v x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>is_pridx_nv (v x y)\<rbrace>)"
  by (unfold is_pridx_nv_def, auto intro: n2pr_is_pridx_nxt)

lemma is_pridx_nxt_correct: "is_pridx_vec v \<Longrightarrow> is_pridx_vec (is_pridx_nxt v (length v))"
proof -
  assume v: "is_pridx_vec v"
  define n where "n = length v"
  define v' where "v' = is_pridx_nxt v n"
  have lenv': "length v' = Suc n" by (simp add: is_pridx_nxt_len n_def v'_def)
  have vltn: "\<forall>i<n. v!i = is_pridx i" using is_pridx_vec_def n_def v by blast
  then have v'ltn: "\<forall>i<n. v'!i = is_pridx i" by (simp add: is_pridx_nxt_def n_def nth_append_left v'_def)
  define isi where "isi \<equiv> \<exists>i\<le>n. is_rifidx i \<and> n = \<langle>0,\<lbrace>i\<rbrace>\<rangle>"
  define iss where "iss \<equiv> \<exists>g<n. \<exists>h1<n. \<exists>h2<n. nthu v g \<and> nthu v h1 \<and> nthu v h2 \<and> n = \<langle>Suc 0,g,h1,h2\<rangle>"
  define isp where "isp \<equiv> \<exists>g<n. \<exists>h<n. \<exists>h'<n. nthu v g \<and> nthu v h \<and> nthu v h' \<and> n = \<langle>Suc (Suc 0),g,h,h'\<rangle>"
  have "v'!n = is_pridx n"
  proof (intro iffI)
    assume "v' ! n"
    then have "isi \<or> iss \<or> isp" by (simp add: is_pridx_nxt_def isi_def isp_def iss_def n_def v'_def)
    then show "is_pridx n"
    proof (elim disjE)
      assume isi
      then obtain ni where le: "ni \<le> n" and ri: "is_rifidx ni" and n: "n = \<langle>0,\<lbrace>ni\<rbrace>\<rangle>"
        using isi_def by blast
      then obtain i where "ni = \<lbrace>i :: rifidx\<rbrace>" using is_rifidx_def by blast
      then have "n = \<lbrace>prInit i\<rbrace>"
        by (simp add: encode_pridx_def encode_prod_def n)
      then show "is_pridx n" by (simp add: is_pridx_def)
    next
      assume "iss"
      then obtain ng nh1 nh2 
        where glt: "ng < n" and h1lt: "nh1 < n" and h2lt: "nh2 < n" and
              vg: "nthu v ng" and vh1: "nthu v nh1" and vh2: "nthu v nh2" and
              n: "n = \<langle>Suc 0,ng,nh1,nh2\<rangle>"
        using iss_def by blast
      have "is_pridx ng" using glt is_pridx_vec_def n_def nthu_eq_nth_def v vg by blast
      then obtain g where "ng = \<lbrace>g :: pridx\<rbrace>" by (metis is_pridx_dec_enc)
      then have eg: "\<lbrace>pric g\<rbrace> = ng" by (simp add: encode_pridx_def)
      have "is_pridx nh1" using h1lt is_pridx_vec_def n_def nthu_eq_nth_def v vh1 by blast
      then obtain h1 where "nh1 = \<lbrace>h1 :: pridx\<rbrace>" by (metis is_pridx_dec_enc)
      then have eh1: "\<lbrace>pric h1\<rbrace> = nh1" by (simp add: encode_pridx_def)
      have "is_pridx nh2" using h2lt is_pridx_vec_def n_def nthu_eq_nth_def v vh2 by blast
      then obtain h2 where "nh2 = \<lbrace>h2 :: pridx\<rbrace>" by (metis is_pridx_dec_enc)
      then have eh2: "\<lbrace>pric h2\<rbrace> = nh2" by (simp add: encode_pridx_def)
      have "\<langle>pric g, pric h1, pric h2\<rangle> = \<langle>ng,nh1,nh2\<rangle>"
        by (simp add: \<open>ng = \<lbrace>g\<rbrace>\<close> \<open>nh1 = \<lbrace>h1\<rbrace>\<close> \<open>nh2 = \<lbrace>h2\<rbrace>\<close> encode_pridx_def)
      then have "n = \<langle>Suc 0, pric g, pric h1, pric h2\<rangle>"
        by (simp add: encode_prod_def n)
      then have "n = \<lbrace>prSub g h1 h2\<rbrace>"
        by (auto simp: encode_pridx_def eg eh1 eh2)
      then show "is_pridx n"
        by (simp add: decode_encode is_pridx_dec_enc)    
    next
      assume "isp"
      then obtain ng nh nh' 
        where glt: "ng < n" and hlt: "nh < n" and h'lt: "nh' < n" and
              vg: "nthu v ng" and vh: "nthu v nh" and vh': "nthu v nh'" and
              n: "n = \<langle>Suc (Suc 0),ng,nh,nh'\<rangle>"
        using isp_def by blast
      have "is_pridx ng" using glt is_pridx_vec_def n_def nthu_eq_nth_def v vg by blast
      then obtain g where "ng = \<lbrace>g :: pridx\<rbrace>" by (metis is_pridx_dec_enc)
      then have eg: "\<lbrace>pric g\<rbrace> = ng" by (simp add: encode_pridx_def)
      have "is_pridx nh" using hlt is_pridx_vec_def n_def nthu_eq_nth_def v vh by blast
      then obtain h where "nh = \<lbrace>h :: pridx\<rbrace>" by (metis is_pridx_dec_enc)
      then have eh: "\<lbrace>pric h\<rbrace> = nh" by (simp add: encode_pridx_def)
      have "is_pridx nh'" using h'lt is_pridx_vec_def n_def nthu_eq_nth_def v vh' by blast
      then obtain h' where "nh' = \<lbrace>h' :: pridx\<rbrace>" by (metis is_pridx_dec_enc)
      then have eh': "\<lbrace>pric h'\<rbrace> = nh'" by (simp add: encode_pridx_def)
      have "\<langle>pric g, pric h, pric h'\<rangle> = \<langle>ng,nh,nh'\<rangle>"
        by (metis eg eh eh' encode_nat_def)
      then have "n = \<langle>Suc (Suc 0), pric g, pric h, pric h'\<rangle>"
        by (simp add: encode_prod_def n)
      then have "n = \<lbrace>prRec g h h'\<rbrace>"
        by (auto simp: encode_pridx_def eg eh eh')
      then show "is_pridx n"
        by (simp add: decode_encode is_pridx_dec_enc)    
    qed
  next
    assume "is_pridx n"
    then obtain f where n: "n = \<lbrace>f :: pridx\<rbrace>" by (metis is_pridx_dec_enc)
    show "v' ! n"
    proof (cases f)
      fix i
      assume f: "f = prInit i"
      then have "n = \<lbrace>prInit i :: pridx\<rbrace>" by (simp add: n)
      then have "n = \<langle>0,\<lbrace>i\<rbrace>\<rangle>"
        by (simp add: encode_pridx_def encode_prod_def)
      then have "isi"
        by (metis cpair_yle encode_nat_def is_rifidx_def isi_def range_eqI)
      then show "v' ! n"
        by (simp add: is_pridx_nxt_def isi_def n_def v'_def)
    next
      fix g h1 h2
      assume fsub: "f = prSub g h1 h2"
      then have "n = \<lbrace>prSub g h1 h2\<rbrace>" by (simp add: n)
      then have "n = \<langle>Suc 0,pric g,pric h1,pric h2\<rangle>" by (simp add: encode_pridx_def)
      then have npric: "n = \<langle>Suc 0,\<lbrace>(pric g,pric h1,pric h2)\<rbrace>\<rangle>" by (simp add: encode_prod_def)
      have priceq: "\<langle>pric g,pric h1,pric h2\<rangle> = \<langle>\<lbrace>g\<rbrace>,\<lbrace>h1\<rbrace>,\<lbrace>h2\<rbrace>\<rangle>"
        by (simp add: encode_pridx_def encode_prod_def)
      then have ntup: "n = \<langle>Suc 0,\<lbrace>g\<rbrace>,\<lbrace>h1\<rbrace>,\<lbrace>h2\<rbrace>\<rangle>"
        by (simp add: \<open>n = \<langle>Suc 0,pric g,pric h1,pric h2\<rangle>\<close>)
      have glt: "\<lbrace>g\<rbrace> < n"
        by (metis (no_types, lifting) fsub ntup add.right_neutral add_Suc_right cpair_xle
            cpair_yle decode_encode pridx.size(5) le_eq_less_or_eq le_trans less_add_Suc1 n not_add_less1)
      have h1lt: "\<lbrace>h1\<rbrace> < n"
        by (metis \<open>n = \<langle>Suc 0,pric g,pric h1,pric h2\<rangle>\<close> cpair_cpx_simp cpair_xle cpair_yle glt
            le_eq_less_or_eq le_trans linorder_not_less priceq)
      have h2lt: "\<lbrace>h2\<rbrace> < n"
        by (metis add.right_neutral add_Suc_right cpair_yle dual_order.strict_trans1 encode_eq fsub pridx.size(5) less_add_Suc2 n
            nat_neq_iff ntup)
      have "iss"
        by (metis vltn decode_encode glt h1lt h2lt is_pridx_dec_enc iss_def n_def nthu_eq_nth_def ntup)
      then show "v' ! n"
        by (simp add: is_pridx_nxt_def iss_def n_def v'_def)
    next
      fix g h h'
      assume fsub: "f = prRec g h h'"
      then have "n = \<lbrace>prRec g h h'\<rbrace>" by (simp add: n)
      then have "n = \<langle>Suc (Suc 0),pric g,pric h,pric h'\<rangle>" by (simp add: encode_pridx_def)
      then have npric: "n = \<langle>Suc (Suc 0),pric g,pric h,pric h'\<rangle>" by (simp add: encode_prod_def)
      have priceq: "\<lbrace>(pric g,pric h,pric h')\<rbrace> = \<langle>\<lbrace>g\<rbrace>,\<lbrace>h\<rbrace>,\<lbrace>h'\<rbrace>\<rangle>"
        by (simp add: encode_pridx_def encode_prod_def)
      then have ntup: "n = \<langle>Suc (Suc 0),\<lbrace>g\<rbrace>,\<lbrace>h\<rbrace>,\<lbrace>h'\<rbrace>\<rangle>"
        by (simp add: encode_pridx_def npric)
      have glt: "\<lbrace>g\<rbrace> < n"
        by (metis (no_types, lifting) add_Suc_right cpair_xle cpair_yle decode_encode fsub pridx.size(6) le_eq_less_or_eq
            le_trans less_add_Suc1 n nat_arith.rule0 not_add_less1 ntup)
      have hlt: "\<lbrace>h\<rbrace> < n"
        by (metis cpair_cpx_simp cpair_xle cpair_yle dual_order.strict_trans1 glt le_eq_less_or_eq ntup)
      have h'lt: "\<lbrace>h'\<rbrace> < n"
        by (metis (no_types, lifting) add_Suc_right cpair_yle decode_encode fsub pridx.size(6) le_eq_less_or_eq le_trans
            less_add_Suc1 n not_add_less2 ntup)
      have "isp"
        by (metis vltn decode_encode glt hlt h'lt is_pridx_dec_enc isp_def n_def nthu_eq_nth_def ntup)
      then show "v' ! n"
        by (simp add: is_pridx_nxt_def isp_def n_def v'_def)
    qed
  qed
  then show "is_pridx_vec (is_pridx_nxt v (length v))"
    using is_pridx_vec_def lenv' less_Suc_eq n_def v'_def v'ltn by auto
qed

lemma is_pridx_pow_vec: "is_pridx_vec (is_pridx_pow n)"
proof (induction n)
  show "is_pridx_vec (is_pridx_pow 0)"
    by (simp add: is_pridx_pow_def is_pridx_vec_def)
next
  fix n
  show "is_pridx_vec (is_pridx_pow n) \<Longrightarrow> is_pridx_vec (is_pridx_pow (Suc n))"
    by (simp add: is_pridx_nv_def is_pridx_nxt_correct is_pridx_pow_def)
qed

lemma is_pridx_pow_len: "length (is_pridx_pow n) = n"
proof (induction n)
  show "length (is_pridx_pow 0) = 0"
    by (simp add: is_pridx_pow_def)
next
  fix n
  show "length (is_pridx_pow n) = n \<Longrightarrow> length (is_pridx_pow (Suc n)) = Suc n"
    by (metis comp_apply funpow.simps(2) is_pridx_nv_def is_pridx_nxt_len is_pridx_pow_def)
qed

lemma is_pridx_pow_correct: "is_pridx_pow (Suc i) ! i = is_pridx i"
  using is_pridx_pow_len is_pridx_pow_vec is_pridx_vec_def by auto

lemma n2pr_is_pridx_powI: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>is_pridx_pow (n x y)\<rbrace>)"
proof (unfold is_pridx_pow_def, intro n2pr_fun_compowI, auto)
  show "n2pr (\<lambda>x y. \<lbrace>is_pridx_nv (decode y)\<rbrace>)"
    by (simp add: n2pr_coding_decodeI n2pr_is_pridx_nv)
qed

lemma n2pr_is_pridx: "n2pr i \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>is_pridx (i x y)\<rbrace>)"
proof -
  assume i: "n2pr i"
  have "\<And>x y. i x y < length (is_pridx_pow (Suc (i x y)))"
    by (simp add: is_pridx_pow_len)
  then have eq: "\<And>x y. (nthu (is_pridx_pow (Suc (i x y)))) (i x y) = 
                        is_pridx_pow (Suc (i x y)) ! i x y"
    by (simp add: nthu_eq_nth_def)
  have "n2pr (\<lambda>x y. \<lbrace>(nthu (is_pridx_pow (Suc (i x y)))) (i x y)\<rbrace>)"
    by (auto intro: i n2pr_is_pridx_powI)
  then have "n2pr (\<lambda>x y. \<lbrace>is_pridx_pow (Suc (i x y)) ! i x y\<rbrace>)"
    by (simp add: eq)
  then show "n2pr (\<lambda>x y. \<lbrace>is_pridx (i x y)\<rbrace>)"
    by (simp add: is_pridx_pow_correct)
qed

lemma n2pr_coding_pridx: "iscode (t::pridx) x \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>iscode t x\<rbrace>)"
proof -
  have "n2pr (\<lambda>n na. \<lbrace>\<lbrace>decode n::pridx\<rbrace> = n\<rbrace>)"
    using is_pridx_dec_enc n2pr_is_pridx by auto
  then show ?thesis
    by (simp add: iscode_encode_decode)
qed

instance proof qed (rule n2pr_coding_pridx)

end

(* pridxcode yields an always-valid pridx code identical to c if c is valid,
   and otherwise yields the code for the constant zero function. *)
definition pridxcode :: "nat \<Rightarrow> nat" where
  "pridxcode c \<equiv> if c \<in> range (encode :: pridx \<Rightarrow> nat) then c else \<lbrace>prInit rInit0\<rbrace>"

lemma pridxcode_iscode: "iscode (t::pridx) (pridxcode c)"
  by (simp add: iscode_def pridxcode_def)

lemma pridxcode_eq_iscode: "iscode (t::pridx) c \<Longrightarrow> pridxcode c = c"
  by (simp add: iscode_def pridxcode_def)

lemma pridxcode_eq_niscode: "\<not> iscode (t::pridx) c \<Longrightarrow> pridxcode c = \<lbrace>prInit rInit0\<rbrace>"
  by (simp add: iscode_def pridxcode_def)

lemma n2pr_pridxcodeI [intro!]: "n2pr c \<Longrightarrow> n2pr (\<lambda>x y. pridxcode (c x y))"
proof -
  assume c: "n2pr c"
  then have "n2pr (\<lambda>x y. \<lbrace>iscode (prInit rInit0) (c x y)\<rbrace>)"
    using n2pr_coding_pridx n2pr_comp_subI pridxcode_iscode by blast
  then show "n2pr (\<lambda>x y. pridxcode (c x y))"
    by (simp add: c iscode_def n2pr_if pridxcode_def)
qed


subsection "Gödel coding of general recursive function indices"

instantiation gridx :: coding
begin

(* primitive-recursive Gödel coding for general recursive function indices *)
fun gric :: "gridx \<Rightarrow> nat" where
    "gric (grInit i) = \<langle>0,\<lbrace>i\<rbrace>\<rangle>"
  | "gric (grSub g h1 h2) = \<langle>Suc 0,gric g,gric h1,gric h2\<rangle>"
  | "gric (grRec g h h') = \<langle>Suc (Suc 0),gric g,gric h,gric h'\<rangle>"
  | "gric (grMu g) = \<langle>Suc (Suc (Suc 0)),\<lbrace>gric g\<rbrace>\<rangle>"

definition
  encode_gridx_def: "encode (x::gridx) \<equiv> \<lbrace>gric x\<rbrace>"

(* proving injectiveness is a bit of a beast but well *)
lemma encode_gridx_inj: "inj (encode::gridx \<Rightarrow> any)"
proof (intro injI)
  fix x y
  show "\<lbrace>x::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y"
  proof (induction x arbitrary: y)
    fix x y
    show "\<lbrace>grInit x\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> grInit x = y"
      unfolding encode_gridx_def
      by (cases y, auto)
  next
    fix x1 x2 x3 y
    assume i1: "(\<And>y. \<lbrace>x1::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x1 = y)" and
           i2: "(\<And>y. \<lbrace>x2::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x2 = y)" and
           i3: "(\<And>y. \<lbrace>x3::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x3 = y)"
    from i1 have g1: "\<And>y. gric x1 = gric y \<Longrightarrow> x1 = y" unfolding encode_gridx_def by (simp)
    from i2 have g2: "\<And>y. gric x2 = gric y \<Longrightarrow> x2 = y" unfolding encode_gridx_def by (simp)
    from i3 have g3: "\<And>y. gric x3 = gric y \<Longrightarrow> x3 = y" unfolding encode_gridx_def by (simp)
    from g1 g2 g3 have "\<And>y1 y2 y3.
                        \<langle>gric x1, gric x2, gric x3\<rangle> = \<langle>gric y1, gric y2, gric y3\<rangle>
                        \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3" by (auto)
    then have "\<And>y1 y2 y3.
               \<langle>Suc 0, gric x1, gric x2, gric x3\<rangle> = \<langle>Suc 0, gric y1, gric y2, gric y3\<rangle>
               \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3"
      by (metis cpair_cpy_simp)
    then have [elim]: "\<And>y1 y2 y3 P.
               \<langle>Suc 0, gric x1, gric x2, gric x3\<rangle> = \<langle>Suc 0, gric y1, gric y2, gric y3\<rangle>
               \<Longrightarrow> (x1 = y1 \<Longrightarrow> x2 = y2 \<Longrightarrow> x3 = y3 \<Longrightarrow> P) \<Longrightarrow> P" by (auto)
    show "\<lbrace>grSub x1 x2 x3\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> grSub x1 x2 x3 = y"
      unfolding encode_gridx_def
      by (cases y, auto)
  next
    fix x1 x2 x3 y
    assume i1: "(\<And>y. \<lbrace>x1::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x1 = y)" and
           i2: "(\<And>y. \<lbrace>x2::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x2 = y)" and
           i3: "(\<And>y. \<lbrace>x3::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x3 = y)"
    from i1 have g1: "\<And>y. gric x1 = gric y \<Longrightarrow> x1 = y" unfolding encode_gridx_def by (simp)
    from i2 have g2: "\<And>y. gric x2 = gric y \<Longrightarrow> x2 = y" unfolding encode_gridx_def by (simp)
    from i3 have g3: "\<And>y. gric x3 = gric y \<Longrightarrow> x3 = y" unfolding encode_gridx_def by (simp)
    from g1 g2 g3 have "\<And>y1 y2 y3.
                        \<langle>gric x1, gric x2, gric x3\<rangle> = \<langle>gric y1, gric y2, gric y3\<rangle>
                        \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3" by (auto)
    then have "\<And>y1 y2 y3.
               \<langle>Suc (Suc 0), gric x1, gric x2, gric x3\<rangle> = \<langle>Suc (Suc 0), gric y1, gric y2, gric y3\<rangle>
               \<Longrightarrow> x1 = y1 \<and> x2 = y2 \<and> x3 = y3"
      by (metis ctriple_eqE)
    then have [elim]: "\<And>y1 y2 y3 P.
               \<langle>Suc (Suc 0), gric x1, gric x2, gric x3\<rangle> = \<langle>Suc (Suc 0), gric y1, gric y2, gric y3\<rangle>
               \<Longrightarrow> (x1 = y1 \<Longrightarrow> x2 = y2 \<Longrightarrow> x3 = y3 \<Longrightarrow> P) \<Longrightarrow> P" by (auto)
    show "\<lbrace>grRec x1 x2 x3\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> grRec x1 x2 x3 = y"
      unfolding encode_gridx_def
      by (cases y, auto)
  next
    fix x y
    assume "(\<And>y. \<lbrace>x::gridx\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y)"
    then have "\<And>y. gric x = gric y \<Longrightarrow> x = y" unfolding encode_gridx_def by (simp)
    then have "\<And>y. \<lbrace>gric x\<rbrace> = \<lbrace>gric y\<rbrace> \<Longrightarrow> x = y" by (auto)
    then have "\<And>y. \<langle>Suc (Suc (Suc 0)), gric x\<rangle> = \<langle>Suc (Suc (Suc 0)), gric y\<rangle> \<Longrightarrow> x = y" 
      by (auto)
    then have [elim]: "\<And>y P. \<langle>Suc (Suc (Suc 0)), gric x\<rangle> = \<langle>Suc (Suc (Suc 0)), gric y\<rangle> 
                       \<Longrightarrow> (x = y \<Longrightarrow> P) \<Longrightarrow> P" by (auto)
    then show "(\<And>y. \<lbrace>x\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y) \<Longrightarrow> \<lbrace>grMu x\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> grMu x = y"
      by (metis add.right_neutral add_Suc_right add_left_cancel cpair_eqE encode_gridx_def encode_nat_def
          gr2fi.cases gric.simps(1,2,3,4) nat.distinct(1))
  qed
qed

instance proof qed (rule encode_gridx_inj)
end


subsection "Indexed primitive-recursive functions"

(* every primitive-recursive function index generates a primitive-recursive function *)
lemma pr2fi_n2pr: "n2pr (pr2fi (i::pridx))"
proof (induction i, simp)
  fix x
  show "n2pr (rif (x::rifidx))"
    by (cases x, auto)
next
  fix g h1 h2
  assume g: "n2pr (pr2fi (g::pridx))" and 
         h1: "n2pr (pr2fi (h1::pridx))" and 
         h2: "n2pr (pr2fi (h2::pridx))"
  have f: "pr2fi (prSub g h1 h2) = n2comp_sub (pr2fi g) (pr2fi h1) (pr2fi h2)" by (simp)
  from f and g and h1 and h2 show "n2pr (pr2fi (prSub g h1 h2))" by (rule n2prSub)
next
  fix g h h'
  assume g: "n2pr (pr2fi (g::pridx))" and 
         h: "n2pr (pr2fi (h::pridx))" and 
         h': "n2pr (pr2fi (h'::pridx))"
  have f: "pr2fi (prRec g h h') = n2comp_rec (pr2fi g) (pr2fi h) (pr2fi h')" by (simp)
  from f and g and h and h' show "n2pr (pr2fi (prRec g h h'))" by (rule n2prRec)
qed

(* any primitive-recursive function has an index describing some way to compose that function *)
lemma n2pr_pr2fi: "n2pr f \<Longrightarrow> \<exists>i::pridx. pr2fi i = f"
proof (induction rule: n2pr.induct)
  fix f
  show "n2init f \<Longrightarrow> \<exists>i::pridx. pr2fi i = f"
  proof (cases rule: n2init.cases)
    assume "f = (\<lambda>x y. 0)"
    then have "pr2fi (prInit rInit0) = f" by (simp)
    then show "\<exists>i::pridx. pr2fi i = f" by (rule exI)
  next
    assume "f = (\<lambda>x y. Suc x)"
    then have "pr2fi (prInit rInitS) = f" by (simp)
    then show "\<exists>i::pridx. pr2fi i = f" by (rule exI)
  next
    assume "f = (\<lambda>x y. x)"
    then have "pr2fi (prInit rInitL) = f" by (simp)
    then show "\<exists>i::pridx. pr2fi i = f" by (rule exI)
  next
    assume "f = (\<lambda>x y. y)"
    then have "pr2fi (prInit rInitR) = f" by (simp)
    then show "\<exists>i::pridx. pr2fi i = f" by (rule exI)
  qed
next
  fix f g h1 h2
  assume f: "f = n2comp_sub g h1 h2" and 
         "n2pr g" and "\<exists>i::pridx. pr2fi i = g" and 
         "n2pr h1" and "\<exists>i::pridx. pr2fi i = h1" and 
         "n2pr h2" and "\<exists>i::pridx. pr2fi i = h2"
  then show "\<exists>i::pridx. pr2fi i = f"
  proof (elim exE)
    fix gi h1i h2i
    assume geq: "pr2fi (gi::pridx) = g" and 
           h1eq: "pr2fi (h1i::pridx) = h1" and 
           h2eq: "pr2fi (h2i::pridx) = h2"
    have "pr2fi (prSub gi h1i h2i) = f"
      by (simp add: f geq h1eq h2eq)
    then show "\<exists>i::pridx. pr2fi i = f"
      by (intro exI)
  qed
next
  fix f g h h'
  assume f: "f = n2comp_rec g h h'" and 
         "n2pr g" and "\<exists>i::pridx. pr2fi i = g" and 
         "n2pr h" and "\<exists>i::pridx. pr2fi i = h" and 
         "n2pr h'" and "\<exists>i::pridx. pr2fi i = h'"
  then show "\<exists>i::pridx. pr2fi i = f"
  proof (elim exE)
    fix gi hi h'i
    assume geq: "pr2fi (gi::pridx) = g" and 
           heq: "pr2fi (hi::pridx) = h" and 
           h'eq: "pr2fi (h'i::pridx) = h'"
    have "pr2fi (prRec gi hi h'i) = f"
      by (simp add: f geq heq h'eq)
    then show "\<exists>i::pridx. pr2fi i = f"
      by (intro exI)
  qed
qed

lemma n2pr_iff_pr2fi: "n2pr f \<longleftrightarrow> (\<exists>i::pridx. pr2fi i = f)"
  by (auto intro: pr2fi_n2pr n2pr_pr2fi)

(* if function f is primitive recursive, then priof f yields an index representing it *)
lemma pr2fi_priof: "n2pr f \<Longrightarrow> pr2fi (priof f) = f"
proof -
  assume f: "n2pr f"
  define P where "P \<equiv> \<lambda>i. pr2fi i = f"
  have "\<exists>i. P i" using f n2pr_iff_pr2fi P_def by auto
  then have "P (SOME i. P i)" by (simp add: someI_ex)
  then show ?thesis by (simp add: P_def priof_def)
qed

(* XXX these work if we just import Recursion_Typed.thy, but we've never used them yet...
(* same theorems but applicable to arbitrary HOL function types *)
lemma pr1_pr2fi: "pr1 f \<Longrightarrow> \<exists>i::pridx. \<forall>x. pr2fi i \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>"
  unfolding pr1_def
proof (elim exE conjE)
  fix nf
  assume nf: "n2pr nf" and xy: "\<forall>x. nf \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>"
  from nf have "\<exists>i::pridx. pr2fi i = nf" by (rule n2pr_pr2fi)
  then show "\<exists>i::pridx. \<forall>x. pr2fi i \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>"
  proof (elim exE)
    fix i
    assume eq: "pr2fi (i::pridx) = nf"
    from xy have "\<forall>x. pr2fi i \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>" by (simp add: eq)
    then show "\<exists>i::pridx. \<forall>x. pr2fi i \<lbrace>x\<rbrace> \<lbrace>x\<rbrace> = \<lbrace>f x\<rbrace>" by (auto)
  qed
qed

lemma pr2_pr2fi: "pr2 f \<Longrightarrow> \<exists>i::pridx. \<forall>x y. pr2fi i \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"
  unfolding pr2_def
proof (elim exE conjE)
  fix nf
  assume nf: "n2pr nf" and xy: "\<forall>x y. nf \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"
  from nf have "\<exists>i::pridx. pr2fi i = nf" by (rule n2pr_pr2fi)
  then show "\<exists>i::pridx. \<forall>x y. pr2fi i \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>"
  proof (elim exE)
    fix i
    assume eq: "pr2fi (i::pridx) = nf"
    from xy have "\<forall>x y. pr2fi i \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>" by (simp add: eq)
    then show "\<exists>i::pridx. \<forall>x y. pr2fi i \<lbrace>x\<rbrace> \<lbrace>y\<rbrace> = \<lbrace>f x y\<rbrace>" by (auto)
  qed
qed

lemma pr3_pr2fi: "pr3 f \<Longrightarrow> \<exists>i::pridx. \<forall>x y z. pr2fi i \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>"
  unfolding pr3_def
proof (elim exE conjE)
  fix nf
  assume nf: "n2pr nf" and xy: "\<forall>x y z. nf \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>"
  from nf have "\<exists>i::pridx. pr2fi i = nf" by (rule n2pr_pr2fi)
  then show "\<exists>i::pridx. \<forall>x y z. pr2fi i \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>"
  proof (elim exE)
    fix i
    assume eq: "pr2fi (i::pridx) = nf"
    from xy have "\<forall>x y z. pr2fi i \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>" by (simp add: eq)
    then show "\<exists>i::pridx. \<forall>x y z. pr2fi i \<langle>\<lbrace>x\<rbrace>,\<lbrace>y\<rbrace>\<rangle> \<lbrace>z\<rbrace> = \<lbrace>f x y z\<rbrace>" by (auto)
  qed
qed
*)

lemma gr2fi_pr2fi:"gr2fi (pridx_gridx f) = pr2fi f"
  by (induction f, auto)

lemma encode_pridx_gridx: "\<lbrace>pridx_gridx f\<rbrace> = \<lbrace>f\<rbrace>"
  by (induction f) (auto simp: encode_eq encode_gridx_def encode_pridx_def)


subsection "Indexed total general-recursive functions"

(* the unique first (least-coded) index expressing a particular recursive function *)
definition n2fi_first :: "gridx \<Rightarrow> bool" where
  "n2fi_first i \<equiv> \<forall>j. gr2fi j = gr2fi i \<longrightarrow> \<lbrace>i\<rbrace> \<le> \<lbrace>j\<rbrace>"


(* any primitive-recursive function has an index describing some way to compose that function *)
lemma n2pr_gr2fi: "n2pr f \<Longrightarrow> \<exists>i. gr2fi i = f"
proof (induction rule: n2pr.induct)
  fix f
  show "n2init f \<Longrightarrow> \<exists>i. gr2fi i = f"
  proof (cases rule: n2init.cases)
    assume "f = (\<lambda>x y. 0)"
    then have "gr2fi (grInit rInit0) = f" by (simp)
    then show "\<exists>i. gr2fi i = f" by (rule exI)
  next
    assume "f = (\<lambda>x y. Suc x)"
    then have "gr2fi (grInit rInitS) = f" by (simp)
    then show "\<exists>i. gr2fi i = f" by (rule exI)
  next
    assume "f = (\<lambda>x y. x)"
    then have "gr2fi (grInit rInitL) = f" by (simp)
    then show "\<exists>i. gr2fi i = f" by (rule exI)
  next
    assume "f = (\<lambda>x y. y)"
    then have "gr2fi (grInit rInitR) = f" by (simp)
    then show "\<exists>i. gr2fi i = f" by (rule exI)
  qed
next
  fix f g h1 h2
  assume f: "f = n2comp_sub g h1 h2" and 
         "n2pr g" and "\<exists>i. gr2fi i = g" and 
         "n2pr h1" and "\<exists>i. gr2fi i = h1" and 
         "n2pr h2" and "\<exists>i. gr2fi i = h2"
  then show "\<exists>i. gr2fi i = f"
  proof (elim exE)
    fix gi h1i h2i
    assume geq: "gr2fi gi = g" and h1eq: "gr2fi h1i = h1" and h2eq: "gr2fi h2i = h2"
    have "gr2fi (grSub gi h1i h2i) = f"
      by (simp add: f geq h1eq h2eq)
    then show "\<exists>i. gr2fi i = f"
      by (intro exI)
  qed
next
  fix f g h h'
  assume f: "f = n2comp_rec g h h'" and 
         "n2pr g" and "\<exists>i. gr2fi i = g" and 
         "n2pr h" and "\<exists>i. gr2fi i = h" and 
         "n2pr h'" and "\<exists>i. gr2fi i = h'"
  then show "\<exists>i. gr2fi i = f"
  proof (elim exE)
    fix gi hi h'i
    assume geq: "gr2fi gi = g" and heq: "gr2fi hi = h" and h'eq: "gr2fi h'i = h'"
    have "gr2fi (grRec gi hi h'i) = f"
      by (simp add: f geq heq h'eq)
    then show "\<exists>i. gr2fi i = f"
      by (intro exI)
  qed
qed

(* any general-recursive total function has an index describing a way to compose that function *)
lemma n2gr_gr2fi: "n2gr f \<Longrightarrow> \<exists>i. gr2fi i = f"
proof (induction rule: n2gr.induct)
  fix f
  show "n2pr f \<Longrightarrow> \<exists>i. gr2fi i = f"
    by (rule n2pr_gr2fi)
next
  fix f g h1 h2
  assume f: "f = n2comp_sub g h1 h2" and
         "n2gr g" and "\<exists>i. gr2fi i = g" and 
         "n2gr h1" and "\<exists>i. gr2fi i = h1" and 
         "n2gr h2" and "\<exists>i. gr2fi i = h2"
  then show "\<exists>i. gr2fi i = f"
  proof (elim exE)
    fix gi h1i h2i
    assume geq: "gr2fi gi = g" and h1eq: "gr2fi h1i = h1" and h2eq: "gr2fi h2i = h2"
    have "gr2fi (grSub gi h1i h2i) = f"
      by (simp add: f geq h1eq h2eq)
    then show "\<exists>i. gr2fi i = f"
      by (intro exI)
  qed
next
  fix f g
  assume f: "f = n2comp_mu g" and "n2gr g" and "\<exists>i. gr2fi i = g" and "\<forall>x. \<exists>y. g x y \<noteq> 0"
  then show "\<exists>i. gr2fi i = f"
  proof (elim exE)
    fix gi
    assume geq: "gr2fi gi = g"
    have "gr2fi (grMu gi) = f"
      by (simp add: f geq)
    then show "\<exists>i. gr2fi i = f"
      by (intro exI)
  qed
qed


subsection "PR function index construction and their primitive recursiveness"

(* given the index of f(x,y), yield a function index for g(x,y) = f(y,x) *)
definition prSwap :: "pridx \<Rightarrow> pridx" where
  "prSwap f \<equiv> prSub f (prInit rInitR) (prInit rInitL)"

definition prProjL :: pridx where "prProjL \<equiv> prInit rInitL"
definition prProjR :: pridx where "prProjR \<equiv> prInit rInitR"
definition prSucL :: pridx where "prSucL \<equiv> prInit rInitS"
definition prSucR :: pridx where "prSucR \<equiv> prSwap prSucL"


lemma n2pr_prSubI [intro!]:
  assumes prg: "n2pr (\<lambda>x y. \<lbrace>g x y\<rbrace>)" and 
          prh1: "n2pr (\<lambda>x y. \<lbrace>h1 x y\<rbrace>)" and prh2: "n2pr (\<lambda>x y. \<lbrace>h2 x y\<rbrace>)"
  shows "n2pr (\<lambda>x y. \<lbrace>prSub (g x y) (h1 x y) (h2 x y)\<rbrace>)"
proof -
  define f where "f \<equiv> \<lambda>x y. \<langle>Suc 0,\<lbrace>g x y\<rbrace>,\<lbrace>h1 x y\<rbrace>,\<lbrace>h2 x y\<rbrace>\<rangle>"
  have pr: "n2pr f" by (unfold f_def, auto simp: prg prh1 prh2)
  have "\<And>x y. \<lbrace>(pric (g x y),pric (h1 x y),pric (h2 x y))\<rbrace> = \<langle>\<lbrace>g x y\<rbrace>,\<lbrace>h1 x y\<rbrace>,\<lbrace>h2 x y\<rbrace>\<rangle>"
    by (simp add: encode_pridx_def encode_prod_def)
  then have eq: "\<And>x y. f x y = \<lbrace>prSub (g x y) (h1 x y) (h2 x y)\<rbrace>"
    by (simp add: encode_pridx_def encode_prod_def f_def)
  then show ?thesis
    using pr by presburger
qed

lemma n2pr_prRecI [intro!]:
  assumes prg: "n2pr (\<lambda>x y. \<lbrace>g x y\<rbrace>)" and 
          prh: "n2pr (\<lambda>x y. \<lbrace>h x y\<rbrace>)" and prh': "n2pr (\<lambda>x y. \<lbrace>h' x y\<rbrace>)"
  shows "n2pr (\<lambda>x y. \<lbrace>prRec (g x y) (h x y) (h' x y)\<rbrace>)"
proof -
  define f where "f \<equiv> \<lambda>x y. \<langle>Suc (Suc 0),\<lbrace>g x y\<rbrace>,\<lbrace>h x y\<rbrace>,\<lbrace>h' x y\<rbrace>\<rangle>"
  have pr: "n2pr f" by (unfold f_def, auto simp: prg prh prh')
  have "\<And>x y. \<lbrace>(pric (g x y),pric (h x y),pric (h' x y))\<rbrace> = \<langle>\<lbrace>g x y\<rbrace>,\<lbrace>h x y\<rbrace>,\<lbrace>h' x y\<rbrace>\<rangle>"
    by (simp add: encode_pridx_def encode_prod_def)
  then have eq: "\<And>x y. f x y = \<lbrace>prRec (g x y) (h x y) (h' x y)\<rbrace>"
    by (simp add: encode_pridx_def encode_prod_def f_def)
  then show ?thesis
    using pr by presburger
qed

(* produce a function index for a given constant function *)
primrec prconstfi :: "nat \<Rightarrow> pridx" where
    "prconstfi (0) = prInit rInit0"
  | "prconstfi (Suc n) = prSub (prInit rInitS) (prconstfi n) (prInit rInit0)"

lemma pr2fi_prconstfi [simp]: "pr2fi (prconstfi n) = (\<lambda>x y. n)"
proof (induction n)
  show "pr2fi (prconstfi 0) = (\<lambda>x y. 0)"
    by simp
next
  fix n
  show "pr2fi (prconstfi n) = (\<lambda>x y. n) \<Longrightarrow> pr2fi (prconstfi (Suc n)) = (\<lambda>x y. Suc n)"
    by fastforce
qed

(* the calculation of a function index for any constant function is primitive recursive *)
lemma n2pr_prconstfiI [intro!]: "n2pr n \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>prconstfi (n x y)\<rbrace>)"
proof -
  assume n: "n2pr n"
  define f where "f \<equiv> n2comp_rec (\<lambda>x y. \<lbrace>prInit rInit0\<rbrace>)
                                      (\<lambda>x y. \<lbrace>prSub (prInit rInitS) (decode y) (prInit rInit0)\<rbrace>)
                                      (\<lambda>x y. 0)"
  have pr: "n2pr f" by (unfold f_def, intro n2pr_comp_primrecI, auto)
  have "\<And>x y. f x y = \<lbrace>prconstfi y\<rbrace>"
  proof -
    fix x y
    show "f x y = \<lbrace>prconstfi y\<rbrace>"
    proof (induction y)
      show "f x 0 = \<lbrace>prconstfi 0\<rbrace>" by (simp add: f_def)
    next
      fix y
      show "f x y = \<lbrace>prconstfi y\<rbrace> \<Longrightarrow> f x (Suc y) = \<lbrace>prconstfi (Suc y)\<rbrace>"
        by (simp add: decode_encode f_def)
    qed
  qed
  then show "n2pr (\<lambda>x y. \<lbrace>prconstfi (n x y)\<rbrace>)"
    by (metis (no_types, lifting) n n2comp_sub.simps n2pr_comp_sub pr)
qed


subsection "Derived non-primitive function-index constructors"

lemma pr2fi_prSwap [simp]: "pr2fi (prSwap f) x y = pr2fi f y x"
  using prSwap_def by simp

lemma n2pr_prSwapI [intro!]: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>prSwap (f x y)\<rbrace>)"
  by (unfold prSwap_def, auto)

lemma pr2fi_prProjL [simp]: "pr2fi prProjL x y \<equiv> x" by (simp add: prProjL_def)
lemma pr2fi_prProjR [simp]: "pr2fi prProjR x y \<equiv> y" by (simp add: prProjR_def)
lemma pr2fi_prSucL [simp]: "pr2fi prSucL x y \<equiv> Suc x" by (simp add: prSucL_def)
lemma pr2fi_prSucR [simp]: "pr2fi prSucR x y \<equiv> Suc y" by (simp add: prSucR_def)


(* given the index of a function f(x,y), yield a function index for g(x,y) = Suc(f(x,y)) *)
definition prSucr :: "pridx \<Rightarrow> pridx" where
  "prSucr f \<equiv> prSub (prInit rInitS) f (prInit rInit0)"

lemma pr2fi_prSucr [simp]: "pr2fi (prSucr f) x y = Suc (pr2fi f x y)"
  using prSucr_def by force

lemma n2pr_prSucrI [intro!]: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>prSucr (f x y)\<rbrace>)"
  by (unfold prSucr_def, auto)


(* given the index of a function f(x,y), yield a function index for g(x,y) = f(Suc x,y)) *)
definition prSucx :: "pridx \<Rightarrow> pridx" where
  "prSucx f \<equiv> prSub f (prInit rInitS) (prInit rInitR)"

lemma pr2fi_prSucx [simp]: "pr2fi (prSucx f) x y = pr2fi f (Suc x) y"
  using prSucx_def by fastforce

lemma n2pr_prSucxI [intro!]: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>prSucx (f x y)\<rbrace>)"
  by (unfold prSucx_def, auto)


(* given the index of a function f(x,y), yield a function index for g(x,y) = f(x,Suc y)) *)
definition prSucy :: "pridx \<Rightarrow> pridx" where
  "prSucy f \<equiv> prSub f (prInit rInitL) (prSwap (prInit rInitS))"

lemma pr2fi_prSucy [simp]: "pr2fi (prSucy f) x y = pr2fi f x (Suc y)"
  using prSucy_def prSwap_def by fastforce

lemma n2pr_prSucyI [intro!]: "n2pr (\<lambda>x y. \<lbrace>f x y\<rbrace>) \<Longrightarrow> n2pr (\<lambda>x y. \<lbrace>prSucy (f x y)\<rbrace>)"
  by (unfold prSucy_def, auto)


(* the Cantor pairing function *)
definition prPair :: pridx where
  "prPair \<equiv> priof (\<lambda>x y. \<langle>x,y\<rangle>)"

lemma pr2fi_prPair [simp]: "pr2fi (prPair) x y = \<langle>x,y\<rangle>"
  by (metis (mono_tags, lifting) n2pr_cpair n2pr_pr2fi prPair_def priof_def
      verit_sko_ex_indirect)


(* a constant function that yields a code for the constant zero function *)
definition prConstFun0 :: "pridx" where
  "prConstFun0 \<equiv> prconstfi \<lbrace>prInit rInit0\<rbrace>"

lemma pr2fi_prConstFun0: "pr2fi prConstFun0 x y = \<lbrace>prInit rInit0\<rbrace>"
  by (simp add: prConstFun0_def)

lemma pr2fi_prConstFun0_prconstfi [simp]: "pr2fi prConstFun0 x y = \<lbrace>prconstfi 0\<rbrace>"
  by (simp add: pr2fi_prConstFun0)

(* a function that takes as y the code for a constant function yielding the constant c,
   and yields the code for a constant function yielding the constant c+1 *)
definition prConstFunSuc :: "pridx" where
  "prConstFunSuc \<equiv> SOME i. \<forall>x y. pr2fi i x y = \<lbrace>prSub (prInit rInitS) (decode y) (prInit rInit0)\<rbrace>"

lemma pr2fi_prConstFunSuc: 
  "pr2fi prConstFunSuc x y = \<lbrace>prSub (prInit rInitS) (decode y) (prInit rInit0)\<rbrace>"
proof -
  define f where "f \<equiv> \<lambda>(x::nat) y. \<lbrace>prSub (prInit rInitS) (decode y) (prInit rInit0)\<rbrace>"
  define P where "P \<equiv> \<lambda>i. \<forall>x y. pr2fi i x y = f x y"
  have pr: "n2pr f" using f_def by auto
  then have "\<exists>i. P i" using n2pr_iff_pr2fi P_def by auto
  then have "P (SOME i. P i)" by (rule someI_ex)
  then show ?thesis by (simp add: P_def f_def prConstFunSuc_def)
qed

lemma pr2fi_prConstFunSuc_prconstfi: 
  "y = \<lbrace>prconstfi n\<rbrace> \<Longrightarrow> pr2fi prConstFunSuc x y = \<lbrace>prconstfi (Suc n)\<rbrace>"
  by (simp add: decode_encode pr2fi_prConstFunSuc)

(* a PR function f(x,y) computing the encoding of a constant function yielding the value y *)
definition prConstFuny :: "pridx" where
  "prConstFuny \<equiv> prRec (prConstFun0) (prConstFunSuc) (prInit rInit0)"

lemma pr2fi_prConstFuny: "pr2fi prConstFuny x y = \<lbrace>prconstfi y\<rbrace>"
proof (induction y)
  show "pr2fi prConstFuny x 0 = \<lbrace>prconstfi 0\<rbrace>"
    by (simp add: prConstFuny_def)
next
  fix y
  show "pr2fi prConstFuny x y = \<lbrace>prconstfi y\<rbrace> \<Longrightarrow> pr2fi prConstFuny x (Suc y) = \<lbrace>prconstfi (Suc y)\<rbrace>"
    by (simp add: pr2fi_prConstFunSuc_prconstfi prConstFuny_def)
qed

(* a PR function f(x,y) computing the encoding of a constant function yielding the value x *)
definition prConstFunx :: "pridx" where
  "prConstFunx \<equiv> prSwap prConstFuny"

lemma pr2fi_prConstFunx [simp]: "pr2fi prConstFunx x y = \<lbrace>prconstfi x\<rbrace>"
  by (simp add: pr2fi_prConstFuny prConstFunx_def)


(* a constant function producing the natural-number code of a PR function *)
definition prCode :: "pridx \<Rightarrow> pridx" where
  "prCode f \<equiv> priof (\<lambda>x y. \<lbrace>f\<rbrace>)"

lemma pr2fi_prCode [simp]: "pr2fi (prCode f) x y = \<lbrace>f\<rbrace>"
  using pr2fi_priof prCode_def by auto


end
