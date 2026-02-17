(* Type-class framework for Gödel coding of (countable) HOL types *)
theory Coding
  imports CantorPairing "HOL-Library.FSet"
begin


(* we'll use this type synonym to represent any typed HOL object encoded as a natural number:
   this is purely for expressive clarity, to distinguish "nat playing a role of code object". *)
type_synonym any = nat


(* This class denotes any HOL type having a distinguished Gödel coding into the natural numbers.
   I'd rather use the Unicode corner-quote symbols U+231C and U+231D instead of these braces,
   since those are traditional for Gödel coding, but Isabelle doesn't seem to support them yet. *)
(* XXX actually Isabelle supports the white square brackets \<lbrakk>_\<rbrakk> which might be a better choice;
   some textbooks use these brackets to express coding of language syntax. *)
class coding =
  fixes encode :: "'a \<Rightarrow> any" ("\<lbrace>_\<rbrace>")
  assumes encode_inj: "inj encode"
begin


definition decode :: "any \<Rightarrow> 'a" where
  "decode \<equiv> the_inv encode"

definition iscode :: "'a \<Rightarrow> any \<Rightarrow> bool" where
  "iscode _ n \<equiv> n \<in> range encode"

lemma encode_eqD: "\<lbrace>x::'a\<rbrace> = \<lbrace>y::'a\<rbrace> \<Longrightarrow> x = y"
  by (rule injD, rule encode_inj)

lemma encode_eq: "(\<lbrace>x::'a\<rbrace> = \<lbrace>y::'a\<rbrace>) = (x = y)"
  by (auto dest: encode_eqD)

lemma encode_eqE [elim]: "\<lbrace>x::'a\<rbrace> = \<lbrace>y::'a\<rbrace> \<Longrightarrow> (x = y \<Longrightarrow> P) \<Longrightarrow> P"
  by (auto dest: encode_eqD)

lemma decode_encode: "decode \<lbrace>x\<rbrace> = x"
  unfolding decode_def
  by (rule the_inv_f_f, rule encode_inj)

lemma iscode_encode_decode: "iscode x y \<longleftrightarrow> \<lbrace>decode(y)\<rbrace> = y"
  by (metis decode_def f_the_inv_into_f iscode_def local.encode_inj range_eqI)

(* probably obsolete, better to use iscode *)
lemma encode_decode: "y \<in> range encode \<Longrightarrow> \<lbrace>decode(y)\<rbrace> = y"
  unfolding decode_def
  by (intro f_the_inv_into_f, rule encode_inj)

lemma encode_eqE2: "\<lbrace>S\<rbrace> = s \<Longrightarrow> (S = decode s \<Longrightarrow> p) \<Longrightarrow> p"
proof -
  assume S: "\<lbrace>S\<rbrace> = s" and h: "S = decode s \<Longrightarrow> p"
  then have eq: "decode \<lbrace>S\<rbrace> = decode s" by (simp)
  from decode_encode and eq have "S = decode s" by (rule subst)
  then show "p" by (rule h)
qed

(* decoding any two out-of-range natural numbers yields the same undefined element *)
lemma notcode_decode_eq: "\<not>iscode x y \<Longrightarrow> \<not>iscode x z \<Longrightarrow> decode y = decode z"
proof -
  assume y: "\<not>iscode x y" and z: "\<not>iscode x z"
  have dy: "decode y = (THE x. x \<in> UNIV \<and> encode x = y)"
    by (simp add: decode_def the_inv_into_def)
  have dz: "decode z = (THE x. x \<in> UNIV \<and> encode x = z)"
    by (simp add: decode_def the_inv_into_def)
  have "(THE x. x \<in> UNIV \<and> encode x = y) = (THE x. x \<in> UNIV \<and> encode x = z)"
    by (metis decode_encode iscode_encode_decode y z)
  then show "decode y = decode z"
    by (simp add: dy dz)
qed

(* same but with decoding errors as preconditions *)
lemma ndecode_decode_eq: "\<lbrace>decode y\<rbrace> \<noteq> y \<Longrightarrow> \<lbrace>decode z\<rbrace> \<noteq> z \<Longrightarrow> decode y = decode z"
  using iscode_encode_decode notcode_decode_eq by presburger

end


(* a type satisfying bicoding supports a bijective coding, one-to-one onto natural numbers *)
class bicoding = coding +
  assumes encode_surj: "surj encode"
begin

lemma encode_bij: "bij encode"
  unfolding bij_def
  by (simp add: encode_inj encode_surj)

lemma encode_decode_bij: "encode(decode(y)) = y"
  by (intro encode_decode, simp add: encode_surj)

end


(* a type satisfying ordcoding has codes ordered consistently with its HOL type elements *)
class ordcoding = coding + ord +
  assumes encode_less_eq: "(\<lbrace>a\<rbrace> \<le> \<lbrace>b\<rbrace>) = (a \<le> b)"
  assumes encode_less:    "(\<lbrace>a\<rbrace> < \<lbrace>b\<rbrace>) = (a < b)"

(* linear order type *)
class linordcoding = ordcoding + linorder

(*
class linordcoding = coding + linorder +
  assumes encode_less_eq: "(\<lbrace>a\<rbrace> \<le> \<lbrace>b\<rbrace>) = (a \<le> b)"
  assumes encode_less:    "(\<lbrace>a\<rbrace> < \<lbrace>b\<rbrace>) = (a < b)"
*)

(* a natural number is trivially encodable *)
instantiation nat :: bicoding (* XXX could be stronger bicoding *)
begin

definition
  encode_nat_def [simp]: "\<lbrace>n\<rbrace> \<equiv> n"

lemma encode_nat_id: "encode = id"
  unfolding encode_nat_def
  by (auto)

instance proof qed (auto simp: encode_nat_id)

(* XXX should be in Fun.thy? *)
lemma the_inv_id: "the_inv id = id" unfolding the_inv_into_def by (auto)

lemma decode_nat_id: "decode = id"
  unfolding decode_def
  by (simp add: encode_nat_id the_inv_id)

lemma decode_nat_def [simp]: "decode x = x"
  by (simp add: decode_nat_id)

end

(* the natural numbers trivially have an order-preserving encoding *)
instantiation nat :: ordcoding
begin

instance proof qed (auto)
end

(* the natural numbers also satisfy linear order *)
instantiation nat :: linordcoding
begin

instance ..
end

(* a boolean is also trivially codable (but not bijectively codable - not enough booleans) *)
instantiation bool :: coding
begin

definition
  encode_bool_def: "\<lbrace>b\<rbrace> \<equiv> of_bool b"

lemma encode_bool_inj: "inj (encode::bool \<Rightarrow> any)"
proof (intro injI)
  fix x y
  show "\<lbrace>x::bool\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y"
  proof (cases x, simp)
    show "\<lbrace>True\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x \<Longrightarrow> y"
      by (cases y, auto simp: encode_bool_def)
  next
    show "\<lbrace>x\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> \<not> x \<Longrightarrow> x = y"
      by (cases y, auto simp: encode_bool_def)
  qed
qed

instance proof qed (rule encode_bool_inj)

(* I had encode_bool_true as default [simp] rules but then decided against that,
   because I want later reasoning to distinguish the concept of "encoded True/False"
   from the concrete natural numbers represented by this particular encoding.
   For example, other encodings may be perfectly reasonable (e.g., just flipping 0/1),
   and I would like most downstream proofs not to know or care about the encoding. *)

lemma encode_bool_true: "\<lbrace>True\<rbrace> = 1" 
  unfolding encode_bool_def by (simp)

lemma encode_bool_false: "\<lbrace>False\<rbrace> = 0"
  unfolding encode_bool_def by (simp)

lemmas encode_bool_simps = encode_bool_true encode_bool_false

lemma encode_boolI [intro]: "(b \<Longrightarrow> n = 1) \<Longrightarrow> (\<not>b \<Longrightarrow> n = 0) \<Longrightarrow> \<lbrace>b\<rbrace> = n"
  unfolding encode_bool_def by (cases b, auto)

lemma encode_boolE [elim]: "\<lbrace>b\<rbrace> = n \<Longrightarrow> (b \<Longrightarrow> n = 1 \<Longrightarrow> P) \<Longrightarrow> (\<not>b \<Longrightarrow> n = 0 \<Longrightarrow> P) \<Longrightarrow> P"
  unfolding encode_bool_def by (cases b, auto)

lemma encode_bool_ne0: "(\<lbrace>b\<rbrace> \<noteq> 0) = b"
  by (simp add: encode_bool_def)

lemma iscode_bool_le1: "iscode (t::bool) x \<longleftrightarrow> x \<le> 1"
proof (cases "x \<le> 1")
  show "x \<le> 1 \<Longrightarrow> iscode t x = (x \<le> 1)"
    by (metis One_nat_def bot_nat_0.extremum encode_bool_false encode_bool_true encode_eqE2
        iscode_encode_decode le_eq_less_or_eq le_less_Suc_eq)
next
  show "\<not> x \<le> 1 \<Longrightarrow> iscode t x = (x \<le> 1)"
    using iscode_encode_decode less_or_eq_imp_le by blast
qed

end


(* the product type of any two codable types is in turn codable *)
instantiation prod :: (coding,coding) coding
begin

definition
  encode_prod_def: "encode (p::('a \<times> 'b)) \<equiv> cpair \<lbrace>fst p\<rbrace> \<lbrace>snd p\<rbrace>"

lemma encode_prod_inj: "inj (encode::('a \<times> 'b) \<Rightarrow> any)"
  unfolding encode_prod_def
  by (intro injI, auto simp: encode_eq)

instance proof qed (rule encode_prod_inj)
end

(* a product type has a bijective encoding if its underlying type does *)
instantiation prod :: (bicoding,bicoding) bicoding
begin

lemma encode_prod_surj: "surj (encode::('a \<times> 'b) \<Rightarrow> any)"
  unfolding encode_prod_def
proof (intro surjI)
  fix z
  let ?f = "\<lambda>np. (decode::nat \<Rightarrow> ('a \<times> 'b)) np"
  from cpair_surj have "\<exists>x y. z = (cpair x y)" .
  then show "cpair \<lbrace>fst (?f z)\<rbrace> \<lbrace>snd (?f z)\<rbrace> = z"
  proof (elim exE)
    fix x y
    assume cp: "z = cpair x y"
    then have "z = cpair \<lbrace>(decode::nat \<Rightarrow> 'a) x\<rbrace> \<lbrace>(decode::nat \<Rightarrow> 'b) y\<rbrace>"
      by (simp add: encode_decode_bij)
    then have zp: "z = cpair \<lbrace>fst ((decode::nat \<Rightarrow> 'a) x,(decode::nat \<Rightarrow> 'b) y)\<rbrace> 
                                 \<lbrace>snd ((decode::nat \<Rightarrow> 'a) x,(decode::nat \<Rightarrow> 'b) y)\<rbrace>"
      by (simp)
    then have "z = \<lbrace>((decode::nat \<Rightarrow> 'a) x,(decode::nat \<Rightarrow> 'b) y)\<rbrace>"
      by (simp add: encode_prod_def)
    then have "(decode::nat \<Rightarrow> ('a \<times> 'b)) z = decode \<lbrace>((decode::nat \<Rightarrow> 'a) x,(decode::nat \<Rightarrow> 'b) y)\<rbrace>" 
      by (simp)
    then have "(decode::nat \<Rightarrow> ('a \<times> 'b)) z = ((decode::nat \<Rightarrow> 'a) x,(decode::nat \<Rightarrow> 'b) y)" 
      by (simp add: decode_encode)
    then have dz: "((decode::nat \<Rightarrow> 'a) x,(decode::nat \<Rightarrow> 'b) y) = (decode::nat \<Rightarrow> ('a \<times> 'b)) z" 
      by (rule sym)
    from zp have "z = cpair \<lbrace>fst ((decode::nat \<Rightarrow> ('a \<times> 'b)) z)\<rbrace> \<lbrace>snd ((decode::nat \<Rightarrow> ('a \<times> 'b)) z)\<rbrace>"
      by (simp add: dz)
    then show "cpair \<lbrace>fst ((decode::nat \<Rightarrow> ('a \<times> 'b)) z)\<rbrace> \<lbrace>snd ((decode::nat \<Rightarrow> ('a \<times> 'b)) z)\<rbrace> = z" 
      by (rule sym)
  qed
qed

instance proof qed (rule encode_prod_surj)
end

(* the encoding of a pair element is upper bounded by the encoding of the pair *)
lemma encode_prod_x_le [simp]: "\<lbrace>x\<rbrace> \<le> \<lbrace>(x,y)\<rbrace>" unfolding encode_prod_def by (simp)
lemma encode_prod_y_le [simp]: "\<lbrace>y\<rbrace> \<le> \<lbrace>(x,y)\<rbrace>" unfolding encode_prod_def by (simp)

lemma encode_prod_enc: "\<lbrace>(x, y)\<rbrace> = \<lbrace>(\<lbrace>x\<rbrace>, \<lbrace>y\<rbrace>)\<rbrace>"
proof -
  have "\<lbrace>(x,y)\<rbrace> = cpair \<lbrace>x\<rbrace> \<lbrace>y\<rbrace>" by (simp add: encode_prod_def)
  also have "... = cpair \<lbrace>\<lbrace>x\<rbrace>\<rbrace> \<lbrace>\<lbrace>y\<rbrace>\<rbrace>" by simp
  finally show ?thesis by (simp add: encode_prod_def)
qed

(* encode an option by using 0 for None and encoding Some values starting with 1 *)
instantiation option :: (coding) coding
begin

definition
  encode_option_def: "encode x \<equiv> case x of None \<Rightarrow> 0 | Some y \<Rightarrow> Suc (encode y)"

lemma encode_option_inj: "inj (encode::'a option \<Rightarrow> any)"
proof (intro injI)
  fix x y
  show "\<lbrace>x::'a option\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y"
  proof (cases x, auto)
    show "\<lbrace>None::'a option\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> None = y"
      unfolding encode_option_def
      by (cases y, auto)
  next
    fix x'
    show "\<lbrace>Some x'\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> Some x' = y"
      unfolding encode_option_def
      by (cases y, auto)
  qed
qed

instance proof qed (rule encode_option_inj)

lemma encode_option_unwrap: "\<lbrace>Some x\<rbrace> - 1 = \<lbrace>x\<rbrace>" by (simp add: encode_option_def)
end

(* option is a bicoding if its underlying type is *)
instantiation option :: (bicoding) bicoding
begin

lemma encode_option_surj: "surj (encode::'a option \<Rightarrow> any)"
  unfolding surj_def
proof (intro allI)
  fix n
  show "\<exists>x. n = \<lbrace>x::'a option\<rbrace>"
  proof (cases n)
    assume "n = 0"
    then have "n = \<lbrace>None\<rbrace>" unfolding encode_option_def by (simp)
    then show "\<exists>x. n = \<lbrace>x::'a option\<rbrace>" by (auto)
  next
    fix np
    assume "n = Suc np"
    then have "n = Suc \<lbrace>(decode::nat \<Rightarrow> 'a) np\<rbrace>" by (simp add: encode_decode_bij)
    then have "n = \<lbrace>Some ((decode::nat \<Rightarrow> 'a) np)\<rbrace>" unfolding encode_option_def by (simp)
    then show "\<exists>x. n = \<lbrace>x::'a option\<rbrace>" by (auto)
  qed
qed

instance proof qed (rule encode_option_surj)
end


(* a list of any encodable type is in turn encodable *)
instantiation list :: (coding) coding
begin

fun encode_list :: "('a::coding) list \<Rightarrow> any" where
  "encode_list ([]) = 0" |
  "encode_list (x # l) = Suc \<lbrace>(encode x,encode_list l)\<rbrace>"

lemma encode_list_inj: "inj (encode::'a list \<Rightarrow> any)"
proof (intro injI)
  fix x y
  show "\<lbrace>x::'a list\<rbrace> = \<lbrace>y::'a list\<rbrace> \<Longrightarrow> x = y"
  proof (induction x arbitrary: y)
    fix y
    show "\<lbrace>[]\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> [] = y"
      by (cases y, auto)
  next
    fix a x y
    assume ih: "\<And>y. \<lbrace>x::'a list\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> x = y"
    show "\<lbrace>a # x\<rbrace> = \<lbrace>y\<rbrace> \<Longrightarrow> a # x = y"
      by (cases y, auto elim: ih)
  qed
qed

instance proof qed (rule encode_list_inj)

lemma encode_list_eq0: "(\<lbrace>L\<rbrace> = 0) = (L = [])" by (cases L, auto)
lemma encode_list_eq0E: "\<lbrace>L\<rbrace> = 0 \<Longrightarrow> (L = [] \<Longrightarrow> P) \<Longrightarrow> P" by (cases L, auto)

(* the encoding of any list element is always less than the encoding of the list *)
lemma encode_list_lt: "a \<in> set L \<Longrightarrow> \<lbrace>a\<rbrace> < \<lbrace>L\<rbrace>"
proof (induction L arbitrary: a, simp)
  fix a b L
  assume ih: "\<And>a. a \<in> set L \<Longrightarrow> \<lbrace>a\<rbrace> < \<lbrace>L\<rbrace>" and b: "b \<in> set (a # L)"
  then have "b = a \<or> b \<in> set L" by (simp)
  then show "\<lbrace>b\<rbrace> < \<lbrace>a # L\<rbrace>"
  proof (elim disjE, simp)
    assume b: "b = a"
    have "\<lbrace>\<lbrace>a\<rbrace>\<rbrace> \<le> \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>L\<rbrace>)\<rbrace>" by (rule encode_prod_x_le)
    then show "\<lbrace>a\<rbrace> < Suc \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>L\<rbrace>)\<rbrace>" by (simp)
  next
    assume b: "b \<in> set L"
    then have lt: "\<lbrace>b\<rbrace> < \<lbrace>L\<rbrace>" by (rule ih)
    have "\<lbrace>\<lbrace>L\<rbrace>\<rbrace> \<le> \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>L\<rbrace>)\<rbrace>" by (rule encode_prod_y_le)
    then have le: "\<lbrace>L\<rbrace> \<le> \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>L\<rbrace>)\<rbrace>" by (simp)
    from lt and le have "\<lbrace>b\<rbrace> < \<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>L\<rbrace>)\<rbrace>" by (simp)
    then show "\<lbrace>b\<rbrace> < \<lbrace>a # L\<rbrace>" by (simp)
  qed
qed

lemma encode_list_map_le: "(\<And>x. x \<in> set xs \<Longrightarrow> \<lbrace>x\<rbrace> \<le> \<lbrace>f x\<rbrace>) \<Longrightarrow> \<lbrace>xs\<rbrace> \<le> \<lbrace>map f xs\<rbrace>"
proof (induction xs, auto)
  fix a xs
  assume "\<lbrace>xs\<rbrace> \<le> \<lbrace>map f xs\<rbrace>" and "\<And>x. x = a \<or> x \<in> set xs \<Longrightarrow> \<lbrace>x\<rbrace> \<le> \<lbrace>f x\<rbrace>"
  then show "\<lbrace>(\<lbrace>a\<rbrace>, \<lbrace>xs\<rbrace>)\<rbrace> \<le> \<lbrace>(\<lbrace>f a\<rbrace>, \<lbrace>map f xs\<rbrace>)\<rbrace>"
    by (metis (lifting) ext cpair_x_le cpair_y_le dual_order.trans encode_eqE encode_prod_def encode_prod_enc prod.sel(1) snd_eqD)
qed

(* a list's code is an upper bound on the list's length *)
lemma encode_list_len: "length L \<le> \<lbrace>L\<rbrace>"
proof (induction L, simp)
  fix a L
  assume "length L \<le> \<lbrace>L\<rbrace>"
  then show "length (a # L) \<le> \<lbrace>a # L\<rbrace>"
    by (metis Suc_le_mono encode_list.simps(2) encode_nat_def 
              encode_prod_y_le le_trans length_Cons)
qed

lemma encode_list_nat: "\<lbrace>xs\<rbrace> = \<lbrace>map encode xs\<rbrace>"
  by (induction xs, auto simp add: Coding.encode_list.simps)

lemma encode_map_encode: "\<lbrace>map (\<lambda>x. \<lbrace>f x\<rbrace>) xs\<rbrace> = \<lbrace>map f xs\<rbrace>"
proof -
  have "\<lbrace>map (\<lambda>x. \<lbrace>f x\<rbrace>) xs\<rbrace> = \<lbrace>map encode (map f xs)\<rbrace>"
    by (simp add: comp_def)
  then show ?thesis using encode_list_nat by presburger
qed

function shuffles' where
  "shuffles' [] ys = [ys]"
| "shuffles' xs [] = [xs]"
| "shuffles' (x # xs) (y # ys) = (map ((#) x) (shuffles' xs (y # ys))) @ (map ((#) y) (shuffles' (x # xs) ys))"
  by pat_completeness simp_all
termination by lexicographic_order

fun list_perms :: "'a list \<Rightarrow> 'a list list" where
  "list_perms [] = [[]]" |
  "list_perms (h#t) = concat (map (\<lambda>l. shuffles' [h] l) (list_perms t))"

definition ord_list_min_enc :: "'a list \<Rightarrow> 'a list" where
  "ord_list_min_enc l \<equiv> arg_min_list encode (list_perms l)"

lemma shuffles'_eq_shuffles: "set (shuffles' xs ys) = shuffles xs ys"
proof (induction xs arbitrary: ys, simp)
  fix x xs ys
  assume "\<And>ys. set (shuffles' xs ys) = shuffles xs ys"
  then show "set (shuffles' (x#xs) ys) = shuffles (x#xs) ys"
  proof (induction ys, simp)
    fix y ys
    assume "(\<And>ys. set (shuffles' xs ys) = shuffles xs ys) \<Longrightarrow> set (shuffles' (x # xs) ys) = shuffles (x # xs) ys"
      and "\<And>ys. set (shuffles' xs ys) = shuffles xs ys"
    then show "set (shuffles' (x#xs) (y#ys)) = shuffles (x#xs) (y#ys)" by simp
  qed
qed

lemma l_in_list_perms: "l \<in> set (list_perms l)"
proof (induction l)
  case Nil
  then show ?case by simp
next
  case (Cons a l)
  have "a#l \<in> set (shuffles' [a] l)" by (simp add: Cons_in_shuffles_leftI shuffles'_eq_shuffles)
  then show ?case using local.Cons by auto
qed

lemma min_enc_le: "\<lbrace>ord_list_min_enc l\<rbrace> \<le> \<lbrace>l\<rbrace>"
  unfolding ord_list_min_enc_def
proof -
  have "\<lbrace>l\<rbrace> \<in> encode ` (set (list_perms l))" by (simp add: l_in_list_perms)
  then have "\<lbrace>l\<rbrace> \<ge> Min (encode ` (set (list_perms l)))" using Min_le by simp
  then show "\<lbrace>arg_min_list encode (local.list_perms l)\<rbrace> \<le> \<lbrace>l\<rbrace>"
    by (metis empty_iff f_arg_min_list_f l_in_list_perms list.set(1))
qed

lemma "x < y \<Longrightarrow> \<lbrace>x#y#l\<rbrace> > \<lbrace>y#x#l\<rbrace>"
  sorry

lemma "\<lbrace>insort (x::nat) xs\<rbrace> \<ge> \<lbrace>x#xs\<rbrace>"
proof (induction xs)
  case Nil
  then show ?case by auto
next
  case (Cons a xs)
  show ?case
  proof (cases "x \<le> a")
    case True
    then show ?thesis by simp
  next
    case False
    then have "insort x (a#xs) = a#insort x xs" by auto
    then have "\<lbrace>insort x (a#xs)\<rbrace> = Suc \<lbrace>(a, insort x xs)\<rbrace>"
      by (metis Coding.encode_list.simps(2) encode_prod_enc)
    have "x > a" using False by auto
    then have "\<langle>a, \<lbrace>xs\<rbrace>\<rangle> < \<langle>x, \<lbrace>xs\<rbrace>\<rangle>" using cpair_x_mono by blast
    then have "\<lbrace>(a::nat)#xs\<rbrace> < \<lbrace>x#xs\<rbrace>" by (simp add: Coding.encode_list.simps(2) encode_prod_def)
    then have "\<lbrace>x#a#xs\<rbrace> \<ge> \<lbrace>a#x#xs\<rbrace>" sorry
    then show ?thesis sorry
  qed
qed

lemma encode_sorted_list_gt: "\<lbrace>sort l\<rbrace> \<ge> \<lbrace>l\<rbrace>"
proof (induction "length l" arbitrary: l)
  case 0
  then show ?case by (simp add: Coding.encode_list.simps(1))
next
  case (Suc n)
  then obtain x xs where "l = x#xs" by (meson Suc_length_conv)
  then have "sort l = insort x (sort xs)" by simp
  (* have "\<lbrace>sort xs\<rbrace> \<ge> \<lbrace>xs\<rbrace>" using Suc.hyps(1,2) \<open>l = x # xs\<close> by auto *)
  show ?case
  proof (cases "sort xs")
    case Nil
    then show ?thesis
      by (metis \<open>l = x # xs\<close> \<open>sort l = insort x (sort xs)\<close> insort_key.simps(1) length_0_conv length_sort order_refl)
  next
    case (Cons x' xs')
    then show ?thesis
    proof (cases "x \<le> x'")
      case True
      then have "sort l = x#x'#xs'" by (simp add: \<open>sort l = insort x (sort xs)\<close> local.Cons)
      then show ?thesis
        by (smt (verit, ccfv_SIG) Coding.encode_list.simps(2) Suc.hyps(1,2) Suc_le_mono \<open>l = x # xs\<close> cpair_y_le encode_nat_def encode_prod_def length_Suc_conv list.inject local.Cons prod.sel(1,2))
    next
      case False
      then have "sort l = x'#insort x xs'" by (simp add: \<open>sort l = insort x (sort xs)\<close> local.Cons)
      obtain xs'' where "sort xs'' = xs'" by (metis local.Cons sorted_sort sorted_sort_id sorted_wrt.simps(2))
      then show ?thesis sorry
    qed
  qed
qed

end

instantiation list :: (bicoding) bicoding
begin

fun decode_list :: "any \<Rightarrow> 'a list" where
  "decode_list 0 = []" |
  "decode_list (Suc x) = decode (cpx x) # decode_list (cpy x)"

lemma encode_list_surj: "surj (encode::'a list \<Rightarrow> any)"
proof (intro surjI)
  fix n
  have "\<And>n'. n' \<le> n \<Longrightarrow> \<lbrace>decode_list n'\<rbrace> = n'"
  proof (induction n, auto)
    fix n n'
    assume ih: "\<And>n'. n' \<le> n \<Longrightarrow> \<lbrace>local.decode_list n'\<rbrace> = n'" and le: "n' \<le> Suc n"
    show "\<lbrace>decode_list n'\<rbrace> = n'"
    proof (cases "n' = Suc n")
      case True
      have "cpy n \<le> n" by simp
      then have ih: "\<lbrace>decode_list (cpy n)\<rbrace> = cpy n" using ih by simp
      then have "decode_list n' = decode (cpx n) # decode (cpy n)" using True encode_eqE2 by auto
      then show ?thesis
        by (metis True ih cpair_inv decode_list.simps(2) encode_decode_bij encode_list.simps(2) encode_nat_def encode_prod_def prod.sel(1,2))
    next
      case False
      then have "n' \<le> n" using le by linarith
      then show ?thesis using ih by simp
    qed
  qed
  then show "\<lbrace>decode_list n\<rbrace> = n" by simp
qed

instance proof qed (rule encode_list_surj)
end


(* a finite set is encodable if its underlying type is *)
instantiation fset :: (coding) coding
begin

(* To encode a finite set we form a set of the linearly-ordered codes of the elements
   and encode a sorted list of these codes.
   There's a sorted_list_of_fset function already,
   but not yet a sorted_list_of_fset_inject rule to go with it,
   and I was too lazy to figure out the transfer prover stuff. *)
definition
  encode_fset_def: "encode (S::'a fset) \<equiv> \<lbrace>sorted_list_of_set (fset (encode |`| S))\<rbrace>"

lemma encode_fset_inj: "inj (encode::'a fset \<Rightarrow> any)"
proof (intro injI)
  fix X Y
  show "\<lbrace>X::'a fset\<rbrace> = \<lbrace>Y\<rbrace> \<Longrightarrow> X = Y"
    unfolding encode_fset_def
  proof -
    assume "\<lbrace>sorted_list_of_set (fset (encode |`| X))\<rbrace> = 
            \<lbrace>sorted_list_of_set (fset (encode |`| Y))\<rbrace>"
    then have "sorted_list_of_set (fset (encode |`| X)) = 
               sorted_list_of_set (fset (encode |`| Y))" 
      by (auto)
    then have "(fset (encode |`| X)) = (fset (encode |`| Y))" 
      by (rule sorted_list_of_set_inject, auto)
    then have "(encode |`| X) = (encode |`| Y)"
      by (auto)
    then show "X = Y" by (auto)
  qed
qed

instance proof qed (rule encode_fset_inj)

lemma encode_fset_lt: "a |\<in>| X \<Longrightarrow> \<lbrace>a\<rbrace> < \<lbrace>X\<rbrace>"
proof -
  assume "a |\<in>| X"
  then have "\<lbrace>a\<rbrace> |\<in>| encode |`| X" by simp
  then have "\<lbrace>a\<rbrace> \<in> set (sorted_list_of_set (fset (encode |`| X)))" by simp
  then show "\<lbrace>a\<rbrace> < \<lbrace>X\<rbrace>" using encode_list_lt encode_fset_def by (metis encode_nat_def)
qed

lemma fimage_inj: "inj f \<Longrightarrow> fcard X = fcard (f |`| X)"
proof -
  assume inj: "inj f"
  show ?thesis
  proof (induction X)
    case empty
    then show ?case by (simp add: fcard_fempty)
  next
    case (insert x X)
    then show ?case by (simp add: fcard_finsert_if inj inj_image_mem_iff)
  qed
qed

lemma encode_fset_fcard: "fcard X \<le> \<lbrace>X::'a fset\<rbrace>"
proof -
  have "fcard X = fcard (encode |`| X)" using encode_inj fimage_inj by auto
  moreover have "... = length (sorted_list_of_set (fset (encode |`| X)))" by (simp add: fcard.rep_eq)
  moreover have "... \<le> \<lbrace>X\<rbrace>" by (metis encode_fset_def encode_list_len)
  ultimately show ?thesis using
    \<open>length (sorted_list_of_set (fset (encode |`| X))) \<le> \<lbrace>X\<rbrace>\<close>
    by presburger
qed

(* an empty finite set always encodes to zero regardless of precise type *)
lemma encode_fset_empty: "\<lbrace>{||}\<rbrace> = 0"
  by (simp add: Coding.encode_fset_def)

end

end
