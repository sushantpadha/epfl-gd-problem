section "Extensions to HOL's built-in Set.thy"

theory Set_Ext
  imports Main
begin

(* Introduce a convenient shorthand notation for set insertion ('insert a A').
   Świerczkowski's proof of Gödel's incompleteness theorem, 
   and Laurence Paulson's mechanically-verifiable version of it in Isabelle,
   set a precedent of using a left-pointing triangle for 'A \<triangleleft> a' meaning "A eats a".
   But using the notation 'a \<triangleright> A' to mean "insert a into A" seems just as justifiable
   and is more directionally consistent with HOL's standard 'insert' function.
   Set precedence to just below binary set union, since 'a \<triangleright> A' means '{a} \<union> A',
   and we want to be able to express multiple successive insertions as in 'a \<triangleright> b \<triangleright> A',
   which requires right-associativity, but we want 'a \<triangleright> A \<union> B' to mean 'a \<triangleright> (A \<union> B)'
   so that the binary set operations "hold together" despite insertions from the edges. *)
notation
  insert (infixr "\<triangleright>" 64)

(* XXX would be nice to use a class to make this operator generic over collections
   including sets, finite sets, and lists at least, but that doesn't seem doable
   as HOL classes can be parameterized by only one variable and we would seem to need
   parameterization over both the collection type and the collection's element type. *)


(* Alternative: "eats" notation used by Świerczkowski and Paulson.
   This can be the same precedence as set union since they're both left-associative.
   Thus, 'A \<triangleleft> a  \<triangleleft> b' means '(A \<triangleleft> a) \<triangleleft> b' and 'A \<union> B \<triangleleft> a' means '(A \<union> B) \<triangleleft> a'. *)
abbreviation (input) eats :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a set" (infixl "\<triangleleft>" 65)where
  "A \<triangleleft> a \<equiv> a \<triangleright> A"


end