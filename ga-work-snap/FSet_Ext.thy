section "Extensions to finite sets"

theory FSet_Ext
  imports "HOL-Library.FSet"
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
   so that the binary set operations "hold together" despite insertions from the edges.
   For finite sets this should probably be |\<triangleright>| for consistency with fset operator notation,
   but then the shorthand wouldn't be as convenient or concise...  (yeah I'm lazy) *)
notation
  finsert (infixr "\<triangleright>" 64)

end