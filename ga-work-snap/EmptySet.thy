section "Generic empty notation for empty collections of various HOL types"

theory EmptySet
  imports "HOL-Library.FSet"
begin

(* Introduce a polymorphic empty symbol usable for sets, lists, maps, ... 
   This doesn't quite seem to work using abbreviations instead of definitions -
   Isabelle accepts the abbreviation in place of a definition,
   but the abbreviation doesn't actually work silently in theorems.
   Using proper definitions makes the substitution less automatic and convenient...
   But almost as convenient with a default simplification rule...
   But then even maybe the default simplification rule is a bad idea,
   because it makes auto and simp revert to the type-specific notation
   and that's often not what we want when we're trying to use emptyset notation consistently.
*)
class emptyset =
  fixes emptyset :: 'a ("\<emptyset>")

instantiation set :: (_) emptyset
begin
definition emptyset_set_def: "\<emptyset> \<equiv> {}"
instance proof qed
end

instantiation fset :: (_) emptyset
begin
definition emptyset_fset_def: "\<emptyset> \<equiv> {||}"
instance proof qed
end

instantiation list :: (_) emptyset
begin
definition emptyset_list_def: "\<emptyset> \<equiv> []"
instance proof qed
end

(* unfortunately doesn't work for map because that's an abbreviation for a function type *)

end