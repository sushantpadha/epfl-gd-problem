section "Extensions to HOL's built-in Map.thy"

theory Map_Ext
  imports Main
begin

(* More concise symbolic notation for the empty map *)
abbreviation (input)
  empty :: "'a \<rightharpoonup> 'b" ("\<emptyset>\<^sub>m") where
  "empty \<equiv> \<lambda>x. None"

(*
notation
  empty ("\<emptyset>\<^sub>m")
*)

end