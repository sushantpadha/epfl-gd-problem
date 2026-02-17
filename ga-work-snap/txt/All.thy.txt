section "Wrap-up theory that depends on all theory files that should compile cleanly"

theory All
  imports Recursion_Typed Step_Enumerable Step_Combinators
          PRA GA_RecDef GA_LogicOp 
          BGA_LogicOp BGA_Unproof BGA_Primrec (*BGA_Quant*)
          QGA_Semantics
          (* CGA CGA_Syntax *)
begin
end