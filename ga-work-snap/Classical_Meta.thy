section "Classical logic inference/proof rules expressed as first-class metasyntactic objects"

theory Classical_Meta
  imports Syntax_Meta Classical_Logic
begin

(* Experimental:
   the same inference rules above expressed as explicit metasyntactic terms *)
(* XXX these are obsolete and will be replaced by rules in a more-constrained format *)
locale mcl_struct = trm_meta_entails + trm_meta_gamma + trm_meta_insert + trm_meta_sub1
begin
definition mcl_ir_sub1 :: trm_meta_rule where
  "mcl_ir_sub1 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0], \<^bold>[0\<^bold>\<Zpinj>\<^bold>v0\<^bold>]\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>[0\<^bold>\<Zpinj>\<^bold>v0\<^bold>]\<^bold>v0)"
definition mcl_ir_hyp :: trm_meta_rule where
  "mcl_ir_hyp \<equiv> ([], \<^bold>v0 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0)"
definition mcl_ir_wk1 :: trm_meta_rule where 
  "mcl_ir_wk1 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1], \<^bold>v0 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1)"
end

(* negation *)
locale mcl_neg = trm_meta_entails + trm_meta_gamma + trm_meta_insert + trm_neg
begin
definition mcl_ir_negI :: trm_meta_rule where
  "mcl_ir_negI \<equiv> ([\<^bold>v0 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1, \<^bold>v0 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>\<not>\<^bold>v1], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>\<not>\<^bold>v0)"
definition mcl_ir_dnegE :: trm_meta_rule where
  "mcl_ir_dnegE \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>\<not>\<^bold>\<not>\<^bold>v0], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0)"
end

(* conjunction *)
locale mcl_conj = trm_meta_entails + trm_meta_gamma + trm_meta_insert + trm_and
begin
definition mcl_ir_negI :: trm_meta_rule where
  "mcl_ir_negI \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0, \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<and> \<^bold>v1)"
definition mcl_ir_negE1 :: trm_meta_rule where
  "mcl_ir_negE1 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<and> \<^bold>v1], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0)"
definition mcl_ir_negE2 :: trm_meta_rule where
  "mcl_ir_negE2 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<and> \<^bold>v1], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1)"
end

(* disjunction *)
locale mcl_disj = trm_meta_entails + trm_meta_gamma + trm_meta_insert + trm_or
begin
definition mcl_ir_disjI1 :: trm_meta_rule where
  "mcl_ir_disjI1 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<or> \<^bold>v1)"
definition mcl_ir_disjI2 :: trm_meta_rule where
  "mcl_ir_disjI2 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<or> \<^bold>v1)"
definition mcl_ir_disjE :: trm_meta_rule where
  "mcl_ir_disjE \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<or> \<^bold>v1, \<^bold>v0 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v2, \<^bold>v1 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v2], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v2)"
end

(* material implication *)
locale mcl_imp = trm_meta_entails + trm_meta_gamma + trm_meta_insert + trm_imp
begin
definition mcl_ir_impI :: trm_meta_rule where
  "mcl_ir_impI \<equiv> ([\<^bold>v0 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1)"
definition mcl_ir_impE :: trm_meta_rule where
  "mcl_ir_impE \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<longrightarrow> \<^bold>v1, \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1)"
end

(* material biconditional *)
locale mcl_iff = trm_meta_entails + trm_meta_gamma + trm_meta_insert + trm_iff
begin
definition mcl_ir_iffI :: trm_meta_rule where
  "mcl_ir_iffI \<equiv> ([\<^bold>v0 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1, \<^bold>v1 \<^bold>\<triangleright> \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<longleftrightarrow> \<^bold>v1)"
definition mcl_ir_iffE1 :: trm_meta_rule where
  "mcl_ir_iffE1 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<longleftrightarrow> \<^bold>v1, \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1)"
definition mcl_ir_iffE2 :: trm_meta_rule where
  "mcl_ir_iffE2 \<equiv> ([\<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0 \<^bold>\<longleftrightarrow> \<^bold>v1, \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v1], \<^bold>\<Gamma> \<^bold>\<turnstile> \<^bold>v0)"
end


end