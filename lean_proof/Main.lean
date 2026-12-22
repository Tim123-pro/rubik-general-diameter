import GeneralPuzzle

-- Axiom audit for all 31 headline theorems of GeneralPuzzle
#print axioms GeneralPuzzle.run_invWord_right
#print axioms GeneralPuzzle.run_invWord_left
#print axioms GeneralPuzzle.run_repWord_comm_order
#print axioms GeneralPuzzle.run_perm_of_pairwiseCommute
#print axioms GeneralPuzzle.add_compExp_mod_eq_zero
#print axioms GeneralPuzzle.add_compExp_mod_dvd
#print axioms GeneralPuzzle.ballWords_le_two_mul_pow
#print axioms GeneralPuzzle.finite_counting_lower_bound
#print axioms GeneralPuzzle.tubeStage_length_le
#print axioms GeneralPuzzle.tubeStage_on_target
#print axioms GeneralPuzzle.tubeStage_outside
#print axioms GeneralPuzzle.box_compensation_outside
#print axioms GeneralPuzzle.box_compensation_outside_mod_leakage
#print axioms GeneralPuzzle.box_reverse_independence
#print axioms GeneralPuzzle.spectator_layer_step
#print axioms GeneralPuzzle.abstract_spectator_inclusion_exclusion
#print axioms GeneralPuzzle.comm_2cycle_2cycle_ltr
#print axioms GeneralPuzzle.comm_3cycle_3cycle_ltr
#print axioms GeneralPuzzle.comm_5cycle_5cycle_ltr
#print axioms GeneralPuzzle.goursat_disjoint_support_contradiction
#print axioms GeneralPuzzle.goursat_disjoint_support_kernel_witness
#print axioms GeneralPuzzle.board_parity_law
#print axioms GeneralPuzzle.cuboid180_parity_law
#print axioms GeneralPuzzle.sqCuboid_cap_parity_law
#print axioms GeneralPuzzle.sqCuboid_side_parity_law
#print axioms GeneralPuzzle.rubik_square_template_cert
#print axioms GeneralPuzzle.cuboid180_template_cert
#print axioms GeneralPuzzle.sqCuboid_side_template_cert
#print axioms GeneralPuzzle.sweep_balance_order5
#print axioms GeneralPuzzle.three_cycle_ltr_fix_step
#print axioms GeneralPuzzle.pyraminx_second_sweep_separation

def main : IO Unit := do
  IO.println "GeneralPuzzle: 31 headline theorems kernel-checked (abstract tube-stage, controlled leakage, spectator IE, templates, Pyraminx separation)."
  IO.println "Axiom audit: see the #print axioms output of `lake env lean Main.lean`."
