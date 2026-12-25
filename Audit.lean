import N12

/-! Audit every declaration of the package modules, private declarations and generated
helpers included. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nDecls := 0
  let mut nTheorems := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`math).isPrefixOf mod.module || mod.module == `N12 do continue
    for n in data.constNames, ci in data.constants do
      nDecls := nDecls + 1
      if ci.isTheorem then nTheorems := nTheorems + 1
      if let .axiomInfo _ := ci then throwError "New axiom {n}"
      for ax in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{n} depends on {ax}"
  if nTheorems == 0 then throwError "No project theorems found"
  IO.println s!"Checked {nDecls} declarations, including {nTheorems} theorems."

/-! The statements cited in the manuscript. -/

#print axioms Theory.BellSigns.manyCopyNonlocality_of_gain
#print axioms Theory.BellSigns.manyCopyNonlocality_of_score
#print axioms Theory.BellSigns.manyCopyNonlocality_ppt_qutrit
#print axioms Theory.BellSigns.small_padded
#print axioms Theory.BellSigns.delayed_nonlocality
#print axioms Theory.BellSigns.ppt_no_uniform_copy_bound
#print axioms Theory.BellSigns.manyCopyNonlocality_iff_full_rank
#print axioms Theory.BellSigns.manyCopyNonlocality_iff_full_rank_gain
#print axioms Theory.BellSigns.gain_of_distillable
#print axioms Theory.BellSigns.manyCopyNonlocality_of_distillable
#print axioms Theory.BellSigns.entangled_of_score
#print axioms Theory.BellSigns.Detected.conclusion
#print axioms Theory.BellSigns.Gain.detected
#print axioms Theory.BellSigns.compressed_test
#print axioms Theory.BellSigns.obstruction
#print axioms Theory.BellSigns.Mixture.estimate
#print axioms Theory.BellSigns.parameters
#print axioms Theory.BellSigns.counterexample_full_rank
#print axioms Theory.BellSigns.Composition.not_gain
#print axioms Theory.BellSigns.Composition.not_gain_comp
#print axioms Theory.BellSigns.Composition.undetected_state
#print axioms Theory.BellSigns.Composition.undetected_full_rank
#print axioms Theory.BellSigns.Entangled.core
#print axioms Theory.BellSigns.Entangled.link_not_separable
#print axioms Theory.BellSigns.Entangled.entangled_composition
#print axioms Theory.BellSigns.Entangled.undetected_entangled
#print axioms Theory.BellSigns.Perfect.Wins.near
#print axioms Theory.BellSigns.Perfect.wins_of_kernel
#print axioms Theory.BellSigns.Perfect.exists_points
#print axioms Theory.BellSigns.Perfect.certain_state
#print axioms Theory.BellSigns.Composition.open_undetected
#print axioms Theory.BellSigns.Perfect.open_set
#print axioms Theory.BellSigns.Perfect.wins_of_general_position
#print axioms Theory.BellSigns.RankBound.separable_of_rank_le
#print axioms Theory.BellSigns.RankBound.separable_of_marg_le_two
#print axioms Theory.BellSigns.RankBound.separable_of_rank_le_three
#print axioms Theory.BellSigns.RankBound.conclusion_of_small
#print axioms Theory.BellSigns.RankBound.two_qubits
#print axioms Theory.BellSigns.TestGap.power_test
#print axioms Theory.BellSigns.TestGap.passes_power
#print axioms Theory.BellSigns.TestGap.manyCopyNonlocality_iff_passes
#print axioms Theory.BellSigns.TestGap.passes_size
#print axioms Theory.BellSigns.TestGap.manyCopyNonlocality_iff_slow
#print axioms Theory.BellSigns.TwoCopy.singlet_bound
#print axioms Theory.BellSigns.TwoCopy.two_copy_gap
#print axioms Theory.BellSigns.TwoCopy.two_copy_sharp
#print axioms Theory.BellSigns.TwoCopy.werner_not_gainAt
#print axioms Theory.BellSigns.TwoCopy.werner_gainAt_one_iff
#print axioms Theory.BellSigns.TwoCopy.werner_not_distillableAt
#print axioms Theory.BellSigns.TwoCopy.entangled_without_gain
#print axioms Theory.Tiles.noisyTiles_threshold
#print axioms Theory.Tiles.noisyTiles_threshold_one
#print axioms Theory.Tiles.noisyTiles_separable_iff
#print axioms Theory.Tiles.noisyTiles_manyCopy
#print axioms Theory.BellSigns.not_separable_of_gain
