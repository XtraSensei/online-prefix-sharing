import PrefixSharing
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Reads the declarations produced by the kernel. Check the transitive
axioms of every theorem in each project module, including private lemmas
and generated equation lemmas. Print the dependencies of selected results. -/
open Lean Elab Command

run_cmd
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Quot.sound, `Classical.choice]
  let key : Array Name := #[
    `PrefixSharing.persistent_ratio_comparisons, `PrefixSharing.fixed_hard_multiset,
    `PrefixSharing.OmissionTree.offline_omission_layout, `PrefixSharing.OmissionTree.balanced_omission_group,
    `PrefixSharing.old_prefix_union,
    `PrefixSharing.fresh_epoch_nodes, `PrefixSharing.dyadic_cut_budget,
    `PrefixSharing.checkpoint_swap, `PrefixSharing.calibration_drop, `PrefixSharing.budget_update_count,
    `PrefixSharing.residual_telescoping, `PrefixSharing.average_cut_bill,
    `PrefixSharing.nested_ball_average, `PrefixSharing.warmup_class_bill,
    `PrefixSharing.promoted_cell_budget, `PrefixSharing.surviving_prefixes,
    `PrefixSharing.capacity_peak, `PrefixSharing.strict_window_constants, `PrefixSharing.color_half,
    `PrefixSharing.batch_stationary_root, `PrefixSharing.batch_maximum_at_root,
    `PrefixSharing.first_clock_mass, `PrefixSharing.race_pair, `PrefixSharing.race_support,
    `PrefixSharing.sorted_clock_expected_cost, `PrefixSharing.clock_online_expected, `PrefixSharing.weighted_gap_coarse,
    `PrefixSharing.tape_hoeffding, `PrefixSharing.universal_tape_table,
    `PrefixSharing.suffix_exception_bill, `PrefixSharing.iid_easy_bill, `PrefixSharing.representation_threshold]
  let targets : Array Name := #[
    `PrefixSharing.MainPersistent, `PrefixSharing.MainPolynomial, `PrefixSharing.MainCapacity,
    `PrefixSharing.CapacityQuarter, `PrefixSharing.Separation, `PrefixSharing.SingleSharp,
    `PrefixSharing.MultiOrder, `PrefixSharing.PersistentConstants, `PrefixSharing.CapacityConstants,
    `PrefixSharing.WindowRefinements, `PrefixSharing.MultiLeading, `PrefixSharing.MultiOblivious]
  let mut count : Nat := 0
  for (name, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if (`PrefixSharing).isPrefixOf env.header.moduleNames[idx]! then
        if let .axiomInfo _ := ci then
          throwError m!"Local axiom {name}"
        if ci.isTheorem then
          count := count + 1
          let deps ← collectAxioms name
          for dep in deps do
            unless allowed.contains dep do
              throwError m!"Unapproved axiom {dep} in {name}"
  for name in key do
    unless (env.find? name).any (·.isTheorem) do
      throwError m!"Expected a checked theorem: {name}"
    if name == `PrefixSharing.representation_threshold then
      logInfo m!"IMPLICATION  {name}  (hypothesis: MultiOrder)  {← collectAxioms name}"
    else
      logInfo m!"PROVED  {name}  {← collectAxioms name}"
  for name in targets do
    match env.find? name with
    | some (.defnInfo info) =>
      unless info.type == mkSort .zero do
        throwError m!"Expected a proposition-valued target: {name}"
      logInfo m!"STATEMENT  {name}"
    | _ => throwError m!"Missing proposition definition: {name}"
  logInfo m!"Audited {count} theorem declarations (including generated lemmas); {key.size} selected proofs; {targets.size} proposition definitions. PASS."
