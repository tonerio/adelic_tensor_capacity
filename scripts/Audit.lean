module

import all Capacity.Bridge
import all Capacity.Calibration
import all Capacity.Cells
import all Capacity.Cuts
import all Capacity.Definitions
import all Capacity.Examples
import all Capacity.Fee
import all Capacity.Gauge
import all Capacity.Newton
import all Capacity.Orders
import all Capacity.Primes
import all Capacity.Rank
import all Capacity.Spectral
import all Capacity.Triangle
import all Capacity
import all Solution
meta import Lean

#print axioms Capacity.sharpArch
#print axioms Capacity.root_product
#print axioms Capacity.fee_iff
#print axioms Capacity.shared_optimizer
#print axioms Capacity.orderThreeBound
#print axioms Capacity.refinedOrderBound
#print axioms Capacity.refinedPairBound
#print axioms Capacity.rank_core
#print axioms Capacity.rank_sharp
#print axioms Capacity.smith_loss
#print axioms Capacity.dyadicCapacity
#print axioms Capacity.width_min
#print axioms Capacity.layer_count
#print axioms Capacity.deletion_bound
#print axioms Capacity.triangle_cost
#print axioms Capacity.triangle_route
#print axioms Capacity.staircase_rank_one
#print axioms Capacity.stair_split
#print axioms Capacity.staircase_frobenius
#print axioms Capacity.newton_variation
#print axioms Capacity.newton_holonomy
#print axioms Capacity.quotientHolonomy
#print axioms Capacity.interior_cap
#print axioms Capacity.floorClamp
#print axioms Capacity.helly_exact
#print axioms Capacity.calibration_grid
#print axioms Capacity.calibration_gap

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless m == `Solution || (`Capacity).isPrefixOf m do continue
    unless env.header.imports.any (fun i => i.module == m && i.importAll) do
      throwError "scripts/Audit.lean must `import all {m}`"
    for c in data.constNames do
      for ax in ← collectAxioms c do
        unless allowed.contains ax do throwError "{c} assumes {ax}"
      audited := audited + 1
    modules := modules + 1
  unless modules == 16 do throwError "expected 16 proof modules, found {modules}"
  logInfo m!"Checked {audited} declarations in {modules} modules against {allowed}"
