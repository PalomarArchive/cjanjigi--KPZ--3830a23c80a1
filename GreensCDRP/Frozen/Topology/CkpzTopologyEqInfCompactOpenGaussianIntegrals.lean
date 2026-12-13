-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
import GreensCDRP.Topology.Provider.CKPZTopologyEq

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

theorem ckpz_topology_eq_inf_compact_open_gaussian_integrals :
    (∀ f : ↥ckpz, ∀ a : ℝ, 0 < a →
      Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x))) ∧
    ckpzTopology =
    (TopologicalSpace.induced
        (fun f : ↥ckpz => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) inferInstance ⊓
      ⨅ a : {a : ℝ // 0 < a},
        TopologicalSpace.induced
          (fun f : ↥ckpz => ∫ x : ℝ,
            Real.exp (-(a.1 * x ^ 2)) * Real.exp (f.1 x)) inferInstance) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.ckpz_topology_eq_inf_compact_open_gaussian_integrals
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
