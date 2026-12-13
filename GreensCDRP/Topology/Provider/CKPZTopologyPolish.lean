module

public import GreensCDRP.Frozen.Assumptions.CKPZTopology
public import Mathlib.Topology.MetricSpace.Polish
import GreensCDRP.Topology.CKPZ.ExpLog
import GreensCDRP.Topology.Provider.CICMTopologyPolish

/-!
# CKPZTopologyPolish

The exponential/logarithm bijection preceding `cor:KPZ` transports the Polish CICM topology
to CKPZ. Gaussian-weighted integrability is inherited from the exponential density.
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- The bijection preceding `cor:KPZ` makes CKPZ Polish and gives Gaussian-weighted
integrability of each exponential height. -/
theorem ckpz_topology_polish :
    (∀ f : ↥ckpz, ∀ a : ℝ, 0 < a →
      Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * Real.exp (f.1 x))) ∧
    @PolishSpace ↥ckpz ckpzTopology := by
  constructor
  · intro f a ha
    -- Read the Gaussian-weighted integrability of the exponential density.
    exact cicm_topology_polish.1 (expCKPZ f) a ha
  · -- Pull back the Polish topology along the shared exponential/logarithm bijection.
    exact @Equiv.polishSpace_induced ↥ckpz ↥cicm cicmTopology
      cicm_topology_polish.2 expLogEquiv

end GreensCDRP.Provider

end
