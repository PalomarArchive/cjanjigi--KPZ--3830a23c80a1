module

public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.ReferencePathLaw
public import KPZInvariance.Frozen.BI.K4Directional.ShiftedPathDomain

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def residualPositiveStarts {R : Type*} (ν : StandardWienerLaw)
    (T : ℝ≥0) (L₀ : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (a : ℝ) (ρ : R) : Set ℝ :=
  {x | a ∈ shiftedPathDomain (referencePathLaw ν T x) (fun X => L₀ X ρ) c}

end KPZInvariance

end
