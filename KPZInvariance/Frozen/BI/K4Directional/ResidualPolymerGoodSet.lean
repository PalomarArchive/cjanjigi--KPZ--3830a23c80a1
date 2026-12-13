module

public import KPZInvariance.Frozen.BI.K2PathKernels.StandardWienerLaw
public import KPZInvariance.Frozen.BI.K2PathKernels.ReferencePathLaw
public import KPZInvariance.Frozen.BI.K3Regularity.SpatialTestFunction
public import KPZInvariance.Frozen.BI.K4Directional.ShiftedPathPartition
public import KPZInvariance.Frozen.BI.K4Directional.ResidualPositiveStarts
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

noncomputable def residualPolymerGoodSet {R : Type*} (ν : StandardWienerLaw)
    (T : ℝ≥0) (L₀ : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (f : SpatialTestFunction)
    (x₁ : ℝ) : Set R :=
  {ρ | x₁ ∈ residualPositiveStarts ν T L₀ c 0 ρ ∧
    (∀ᵐ x ∂volume.restrict (Function.support (deriv f.1)),
      x ∈ residualPositiveStarts ν T L₀ c 0 ρ) ∧
    IntegrableOn (fun x => deriv f.1 x * Real.log
      (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X ρ) c 0).toReal)
      (residualPositiveStarts ν T L₀ c 0 ρ)}

end KPZInvariance

end
