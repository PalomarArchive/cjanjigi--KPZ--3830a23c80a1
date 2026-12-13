module

public import KPZInvariance.Frozen.BI.K2PathKernels.PolymerLaw
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

noncomputable def polymerPairLaw {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x : Fin 2 → ℝ)
    (ω : {ω : Ω // ∀ i, ω ∈ polymerDomain S b φ ε s T ν (x i)}) :
    Measure (C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  (polymerLaw S b φ ε s T ν (x 0) ⟨ω.1, ω.2 0⟩).prod
    (polymerLaw S b φ ε s T ν (x 1) ⟨ω.1, ω.2 1⟩)

end KPZInvariance

end
