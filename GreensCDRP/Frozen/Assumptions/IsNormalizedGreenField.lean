module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

namespace GreensCDRP

open MeasureTheory

def IsNormalizedGreenField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) :
    Prop :=
  Measurable Z ∧
  ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
    ∀ (s y t x β : ℝ) (h : s ≤ t),
      (s < t → ∃ V : Lp ℝ 2 P,
        HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V ∧
        (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V ω) ∧
      (s = t → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1) ∧
      (β = 0 → ∀ᵐ ω ∂P, Z ω (⟨(s, y, t, x), h⟩, β) = 1)

end GreensCDRP

end
