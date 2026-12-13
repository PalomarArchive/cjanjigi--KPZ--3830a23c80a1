module

public import GreensCDRP.MeasureTheory.IsometryFubini

/-! Compatibility interface for closed-subspace integration in `lem:uniq`. -/

@[expose] public section

namespace GreensCDRP.SuperpositionBGFubiniAux

open MeasureTheory

/-- The closed-subspace step in `lem:uniq`, at its former specialized type. -/
theorem exists_integral_mem_of_isClosed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : Submodule ℝ (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))))
    (hD : IsClosed (D : Set (Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ))))))
    (μ : Measure ℝ) [SigmaFinite μ] (F : ℝ → Ω × (ℝ × ℝ) → ℝ)
    (hF : Measurable (Function.uncurry F))
    (hFD : ∀ᵐ y ∂μ, ∃ X : D,
      ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
        =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] F y)
    (hL1 : ∫⁻ y, (∫⁻ q, ‖F y q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ)))) ^ (1 / 2 : ℝ) ∂μ
      < ⊤) :
    ∃ X : D, ((X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) : Ω × (ℝ × ℝ) → ℝ)
      =ᵐ[P.prod (volume : Measure (ℝ × ℝ))] (fun q => ∫ y, F y q ∂μ) := by
  exact (GreensCDRP.exists_integral_mem_of_isClosed
    (P.prod (volume : Measure (ℝ × ℝ))) D hD μ F hF hFD hL1).2

end GreensCDRP.SuperpositionBGFubiniAux

end
