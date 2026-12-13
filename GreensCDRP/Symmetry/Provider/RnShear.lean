module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Symmetry.RnFieldShear
import GreensCDRP.WalshChaos.HeatKernelTransforms
import Mathlib.Tactic.Ring

/-! Proof of the frozen theorem in `GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenShearCovariance`. -/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_shear_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (r ν : ℝ) (θ : Ω → Ω), MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun r ν (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ ω) (⟨(s, y + ν * (s - r), t, x + ν * (t - r)), h⟩, β) =
            Z ω (⟨(s, y, t, x), h⟩, β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          Real.exp (ν * (x - y) + ν ^ 2 * (t - s) / 2) *
            (heat (t - s) ((x + ν * (t - r)) - (y + ν * (s - r))) *
              Z (θ ω) (⟨(s, y + ν * (s - r), t, x + ν * (t - r)), h.le⟩, β)) =
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
  by
    intro Ω _ P _ W hW Z hZ r ν θ hθ hact
    filter_upwards [rnField_shear_normalized_ae hW hZ r ν hθ hact] with ω hω
    refine ⟨hω, ?_⟩
    intro s y t x β h
    have hk : Real.exp (ν * (x - y) + ν ^ 2 * (t - s) / 2) *
          heat (t - s) ((x + ν * (t - r)) - (y + ν * (s - r))) =
        heat (t - s) (x - y) := by
      rw [show (x + ν * (t - r)) - (y + ν * (s - r)) =
        (x - y) + ν * (t - s) by ring, heat_shear, ← mul_assoc, ← Real.exp_add]
      rw [show ν * (x - y) + ν ^ 2 * (t - s) / 2 +
        (-ν * (x - y) - ν ^ 2 * (t - s) / 2) = 0 by ring, Real.exp_zero, one_mul]
    rw [hω s y t x β h.le, ← mul_assoc, hk]

end GreensCDRP.Provider

end
