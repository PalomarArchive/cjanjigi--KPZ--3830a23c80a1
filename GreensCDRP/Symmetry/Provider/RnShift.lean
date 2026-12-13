module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shift
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Chaos.Provider.CovShift
import GreensCDRP.Symmetry.RnFieldCovariance
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Proof of the frozen theorem in `GreensCDRP.Frozen.Symmetry.GreenFunctionAndNormalizedGreenShiftCovariance`. -/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_shift_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (u z : ℝ) (θ : Ω → Ω), MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] shiftFun u z (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ ω) (⟨(s + u, y + z, t + u, x + z), (add_le_add_iff_right u).mpr h⟩, β) =
            Z ω (⟨(s, y, t, x), h⟩, β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          heat ((t + u) - (s + u)) ((x + z) - (y + z)) *
              Z (θ ω) (⟨(s + u, y + z, t + u, x + z), (add_le_add_iff_right u).mpr h.le⟩, β) =
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
  by
    intro Ω _ P _ W hW Z hZ u z θ hθ hact
    let F (p : ↥timeOrderedQuadruples × ℝ) : ↥timeOrderedQuadruples × ℝ :=
      (⟨(p.1.val.1 + u, p.1.val.2.1 + z, p.1.val.2.2.1 + u, p.1.val.2.2.2 + z),
        (add_le_add_iff_right u).mpr p.1.property⟩, p.2)
    have hF : Continuous F := by
      dsimp only [F]
      fun_prop
    have hnorm : ∀ᵐ ω ∂P, ∀ p, Z (θ ω) (F p) = Z ω p := by
      apply rnField_transform_ae_eq hZ hθ hF (fun _ h => congrArg (· + u) h)
      rintro ⟨⟨⟨s, y, t, x⟩, _⟩, β⟩ h
      change s < t at h
      refine rnField_eval_ae_eq_of_chaos_covariance hZ hθ h
        ((add_lt_add_iff_right u).mpr h) (fun hz => hz) ?_
      intro I hI V V' hV hV'
      have hc := (GreensCDRP.Provider.chaos_shift_covariance Ω P W I 1
        (fun _ => s) (fun _ => y) (fun _ => t) (fun _ => x) (fun _ => β) u z
        (fun _ => V) (fun _ => V') hW (fun k _ => hI k) (fun _ => h)
        (fun _ => hV) (fun _ => hV')).2 θ hθ hact
      filter_upwards [hc] with ω hω
      exact hω.1 0
    filter_upwards [hnorm] with ω hω
    have hn (s y t x β : ℝ) (h : s ≤ t) :=
      hω (⟨(s, y, t, x), h⟩, β)
    refine ⟨hn, ?_⟩
    intro s y t x β h
    rw [hn s y t x β h.le, show (t + u) - (s + u) = t - s by ring,
      show (x + z) - (y + z) = x - y by ring]

end GreensCDRP.Provider

end
