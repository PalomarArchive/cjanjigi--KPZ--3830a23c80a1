module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Dilation
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Chaos.Provider.CovDilation
import GreensCDRP.Symmetry.RnFieldCovariance
import GreensCDRP.WalshChaos.HeatKernelTransforms
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Provider for RnDilation

The frozen statement imports this provider module.
The corresponding theorem is to be proved here.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_scaling_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (l : ℝ) (θ : Ω → Ω), 0 < l → MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] dilationFun (l ^ 2) l (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ ω) (⟨(l ^ 2 * s, l * y, l ^ 2 * t, l * x),
            mul_le_mul_of_nonneg_left h (sq_nonneg l)⟩, β / Real.sqrt l) =
            Z ω (⟨(s, y, t, x), h⟩, β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          l * (heat ((l ^ 2 * t) - (l ^ 2 * s)) ((l * x) - (l * y)) *
              Z (θ ω) (⟨(l ^ 2 * s, l * y, l ^ 2 * t, l * x),
                mul_le_mul_of_nonneg_left h.le (sq_nonneg l)⟩, β / Real.sqrt l)) =
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) := by
  intro Ω _ P _ W hW Z hZ l θ hl hθ hact
  let F (p : ↥timeOrderedQuadruples × ℝ) : ↥timeOrderedQuadruples × ℝ :=
    (⟨(l ^ 2 * p.1.val.1, l * p.1.val.2.1, l ^ 2 * p.1.val.2.2.1, l * p.1.val.2.2.2),
      mul_le_mul_of_nonneg_left p.1.property (sq_nonneg l)⟩, p.2 / Real.sqrt l)
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hnorm : ∀ᵐ ω ∂P, ∀ p, Z (θ ω) (F p) = Z ω p := by
    apply rnField_transform_ae_eq hZ hθ hF (fun _ h => congrArg (l ^ 2 * ·) h)
    rintro ⟨⟨⟨s, y, t, x⟩, _⟩, β⟩ h
    change s < t at h
    refine rnField_eval_ae_eq_of_chaos_covariance hZ hθ h
      (mul_lt_mul_of_pos_left h (sq_pos_of_pos hl)) (fun hz => by rw [hz, zero_div]) ?_
    intro I hI V V' hV hV'
    have hc := (GreensCDRP.Provider.chaos_scaling_covariance Ω P W I 1
      (fun _ => s) (fun _ => y) (fun _ => t) (fun _ => x) (fun _ => β) l
      (fun _ => V) (fun _ => V') hW (fun k _ => hI k) (fun _ => h) hl
      (fun _ => hV) (fun _ => hV')).2 θ hθ hact
    filter_upwards [hc] with ω hω
    exact hω.1 0
  filter_upwards [hnorm] with ω hω
  have hn (s y t x β : ℝ) (h : s ≤ t) :=
    hω (⟨(s, y, t, x), h⟩, β)
  refine ⟨hn, ?_⟩
  intro s y t x β h
  rw [hn s y t x β h.le, ← mul_assoc,
    show l ^ 2 * t - l ^ 2 * s = l ^ 2 * (t - s) by ring,
    show l * x - l * y = l * (x - y) by ring, heat_parabolic_scaling l _ _ hl]

end GreensCDRP.Provider

end
