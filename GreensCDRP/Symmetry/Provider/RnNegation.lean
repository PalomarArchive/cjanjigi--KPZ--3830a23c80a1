module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Negation
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Chaos.Provider.CovNegation
import GreensCDRP.Symmetry.RnFieldCovariance
import Mathlib.Tactic.FunProp

/-!
# Provider for RnNegation

The frozen statement imports this provider module.
The corresponding theorem is to be proved here.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_negation_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ θ : Ω → Ω, MeasurePreserving θ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] negationFun (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ ω) (⟨(s, y, t, x), h⟩, β) = Z ω (⟨(s, y, t, x), h⟩, -β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          heat (t - s) (x - y) * Z (θ ω) (⟨(s, y, t, x), h.le⟩, β) =
            heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, -β)) := by
  intro Ω _ P _ W hW Z hZ θ hθ hact
  let F (p : ↥timeOrderedQuadruples × ℝ) : ↥timeOrderedQuadruples × ℝ := (p.1, -p.2)
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hnorm : ∀ᵐ ω ∂P, ∀ p, Z (θ ω) (F p) = Z ω p := by
    apply rnField_transform_ae_eq hZ hθ hF (fun _ h => h)
    rintro ⟨⟨⟨s, y, t, x⟩, _⟩, β⟩ h
    change s < t at h
    refine rnField_eval_ae_eq_of_chaos_covariance hZ hθ h h
      (fun hz => neg_eq_zero.mpr hz) ?_
    intro I hI V V' hV hV'
    have hc := (GreensCDRP.Provider.chaos_negation_covariance Ω P W I 1
      (fun _ => s) (fun _ => y) (fun _ => t) (fun _ => x) (fun _ => β)
      (fun _ => V) (fun _ => V') hW (fun k _ => hI k) (fun _ => h)
      (fun _ => hV) (fun _ => hV')).2 θ hθ hact
    filter_upwards [hc] with ω hω
    exact hω.1 0
  filter_upwards [hnorm] with ω hω
  have hn (s y t x β : ℝ) (h : s ≤ t) :
      Z (θ ω) (⟨(s, y, t, x), h⟩, β) = Z ω (⟨(s, y, t, x), h⟩, -β) := by
    simpa only [F, neg_neg] using hω (⟨(s, y, t, x), h⟩, -β)
  exact ⟨hn, fun s y t x β h => congrArg (heat (t - s) (x - y) * ·) (hn s y t x β h.le)⟩

end GreensCDRP.Provider

end
