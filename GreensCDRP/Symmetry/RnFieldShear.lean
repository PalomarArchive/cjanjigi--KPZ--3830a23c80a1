module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import GreensCDRP.Chaos.Provider.CovShear
import GreensCDRP.Symmetry.RnFieldCovariance
import Mathlib.Tactic.FunProp

/-! The simultaneous identity for the normalized field, used in `prop:cov` (iii)
and both parts of `cor:stat` (arXiv:2208.11255v3, lines 270–278, 299–305, 1043–1045). -/

public section

namespace GreensCDRP

open MeasureTheory

/-- The pointwise shear identities of `lem:cov` hold for the continuous field on a
single event for all space, time and inverse-temperature parameters. -/
theorem rnField_shear_normalized_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z)
    (r ν : ℝ) {θ : Ω → Ω} (hθ : MeasurePreserving θ P P)
    (hact : ∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun r ν (f : ℝ × ℝ → ℝ) →
      (fun ω => W f (θ ω)) =ᵐ[P] W g) :
    ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s ≤ t),
      Z (θ ω) (⟨(s, y + ν * (s - r), t, x + ν * (t - r)), h⟩, β) =
        Z ω (⟨(s, y, t, x), h⟩, β) := by
  let F (p : ↥timeOrderedQuadruples × ℝ) : ↥timeOrderedQuadruples × ℝ :=
    (⟨(p.1.val.1, p.1.val.2.1 + ν * (p.1.val.1 - r), p.1.val.2.2.1,
      p.1.val.2.2.2 + ν * (p.1.val.2.2.1 - r)), p.1.property⟩, p.2)
  have hF : Continuous F := by
    dsimp only [F]
    fun_prop
  have hnorm : ∀ᵐ ω ∂P, ∀ p, Z (θ ω) (F p) = Z ω p := by
    apply rnField_transform_ae_eq hZ hθ hF (fun _ h => h)
    rintro ⟨⟨⟨s, y, t, x⟩, _⟩, β⟩ h
    change s < t at h
    refine rnField_eval_ae_eq_of_chaos_covariance hZ hθ h h (fun hz => hz) ?_
    intro I hI V V' hV hV'
    have hc := (GreensCDRP.Provider.chaos_shear_covariance Ω P W I 1
      (fun _ => s) (fun _ => y) (fun _ => t) (fun _ => x) (fun _ => β) r ν
      (fun _ => V) (fun _ => V') hW (fun k _ => hI k) (fun _ => h)
      (fun _ => hV) (fun _ => hV')).2 θ hθ hact
    filter_upwards [hc] with ω hω
    exact hω.1 0
  filter_upwards [hnorm] with ω hω s y t x β h
  exact hω (⟨(s, y, t, x), h⟩, β)

end GreensCDRP

end
