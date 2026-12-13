module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7SpaceReflection
public import GreensCDRP.Frozen.Assumptions.S7TimeReflection
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Chaos.Provider.CovTimeReflection
import GreensCDRP.Chaos.Provider.CovSpaceReflection
import GreensCDRP.Symmetry.RnFieldCovariance
import GreensCDRP.WalshChaos.ChaosSumScaling
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Provider for RnReflection

The frozen statement imports this provider module.
The corresponding theorem is to be proved here.
-/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem greenFunction_and_normalizedGreen_reflection_covariance :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ θ₁ θ₂ : Ω → Ω, MeasurePreserving θ₁ P P →
      MeasurePreserving θ₂ P P →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] timeReflectionFun (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ₁ ω)) =ᵐ[P] W g) →
      (∀ f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] spaceReflectionFun (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (θ₂ ω)) =ᵐ[P] W g) →
      ∀ᵐ ω ∂P,
        (∀ (s y t x β : ℝ) (h : s ≤ t),
          Z (θ₁ ω) (⟨(-t, x, -s, y), neg_le_neg h⟩, β) =
            Z ω (⟨(s, y, t, x), h⟩, β) ∧
          Z (θ₂ ω) (⟨(s, -y, t, -x), h⟩, β) =
            Z ω (⟨(s, y, t, x), h⟩, β)) ∧
        (∀ (s y t x β : ℝ) (h : s < t),
          heat ((-s) - (-t)) (y - x) *
            Z (θ₁ ω) (⟨(-t, x, -s, y), neg_le_neg h.le⟩, β) =
              heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) ∧
          heat (t - s) ((-x) - (-y)) *
            Z (θ₂ ω) (⟨(s, -y, t, -x), h.le⟩, β) =
              heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) := by
  intro Ω _ P _ W hW Z hZ θ₁ θ₂ hθ₁ hθ₂ hact₁ hact₂
  let time (p : ↥timeOrderedQuadruples × ℝ) : ↥timeOrderedQuadruples × ℝ :=
    (⟨(-p.1.val.2.2.1, p.1.val.2.2.2, -p.1.val.1, p.1.val.2.1),
      neg_le_neg (show p.1.val.1 ≤ p.1.val.2.2.1 from p.1.property)⟩, p.2)
  let space (p : ↥timeOrderedQuadruples × ℝ) : ↥timeOrderedQuadruples × ℝ :=
    (⟨(p.1.val.1, -p.1.val.2.1, p.1.val.2.2.1, -p.1.val.2.2.2), p.1.property⟩, p.2)
  have ht : Continuous time := by
    dsimp only [time]
    fun_prop
  have hspace : Continuous space := by
    dsimp only [space]
    fun_prop
  have htimeEq : ∀ᵐ ω ∂P, ∀ p, Z (θ₁ ω) (time p) = Z ω p := by
    apply rnField_transform_ae_eq hZ hθ₁ ht (fun _ h => congrArg Neg.neg h.symm)
    rintro ⟨⟨⟨s, y, t, x⟩, _⟩, β⟩ h
    change s < t at h
    refine rnField_eval_ae_eq_of_chaos_covariance hZ hθ₁ h (neg_lt_neg h) (fun hz => hz) ?_
    intro I hI V V' hV hV'
    have hc := (GreensCDRP.Provider.chaos_time_reflection_covariance Ω P W I 1
      (fun _ => s) (fun _ => y) (fun _ => t) (fun _ => x) (fun _ => β)
      (fun _ => V) (fun _ => V') hW (fun k _ => hI k) (fun _ => h)
      (fun _ => hV) (fun _ => hV')).2 θ₁ hθ₁ hact₁
    filter_upwards [hc] with ω hω
    exact hω.1 0
  have hspaceEq : ∀ᵐ ω ∂P, ∀ p, Z (θ₂ ω) (space p) = Z ω p := by
    apply rnField_transform_ae_eq hZ hθ₂ hspace (fun _ h => h)
    rintro ⟨⟨⟨s, y, t, x⟩, _⟩, β⟩ h
    change s < t at h
    refine rnField_eval_ae_eq_of_chaos_covariance hZ hθ₂ h h (fun hz => hz) ?_
    intro I hI V V' hV hV'
    have hc := (GreensCDRP.Provider.chaos_space_reflection_covariance Ω P W I 1
      (fun _ => s) (fun _ => y) (fun _ => t) (fun _ => x) (fun _ => β)
      (fun _ => V) (fun _ => V') hW (fun k _ => hI k) (fun _ => h)
      (fun _ => hV) (fun _ => hV')).2 θ₂ hθ₂ hact₂
    filter_upwards [hc] with ω hω
    exact hω.1 0
  filter_upwards [htimeEq, hspaceEq] with ω h₁ h₂
  have hn (s y t x β : ℝ) (h : s ≤ t) :=
    And.intro (h₁ (⟨(s, y, t, x), h⟩, β)) (h₂ (⟨(s, y, t, x), h⟩, β))
  refine ⟨hn, ?_⟩
  intro s y t x β h
  refine ⟨?_, ?_⟩
  · rw [(hn s y t x β h.le).1, show -s - -t = t - s by ring, heat_sub_comm (t - s) x y]
  · rw [(hn s y t x β h.le).2, show -x - -y = y - x by ring, heat_sub_comm (t - s) x y]

end GreensCDRP.Provider

end
