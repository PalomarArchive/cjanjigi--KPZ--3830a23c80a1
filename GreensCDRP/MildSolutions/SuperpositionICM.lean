module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Mild.Indistinguishable
import GreensCDRP.Mild.SuperpositionCD
import GreensCDRP.MildSolutions.InitialConditionConsequences
import GreensCDRP.Mild.Uniqueness

/-!
# Mild solutions from admissible measures

Superposition gives a continuous mild solution for admissible deterministic initial data, with
uniqueness (`lem:uniq`, `eq:CDcond`).
-/

public section
namespace GreensCDRP
open MeasureTheory
universe u

/-- Superposition gives a continuous mild solution for admissible deterministic initial data, with
uniqueness (`lem:uniq`, `eq:CDcond`). -/
theorem isMildSolution_superposition_of_icm :
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (P : @Measure Ω mΩ) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s β : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω), IsNoiseCompatible P W s G →
    ∀ X : Measure ℝ, X ∈ icm →
      (∀ (t : ℝ), s < t → ∀ x : ℝ, Integrable (fun z => heat (t - s) (x - z)) X) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ), superposition (Z ω) β s t x h X < ⊤) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          V t x ω = (superposition (Z ω) β s t x h X).toReal) →
        IsMildSolution P W s G β (fun t x _ => ∫ z, heat (t - s) (x - z) ∂X) V ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) ∧
        ∀ U : ℝ → ℝ → Ω → ℝ,
          IsMildSolution P W s G β (fun t x _ => ∫ z, heat (t - s) (x - z) ∂X) U →
          (∀ (t : ℝ), s < t → ∀ x : ℝ, U t x =ᵐ[P] V t x) ∧
          ((∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
            ∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ, U t x ω = V t x ω) := by

  intro Ω _ P _ W hW Z hZ s β G hG X hX
  obtain ⟨hint, hmild⟩ := superposition_isMildSolution_of_pos P W hW Z hZ
    (isRnField_ae_positive Ω P W hW Z hZ) s β G hG X hX
  refine ⟨hint, isRnField_superposition_finite_icm Ω P W hW Z hZ s β X hX, fun V hV => ?_⟩
  have hVc := isRnField_superposition_continuous_icm Ω P W hW Z hZ s β X hX V hV
  refine ⟨hmild V hV, hVc, fun U hU => ?_⟩
  have hmod := isMildSolution_ae_eq P W s G β _ U V hU (hmild V hV)
  exact ⟨hmod, fun hUc => ae_forall_eq_of_modification P s U V hmod hUc hVc⟩
end GreensCDRP
end
