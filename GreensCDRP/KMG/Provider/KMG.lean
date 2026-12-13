module

public import GreensCDRP.KarlinMcGregor.ForwardIdentity
public import GreensCDRP.KarlinMcGregor.BackwardIdentity
public import GreensCDRP.KarlinMcGregor.TransitionPositivity
public import GreensCDRP.KarlinMcGregor.StrictGreen
public import GreensCDRP.Frozen.KMG.IsCoordinatewiseOrdered
public import GreensCDRP.Frozen.KMG.KmgIndependentLaw
public import GreensCDRP.Frozen.KMG.KmgForwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgBackwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.KMG.HasStrictlyTotallyPositiveGreenFunction
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField

/-! Assembly of the common event in `prop:KMG(i)-(iii)`. -/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory Set
open scoped ENNReal

universe u

/-- The common event in `prop:KMG` carries both no-collision identities, transition
positivity, and strict total positivity of the Green function. -/
theorem karlin_mcgregor_and_strict_total_positivity_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P,
      -- (i) Forward identity and E4's corrected backward identity.
      (∀ (n : ℕ), 0 < n → ∀ (s t : ℝ), s < t → ∀ (r : ℝ) (hr : r ∈ Ioo s t)
        (β : ℝ) (B : Fin n → Set ℝ), MeasurableSet (Set.pi univ B) → IsCoordinatewiseOrdered B →
        ∀ (μ ζ : ↥icm) (x y : Fin n → ℝ), x ∈ weylChamber n → y ∈ weylChamber n →
          (∃ hdom : HasFinitePositiveForwardBoundaryValues (Z ω) β s r t hr.1 hr.2 ζ,
            IntegrableOn (kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hdom y)
              (Set.pi univ B) ∧
            ∀ Q : Fin n → PathLaw s t,
              (∀ i, ∃ R, IsM2MPolymer (Z ω) β s t (hr.1.trans hr.2)
                (Measure.dirac (y i)) ζ.1 R (Q i)) →
              ((kmgIndependentLaw Q) (kmgForwardNoncollisionEvent ⟨r, hr.1.le, hr.2.le⟩ B)).toReal =
                ∫ w in Set.pi univ B,
                  kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hdom y w) ∧
          (∃ hdom : HasFinitePositiveBackwardBoundaryValues (Z ω) β s r t hr.1 hr.2 μ,
            IntegrableOn (kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hdom x)
              (Set.pi univ B) ∧
            ∀ Q : Fin n → PathLaw s t,
              (∀ i, ∃ R, IsM2MPolymer (Z ω) β s t (hr.1.trans hr.2)
                μ.1 (Measure.dirac (x i)) R (Q i)) →
              ((kmgIndependentLaw Q) (kmgBackwardNoncollisionEvent ⟨r, hr.1.le, hr.2.le⟩ B)).toReal =
                ∫ w in Set.pi univ B,
                  kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hdom x w)) ∧
      -- (ii) Both transition determinants are strictly positive (D1).
      (∀ (n : ℕ), 0 < n → ∀ (s t : ℝ), s < t → ∀ (r : ℝ) (hr : r ∈ Ioo s t)
        (β : ℝ) (x y w : Fin n → ℝ),
        x ∈ weylChamber n → y ∈ weylChamber n → w ∈ weylChamber n → ∀ μ ζ : ↥icm,
          ∃ (hf : HasFinitePositiveForwardBoundaryValues (Z ω) β s r t hr.1 hr.2 ζ)
            (hb : HasFinitePositiveBackwardBoundaryValues (Z ω) β s r t hr.1 hr.2 μ),
            0 < kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hf y w ∧
            0 < kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hb x w) ∧
      -- (iii) Strict total positivity of the Green function (D1).
      HasStrictlyTotallyPositiveGreenFunction (Z ω) := by
  -- Intersect the four parameter-uniform events of prop:KMG.
  filter_upwards [kmg_forward_identity_ae Ω P W hW Z hZ,
    kmg_backward_identity_ae Ω P W hW Z hZ,
    kmg_transition_pos_ae Ω P W hW Z hZ,
    strict_total_positivity_of_kmg_halves_ae Ω P W hW Z hZ]
    with ω hforward hbackward htransition hgreen
  refine ⟨?_, htransition, hgreen⟩
  -- Introduce the common parameters only inside the intersection.
  intro n hn s t hst r hr β B hB hordered μ ζ x y hx hy
  exact ⟨hforward n hn s t hst r hr β B hB hordered ζ y hy,
    hbackward n hn s t hst r hr β B hB hordered μ x hx⟩

end GreensCDRP.Provider
