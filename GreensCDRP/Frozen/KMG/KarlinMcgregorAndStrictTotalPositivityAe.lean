-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.KMG.IsCoordinatewiseOrdered
public import GreensCDRP.Frozen.KMG.KmgIndependentLaw
public import GreensCDRP.Frozen.KMG.KmgForwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgBackwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.KMG.HasStrictlyTotallyPositiveGreenFunction
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
import GreensCDRP.KMG.Provider.KMG

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

theorem karlin_mcgregor_and_strict_total_positivity_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P,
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
      (∀ (n : ℕ), 0 < n → ∀ (s t : ℝ), s < t → ∀ (r : ℝ) (hr : r ∈ Ioo s t)
        (β : ℝ) (x y w : Fin n → ℝ),
        x ∈ weylChamber n → y ∈ weylChamber n → w ∈ weylChamber n → ∀ μ ζ : ↥icm,
          ∃ (hf : HasFinitePositiveForwardBoundaryValues (Z ω) β s r t hr.1 hr.2 ζ)
            (hb : HasFinitePositiveBackwardBoundaryValues (Z ω) β s r t hr.1 hr.2 μ),
            0 < kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hf y w ∧
            0 < kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hb x w) ∧
      HasStrictlyTotallyPositiveGreenFunction (Z ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.karlin_mcgregor_and_strict_total_positivity_ae Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
