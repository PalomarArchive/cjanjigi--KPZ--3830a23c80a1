-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.IsCompactC1Test
public import PathLaws.Frozen.KH.ScalarLaws.WeightedLaw
public import PathLaws.Frozen.KH.ScalarLaws.CoordinateDomain
public import PathLaws.Frozen.KH.ScalarLaws.CoordinateComplement
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Integral.Pi
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory Set ENNReal NNReal

namespace PathLaws

theorem eq_prod_pi_of_compact_weighted_coordinate_laws
    {d n : ℕ} (U : Set (Fin d → ℝ)) (V : Fin n → Set ℝ)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (μ : Measure ((Fin d → ℝ) × (Fin n → ℝ))) [IsFiniteMeasure μ]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : ∀ᵐ z ∂μ, z.1 ∈ U ∧ z.2 ∈ coordinateDomain V)
    (hν : ∀ i, ∀ᵐ x ∂ν i, x ∈ V i)
    (hweighted : ∀ (j : Fin n)
      (h : ((Fin d → ℝ) × ({i : Fin n // i ≠ j} → ℝ)) → ℝ)
      (hh : is_compact_c1_test
        (U ×ˢ coordinateDomain (fun i : {i : Fin n // i ≠ j} => V i.1)) h),
      (∀ z, 0 ≤ h z) →
      Integrable (fun z => h (coordinateComplement j z)) μ ∧
        weightedLaw μ (fun z => z.2 j)
          (fun z => Real.toNNReal (h (coordinateComplement j z)))
          ((measurable_pi_apply j).comp measurable_snd).aemeasurable
          (by
            have hh_cont : Continuous h := hh.1.continuous
            apply Measurable.aemeasurable
            apply Continuous.measurable
            unfold coordinateComplement
            fun_prop) =
          ENNReal.ofReal (∫ z, h (coordinateComplement j z) ∂μ) • ν j) :
    μ = (μ.map Prod.fst).prod (Measure.pi ν) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.eq_prod_pi_of_compact_weighted_coordinate_laws_provider U V hU hV μ ν hμ hν hweighted
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
