-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.IsCompactC1Test
public import PathLaws.Frozen.KH.ScalarLaws.WeightedLaw
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Integral.Pi
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory Set ENNReal NNReal

namespace PathLaws

theorem eq_prod_of_compact_weighted_laws
    {d : ℕ} (U : Set (Fin d → ℝ)) (V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V)
    (μ : Measure ((Fin d → ℝ) × ℝ)) [IsFiniteMeasure μ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ z ∂μ, z.1 ∈ U ∧ z.2 ∈ V) (hν : ∀ᵐ x ∂ν, x ∈ V)
    (hweighted : ∀ (h : (Fin d → ℝ) → ℝ) (hh : is_compact_c1_test U h),
      (∀ x, 0 ≤ h x) →
      Integrable (fun z => h z.1) μ ∧
        weightedLaw μ Prod.snd (fun z => Real.toNNReal (h z.1))
          measurable_snd.aemeasurable
          (hh.1.continuous.comp continuous_fst).measurable.aemeasurable.real_toNNReal =
          ENNReal.ofReal (∫ z, h z.1 ∂μ) • ν) :
    μ = (μ.map Prod.fst).prod ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.eq_prod_of_compact_weighted_laws_provider U V hU hV μ ν hμ hν hweighted
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
