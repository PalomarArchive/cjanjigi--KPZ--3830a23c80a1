-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.ProductTest
public import Mathlib.MeasureTheory.Integral.Pi
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory Set BigOperators

namespace PathLaws

theorem integral_productTest_of_prod_pi
    {d n : ℕ} (μ : Measure ((Fin d → ℝ) × (Fin n → ℝ))) [IsProbabilityMeasure μ]
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (hLaw : μ = (μ.map Prod.fst).prod (Measure.pi ν))
    (h : (Fin d → ℝ) → ℝ) (f : Fin n → ℝ → ℝ)
    (hh : Measurable h) (hhb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (hf : ∀ i, Measurable (f i)) (hfb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) :
    Integrable h (μ.map Prod.fst) ∧
      (∀ i, Integrable (f i) (ν i)) ∧
      Integrable (fun z => h z.1 * productTest f z.2) μ ∧
      (∫ z, h z.1 * productTest f z.2 ∂μ) =
        (∫ x, h x ∂μ.map Prod.fst) * ∏ i, ∫ x, f i x ∂ν i :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.integral_productTest_of_prod_pi_provider μ ν hLaw h f hh hhb hf hfb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
