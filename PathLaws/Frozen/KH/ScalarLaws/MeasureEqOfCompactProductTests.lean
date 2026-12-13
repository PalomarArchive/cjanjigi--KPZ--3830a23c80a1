-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.ScalarLaws.IsCompactC1Test
public import PathLaws.Frozen.KH.ScalarLaws.CoordinateDomain
public import PathLaws.Frozen.KH.ScalarLaws.ProductTest
public import Mathlib.MeasureTheory.Integral.Pi
import PathLaws.Probability.ScalarLaws

@[expose] public section

open MeasureTheory Set

namespace PathLaws

theorem measure_eq_of_compact_product_tests
    {n : ℕ} (U : Fin n → Set ℝ) (hU : ∀ i, IsOpen (U i))
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ coordinateDomain U)
    (hν : ∀ᵐ x ∂ν, x ∈ coordinateDomain U)
    (htest : ∀ f : Fin n → ℝ → ℝ,
      (∀ i, is_compact_c1_test (U i) (f i)) →
      (∀ i x, 0 ≤ f i x) →
      Integrable (productTest f) μ ∧ Integrable (productTest f) ν ∧
        (∫ x, productTest f x ∂μ) = ∫ x, productTest f x ∂ν) :
    μ = ν :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.measure_eq_of_compact_product_tests_provider U hU μ ν hμ hν htest
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
