-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import Mathlib.MeasureTheory.Measure.Dirac.Def
import GreensCDRP.Setting.Provider.ICMMDirac

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped NNReal

theorem dirac_endpoints_mem_icmm :
    ∀ x y : ℝ, ∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm → ∀ p : ℝ≥0,
      (ζ, Measure.dirac y) ∈ icmm p ∧ (Measure.dirac x, μ) ∈ icmm p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.dirac_endpoints_mem_icmm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

