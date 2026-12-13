-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsAtomlessMeasure
import GaussianAnalysis.KH.Provider.MultipleIntegralOrderedNorm.IntegralMulEqZeroOfNe

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

theorem integral_mul_eq_zero_of_ne {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k j : ℕ) (hkj : k ≠ j)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (J : Lp ℝ 2 (Measure.pi (fun _ : Fin j => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (hJ : IsOffDiagonalMultipleWienerIntegral μ P W j J)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)))
    (g : Lp ℝ 2 (Measure.pi (fun _ : Fin j => μ))) :
    Integrable (fun ω => (I f : Ω → ℝ) ω * (J g : Ω → ℝ) ω) P ∧
      ∫ ω, (I f : Ω → ℝ) ω * (J g : Ω → ℝ) ω ∂P = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.MultipleIntegral.integral_mul_eq_zero_of_ne_provider μ hμ P W hW k j hkj I J hI hJ f g
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.MultipleIntegral

end
-- FROZEN_ANCHOR_SUFFIX_END
