-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.IsAtomlessMeasure
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.SymmetrizeKernel
import GaussianAnalysis.KH.Provider.MultipleIntegralOrderedNorm.IntegralSqEqFactorialMulNormSymmetrizeKernelSq

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

theorem integral_sq_eq_factorial_mul_norm_symmetrizeKernel_sq {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (hμ : IsAtomlessMeasure μ)
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))) :
    Integrable (fun ω => (I f : Ω → ℝ) ω ^ 2) P ∧
      ∫ ω, (I f : Ω → ℝ) ω ^ 2 ∂P =
        (Nat.factorial k : ℝ) * ‖symmetrizeKernel μ k f‖ ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GaussianAnalysis.MultipleIntegral.integral_sq_eq_factorial_mul_norm_symmetrizeKernel_sq_provider μ hμ P W hW k I hI f
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GaussianAnalysis.MultipleIntegral

end
-- FROZEN_ANCHOR_SUFFIX_END
