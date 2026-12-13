module
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Run 080 intake: ga_L3c

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Transform.Negation`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-L)
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

theorem isWhiteNoise_neg {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ)
    (hW : IsWhiteNoise μ P W) : IsWhiteNoise μ P (fun f ω => -W f ω) := by
  have hG : IsGaussianProcess (fun f ω => -W f ω) P := by
    simpa only [neg_one_smul] using
      (IsGaussianProcess.smul (fun _ => (-1 : ℝ)) hW.2.1)
  refine ⟨fun f => (hW.1 f).neg, hG, ?_, ?_, ?_⟩
  · intro f
    refine ⟨(hW.2.2.1 f).1.neg, ?_⟩
    rw [integral_neg, (hW.2.2.1 f).2, neg_zero]
  · intro a b f g
    filter_upwards [hW.2.2.2.1 a b f g] with ω h
    rw [h]
    ring
  · intro f g
    simpa only [neg_mul_neg] using hW.2.2.2.2 f g

theorem isOffDiagonalMultipleWienerIntegral_neg {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) (P : Measure Ω)
    (W : Lp ℝ 2 μ → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsOffDiagonalMultipleWienerIntegral μ P W k I) :
    IsOffDiagonalMultipleWienerIntegral μ P (fun f ω => -W f ω) k (((-1 : ℝ) ^ k) • I) := by
  intro A hA hAf hAp hd
  rw [smul_apply]
  filter_upwards [Lp.coeFn_smul ((-1 : ℝ) ^ k)
    (I (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ))),
    hI A hA hAf hAp hd] with ω hs hi
  rw [hs, Pi.smul_apply, smul_eq_mul, hi]
  simp only [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

end GaussianAnalysis
end
