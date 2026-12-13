module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import GreensCDRP.Chaos.Positivity.LowerTail
import GaussianAnalysis.Concentration.NegativeMoment
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Uniform negative moments

Lower-tail bounds give uniform negative moments for each supplied normalized chaos sum
(`lem:mombd`).
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- Uniform negative moments of each given chaos sum; no common event over points is asserted.
Source: `lem:mombd`. -/
theorem normalized_chaos_uniform_negative_moment :
    ∀ q B T : ℝ, 0 < q → 0 < B → 0 < T → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ I : (k : ℕ) →
        (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ (s y t x β : ℝ) (V : Lp ℝ 2 P),
      s ≤ t → t - s ≤ T → |β| ≤ B →
      HasChaosSeriesSum P I β
        (fun k r => rhoK k s y t x r / heat (t - s) (x - y)) V →
      (∀ᵐ ω ∂P, 0 < 1 + V ω) ∧
        (∫⁻ ω, ENNReal.ofReal (1 + V ω) ^ (-q) ∂P) ≤ ENNReal.ofReal C ∧
        Integrable (fun ω => (1 + V ω) ^ (-q)) P ∧
        (∫ ω, (1 + V ω) ^ (-q) ∂P) ≤ C := by
  intro q B T hq hB hT
  obtain ⟨a, b, ha, hb, htail⟩ := normalized_chaos_lower_tail B T hB hT
  refine ⟨a ^ (-q) *
    (1 + q * b * Real.sqrt (2 * Real.pi) * Real.exp ((q * b) ^ 2 / 2)), ?_, ?_⟩
  · exact mul_pos (Real.rpow_pos_of_pos ha.1 _) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (mul_nonneg hq.le hb.le) (Real.sqrt_nonneg _))
        (Real.exp_nonneg _)))
  · intro Ω mΩ P W hW I hI s y t x β V hst hdur hβ hV
    have : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
    have hX : Measurable (fun ω => 1 + V ω) :=
      measurable_const.add (Lp.stronglyMeasurable V).measurable
    obtain ⟨hpos, hm⟩ := GaussianAnalysis.ae_pos_and_negative_moment_of_lower_tail Ω P
      (fun ω => 1 + V ω) a b hX ha.1 hb
      (htail Ω P W hW I hI s y t x β V hst hdur hβ hV)
    obtain ⟨_, _, hbound, hi, hreal⟩ := hm q hq
    exact ⟨hpos, hbound, hi, hreal⟩

end GreensCDRP

end
