module
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Run 080 intake: ga_CA

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Concentration.TailAlgebra`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C2), without two redundant hypotheses (audit fix)
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

theorem positive_mass_nonempty_and_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} {c : ℝ}
    (hc : 0 < c) (hA : c ≤ P.real A) : A.Nonempty ∧ c ≤ 1 := by
  refine ⟨nonempty_of_measureReal_ne_zero (ne_of_gt (hc.trans_le hA)), ?_⟩
  exact hA.trans measureReal_le_one

theorem square_bound_from_exp {a c : ℝ} (hc : 0 < c)
    (h : c ≤ Real.exp (-a ^ 2 / 2)) : a ≤ Real.sqrt (2 * Real.log (1 / c)) := by
  have hlog : Real.log c ≤ -a ^ 2 / 2 := by
    simpa only [Real.log_exp] using Real.log_le_log hc h
  have hsq : a ^ 2 ≤ 2 * Real.log (1 / c) := by
    rw [one_div, Real.log_inv]
    linarith
  exact (le_abs_self a).trans (Real.abs_le_sqrt hsq)

theorem shifted_tail_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → ℝ} {a b u : ℝ}
    (hD : HasSubgaussianMGF (fun x => D x - a) 1 P)
    (hab : a ≤ b) (hu : 0 ≤ u) :
    P.real {x | u + b ≤ D x} ≤ Real.exp (-u ^ 2 / 2) := by
  have : IsFiniteMeasure P := by
    have h0 := hD.integrable_exp_mul 0
    simp only [zero_mul, Real.exp_zero] at h0
    exact (integrable_const_iff.1 h0).resolve_left one_ne_zero
  have hsubset : {x | u + b ≤ D x} ⊆ {x | u ≤ D x - a} := by
    intro x hx
    exact (le_sub_iff_add_le).2 (by linarith [show u + b ≤ D x from hx])
  exact (measureReal_mono hsubset).trans (by simpa using hD.measure_ge_le hu)

end GaussianAnalysis
end
