module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

/-! # Summable moment bounds for `cor:growth` -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory Filter
open scoped ENNReal Topology

/-- Markov's inequality and Borel–Cantelli give strict eventual bounds (`cor:growth`). -/
theorem ae_eventually_lt_of_summable_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ N, AEMeasurable (Y N) P) {p : ℝ} (hp : 0 < p)
    {c b : ℕ → ℝ} (hc : ∀ N, 0 < c N) (hb0 : ∀ N, 0 ≤ b N) (hsum : Summable b)
    (hmom : ∀ N, ∫⁻ ω, Y N ω ^ p ∂P ≤ ENNReal.ofReal (b N * c N ^ p)) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, Y N ω < ENNReal.ofReal (c N) := by
  -- Markov bounds each threshold event by the summable majorant.
  have hmeas : ∀ N, P {ω | ENNReal.ofReal (c N) ≤ Y N ω} ≤ ENNReal.ofReal (b N) := by
    intro N
    have hcp : 0 < c N ^ p := Real.rpow_pos_of_pos (hc N) p
    calc P {ω | ENNReal.ofReal (c N) ≤ Y N ω}
        ≤ P {ω | ENNReal.ofReal (c N ^ p) ≤ Y N ω ^ p} := by
          apply measure_mono
          intro ω hω
          change ENNReal.ofReal (c N) ≤ Y N ω at hω
          change ENNReal.ofReal (c N ^ p) ≤ Y N ω ^ p
          rw [← ENNReal.ofReal_rpow_of_pos (hc N)]
          exact ENNReal.rpow_le_rpow hω hp.le
      _ ≤ (∫⁻ ω, Y N ω ^ p ∂P) / ENNReal.ofReal (c N ^ p) :=
          meas_ge_le_lintegral_div
            (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hY N))
            (ENNReal.ofReal_pos.2 hcp).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (b N * c N ^ p) / ENNReal.ofReal (c N ^ p) := by
          gcongr
          exact hmom N
      _ = ENNReal.ofReal (b N) := by
          rw [← ENNReal.ofReal_div_of_pos hcp, mul_div_assoc, div_self hcp.ne', mul_one]
  -- Borel–Cantelli excludes all but finitely many threshold events.
  have hfin : (∑' N, P {ω | ENNReal.ofReal (c N) ≤ Y N ω}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmeas)
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with N hN
  simpa [not_le] using hN

/-- The shifted power series in `cor:growth` converges for `r > 1`. -/
theorem summable_mul_shift_rpow {r : ℝ} (hr : 1 < r) (A : ℝ) :
    Summable (fun N : ℕ => A * ((N : ℝ) + 2) ^ (-r)) := by
  have h : Summable (fun N : ℕ => ((N : ℝ)) ^ (-r)) := Real.summable_nat_rpow.2 (by linarith)
  have h2 := (summable_nat_add_iff 2).2 h
  refine (h2.mul_left A).congr fun N => ?_
  push_cast
  ring_nf

end GreensCDRP
end
