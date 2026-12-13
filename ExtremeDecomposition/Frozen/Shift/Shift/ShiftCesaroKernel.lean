module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

noncomputable def shiftCesaroKernel {Ω : Type*} [MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (n : ℕ+) : MarkovKernel Ω := by
  refine ⟨⟨fun ω => (n.val : ℝ≥0∞)⁻¹ •
    ∑ k ∈ Finset.range n.val, (shiftKernel (T^[k]) (hT.iterate k)).val ω, ?_⟩, ⟨?_⟩⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    exact (Finset.measurable_fun_sum _ fun k _ =>
      (shiftKernel (T^[k]) (hT.iterate k)).val.measurable_coe hA).const_mul _
  · intro ω
    constructor
    change ((n.val : ℝ≥0∞)⁻¹ •
      ∑ k ∈ Finset.range n.val, (shiftKernel (T^[k]) (hT.iterate k)).val ω) Set.univ = 1
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      shiftKernel, Kernel.deterministic_apply, measure_univ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast n.ne_zero) (ENNReal.natCast_ne_top _)

end ExtremeDecomposition

end
