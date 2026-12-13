module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftCesaroKernel
public import ExtremeDecomposition.Provider.Shift.Shift.ShiftKernelActsOnFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin (6.1): the Cesàro shift kernel acts by averaging the iterated compositions. -/
theorem shiftCesaroKernel_actsOnFunction_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (hT : Measurable T) (n : ℕ+) (f : Ω → ℝ)
    (hf : IsBoundedMeasurable m f) :
    KernelActsOnFunction (shiftCesaroKernel T hT n) f
      (fun ω => (n.val : ℝ)⁻¹ * ∑ k ∈ Finset.range n.val, f ((T^[k]) ω)) := by
  intro ω
  -- Each iterated shift evaluates the test by composition, with integrability.
  have hshift (k : ℕ) :=
    shiftKernel_actsOnFunction_provider (T^[k]) (hT.iterate k) f hf ω
  have hint : ∀ k ∈ Finset.range n.val,
      Integrable f ((shiftKernel (T^[k]) (hT.iterate k)).val ω) :=
    fun k _ => (hshift k).1
  -- The positive normalization preserves integrability of the finite sum.
  have hfinite : (n.val : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast n.ne_zero)
  change Integrable f ((n.val : ℝ≥0∞)⁻¹ •
      ∑ k ∈ Finset.range n.val, (shiftKernel (T^[k]) (hT.iterate k)).val ω) ∧ _
  refine ⟨(integrable_finsetSum_measure.mpr hint).smul_measure hfinite, ?_⟩
  -- Integrate the finite sum and convert its scalar to the real normalization.
  change _ = ∫ x, f x ∂((n.val : ℝ≥0∞)⁻¹ •
    ∑ k ∈ Finset.range n.val, (shiftKernel (T^[k]) (hT.iterate k)).val ω)
  rw [integral_smul_measure, integral_finsetSum_measure hint]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (hshift k).2

end ExtremeDecomposition

end
