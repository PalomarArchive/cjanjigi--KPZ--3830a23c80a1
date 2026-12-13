module

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Analysis.WeightedSeries
import Mathlib.Tactic

/-!
# Uniform Gaussian-integral bounds for converging ICM data

This is the conversion of convergence of the Gaussian coordinates to the uniform lower
integral bounds used for testing measure and pointwise superpositions in `thm:jcont`(i),(ii).
-/

public section

namespace GreensCDRP

open Filter MeasureTheory Topology
open scoped ENNReal

theorem iSup_lintegral_gauss_lt_top_of_tendsto_icm {μn : ℕ → ↥icm} {μ : ↥icm}
    (hμ : Tendsto μn atTop (@nhds ↥icm (TopologicalSpace.induced
      (fun m : ↥icm => (⟨m.1, Or.inl m.2⟩ : ↥(icm ∪ {0}))) icmTopology) μ))
    (a : ℝ) (ha : 0 < a) :
    (⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂(μn n).1) < ∞ := by
  let i : ↥icm → ↥(icm ∪ {0}) := fun m => ⟨m.1, Or.inl m.2⟩
  let _ : TopologicalSpace ↥(icm ∪ {0}) := icmTopology
  have hi : Tendsto (fun n => i (μn n)) atTop (@nhds _ icmTopology (i μ)) := by
    change Tendsto μn atTop (@nhds _ (TopologicalSpace.induced i icmTopology) μ) at hμ
    rw [nhds_induced, tendsto_comap_iff] at hμ
    exact hμ
  have ht : Tendsto (fun n => ∫ x, Real.exp (-(a * x ^ 2)) ∂(μn n).1)
      atTop (𝓝 (∫ x, Real.exp (-(a * x ^ 2)) ∂μ.1)) :=
    (continuous_icm_gauss ⟨a, ha⟩).continuousAt.tendsto.comp hi
  obtain ⟨C, hC⟩ := exists_forall_le_of_cauchySeq ht.cauchySeq
  refine (iSup_le fun n => ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_of_mem_icm_union_zero (Or.inl (μn n).2) ha)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (hC n)

end GreensCDRP
end
