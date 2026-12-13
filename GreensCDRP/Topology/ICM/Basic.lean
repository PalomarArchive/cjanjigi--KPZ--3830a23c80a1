module

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib
import GreensCDRP.MeasureTheory.GaussianWeight

/-! Run 028 r2 hint probe for Q06 (module D): the reviewer's fprobe8 proofs of D1–D6 and
fprobe3 proofs of D7, D8, against the r2 interface of C1, C2. -/

public section

namespace GreensCDRP

open MeasureTheory Topology
open scoped ENNReal

theorem isFiniteMeasureOnCompacts_of_mem_icm_union_zero {μ : Measure ℝ}
    (h : μ ∈ icm ∪ {0}) : IsFiniteMeasureOnCompacts μ := by
  rcases h with h | h
  · exact isFiniteMeasureOnCompacts_of_lintegral_exp_lt_top (h.2 1 one_pos)
  · rw [Set.mem_singleton_iff.1 h]
    infer_instance

theorem sigmaFinite_of_mem_icm_union_zero {μ : Measure ℝ} (h : μ ∈ icm ∪ {0}) :
    SigmaFinite μ :=
  @SigmaFinite.of_isFiniteMeasureOnCompacts ℝ _ _ _ μ (isFiniteMeasureOnCompacts_of_mem_icm_union_zero h)

theorem sFinite_of_mem_icm_union_zero {μ : Measure ℝ} (h : μ ∈ icm ∪ {0}) : SFinite μ := by
  have := sigmaFinite_of_mem_icm_union_zero h
  infer_instance

theorem integrable_of_mem_icm_union_zero {μ : Measure ℝ} (h : μ ∈ icm ∪ {0}) {ψ : ℝ → ℝ}
    (hc : Continuous ψ) (hs : HasCompactSupport ψ) : Integrable ψ μ := by
  have := isFiniteMeasureOnCompacts_of_mem_icm_union_zero h
  exact hc.integrable_of_hasCompactSupport hs

theorem integrable_exp_of_mem_icm_union_zero {μ : Measure ℝ} (h : μ ∈ icm ∪ {0}) {a : ℝ}
    (ha : 0 < a) : Integrable (fun y => Real.exp (-(a * y ^ 2))) μ := by
  rcases h with h | h
  · exact integrable_of_lintegral_ofReal_lt_top (by fun_prop) (fun _ => (Real.exp_pos _).le)
      (h.2 a ha)
  · rw [Set.mem_singleton_iff.1 h]
    exact integrable_zero_measure

theorem mem_icm_union_zero_of_lintegral {ν : Measure ℝ}
    (h : ∀ m : ℕ, ∫⁻ y, ENNReal.ofReal (Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2))) ∂ν < ∞) :
    ν ∈ icm ∪ {0} := by
  by_cases hν : ν = 0
  · exact Or.inr hν
  · refine Or.inl ⟨hν, fun a ha => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
    refine lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) (h m)
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])

theorem continuous_icm_test (ψ : {ψ : ℝ → ℝ // Continuous ψ ∧ HasCompactSupport ψ}) :
    Continuous[icmTopology, _] fun ζ : ↥(icm ∪ {0}) => ∫ x, ψ.1 x ∂ζ.1 :=
  continuous_inf_dom_left (continuous_iInf_dom continuous_induced_dom)

theorem continuous_icm_gauss (a : {a : ℝ // 0 < a}) :
    Continuous[icmTopology, _] fun ζ : ↥(icm ∪ {0}) => ∫ y, Real.exp (-(a.1 * y ^ 2)) ∂ζ.1 :=
  continuous_inf_dom_right (continuous_iInf_dom continuous_induced_dom)

end GreensCDRP

end
