module

public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.Topology.ICM.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal NNReal

/-- `prop:IC:1`, deterministic core: positivity everywhere and a degree-4 bound at `(s,t,β)`. -/
theorem measurePartition_pos_lt_top_of_bounds (z : C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hpos : ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < z (⟨(s, y, t, x), h⟩, β))
    (s t β : ℝ) (h : s < t)
    (hgr : ∃ C : ℝ, ∀ x y : ℝ,
      z (⟨(s, y, t, x), h.le⟩, β) ≤ C * (1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ)))
    (μ ζ : Measure ℝ) (hμζ : (μ, ζ) ∈ icmm 4) :
    0 < measureToMeasurePartitionFunction z β s t h μ ζ ∧ measureToMeasurePartitionFunction z β s t h μ ζ < ∞ := by
  obtain ⟨hμ, hζ, hmom⟩ := hμζ
  have hτ : 0 < t - s := sub_pos.2 h
  have hcont : Continuous fun q : ℝ × ℝ =>
      heat (t - s) (q.1 - q.2) * z (⟨(s, q.2, t, q.1), h.le⟩, β) := by
    have h1 : Continuous fun q : ℝ × ℝ => heat (t - s) (q.1 - q.2) :=
      (HeatKernel.continuous_heat_space (t - s)).comp (continuous_fst.sub continuous_snd)
    have h2 : Continuous fun q : ℝ × ℝ => z (⟨(s, q.2, t, q.1), h.le⟩, β) := by
      fun_prop
    exact h1.mul h2
  have hmeas : Measurable fun q : ℝ × ℝ =>
      ENNReal.ofReal (heat (t - s) (q.1 - q.2) * z (⟨(s, q.2, t, q.1), h.le⟩, β)) :=
    ENNReal.measurable_ofReal.comp (f := fun q : ℝ × ℝ =>
      heat (t - s) (q.1 - q.2) * z (⟨(s, q.2, t, q.1), h.le⟩, β)) hcont.measurable
  have : SFinite μ := sFinite_of_mem_icm_union_zero (Or.inl hμ)
  have hinner_meas : Measurable fun x => superposition z β s t x h μ :=
    hmeas.lintegral_prod_right'
  have hpt : ∀ x y, 0 < heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β) := fun x y =>
    mul_pos (HeatKernel.heat_pos hτ _) (hpos s y t x β h.le)
  have hinner_pos : ∀ x, 0 < superposition z β s t x h μ := by
    intro x
    have hm : Measurable fun y =>
        ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) := by
      have : Continuous fun y : ℝ => heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β) :=
        hcont.comp (Continuous.prodMk continuous_const continuous_id)
      exact ENNReal.measurable_ofReal.comp (f := fun y : ℝ =>
        heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) this.measurable
    show 0 < ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) ∂μ
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun y =>
        ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β))) = Set.univ :=
      Set.eq_univ_of_forall fun y => Function.mem_support.2 (ENNReal.ofReal_pos.2 (hpt x y)).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.2 hμ.1
  refine ⟨?_, ?_⟩
  · show 0 < ∫⁻ x, superposition z β s t x h μ ∂ζ
    rw [lintegral_pos_iff_support hinner_meas]
    have hsupp : Function.support (fun x => superposition z β s t x h μ) = Set.univ :=
      Set.eq_univ_of_forall fun x => Function.mem_support.2 (hinner_pos x).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.2 hζ.1
  · obtain ⟨C, hC⟩ := hgr
    set a : ℝ := 1 / (2 * (t - s)) with ha
    have ha0 : 0 < a := by positivity
    set c : ℝ := (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * max C 0 with hc
    have hc0 : 0 ≤ c := by positivity
    have hbound : ∀ x y,
        ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) ≤
          ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(a * (y - x) ^ 2)) *
            (1 + |y| ^ ((4 : ℝ≥0) : ℝ) + |x| ^ ((4 : ℝ≥0) : ℝ))) := by
      intro x y
      rw [← ENNReal.ofReal_mul hc0]
      apply ENNReal.ofReal_le_ofReal
      have hexp : -((x - y) ^ 2) / (2 * (t - s)) = -(a * (y - x) ^ 2) := by
        rw [ha]
        field_simp
        ring
      rw [HeatKernel.heat_eq_of_pos hτ, hexp]
      have hw : 0 ≤ 1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ) := by positivity
      have hz' : z (⟨(s, y, t, x), h.le⟩, β) ≤ max C 0 * (1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ)) :=
        (hC x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw)
      have hk : 0 ≤ (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * Real.exp (-(a * (y - x) ^ 2)) := by
        positivity
      simp only [NNReal.coe_ofNat]
      calc (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * Real.exp (-(a * (y - x) ^ 2)) *
            z (⟨(s, y, t, x), h.le⟩, β)
          ≤ (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * Real.exp (-(a * (y - x) ^ 2)) *
            (max C 0 * (1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ))) := mul_le_mul_of_nonneg_left hz' hk
        _ = c * (Real.exp (-(a * (y - x) ^ 2)) * (1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ))) := by
          rw [hc]; ring
    have hm := hmom a ha0
    calc measureToMeasurePartitionFunction z β s t h μ ζ
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) *
            z (⟨(s, y, t, x), h.le⟩, β)) ∂μ ∂ζ := rfl
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(a * (y - x) ^ 2)) *
            (1 + |y| ^ ((4 : ℝ≥0) : ℝ) + |x| ^ ((4 : ℝ≥0) : ℝ))) ∂μ ∂ζ :=
          lintegral_mono fun x => lintegral_mono fun y => hbound x y
      _ = ENNReal.ofReal c * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-(a * (y - x) ^ 2)) *
            (1 + |y| ^ ((4 : ℝ≥0) : ℝ) + |x| ^ ((4 : ℝ≥0) : ℝ))) ∂μ ∂ζ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          funext x
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm


end GreensCDRP
end
