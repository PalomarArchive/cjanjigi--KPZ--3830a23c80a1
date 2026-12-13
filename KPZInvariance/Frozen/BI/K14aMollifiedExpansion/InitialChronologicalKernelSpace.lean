module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def initialChronologicalKernelSpace {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : Ω → C(ℝ, ℝ)) (n : ℕ) :
    Submodule ℝ (Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P) where
  carrier := {K | AEStronglyMeasurable[MeasurableSpace.comap B inferInstance]
      (K : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) P ∧
    ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      ¬ StrictMono (fun i => (z i).1) → K ω z = 0}
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · exact (stronglyMeasurable_const.aestronglyMeasurable).congr
        (Lp.coeFn_zero _ _ _).symm
    · filter_upwards [Lp.coeFn_zero (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P]
        with ω hω
      rw [hω]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))] with z hz
      exact fun _ => hz
  add_mem' {F G} hF hG := by
    refine ⟨(hF.1.add hG.1).congr (Lp.coeFn_add F G).symm, ?_⟩
    filter_upwards [hF.2, hG.2, Lp.coeFn_add F G] with ω hFω hGω hω
    rw [hω]
    filter_upwards [hFω, hGω, Lp.coeFn_add (F ω) (G ω)] with z hFz hGz hz
    intro hnot
    simp only [hz, Pi.add_apply, hFz hnot, hGz hnot, add_zero]
  smul_mem' c F hF := by
    refine ⟨(hF.1.const_smul c).congr (Lp.coeFn_smul c F).symm, ?_⟩
    filter_upwards [hF.2, Lp.coeFn_smul c F] with ω hFω hω
    rw [hω]
    filter_upwards [hFω, Lp.coeFn_smul c (F ω)] with z hFz hz
    intro hnot
    simp only [hz, Pi.smul_apply, smul_eq_mul, hFz hnot, mul_zero]

end KPZInvariance

end
