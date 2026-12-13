module
public import GaussianAnalysis.MultipleIntegral.Defs

import Mathlib.Tactic

/-!
# Run 080 intake: ga_I0

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.MultipleIntegral.Zero`.

Origin: Run 078 (drafting), audited in Run 080 (group GA-I)
-/

public section
namespace GaussianAnalysis
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

theorem exists_isOffDiagonalMultipleWienerIntegral_zero {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T)
    (P : Measure Ω) [IsFiniteMeasure P] (W : Lp ℝ 2 μ → Ω → ℝ) :
    ∃ I : Lp ℝ 2 (Measure.pi (fun _ : Fin 0 => μ)) →L[ℝ] Lp ℝ 2 P,
      IsOffDiagonalMultipleWienerIntegral μ P W 0 I := by
  let Q : Measure (Fin 0 → T) := Measure.pi (fun _ : Fin 0 => μ)
  let : IsProbabilityMeasure Q :=
    ⟨Measure.pi_empty_univ (fun _ : Fin 0 => μ)⟩
  let e : Lp ℝ 2 Q := Lp.const 2 Q (1 : ℝ)
  let a : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  let I : Lp ℝ 2 Q →L[ℝ] Lp ℝ 2 P := (innerSL ℝ e).smulRight a
  refine ⟨I, ?_⟩
  intro A hA hAf hAp hd
  have hset : Set.univ.pi A = Set.univ := by
    ext q
    simp
  have hgen : indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ) = e := by
    simp only [hset, indicatorConstLp_univ, e]
    rfl
  have he : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp only [e, Lp.norm_const' 2 Q (1 : ℝ) (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤), norm_one, probReal_univ,
      Real.one_rpow, mul_one, one_pow]
  rw [hgen]
  have hIe : I e = a := by
    change inner ℝ e e • a = a
    rw [he, one_smul]
  rw [hIe]
  filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h
  simpa only [a, Fin.prod_univ_zero, Function.const_apply] using h

end GaussianAnalysis
end
