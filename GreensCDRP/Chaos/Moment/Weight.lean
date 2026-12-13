module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-! # The extended CDRP moment weight

The convention of `lem:mombd` is defined for every real order and value.
-/

@[expose] public section
namespace GreensCDRP
open scoped ENNReal

/-- The complete extended moment weight of `lem:mombd`: zero order is one;
negative orders at nonpositive values are infinite. -/
noncomputable def momentWeight (a z : ℝ) : ℝ≥0∞ :=
  if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a

/-- At negative order, the guarded weight equals the power of the nonnegative part
(`lem:mombd`, extended convention). -/
lemma momentWeight_of_neg {a : ℝ} (ha : a < 0) (z : ℝ) : momentWeight a z = ENNReal.ofReal z ^ a := by
  unfold momentWeight
  split_ifs with h0 h1
  · exact absurd h0 ha.ne
  · rw [ENNReal.ofReal_of_nonpos h1.2, ENNReal.zero_rpow_of_neg ha]
  · rw [abs_of_pos (lt_of_not_ge fun hz => h1 ⟨ha, hz⟩)]

/-- Doubling a negative order squares the weight (`lem:mombd`). -/
lemma momentWeight_two_mul_of_neg {a : ℝ} (ha : a < 0) (z : ℝ) : momentWeight (2 * a) z = momentWeight a z ^ (2 : ℝ) := by
  rw [momentWeight_of_neg (by linarith), momentWeight_of_neg ha, ← ENNReal.rpow_mul, mul_comm]

/-- At positive order, the weight is the absolute moment (`lem:mombd`). -/
lemma momentWeight_of_pos {a : ℝ} (ha : 0 < a) (z : ℝ) : momentWeight a z = ENNReal.ofReal |z| ^ a := by
  unfold momentWeight
  split_ifs with h0 h1
  · exact absurd h0 ha.ne'
  · exact absurd h1.1 (not_lt.mpr ha.le)
  · rfl

/-- Every moment weight equals one at the diagonal field value (`lem:mombd`). -/
lemma momentWeight_one (a : ℝ) : momentWeight a 1 = 1 := by
  unfold momentWeight
  split_ifs with h0 h1
  · rfl
  · exact absurd h1.2 (by norm_num)
  · rw [abs_one, ENNReal.ofReal_one, ENNReal.one_rpow]

/-- Zero order gives the constant unit weight (`lem:mombd`). -/
@[simp] lemma momentWeight_zero (z : ℝ) : momentWeight 0 z = 1 := by
  simp only [momentWeight, ite_true]

/-- The guarded weight is a measurable function of the field value (`lem:mombd`). -/
lemma measurable_momentWeight (p : ℝ) : Measurable (momentWeight p) := by
  unfold momentWeight
  by_cases hz : p = 0
  · simp only [hz, ↓reduceIte]
    exact measurable_const
  · by_cases hn : p < 0
    · simp only [hz, hn, true_and, ↓reduceIte]
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const ((ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const p)
    · simp only [hz, hn, false_and, ↓reduceIte]
      exact (ENNReal.measurable_ofReal.comp continuous_abs.measurable).pow_const p

end GreensCDRP
end
