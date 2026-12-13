module

public import HermiteSobolev.Hermite.CoordinateLadder
public import HermiteSobolev.Hermite.Parseval
public import HermiteSobolev.Frozen.Hermite.PartialDeriv
public import HermiteSobolev.Frozen.Space.SobolevMultiIndices

/-!
# The lower weighted Sobolev estimate

Iteration of the adjacent-index ladder estimates controls derivatives through
order four and fourth coordinate powers by the fourth weighted Hermite square
sum. Oscillator Parseval identifies that sum with the squared norm of the
second oscillator iterate, giving the lower bound in `eq:SobWe`.
-/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory SobolevLower
open scoped SchwartzMap

local notation "energy" => (fun (b : HilbertBasis (ℕ × ℕ) ℝ L2)
  (k : ℕ) (f : Schwartz) => ∑' i, oscillatorEigenvalue i ^ k * (HilbertBasis.repr b (SchwartzMap.toLp f 2 volume)) i ^ 2)

/-- The lower weighted Sobolev bound in `eq:SobWe`. -/
theorem sobolev_energy_le_oscillator :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Schwartz,
      Integrable (fun z : Plane => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
      (∑ α ∈ sobolevMultiIndices, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2) +
          ∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2 ≤
        C * ‖(oscillator (oscillator f)).toLp 2 volume‖ ^ 2 := by
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  -- One uniform constant covers the finite derivative sum and two coordinate powers.
  refine ⟨((sobolevMultiIndices.card : ℝ) + 2) * 16 ^ 4, by positivity, fun f => ?_⟩
  obtain ⟨_, hs, hnorm⟩ := oscillator_iterate_parseval b hb f 2
  have hcoeff (i) := (coefficient_eq_integral b hb f i).2
  have hs4 : Summable (fun i => oscillatorEigenvalue i ^ 4 * b.repr (f.toLp 2 volume) i ^ 2) := by
    simpa only [oscillatorEigenvalue, hcoeff] using hs
  have hE : energy b 4 f = ‖(oscillator (oscillator f)).toLp 2 volume‖ ^ 2 := by
    simpa only [oscillatorEigenvalue, hcoeff, Function.iterate_succ_apply',
      Function.iterate_zero_apply] using hnorm.symm
  -- Sum the derivative estimates, then add the integrable polynomial weight.
  obtain ⟨hint, hweight⟩ := weighted_integral_bound b hb f hs4
  refine ⟨hint, ?_⟩
  have hsum : (∑ α ∈ sobolevMultiIndices, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2) ≤
      (sobolevMultiIndices.card : ℝ) * (16 ^ 4 * energy b 4 f) := by
    calc
      _ ≤ ∑ _α ∈ sobolevMultiIndices, 16 ^ 4 * energy b 4 f :=
        Finset.sum_le_sum fun α hα => partialDeriv_norm_bound b hb f α hα hs4
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hE]
  linarith only [hsum, hweight]

end HermiteSobolev
