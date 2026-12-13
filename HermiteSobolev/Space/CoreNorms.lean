module

public import HermiteSobolev.Frozen.Space.SchwartzEmbedding
public import HermiteSobolev.Hermite.Parseval
public import HermiteSobolev.Hermite.SchwartzL2
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Coefficient and second-oscillator-iterate norm formulas (`eq:norm1`, `eq:norm2`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- The coefficient formula for the squared Schwartz norm (`eq:norm1`). -/
theorem SchwartzEmbedding.norm_sq (J : SchwartzEmbedding) (f : Schwartz) :
    (∀ i : ℕ × ℕ, Integrable (fun z => f z * planeHermite i z) volume) ∧
    Summable (fun i : ℕ × ℕ => 16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4 *
      (∫ z, f z * planeHermite i z) ^ 2) ∧
    ‖J.val f‖ ^ 2 = ∑' m : ℕ, ∑' n : ℕ,
      16 * (1 + (m : ℝ) + (n : ℝ)) ^ 4 *
        (∫ z, f z * planeHermite (m, n) z) ^ 2 := by
  -- Square the prescribed coordinates and apply the ℓ² norm identity.
  have hcoordinate (i : ℕ × ℕ) :
      ‖J.val f i‖ ^ 2 = 16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4 *
        (∫ z, f z * planeHermite i z) ^ 2 := by
    rw [(J.property f i).2, Real.norm_eq_abs, sq_abs]
    unfold hermiteWeight
    ring
  have hsum : HasSum (fun i : ℕ × ℕ =>
      16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4 *
        (∫ z, f z * planeHermite i z) ^ 2) (‖J.val f‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) (J.val f)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hcoordinate] using h
  -- Summability permits passage from pair indices to the iterated series.
  refine ⟨fun i => (J.property f i).1, hsum.summable, ?_⟩
  exact hsum.tsum_eq.symm.trans hsum.summable.tsum_prod

/-- The squared L² norm of the second oscillator iterate is the coefficient norm (`eq:norm2`). -/
theorem SchwartzEmbedding.norm_sq_eq_integral_sq_oscillator_iterate_two (J : SchwartzEmbedding) (f : Schwartz) :
    Integrable (fun z => |oscillator (oscillator f) z| ^ 2) volume ∧
    ‖J.val f‖ ^ 2 = ∫ z, |oscillator (oscillator f) z| ^ 2 := by
  -- Parseval for H² has exactly the fourth-power weight of eq:norm1.
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_plane_hilbertBasis
  have hp := (oscillator_iterate_parseval b hb f 2).2.2
  have hweight (i : ℕ × ℕ) :
      (2 * (1 + (i.1 : ℝ) + (i.2 : ℝ))) ^ (2 * 2) =
        16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4 := by ring
  simp only [hweight] at hp
  change ‖(oscillator (oscillator f)).toLp 2 volume‖ ^ 2 = _ at hp
  have hnorm : ‖J.val f‖ ^ 2 = ‖(oscillator (oscillator f)).toLp 2 volume‖ ^ 2 := by
    rw [(SchwartzEmbedding.norm_sq J f).2.2, hp, (SchwartzEmbedding.norm_sq J f).2.1.tsum_prod]
  -- The shared Schwartz square-integral identity supplies integrability as well.
  have hs := schwartz_integrable_sq_and_integral_eq_norm_sq
    (μ := (volume : Measure Plane)) (oscillator (oscillator f))
  simpa only [sq_abs] using And.intro hs.1 (hnorm.trans hs.2.symm)

/-- The approved coefficient norm formula (`eq:norm1`). -/
theorem schwartz_norm_sq_provider (J : SchwartzEmbedding) (f : Schwartz) :
    (∀ i : ℕ × ℕ, Integrable (fun z => f z * planeHermite i z) volume) ∧
    Summable (fun i : ℕ × ℕ => 16 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 4 *
      (∫ z, f z * planeHermite i z) ^ 2) ∧
    ‖J.val f‖ ^ 2 = ∑' m : ℕ, ∑' n : ℕ,
      16 * (1 + (m : ℝ) + (n : ℝ)) ^ 4 *
        (∫ z, f z * planeHermite (m, n) z) ^ 2 := by
  exact SchwartzEmbedding.norm_sq J f

end HermiteSobolev
