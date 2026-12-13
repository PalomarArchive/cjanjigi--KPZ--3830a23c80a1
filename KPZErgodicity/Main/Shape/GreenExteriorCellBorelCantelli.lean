module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic
public import KPZErgodicity.Main.Shape.GreenExteriorUpperGeometry

/-! Finite cell unions and Borel--Cantelli for exponentially decaying Green
exterior cell masses (the finite-union, Markov, and Borel--Cantelli steps of
`aux0001`, using KE38). -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal

/-- Common symmetric integer range for the four cell coordinates. -/
def greenExteriorCellRange (D : ℕ) (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(D * (n + 1) : ℤ)) (D * (n + 1) : ℤ)

/-- The four exact integer coordinates of the cell union in `aux0001` (KE38). -/
theorem mem_greenExteriorCellProduct_iff (D : ℕ) (n : ℕ)
    (c : ℤ × (ℤ × (ℤ × ℤ))) :
    c ∈ (greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product
          ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))) ↔
      c.1 ∈ greenExteriorCellRange D n ∧ c.2.1 ∈ greenExteriorCellRange D n ∧
        c.2.2.1 ∈ greenExteriorCellRange D n ∧ c.2.2.2 ∈ greenExteriorCellRange D n := by
  simp [Finset.mem_product]

/-- The manuscript's quarter-time and unit-space indices lie in the common
cell product under the endpoint window bounds (`aux0001`, `aux638`, KE38). -/
theorem greenExteriorRoundedIndices_mem (C : ℝ) (hC : 0 < C) (D : ℕ)
    (hD : 4 * C + 3 < (D : ℝ)) (n : ℕ) (s x t y : ℝ)
    (hs : |s| ≤ C * ((n + 1 : ℕ) : ℝ))
    (hx : |x| ≤ C * ((n + 1 : ℕ) : ℝ))
    (ht : |t| ≤ C * ((n + 1 : ℕ) : ℝ))
    (hy : |y| ≤ C * ((n + 1 : ℕ) : ℝ)) (hst : 1 < t - s) :
    ((⌈4 * s⌉ + 1 : ℤ), (⌊4 * t⌋ - 1 : ℤ), (⌊x⌋ : ℤ), (⌊y⌋ : ℤ)) ∈
      (greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product
          ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))) := by
  -- Apply the accepted rounded-index bound at the natural scale n + 1.
  have hgeom := green_exterior_upper_indices C hC D hD ⟨n + 1, Nat.succ_pos n⟩
    s x t y hs hx ht hy hst
  -- Translate the four individual interval memberships to the finite product.
  apply (mem_greenExteriorCellProduct_iff D n _).2
  rcases hgeom with ⟨hk, hl, hm, hm', _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [greenExteriorCellRange, Nat.cast_add, Nat.cast_one] using hk
  · simpa [greenExteriorCellRange, Nat.cast_add, Nat.cast_one] using hl
  · simpa [greenExteriorCellRange, Nat.cast_add, Nat.cast_one] using hm
  · simpa [greenExteriorCellRange, Nat.cast_add, Nat.cast_one] using hm'

/-- The four-dimensional cell union in `aux0001` (KE38) has this polynomial count. -/
theorem greenExteriorCellProduct_card_le (D : ℕ) (hD : 0 < D) (n : ℕ) :
    ((greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product
          ((greenExteriorCellRange D n).product (greenExteriorCellRange D n)))).card ≤
      (3 * D * (n + 1)) ^ 4 := by
  let E : ℕ := D * (n + 1)
  -- Count the integer interval and then multiply its four cardinalities.
  have hcard : (greenExteriorCellRange D n).card = 2 * E + 1 := by
    change (Finset.Icc (-(E : ℤ)) (E : ℤ)).card = _
    rw [Int.card_Icc]
    omega
  have hcardprod : ((greenExteriorCellRange D n).product
      ((greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product (greenExteriorCellRange D n)))).card =
      (greenExteriorCellRange D n).card ^ 4 := by
    simp only [Finset.product_eq_sprod, Finset.card_product]
    ring
  rw [hcardprod, hcard]
  have hpos : 0 < E := Nat.mul_pos hD (Nat.succ_pos n)
  have hle : 2 * E + 1 ≤ 3 * E := by omega
  simpa only [E, Nat.mul_assoc] using Nat.pow_le_pow_left hle 4

/-- Markov and Borel--Cantelli make every cell in the four-coordinate range
eventually smaller than the prescribed quadratic exponential threshold on one
probability-one event. The expectation bound is required only on this finite
carrier, as in the cell union in `aux0001` (KE38). -/
theorem green_exterior_cells_eventually_below
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℕ) (hD : 0 < D) (A : ℝ≥0∞) (hA : A < ∞) (L a : ℝ)
    (_ha : 0 < a) (haL : a < L)
    (X : ℕ → (ℤ × (ℤ × (ℤ × ℤ))) → Ω → ℝ≥0∞)
    (hmeas : ∀ n c, c ∈ (greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product
          ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))) →
      AEMeasurable (X n c) P)
    (hbound : ∀ n c, c ∈ (greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product
          ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))) →
      ∫⁻ ω, X n c ω ∂P ≤ A * ENNReal.ofReal
        (Real.exp (-L * ((n + 1 : ℝ) ^ 2)))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ c ∈ (greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product
          ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))),
        X n c ω < ENNReal.ofReal (Real.exp (-a * ((n + 1 : ℝ) ^ 2))) := by
  classical
  let J := greenExteriorCellRange D
  let C (n : ℕ) := J n |>.product ((J n).product ((J n).product (J n)))
  let E (n : ℕ) : Set Ω := {ω | ∃ c ∈ C n,
    ENNReal.ofReal (Real.exp (-a * ((n + 1 : ℝ) ^ 2))) ≤ X n c ω}
  let δ := L - a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- Markov's inequality divides each expectation by the positive threshold.
  have htail (n : ℕ) (c : ℤ × (ℤ × (ℤ × ℤ))) (hc : c ∈ C n) :
      P {ω | ENNReal.ofReal (Real.exp (-a * ((n + 1 : ℝ) ^ 2))) ≤ X n c ω} ≤
        A * ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℝ) ^ 2))) := by
    let t := ENNReal.ofReal (Real.exp (-a * ((n + 1 : ℝ) ^ 2)))
    have ht0 : t ≠ 0 := by
      dsimp [t]
      exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
    have httop : t ≠ ∞ := ENNReal.ofReal_ne_top
    have hm := (meas_ge_le_lintegral_div (hmeas n c (by simpa only [C, J] using hc)) ht0 httop)
    dsimp only [t] at hm
    have hb := hbound n c (by simpa only [C, J] using hc)
    calc
      _ ≤ (∫⁻ ω, X n c ω ∂P) / t := hm
      _ ≤ (A * ENNReal.ofReal (Real.exp (-L * ((n + 1 : ℝ) ^ 2)))) / t :=
        ENNReal.div_le_div_right hb t
      _ = A * ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℝ) ^ 2))) := by
        have he : ENNReal.ofReal (Real.exp (-L * ((n + 1 : ℝ) ^ 2))) /
            ENNReal.ofReal (Real.exp (-a * ((n + 1 : ℝ) ^ 2))) =
            ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℝ) ^ 2))) := by
          rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_neg, ← Real.exp_add]
          congr 2
          dsimp [δ]
          ring
        dsimp only [t]
        rw [mul_div_assoc, he]
  -- Sum the cell bounds over the finite four-coordinate product.
  have hunion (n : ℕ) : P (E n) ≤
      ((3 * D * (n + 1) : ℕ) ^ 4 : ℕ) *
        (A * ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℝ) ^ 2)))) := by
    calc
      P (E n) ≤ ∑ c ∈ C n, P {ω | ENNReal.ofReal
          (Real.exp (-a * ((n + 1 : ℝ) ^ 2))) ≤ X n c ω} := by
        have heq : E n = ⋃ c ∈ C n, {ω | ENNReal.ofReal
            (Real.exp (-a * ((n + 1 : ℝ) ^ 2))) ≤ X n c ω} := by
          ext ω
          simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨c, hc, h⟩
            exact ⟨c, hc, h⟩
          · rintro ⟨c, hc, h⟩
            exact ⟨c, hc, h⟩
        rw [heq]
        exact measure_biUnion_finset_le (C n) _
      _ ≤ ∑ _c ∈ C n, A * ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℝ) ^ 2))) := by
        exact Finset.sum_le_sum fun c hc => htail n c hc
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast greenExteriorCellProduct_card_le D hD n) _
  -- Bound the quadratic exponential by a summable linear exponential.
  have hs : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 4 *
      Real.exp (-δ * (n + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 4 hδ)
  have hlinear (n : ℕ) : P (E n) ≤
      (A * ENNReal.ofReal ((3 * D : ℝ) ^ 4)) *
        ENNReal.ofReal ((n + 1 : ℝ) ^ 4 * Real.exp (-δ * (n + 1))) := by
    have hexp : Real.exp (-δ * ((n + 1 : ℝ) ^ 2)) ≤ Real.exp (-δ * (n + 1)) := by
      apply Real.exp_le_exp.mpr
      have hn1 : (1 : ℝ) ≤ n + 1 := by
        have hn0 : (0 : ℝ) ≤ n := by positivity
        linarith
      have hsquare : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonpos_left hsquare (by linarith)
    calc
      P (E n) ≤ _ := hunion n
      _ ≤ ((3 * D * (n + 1) : ℕ) ^ 4 : ℕ) *
          (A * ENNReal.ofReal (Real.exp (-δ * (n + 1)))) := by
        gcongr
      _ = _ := by
        have hp : (((3 * D * (n + 1) : ℕ) ^ 4 : ℕ) : ℝ) =
            (3 * D : ℝ) ^ 4 * (n + 1 : ℝ) ^ 4 := by push_cast; ring
        rw [← ENNReal.ofReal_natCast, hp, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        ac_rfl
  have hsum : (∑' n, P (E n)) < ∞ := by
    refine (ENNReal.tsum_le_tsum hlinear).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top) hs.tsum_ofReal_lt_top
  -- Borel--Cantelli excludes the bad finite union at every sufficiently large scale.
  filter_upwards [ae_eventually_notMem hsum.ne] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop N] with n hn
  intro c hc
  apply lt_of_not_ge
  intro hbad
  exact hN n hn ⟨c, hc, hbad⟩

end KPZErgodicity

end
