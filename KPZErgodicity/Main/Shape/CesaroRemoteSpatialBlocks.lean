module

public import KPZErgodicity.Main.Shape.CesaroUniformCellError
public import KPZErgodicity.Main.Shape.CesaroDenseSpatialShape
public import KPZErgodicity.Main.Busemann.CesaroLimitCocycle
public import KPZErgodicity.Main.Shape.SignedSpatialGrowth

/-! The direct extended cocycle growth argument follows `bus:exp2` and KE41.
The manuscript statement and proof ranges are recorded in the review evidence.
KE41 fixes the negative-block endpoint anchor. The integer-block component
bounds, finite-family summability and cocycle decomposition below correspond
to that argument. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace KPZErgodicity

/-- A quadratic family of events with fourth-order tails occurs only finitely
often. This is the finite-family Borel–Cantelli calculation of
`cesaro_unit_cell_box_eventually`, used for the block summability in
`bus:exp2` (KE41). -/
theorem cesaro_remote_fourth_tail_eventually
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (P : Measure Ω)
    (I : ℕ+ → Finset ι) (E : ℕ+ → ι → Set Ω) (K : ℕ) (A : ℝ)
    (hcard : ∀ n, (I n).card ≤ K * (n : ℕ) ^ 2)
    (htail : ∀ n i, i ∈ I n → P (E n i) ≤ ENNReal.ofReal (A / (n : ℝ) ^ 4)) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ i ∈ I n, ω ∉ E n i := by
  classical
  let scale (k : ℕ) : ℕ+ := ⟨k + 1, by omega⟩
  let B (k : ℕ) : Set Ω := ⋃ i ∈ I (scale k), E (scale k) i
  have hbound (k : ℕ) : P (B k) ≤
      ENNReal.ofReal ((K : ℝ) * A / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    let n := scale k
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    -- Sum the common fourth-moment bound over the finite index set.
    calc
      P (B k) ≤ ∑ i ∈ I n, P (E n i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ I n, ENNReal.ofReal (A / (n : ℝ) ^ 4) :=
        Finset.sum_le_sum fun i hi => htail n i hi
      _ = (I n).card * ENNReal.ofReal (A / (n : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K * (n : ℕ) ^ 2 : ℕ) * ENNReal.ofReal (A / (n : ℝ) ^ 4) := by
        gcongr
        exact_mod_cast hcard n
      _ = ENNReal.ofReal ((K : ℝ) * A / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [Nat.cast_mul, Nat.cast_pow, n, scale, PNat.mk_coe]
        field_simp
  -- The quadratic number of cells turns the fourth-order tail into a summable square tail.
  have hs : Summable (fun k : ℕ => (K : ℝ) * A / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have h := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left ((K : ℝ) * A)
    simpa only [mul_one_div] using h
  have hsum : (∑' k, P (B k)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum hbound)
  -- Borel–Cantelli excludes every bad cell for all sufficiently large scales.
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨N + 1, fun n hn i hi he => ?_⟩
  have heq : scale ((n : ℕ) - 1) = n := by
    apply Subtype.ext
    change (n : ℕ) - 1 + 1 = (n : ℕ)
    omega
  have hnot := hN ((n : ℕ) - 1) (by omega)
  change ω ∉ ⋃ i ∈ I (scale ((n : ℕ) - 1)), E (scale ((n : ℕ) - 1)) i at hnot
  rw [heq] at hnot
  exact hnot (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, he⟩⟩)

/-- The Brownian spatial window and the two endpoint cells satisfy their
combined union bound, by `cesaro_dense_spatial_window_tail` and
`cesaro_translated_unit_cell_tail` (`bus:exp2`, KE41). -/
theorem cesaro_remote_block_components_tail
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (l : D)
    (j m : ℤ) (a : ℝ) (ha : 0 < a) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    extendedProbability ν
      ({p | ∃ x : ℝ, |x| ≤ |(m : ℝ)| + 1 ∧
          a ≤ |extendedBusemann p l (((j : ℝ), 0), ((j : ℝ), x)) - (l : ℝ) * x|} ∪
       {p | ENNReal.ofReal a ≤ ‖cesaroUnitCellSup (extendedTranslation R D j 0 p) l‖ₑ} ∪
       {p | ENNReal.ofReal a ≤ ‖cesaroUnitCellSup (extendedTranslation R D j m p) l‖ₑ}) ≤
      ENNReal.ofReal (8 * Real.exp (-(a ^ 2) / (2 * (|(m : ℝ)| + 1)))) +
      ((ENNReal.ofReal a)⁻¹ ^ (4 : ℕ) *
        eLpNorm (fun p => cesaroUnitCellSup p l) 4 (extendedProbability ν) ^ (4 : ℕ)) +
      ((ENNReal.ofReal a)⁻¹ ^ (4 : ℕ) *
        eLpNorm (fun p => cesaroUnitCellSup p l) 4 (extendedProbability ν) ^ (4 : ℕ)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- The two-sided Brownian maximal bound covers both endpoints of the spatial window.
  let radius : ℝ≥0 := ⟨|(m : ℝ)| + 1, by positivity⟩
  have hb := cesaro_dense_spatial_window_tail ι P W hW Z hZ BM hBM D ν hconstructed
    j l radius (by change 0 < |(m : ℝ)| + 1; positivity) a ha
  -- Translation invariance gives the same fourth-moment bound at both endpoints.
  have h0 := cesaro_translated_unit_cell_tail ι A R P W hW hrecall Z hZ BM hBM
    D ν hconstructed l j 0 a ha
  have hm := cesaro_translated_unit_cell_tail ι A R P W hW hrecall Z hZ BM hBM
    D ν hconstructed l j m a ha
  -- Sum the three component bounds over their union.
  exact (measure_union_le _ _).trans <|
    add_le_add ((measure_union_le _ _).trans (add_le_add hb h0)) hm

/-- The exponential term in the Brownian maximal tail is bounded by an inverse
fourth power, using `Real.pow_div_factorial_le_exp` (`bus:exp2`). -/
theorem cesaro_remote_exp_fourth_bound (b n : ℝ) (hb : 0 < b) (hn : 0 < n) :
    Real.exp (-b * n) ≤ (24 / b ^ 4) / n ^ 4 := by
  -- Invert the fourth term of the exponential series at the positive argument.
  have h := Real.pow_div_factorial_le_exp (b * n) (by positivity) 4
  norm_num [Nat.factorial] at h
  have hp : 0 < Real.exp (b * n) := Real.exp_pos _
  have he : Real.exp (-b * n) = (Real.exp (b * n))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [he]
  have hpow : 0 < (b * n) ^ 4 / 24 := by positivity
  have hi := inv_le_inv₀ hp hpow |>.2 h
  convert hi using 1; field_simp

/-- On large integer boxes, the Brownian window and both translated cells
simultaneously stay below a linear threshold. This applies
`cesaro_remote_block_components_tail` and `cesaro_remote_fourth_tail_eventually`
to the block family of `bus:exp2` (KE41). -/
theorem cesaro_remote_block_components_eventually
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (l : D) (ξ : ℝ) (hξ : 0 < ξ) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      ∀ j ∈ anchorIntegers 1 n, ∀ m ∈ anchorIntegers 1 n,
      (∀ x : ℝ, |x| ≤ |(m : ℝ)| + 1 →
        |extendedBusemann p l (((j : ℝ), 0), ((j : ℝ), x)) - (l : ℝ) * x| < ξ * (n : ℝ)) ∧
      cesaroUnitCellSup (extendedTranslation R D j 0 p) l < ξ * (n : ℝ) ∧
      cesaroUnitCellSup (extendedTranslation R D j m p) l < ξ * (n : ℝ) := by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let M := eLpNorm (fun p => cesaroUnitCellSup p l) 4 (extendedProbability ν)
  let b : ℝ := ξ ^ 2 / 4
  let T : ℝ := M.toReal ^ 4 / ξ ^ 4
  let Q : ℝ := 8 * (24 / b ^ 4) + T + T
  let I (n : ℕ+) := (anchorIntegers 1 n) ×ˢ (anchorIntegers 1 n)
  let E (n : ℕ+) (q : ℤ × ℤ) :=
    {p | ∃ x : ℝ, |x| ≤ |(q.2 : ℝ)| + 1 ∧
      ξ * (n : ℝ) ≤ |extendedBusemann p l (((q.1 : ℝ), 0), ((q.1 : ℝ), x)) - (l : ℝ) * x|} ∪
    {p | ENNReal.ofReal (ξ * (n : ℝ)) ≤ ‖cesaroUnitCellSup (extendedTranslation R D q.1 0 p) l‖ₑ} ∪
    {p | ENNReal.ofReal (ξ * (n : ℝ)) ≤ ‖cesaroUnitCellSup (extendedTranslation R D q.1 q.2 p) l‖ₑ}
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : M ≠ ∞ := (cesaro_dense_unit_cell_memLp_four ι P W hW Z hZ BM hBM D ν
    hconstructed l).eLpNorm_lt_top.ne
  -- Each integer interval has at most three times the scale many points.
  have hcard (n : ℕ+) : (I n).card ≤ 9 * (n : ℕ) ^ 2 := by
    have h : (anchorIntegers 1 n).card ≤ 3 * (n : ℕ) := by
      have hn : 1 ≤ (n : ℕ) := n.pos
      simp only [anchorIntegers, Int.card_Icc]
      have he : (((1 * (n : ℕ) : ℕ) : ℤ) + 1 - -((1 * (n : ℕ) : ℕ) : ℤ)) =
          ((2 * (n : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he, Int.toNat_natCast]
      omega
    dsimp [I]
    rw [Finset.card_product]
    nlinarith only [h, Nat.zero_le (anchorIntegers 1 n).card, Nat.zero_le (3 * (n : ℕ))]
  -- The component bound is uniform over all pairs in the scale box.
  have htail (n : ℕ+) (q : ℤ × ℤ) (hq : q ∈ I n) :
      extendedProbability ν (E n q) ≤ ENNReal.ofReal (Q / (n : ℝ) ^ 4) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
    have hq2 := (Finset.mem_product.mp hq).2
    have hm : |(q.2 : ℝ)| ≤ (n : ℝ) := by
      simp only [anchorIntegers, Finset.mem_Icc, one_mul] at hq2
      apply abs_le.mpr
      constructor
      · exact_mod_cast hq2.1
      · exact_mod_cast hq2.2
    have hr : |(q.2 : ℝ)| + 1 ≤ 2 * (n : ℝ) := by linarith
    have hrpos : 0 < 2 * (|(q.2 : ℝ)| + 1) := by positivity
    have hexp : -(ξ * (n : ℝ)) ^ 2 / (2 * (|(q.2 : ℝ)| + 1)) ≤ -b * (n : ℝ) := by
      dsimp [b]
      rw [div_le_iff₀ hrpos]
      nlinarith [sq_nonneg ξ, sq_nonneg (n : ℝ)]
    have hgauss : 8 * Real.exp (-(ξ * (n : ℝ)) ^ 2 / (2 * (|(q.2 : ℝ)| + 1))) ≤
        (8 * (24 / b ^ 4)) / (n : ℝ) ^ 4 := by
      have he := (Real.exp_le_exp.mpr hexp).trans (cesaro_remote_exp_fourth_bound b n hb hn)
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 8 by norm_num)
    have hcell : (ENNReal.ofReal (ξ * (n : ℝ)))⁻¹ ^ 4 * M ^ 4 =
        ENNReal.ofReal (T / (n : ℝ) ^ 4) := by
      rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_inv_of_pos (mul_pos hξ hn),
        ← ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt (mul_pos hξ hn))),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [T]
      field_simp
    have ht := cesaro_remote_block_components_tail ι A R P W hW hrecall Z hZ BM hBM
      D ν hconstructed l q.1 q.2 (ξ * (n : ℝ)) (mul_pos hξ hn)
    change extendedProbability ν (E n q) ≤ _ at ht
    rw [hcell] at ht
    refine ht.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [Q]
    rw [add_div, add_div]
    linarith only [hgauss]
  -- Borel–Cantelli excludes the three bad events on every large box.
  have he := cesaro_remote_fourth_tail_eventually (extendedProbability ν) I E 9 Q hcard htail
  filter_upwards [he] with p hp
  obtain ⟨N, hN⟩ := hp
  refine ⟨N, fun n hn j hj m hm => ?_⟩
  have hnot := hN n hn (j, m) (Finset.mem_product.mpr ⟨hj, hm⟩)
  have hbad : p ∉ E n (j, m) := hnot
  have hnpos : 0 < ξ * (n : ℝ) := mul_pos hξ (by exact_mod_cast n.pos)
  have hc (z : ℝ) (hz : 0 ≤ z) (h : ¬ ENNReal.ofReal (ξ * (n : ℝ)) ≤ ‖z‖ₑ) : z < ξ * (n : ℝ) := by
    have hlt := lt_of_not_ge h
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hz, ENNReal.ofReal_lt_ofReal_iff hnpos] at hlt
    exact hlt
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact lt_of_not_ge (fun h => hbad (Or.inl (Or.inl ⟨x, hx, h⟩)))
  · exact hc _ (norm_nonneg _) (fun h => hbad (Or.inl (Or.inr h)))
  · exact hc _ (norm_nonneg _) (fun h => hbad (Or.inr h))

/-- On one event, all dense-slope centered spatial increments are sublinear
at remote time-space scales. The three-segment cocycle path uses
`cesaro_remote_block_components_eventually` (`bus:exp2`, KE41). -/
theorem cesaro_dense_remote_spatial_error_ae
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, ∀ (l : D) (η : ℝ), 0 < η →
      ∃ B : ℝ, 0 < B ∧ ∀ r x : ℝ, B ≤ max |r| |x| →
        |extendedBusemann p l ((r, 0), (r, x)) - (l : ℝ) * x| ≤ η * (|r| + |x|) := by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  have hconstructed : is_cesaro_limit_law P BM D Z ν := ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  -- Intersect the countable dense slopes and reciprocal tolerances.
  have hall : ∀ᵐ p ∂extendedProbability ν, ∀ (l : D) (k : ℕ), ∃ N : ℕ,
      ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ j ∈ anchorIntegers 1 n, ∀ m ∈ anchorIntegers 1 n,
      (∀ x : ℝ, |x| ≤ |(m : ℝ)| + 1 →
        |extendedBusemann p l (((j : ℝ), 0), ((j : ℝ), x)) - (l : ℝ) * x| <
          (1 / ((k : ℝ) + 1)) * (n : ℝ)) ∧
      cesaroUnitCellSup (extendedTranslation R D j 0 p) l < (1 / ((k : ℝ) + 1)) * (n : ℝ) ∧
      cesaroUnitCellSup (extendedTranslation R D j m p) l < (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
    apply ae_all_iff.mpr
    intro l
    apply ae_all_iff.mpr
    intro k
    exact cesaro_remote_block_components_eventually ι A R P W hW hrecall Z hZ BM hBM
      D ν hconstructed l _ (by positivity)
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  filter_upwards [hall, hc] with p hp hc
  intro l η hη
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < η / 12 by positivity)
  obtain ⟨N, hN⟩ := hp l k
  let B : ℝ := max ((N : ℝ) + 2) (max 2 (2 * |(l : ℝ)| / η))
  refine ⟨B, ?_, ?_⟩
  · dsimp [B]; positivity
  intro r x hlarge
  let d : ℝ := max |r| |x|
  let n : ℕ+ := ⟨Nat.ceil d + 1, by omega⟩
  let j : ℤ := ⌊r⌋
  -- m is the floor anchor for the translated unit cell containing x.
  let m : ℤ := ⌊x⌋
  have hd0 : 0 ≤ d := (abs_nonneg r).trans (le_max_left _ _)
  have hdn : d ≤ (n : ℝ) := by
    have h := Nat.le_ceil d
    dsimp [n]
    push_cast
    linarith
  have hnd : (n : ℝ) < d + 2 := by
    have h := Nat.ceil_lt_add_one hd0
    dsimp [n]
    push_cast
    linarith
  have hNle : N ≤ (n : ℕ) := by
    have h : (N : ℝ) ≤ (n : ℝ) := by
      have := (le_max_left ((N : ℝ) + 2) (max 2 (2 * |(l : ℝ)| / η))).trans hlarge
      change _ ≤ d at this
      linarith
    exact_mod_cast h
  have hfloor (y : ℝ) : (⌊y⌋ : ℝ) ≤ y ∧ y < (⌊y⌋ : ℝ) + 1 :=
    ⟨Int.floor_le y, Int.lt_floor_add_one y⟩
  have hj := hfloor r
  have hm := hfloor x
  change (j : ℝ) ≤ r ∧ r < (j : ℝ) + 1 at hj
  change (m : ℝ) ≤ x ∧ x < (m : ℝ) + 1 at hm
  have hmem (z : ℤ) (hz : |(z : ℝ)| ≤ (n : ℝ)) : z ∈ anchorIntegers 1 n := by
    simp only [anchorIntegers, Finset.mem_Icc, one_mul]
    have hz' := abs_le.mp hz
    constructor
    · exact_mod_cast hz'.1
    · exact_mod_cast hz'.2
  have hjn : |(j : ℝ)| ≤ (n : ℝ) := by
    have hrd : |r| ≤ d := le_max_left _ _
    have hc := Nat.le_ceil d
    have hn' : d + 1 ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le r, le_abs_self r]
  have hmn : |(m : ℝ)| ≤ (n : ℝ) := by
    have hxd : |x| ≤ d := le_max_right _ _
    have hc := Nat.le_ceil d
    have hn' : d + 1 ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  obtain ⟨hsp, hcell0, hcellm⟩ := hN n hNle j (hmem j hjn) m (hmem m hmn)
  have hbr := hsp m (by linarith [abs_nonneg (m : ℝ)])
  -- The endpoint cells run forward from (j, 0) and (j, m).
  have htime0 : 0 ≤ r - j := by linarith [hj.1]
  have htime1 : r - j ≤ 1 := by linarith [hj.2]
  have hspace : |x - m| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2]
  have he0 := cesaro_translated_unit_cell_abs_le_sup R D p l j 0 (r - j) 0 htime0 htime1 (by simp)
  have hem := cesaro_translated_unit_cell_abs_le_sup R D p l j m (r - j) (x - m) htime0 htime1 hspace
  have he0' : |extendedBusemann p l (((j : ℝ), 0), (r, 0))| < (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
    simpa using he0.trans_lt hcell0
  have hem' : |extendedBusemann p l (((j : ℝ), (m : ℝ)), (r, x))| < (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
    simpa using hem.trans_lt hcellm
  have hadd := (hc l).1
  have h1 := hadd (r, 0) (j, 0) (j, m)
  have h2 := hadd (r, 0) (j, m) (r, x)
  have h3 := hadd (r, 0) (j, 0) (r, 0)
  have h4 := hadd (r, 0) (r, 0) (r, 0)
  have hid : extendedBusemann p l ((r, 0), (r, x)) - (l : ℝ) * x =
      -(extendedBusemann p l ((j, 0), (r, 0))) +
      (extendedBusemann p l ((j, 0), (j, m)) - (l : ℝ) * m) +
      extendedBusemann p l ((j, m), (r, x)) + (l : ℝ) * (m - x) := by linarith
  -- Bound the drift discrepancy and absorb all four terms into the tolerance.
  have hdrift : |(l : ℝ) * ((m : ℝ) - x)| ≤ |(l : ℝ)| := by
    rw [abs_mul, abs_sub_comm]
    nlinarith [abs_nonneg (l : ℝ)]
  have hdlarge : 2 ≤ d := by
    have := (le_max_left (2 : ℝ) (2 * |(l : ℝ)| / η)).trans
      ((le_max_right ((N : ℝ) + 2) (max 2 (2 * |(l : ℝ)| / η))).trans hlarge)
    exact this
  have hsum : d ≤ |r| + |x| := max_le (by linarith [abs_nonneg x]) (by linarith [abs_nonneg r])
  have hnscale : (n : ℝ) ≤ 2 * (|r| + |x|) := by linarith
  have hld : |(l : ℝ)| ≤ (η / 2) * (|r| + |x|) := by
    have h := (le_max_right (2 : ℝ) (2 * |(l : ℝ)| / η)).trans
      ((le_max_right ((N : ℝ) + 2) (max 2 (2 * |(l : ℝ)| / η))).trans hlarge)
    have h' : 2 * |(l : ℝ)| ≤ η * d := by
      simpa only [mul_comm] using (div_le_iff₀ hη).mp h
    nlinarith
  rw [hid]
  have htri := abs_add_le (-(extendedBusemann p l ((j, 0), (r, 0))) +
      (extendedBusemann p l ((j, 0), (j, m)) - (l : ℝ) * m) +
      extendedBusemann p l ((j, m), (r, x))) ((l : ℝ) * (m - x))
  have ht1 := abs_add_le (-(extendedBusemann p l ((j, 0), (r, 0))) +
      (extendedBusemann p l ((j, 0), (j, m)) - (l : ℝ) * m))
      (extendedBusemann p l ((j, m), (r, x)))
  have ht2 := abs_add_le (-(extendedBusemann p l ((j, 0), (r, 0))))
      (extendedBusemann p l ((j, 0), (j, m)) - (l : ℝ) * m)
  rw [abs_neg] at ht2
  have hkn := mul_le_mul_of_nonneg_right hk.le (show (0 : ℝ) ≤ n by positivity)
  nlinarith [abs_nonneg r, abs_nonneg x]

/-- Dense remote bounds and slope order bound every signed spatial increment on a
common large scale, using `dense_signed_spatial_sandwich` (`bus:exp`). -/
theorem dense_signed_remote_spatial_error_large (D : Set ℝ) (hdense : Dense D)
    (c : D → ContinuousCocycle) (mu : ℝ) (sig : BusemannSign)
    (b : ContinuousCocycle)
    (hlim : ∀ q, dense_signed_limit D c mu sig q (b q))
    (hadd : ∀ l x y z, c l (x,y) + c l (y,z) = c l (x,z))
    (horder : ∀ (l m : D), (l : ℝ) ≤ m → ∀ t x y : ℝ, x ≤ y →
      c l ((t,x),(t,y)) ≤ c m ((t,x),(t,y)))
    (hshape : ∀ (l : D) (ε : ℝ), 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ t x : ℝ, B ≤ max |t| |x| → |c l ((t, 0), (t, x)) - (l : ℝ) * x| ≤ ε * (|t| + |x|))
    (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ t x : ℝ, A ≤ max |t| |x| →
      |b ((t,0),(t,x)) - mu*x| ≤ η * (|t| + |x|) := by
  -- Choose dense slopes close enough to absorb the slope gaps.
  obtain ⟨l, hlD, hl⟩ := hdense.exists_between (show mu - η/2 < mu by linarith)
  obtain ⟨u, huD, hu⟩ := hdense.exists_between (show mu < mu + η/2 by linarith)
  let L : D := ⟨l, hlD⟩
  let U : D := ⟨u, huD⟩
  obtain ⟨A₁, hA₁, hL⟩ := hshape L (η/2) (by positivity)
  obtain ⟨A₂, hA₂, hU⟩ := hshape U (η/2) (by positivity)
  refine ⟨max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), ?_⟩
  intro t x ht
  have hle := hL t x ((le_max_left _ _).trans ht)
  have hue := hU t x ((le_max_right _ _).trans ht)
  have hba := dense_signed_limit_additive D hdense c mu sig b hlim hadd
  have hca (k : D) (a d : ℝ × ℝ) : c k (a,d) = -c k (d,a) := by
    have h₁ := hadd k a d a
    have h₂ := hadd k a a a
    linarith
  have hbb (a d : ℝ × ℝ) : b (a,d) = -b (d,a) := by
    have h₁ := hba a d a
    have h₂ := hba a a a
    linarith
  have hgapl : |l - mu| ≤ η/2 := by rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
  have hgapu : |u - mu| ≤ η/2 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hg (z : ℝ) (hz : |z - mu| ≤ η/2) :
      |(z-mu)*x| ≤ (η/2) * (|t| + |x|) := by
    rw [abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right hz (abs_nonneg x)
    have h₂ := mul_le_mul_of_nonneg_left (show |x| ≤ |t| + |x| by linarith [abs_nonneg t])
      (show 0 ≤ η/2 by positivity)
    exact h₁.trans h₂
  have hgl := hg l hgapl
  have hgu := hg u hgapu
  rw [abs_le] at hle hue hgl hgu ⊢
  -- Reverse the dense order for negative increments using antisymmetry.
  by_cases hx : 0 ≤ x
  · have hs := dense_signed_spatial_sandwich D hdense c mu sig b hlim horder L U hl.2 hu.1 t 0 x hx
    dsimp [L, U] at hs
    constructor <;> nlinarith [hle.1, hle.2, hue.1, hue.2, hgl.1, hgl.2, hgu.1, hgu.2]
  · have hs := dense_signed_spatial_sandwich D hdense c mu sig b hlim horder L U hl.2 hu.1 t x 0 (le_of_not_ge hx)
    have hb := hbb (t,0) (t,x)
    have hcL := hca L (t,0) (t,x)
    have hcU := hca U (t,0) (t,x)
    dsimp [L, U] at hs hcL hcU
    constructor <;> nlinarith [hle.1, hle.2, hue.1, hue.2, hgl.1, hgl.2, hgu.1, hgu.2]


/-- The direct dense block estimate transfers to every signed slope on a common
event, by `dense_signed_remote_spatial_error_large` and the accepted slope
order `cesaro_limit_slope_order_completed_ae` (`bus:exp2`, KE41). -/
theorem signed_remote_spatial_error_large_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (mu : ℝ) (sig : BusemannSign)
      (η : ℝ), 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ t x : ℝ,
        A ≤ max |t| |x| →
        |F p mu sig ((t,0),(t,x)) - mu*x| ≤ η * (|t| + |x|) := by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  have hconstructed : is_cesaro_limit_law P BM D Z ν := ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  obtain ⟨A₀, hA, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let A : HermiteSobolev.L2Actions := ⟨A₀, hA⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι A
  let R : HermiteSobolev.TestActions ι A := ⟨R₀, hR⟩
  -- Intersect the direct block event with slope order, additivity and the signed extension.
  have hs := cesaro_dense_remote_spatial_error_ae ι A R P W hW hrecall Z hZ BM hBM D ν hconstructed
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM D U hU hr hk ν S hS hw
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  filter_upwards [hs, ho, hc, hF] with p hp ho hc hf
  intro mu sig η hη
  exact dense_signed_remote_spatial_error_large D hdense (extendedBusemann p) mu sig (F p mu sig)
    (hf mu sig) (fun l x y z => (hc l).1 x y z) ho hp η hη

end KPZErgodicity
