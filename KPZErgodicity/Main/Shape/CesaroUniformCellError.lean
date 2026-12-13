module

public import KPZErgodicity.Main.Shape.CesaroUnitCellMoment
public import KPZErgodicity.Main.Busemann.CesaroLimitTranslation
public import KPZErgodicity.Main.Shape.GreenGridCellBorelCantelli
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.Analysis.PSeries

@[expose] public section

open MeasureTheory ProbabilityTheory
open Filter
open scoped ENNReal Topology BigOperators

namespace KPZErgodicity

/-- Every literal normalized endpoint is controlled by the compact unit-cell
supremum `cesaroUnitCellSup` (KE40). -/
theorem cesaro_unit_cell_abs_le_sup {Ω : Type*} {D : Set ℝ}
    (p : ExtendedSpace Ω D) (lam : D) (t x : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : |x| ≤ 1) :
    |extendedBusemann p lam ((0, 0), (t, x))| ≤ cesaroUnitCellSup p lam := by
  -- Evaluate the continuous readout at the given point of the compact cell.
  let q : CesaroUnitCell := (⟨t, ht, ht1⟩, ⟨x, (abs_le.mp hx).1, (abs_le.mp hx).2⟩)
  change ‖cesaroUnitCellReadout (⟨fun _ => 0, continuous_const⟩,
    (extendedFutureRestriction D 0 p).2 lam) q‖ ≤ _
  exact ContinuousMap.norm_coe_le_norm _ q

/-- Translation turns the unit-cell bound `cesaro_unit_cell_abs_le_sup` into
the corresponding bound at a literal space-time anchor (KE40). -/
theorem cesaro_translated_unit_cell_abs_le_sup
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual D) (lam : D) (r z t x : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : |x| ≤ 1) :
    |extendedBusemann p lam ((r, z), (r + t, z + x))| ≤
      cesaroUnitCellSup (extendedTranslation R D r z p) lam := by
  -- Evaluate the origin-cell bound after shifting both endpoints.
  simpa only [extendedBusemann, extendedTranslation, ContinuousMap.coe_mk, add_zero] using
    cesaro_unit_cell_abs_le_sup (extendedTranslation R D r z p) lam t x ht ht1 hx

/-- A translated unit-cell supremum has the same fourth-moment Markov bound
as the original supremum, by `extended_cesaro_limit_translation_measurePreserving`
and `cesaro_dense_unit_cell_memLp_four` (KE40). -/
theorem cesaro_translated_unit_cell_tail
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
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D)
    (r z a : ℝ) (ha : 0 < a) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    extendedProbability ν {p | ENNReal.ofReal a ≤
      ‖cesaroUnitCellSup (extendedTranslation R D r z p) lam‖ₑ} ≤
      (ENNReal.ofReal a)⁻¹ ^ (4 : ℕ) *
        eLpNorm (fun p => cesaroUnitCellSup p lam) 4 (extendedProbability ν) ^ (4 : ℕ) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hν, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  -- Invariance identifies the translated tail with the origin-cell tail.
  have hT := extended_cesaro_limit_translation_measurePreserving ι A R P W hW hrecall
    Z hZ BM hBM D U hU hr hk ν S hS hw r z
  have hm : MeasurableSet {p | ENNReal.ofReal a ≤ ‖cesaroUnitCellSup p lam‖ₑ} :=
    measurableSet_le measurable_const (measurable_cesaroUnitCellSup ν lam).enorm
  rw [show {p | ENNReal.ofReal a ≤ ‖cesaroUnitCellSup (extendedTranslation R D r z p) lam‖ₑ} =
      (extendedTranslation R D r z) ⁻¹' {p | ENNReal.ofReal a ≤ ‖cesaroUnitCellSup p lam‖ₑ} from rfl,
    hT.measure_preimage hm.nullMeasurableSet]
  -- Markov's inequality uses the fourth moment of the origin readout.
  have ht := meas_ge_le_mul_pow_eLpNorm_enorm (μ := extendedProbability ν)
    (p := 4) (f := fun p => cesaroUnitCellSup p lam)
    (by norm_num) (by norm_num) (ε := ENNReal.ofReal a)
    (by simpa using ha) (by simp)
  simpa [ENNReal.rpow_natCast] using ht

private theorem finite_fourth_tail_eventually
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

/-- The translated unit-cell suprema are eventually sublinear on every
integer anchor in a fixed box, by `cesaro_translated_unit_cell_tail` and
the finite-union Borel–Cantelli estimate (KE40). -/
theorem cesaro_unit_cell_box_eventually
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
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) (C : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      ∀ j ∈ anchorIntegers C n, ∀ k ∈ anchorIntegers C n,
        cesaroUnitCellSup (extendedTranslation R D (j : ℝ) (k : ℝ) p) lam < ε * (n : ℝ) := by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let f := fun p : ExtendedSpace HermiteSobolev.HDual D => cesaroUnitCellSup p lam
  let M := eLpNorm f 4 (extendedProbability ν)
  let a : ℝ := M.toReal ^ 4 / ε ^ 4
  let I (n : ℕ+) := (anchorIntegers C n) ×ˢ (anchorIntegers C n)
  let E (n : ℕ+) (q : ℤ × ℤ) := {p | ENNReal.ofReal (ε * (n : ℝ)) ≤
    ‖cesaroUnitCellSup (extendedTranslation R D q.1 q.2 p) lam‖ₑ}
  have hM : M ≠ ∞ := (cesaro_dense_unit_cell_memLp_four ι P W hW Z hZ BM hBM D ν
    hconstructed lam).eLpNorm_lt_top.ne
  -- The two integer intervals have at most quadratic cardinality.
  have hcard (n : ℕ+) : (I n).card ≤ (2 * C + 1) ^ 2 * (n : ℕ) ^ 2 := by
    have h : (anchorIntegers C n).card ≤ (2 * C + 1) * (n : ℕ) := by
      have hn : 1 ≤ (n : ℕ) := n.pos
      simp only [anchorIntegers, Int.card_Icc]
      have he : (((C * (n : ℕ) : ℕ) : ℤ) + 1 - -((C * (n : ℕ) : ℕ) : ℤ)) =
          ((2 * C * (n : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he, Int.toNat_natCast]
      nlinarith only [hn]
    dsimp [I]
    rw [Finset.card_product]
    nlinarith only [h, Nat.zero_le (anchorIntegers C n).card,
      Nat.zero_le ((2 * C + 1) * (n : ℕ))]
  -- Rewrite the common translated Markov bound as a real inverse fourth power.
  have htail (n : ℕ+) (q : ℤ × ℤ) (_ : q ∈ I n) :
      extendedProbability ν (E n q) ≤ ENNReal.ofReal (a / (n : ℝ) ^ 4) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
    have ht := cesaro_translated_unit_cell_tail ι A R P W hW hrecall Z hZ BM hBM
      D ν hconstructed lam q.1 q.2 (ε * (n : ℝ)) (mul_pos hε hn)
    change extendedProbability ν (E n q) ≤ (ENNReal.ofReal (ε * (n : ℝ)))⁻¹ ^ 4 * M ^ 4 at ht
    apply ht.trans_eq
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_inv_of_pos (mul_pos hε hn),
      ← ENNReal.ofReal_pow (inv_nonneg.mpr (le_of_lt (mul_pos hε hn))),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [a]
    field_simp
  -- Apply Borel–Cantelli and convert the absence of a bad event to a strict bound.
  have he := finite_fourth_tail_eventually (extendedProbability ν) I E
    ((2 * C + 1) ^ 2) a hcard htail
  filter_upwards [he] with p hp
  obtain ⟨N, hN⟩ := hp
  refine ⟨N, fun n hn j hj k hk => ?_⟩
  have hnot := hN n hn (j, k) (Finset.mem_product.mpr ⟨hj, hk⟩)
  have hlt : ‖cesaroUnitCellSup (extendedTranslation R D j k p) lam‖ₑ <
      ENNReal.ofReal (ε * (n : ℝ)) := lt_of_not_ge hnot
  have hs : 0 ≤ cesaroUnitCellSup (extendedTranslation R D j k p) lam := norm_nonneg _
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hs,
    ENNReal.ofReal_lt_ofReal_iff (mul_pos hε (by exact_mod_cast n.pos))] at hlt
  exact hlt

/-- The CDRP extended Cesaro law has uniformly sublinear unit-cell increments
on every expanding integer box, by `cesaro_unit_cell_box_eventually` and the
literal translation estimate `cesaro_translated_unit_cell_abs_le_sup` (KE40). -/
theorem cesaro_uniform_unit_cell_error_ae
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
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : D) (C ε : ℝ), 0 < C → 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ j k : ℤ,
        |(j : ℝ)| ≤ C * (n : ℝ) → |(k : ℝ)| ≤ C * (n : ℝ) →
        ∀ t x : ℝ, 0 ≤ t → t ≤ 1 → |x| ≤ 1 →
          |extendedBusemann p lam (((j : ℝ), (k : ℝ)),
            ((j : ℝ) + t, (k : ℝ) + x))| < ε * (n : ℝ) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Intersect over slopes, natural box radii, and reciprocal tolerances.
  have hall : ∀ᵐ p ∂extendedProbability ν, ∀ (lam : D) (B m : ℕ), ∃ N : ℕ,
      ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ j ∈ anchorIntegers (B + 1) n,
        ∀ k ∈ anchorIntegers (B + 1) n,
          cesaroUnitCellSup (extendedTranslation R D (j : ℝ) (k : ℝ) p) lam <
            (1 / ((m : ℝ) + 1)) * (n : ℝ) := by
    apply ae_all_iff.mpr
    intro lam
    apply ae_all_iff.mpr
    intro B
    apply ae_all_iff.mpr
    intro m
    exact cesaro_unit_cell_box_eventually ι A R P W hW hrecall Z hZ BM hBM D ν
      hconstructed lam (B + 1) _ (by positivity)
  filter_upwards [hall] with p hp
  intro lam C ε _ hε
  obtain ⟨B, hB⟩ := exists_nat_gt C
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hp lam B m
  refine ⟨N, fun n hn j k hj hk t x ht ht1 hx => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hB' : C ≤ ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hbox : C * (n : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hB' hn0
  have hmem (i : ℤ) (hi : |(i : ℝ)| ≤ C * (n : ℝ)) :
      i ∈ anchorIntegers (B + 1) n := by
    simp only [anchorIntegers, Finset.mem_Icc]
    have hb := abs_le.mp (hi.trans hbox)
    constructor
    · exact_mod_cast hb.1
    · exact_mod_cast hb.2
  -- The literal endpoint lies below the translated supremum on the chosen box.
  exact (cesaro_translated_unit_cell_abs_le_sup R D p lam j k t x ht ht1 hx).trans_lt
    ((hN n hn j (hmem j hj) k (hmem k hk)).trans_le
      (mul_le_mul_of_nonneg_right hm.le hn0))

end KPZErgodicity
