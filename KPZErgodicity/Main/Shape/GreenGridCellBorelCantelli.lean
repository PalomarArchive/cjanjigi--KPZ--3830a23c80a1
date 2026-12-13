module

public import KPZErgodicity.Main.Shape.GreenGridCorner
public import KPZErgodicity.Main.Shape.GreenGridCellLaws
public import KPZErgodicity.Main.Shape.GreenBoundedGap

@[expose] public section

/-! Finite-union Borel--Cantelli for the grid-cell estimates in `lm:Z-grid`. -/

namespace KPZErgodicity

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A polynomial number of events with uniform exponential bounds occurs only
finitely often, by `measure_iUnion_fintype_le` and `ae_eventually_notMem`. -/
theorem green_grid_finite_events_eventually
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℕ+ → Set ι) (E : (n : ℕ+) → I n → Set Ω)
    (K d : ℕ) (A b : ℝ) (hb : 0 < b)
    (hcount : ∀ n : ℕ+, (I n).encard ≤ (K * (n : ℕ) ^ d : ℕ))
    (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (htail : ∀ (n : ℕ+), n₀ ≤ (n : ℕ) → ∀ p : I n,
      P (E n p) ≤ ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ p : I n, ω ∉ E n p := by
  classical
  let scale (k : ℕ) : ℕ+ := ⟨k + n₀, by omega⟩
  let B (k : ℕ) : Set Ω := ⋃ p : I (scale k), E (scale k) p
  have hbound (k : ℕ) : P (B k) ≤ ENNReal.ofReal
      ((K : ℝ) * (k + n₀ : ℝ) ^ d * (A * Real.exp (-b * (k + n₀)))) := by
    let n := scale k
    let := (Set.finite_of_encard_le_coe (hcount n)).fintype
    have hcard : Fintype.card (I n) ≤ K * (n : ℕ) ^ d := by
      exact_mod_cast (Set.coe_fintypeCard _).trans_le (hcount n)
    -- Bound the union by its number of terms times the common tail.
    calc
      P (B k) ≤ ∑ p : I n, P (E n p) := measure_iUnion_fintype_le P _
      _ ≤ ∑ _p : I n, ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) :=
        Finset.sum_le_sum fun p _ => htail n (by change n₀ ≤ k + n₀; omega) p
      _ ≤ (K * (n : ℕ) ^ d : ℕ) * ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hcard) _
      _ = ENNReal.ofReal
          ((K : ℝ) * (k + n₀ : ℝ) ^ d * (A * Real.exp (-b * (k + n₀)))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [n, scale, PNat.mk_coe, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  -- A polynomial times a decaying exponential is summable.
  have hs : Summable (fun k : ℕ => (K : ℝ) * (k + n₀ : ℝ) ^ d *
      (A * Real.exp (-b * (k + n₀)))) := by
    have h := ((summable_nat_add_iff n₀).2
      (Real.summable_pow_mul_exp_neg_nat_mul d hb)).mul_left ((K : ℝ) * A)
    convert h using 1
    ext k
    push_cast
    ring
  have hsum : (∑' k, P (B k)) ≠ ∞ :=
    ne_top_of_le_ne_top hs.tsum_ofReal_lt_top.ne (ENNReal.tsum_le_tsum hbound)
  -- Borel--Cantelli excludes all members of each union eventually.
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨N + n₀, fun n hn p => ?_⟩
  have hkn : N ≤ (n : ℕ) - n₀ := by omega
  have heq : scale ((n : ℕ) - n₀) = n := by
    apply Subtype.ext
    change (n : ℕ) - n₀ + n₀ = (n : ℕ)
    omega
  have hnot := hN ((n : ℕ) - n₀) hkn
  change ω ∉ ⋃ p : I (scale ((n : ℕ) - n₀)), E (scale ((n : ℕ) - n₀)) p at hnot
  rw [heq] at hnot
  exact fun hp => hnot (Set.mem_iUnion.2 ⟨p, hp⟩)

/-- The exact laws `greenGridTerminalSlice_oscillation_measure` and
`greenGridSourceSlice_oscillation_measure` transfer a reference tail to both
orientations at every long-duration anchor of `lm:Z-grid`. -/
theorem green_grid_cell_anchor_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (C η A b : ℝ) (n : ℕ+) (s x t y : ℝ) (hst : s < t)
    (hgap : 1 ≤ t - s) (hupper : t - s ≤ 2 * (C + 2) * (n : ℝ))
    (htail : ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
      P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
        greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
          ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    P {ω | ∃ _ : green_positive (Z ω), η * (n : ℝ) <
        sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x t (y + u) hst.le) -
          Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x t y hst.le)|) '' Set.Icc (0 : ℝ) 1)} ≤
          ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) ∧
    P {ω | ∃ _ : green_positive (Z ω), η * (n : ℝ) <
        sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s (x + u) t y hst.le) -
          Real.log (GreensCDRP.normalizedGreen (Z ω) 1 s x t y hst.le)|) '' Set.Icc (0 : ℝ) 1)} ≤
          ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) := by
  -- Both identities have the literal reference event at the same duration.
  constructor
  · rw [greenGridTerminalSlice_oscillation_measure P W hW Z hZ s x t y hst]
    exact htail ⟨t - s, sub_pos.mpr hst⟩ hgap hupper
  · rw [greenGridSourceSlice_oscillation_measure P W hW Z hZ s x t y hst]
    exact htail ⟨t - s, sub_pos.mpr hst⟩ hgap hupper

/-- The reference tail and `grid_anchors_count` give simultaneous eventual
control of long-duration cell suprema at either family of `lm:Z-grid` anchors. -/
theorem green_grid_long_cell_anchors_eventually
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ) (C δ η : ℝ) (R K d : ℕ) (source : Bool)
    (hcount : ∀ n : ℕ+, greenGridCount S T V C δ n ≤ (K * (n : ℕ) ^ d : ℕ))
    (A b : ℝ) (hb : 0 < b) (n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (htail : ∀ (n : ℕ+), n₀ ≤ (n : ℕ) → ∀ d : Set.Ioi (0 : ℝ),
      1 ≤ (d : ℝ) → (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
      P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
        greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
          ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      ∀ p ∈ gridAnchors source S T V C δ R n, 1 ≤ p.2.2.1 - p.1 →
        ∀ hst : p.1 < p.2.2.1, green_positive (Z ω) →
        (if source then
          sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1 p.2.1 p.2.2.1 (p.2.2.2 + u) hst.le) -
            Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le)|) '' Set.Icc (0 : ℝ) 1)
        else
          sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1 (p.2.1 + u) p.2.2.1 p.2.2.2 hst.le) -
            Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1 p.2.1 p.2.2.1 p.2.2.2 hst.le)|) '' Set.Icc (0 : ℝ) 1)) ≤
          η * (n : ℝ) := by
  classical
  let I (n : ℕ+) := {p ∈ gridAnchors source S T V C δ R n | 1 ≤ p.2.2.1 - p.1}
  let E (n : ℕ+) (p : I n) : Set Ω :=
    {ω | ∃ _ : green_positive (Z ω), η * (n : ℝ) <
      (if source then
        sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
          p.1.1 p.1.2.1 p.1.2.2.1 (p.1.2.2.2 + u)
            (grid_anchors_duration source S T V C δ R n p.2.1).1.le) -
          Real.log (GreensCDRP.normalizedGreen (Z ω) 1
          p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
            (grid_anchors_duration source S T V C δ R n p.2.1).1.le)|) '' Set.Icc (0 : ℝ) 1)
      else
        sSup ((fun u => |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
          p.1.1 (p.1.2.1 + u) p.1.2.2.1 p.1.2.2.2
            (grid_anchors_duration source S T V C δ R n p.2.1).1.le) -
          Real.log (GreensCDRP.normalizedGreen (Z ω) 1
          p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
            (grid_anchors_duration source S T V C δ R n p.2.1).1.le)|) '' Set.Icc (0 : ℝ) 1))}
  have hI (n : ℕ+) : (I n).encard ≤ (K * (2 * R + 1) * (n : ℕ) ^ (d + 1) : ℕ) :=
    (Set.encard_mono (show I n ⊆ gridAnchors source S T V C δ R n from fun _ hp => hp.1)).trans
      (grid_anchors_count source S T V C δ R K d hcount n)
  have hE (n : ℕ+) (hn : n₀ ≤ (n : ℕ)) (p : I n) :
      P (E n p) ≤ ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) := by
    -- Each anchor inherits its duration bound and the appropriate exact law.
    have hd := grid_anchors_duration source S T V C δ R n p.2.1
    have h := green_grid_cell_anchor_tail P W hW Z hZ C η A b n
      p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 hd.1 p.2.2 hd.2.2 (htail n hn)
    cases source
    · simpa only [E, Bool.false_eq_true, ↓reduceIte] using h.2
    · simpa only [E, ↓reduceIte] using h.1
  -- Apply Borel--Cantelli to the finite set of long-duration anchors.
  have h := green_grid_finite_events_eventually P I E (K * (2 * R + 1)) (d + 1)
    A b hb hI n₀ hn₀ hE
  filter_upwards [h] with ω hω
  obtain ⟨N, hN⟩ := hω
  refine ⟨N, fun n hn p hp hgap hst hz => ?_⟩
  have hnot := hN n hn ⟨p, hp, hgap⟩
  apply le_of_not_gt
  intro hbad
  apply hnot
  exact ⟨hz, hbad⟩

private theorem grid_cell_increment_le_sup (f : C(ℝ, ℝ))
    (hf : ∀ u, 0 < f u) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Real.log (f u) - Real.log (f 0)| ≤
      sSup ((fun v => |Real.log (f v) - Real.log (f 0)|) '' Set.Icc (0 : ℝ) 1) := by
  -- Positivity makes the log increment continuous on the compact unit interval.
  have hc : Continuous (fun v => |Real.log (f v) - Real.log (f 0)|) :=
    ((f.continuous.log (fun v => (hf v).ne')).sub continuous_const).abs
  have hb : BddAbove ((fun v => |Real.log (f v) - Real.log (f 0)|) ''
      Set.Icc (0 : ℝ) 1) := (isCompact_Icc.image hc).bddAbove
  -- The chosen offset belongs to that compact image.
  exact le_csSup hb ⟨u, hu, rfl⟩

/-- The exact strict-event laws and `green_grid_long_cell_anchors_eventually`
give uniform long-duration cell estimates on both boxes of `lm:Z-grid`. -/
theorem green_grid_long_cell_control
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ) (C δ : ℝ)
    (hcount : green_grid_polynomial_count S T V C δ)
    (htail : ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    ∀ᵐ ω ∂P, green_positive (Z ω) ∧ ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
        (∀ p ∈ greenSourceGridBox S T V C M δ n, 1 ≤ p.1.2.2.1 - p.1.1 →
          |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) -
           Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) p.2.le)| ≤ ε * (n : ℝ)) ∧
        (∀ p ∈ greenTerminalGridBox S T V C M δ n, 1 ≤ p.1.2.2.1 - p.1.1 →
          |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) -
           Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 ((⌊p.1.2.1⌋ : ℤ) : ℝ) p.1.2.2.1 p.1.2.2.2 p.2.le)| ≤ ε * (n : ℝ)) := by
  classical
  obtain ⟨K, d, _, hcount⟩ := hcount
  choose A b _hA hb n₀ hn₀ htail' using
    fun k : ℕ => htail (1 / (k + 1)) (by positivity)
  -- Countable radii and reciprocal thresholds suffice for all real parameters.
  have hall := ae_all_iff.2 fun R : ℕ => ae_all_iff.2 fun k : ℕ =>
    ae_all_iff.2 fun source : Bool =>
      green_grid_long_cell_anchors_eventually P W hW Z hZ S T V C δ
        (1 / (k + 1)) R K d source hcount (A k) (b k) (hb k) (n₀ k) (hn₀ k) (htail' k)
  filter_upwards [hall, cgh_green_positive_ae P W hW Z hZ] with ω hω hz
  refine ⟨hz, fun M ε _hM hε => ?_⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (M + 1)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨Ns, hs⟩ := hω R k true
  obtain ⟨Nt, ht⟩ := hω R k false
  refine ⟨max Ns Nt, fun n hn => ⟨?_, ?_⟩⟩
  -- The terminal floor and its offset select a source-box cell.
  · intro p hp hgap
    have ha := source_floor_anchor hR.le hp
    have hs' := hs n ((le_max_left _ _).trans hn) _ ha hgap p.2 hz
    have hu : p.1.2.2.2 - (⌊p.1.2.2.2⌋ : ℤ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one p.1.2.2.2]⟩
    let f := greenGridTerminalSlice (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
      (⌊p.1.2.2.2⌋ : ℤ) p.2
    have hf (u : ℝ) : 0 < f u := hz ⟨(p.1.1, p.1.2.1, p.1.2.2.1,
      ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) + u), by change p.1.1 ≤ p.1.2.2.1; exact p.2.le⟩
    have hi := grid_cell_increment_le_sup f hf hu
    simp only [↓reduceIte] at hs'
    have he : ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) + (p.1.2.2.2 - ((⌊p.1.2.2.2⌋ : ℤ) : ℝ)) = p.1.2.2.2 := by ring
    simp only [f, greenGridTerminalSlice, ContinuousMap.coe_mk,
      he, add_zero] at hi
    exact (hi.trans hs').trans (mul_le_mul_of_nonneg_right hk.le (by positivity))
  -- The source floor and its offset select a terminal-box cell.
  · intro p hp hgap
    have ha := terminal_floor_anchor hR.le hp
    have ht' := ht n ((le_max_right _ _).trans hn) _ ha hgap p.2 hz
    have hu : p.1.2.1 - (⌊p.1.2.1⌋ : ℤ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one p.1.2.1]⟩
    let f := greenGridSourceSlice (Z ω) p.1.1 (⌊p.1.2.1⌋ : ℤ) p.1.2.2.1 p.1.2.2.2 p.2
    have hf (u : ℝ) : 0 < f u := hz ⟨(p.1.1, ((⌊p.1.2.1⌋ : ℤ) : ℝ) + u,
      p.1.2.2.1, p.1.2.2.2), by change p.1.1 ≤ p.1.2.2.1; exact p.2.le⟩
    have hi := grid_cell_increment_le_sup f hf hu
    simp only [Bool.false_eq_true, ↓reduceIte] at ht'
    have he : ((⌊p.1.2.1⌋ : ℤ) : ℝ) + (p.1.2.1 - ((⌊p.1.2.1⌋ : ℤ) : ℝ)) = p.1.2.1 := by ring
    simp only [f, greenGridSourceSlice, ContinuousMap.coe_mk,
      he, add_zero] at hi
    exact (hi.trans ht').trans (mul_le_mul_of_nonneg_right hk.le (by positivity))

private theorem grid_floor_abs_le {x B : ℝ} {n : ℕ+}
    (hx : |x| ≤ B * (n : ℝ)) :
    |((⌊x⌋ : ℤ) : ℝ)| ≤ (B + 1) * (n : ℝ) := by
  -- Downward rounding changes the coordinate by less than one.
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
  have hfloor := Int.floor_le x
  have hfloor' := Int.lt_floor_add_one x
  have hx' := abs_le.mp hx
  apply abs_le.mpr
  constructor <;> nlinarith only [hn, hfloor, hfloor', hx'.1, hx'.2]

private theorem grid_expanding_mem (n : ℕ+) (B s x t y : ℝ) (hst : s ≤ t)
    (hs : |s| ≤ B * (n : ℝ)) (hx : |x| ≤ B * (n : ℝ))
    (ht : |t| ≤ B * (n : ℝ)) (hy : |y| ≤ B * (n : ℝ)) :
    (⟨(s, x, t, y), hst⟩ : GreensCDRP.timeOrderedQuadruples) ∈ greenExpandingBox B n := by
  -- Convert absolute-coordinate bounds to the closed intervals of the box.
  exact ⟨hst, abs_le.mp hs, abs_le.mp ht, abs_le.mp hx, abs_le.mp hy⟩

/-- `green_bounded_gap_log_eventually_lt` controls both values of each
within-cell log increment uniformly in a fixed expanding box. -/
theorem green_grid_short_cell_control
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ B ε : ℝ, 0 < B → 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
        ∀ p : GreensCDRP.strictTimeOrderedQuadruples,
          |p.1.1| ≤ B * (n : ℝ) → |p.1.2.1| ≤ B * (n : ℝ) →
          |p.1.2.2.1| ≤ B * (n : ℝ) → |p.1.2.2.2| ≤ B * (n : ℝ) →
          p.1.2.2.1 - p.1.1 ≤ 1 →
          |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) -
           Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) p.2.le)| ≤ ε * (n : ℝ) ∧
          |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) -
           Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 ((⌊p.1.2.1⌋ : ℤ) : ℝ) p.1.2.2.1 p.1.2.2.2 p.2.le)| ≤ ε * (n : ℝ) := by
  filter_upwards [green_bounded_gap_log_eventually_lt P W hW Z hZ] with ω hω
  obtain ⟨_, hω⟩ := hω
  intro B ε hB hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω (B + 1) (by linarith) 1 (by norm_num)
    (ε / 2) (by positivity))
  refine ⟨(N : ℕ), fun n hn p hs hx ht hy hgap => ?_⟩
  have hn' : N ≤ n := by exact_mod_cast hn
  have hbound := hN n hn'
  have hmul : B * (n : ℝ) ≤ (B + 1) * (n : ℝ) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpoint := grid_expanding_mem n (B + 1) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le
    (hs.trans hmul) (hx.trans hmul) (ht.trans hmul) (hy.trans hmul)
  have hsource := grid_expanding_mem n (B + 1) p.1.1 p.1.2.1 p.1.2.2.1
    ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) p.2.le (hs.trans hmul) (hx.trans hmul)
    (ht.trans hmul) (grid_floor_abs_le hy)
  have hterminal := grid_expanding_mem n (B + 1) p.1.1 ((⌊p.1.2.1⌋ : ℤ) : ℝ)
    p.1.2.2.1 p.1.2.2.2 p.2.le (hs.trans hmul) (grid_floor_abs_le hx)
    (ht.trans hmul) (hy.trans hmul)
  -- Bound both logarithms, including the two floor points, in the enlarged box.
  have h₁ := hbound ⟨⟨p.1, by change p.1.1 ≤ p.1.2.2.1; exact p.2.le⟩, hpoint⟩ hgap
  have h₂ := hbound ⟨⟨(p.1.1, p.1.2.1, p.1.2.2.1,
    ((⌊p.1.2.2.2⌋ : ℤ) : ℝ)), by change p.1.1 ≤ p.1.2.2.1; exact p.2.le⟩, hsource⟩ hgap
  have h₃ := hbound ⟨⟨(p.1.1, ((⌊p.1.2.1⌋ : ℤ) : ℝ), p.1.2.2.1,
    p.1.2.2.2), by change p.1.1 ≤ p.1.2.2.1; exact p.2.le⟩, hterminal⟩ hgap
  change |Real.log (GreensCDRP.normalizedGreen (Z ω) 1 _ _ _ _ p.2.le)| < _ at h₁ h₂ h₃
  constructor <;> apply le_trans (abs_sub _ _) <;> linarith

/-- Under the literal reference oscillation tail, `green_grid_long_cell_control`
and `green_grid_short_cell_control` give the within-cell estimate in both exact
`lm:Z-grid` boxes, simultaneously for all free radii and tolerances. -/
theorem green_grid_cell_control
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (S T V : ℕ+ → Set ℝ) (C δ : ℝ) (hC : 0 < C)
    (hcount : green_grid_polynomial_count S T V C δ)
    (htail : ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ)))) :
    ∀ᵐ ω ∂P, green_positive (Z ω) ∧ ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
        (∀ p ∈ greenSourceGridBox S T V C M δ n,
          |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) -
           Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 ((⌊p.1.2.2.2⌋ : ℤ) : ℝ) p.2.le)| ≤ ε * (n : ℝ)) ∧
        (∀ p ∈ greenTerminalGridBox S T V C M δ n,
          |Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.le) -
           Real.log (GreensCDRP.normalizedGreen (Z ω) 1
            p.1.1 ((⌊p.1.2.1⌋ : ℤ) : ℝ) p.1.2.2.1 p.1.2.2.2 p.2.le)| ≤ ε * (n : ℝ)) := by
  -- Intersect the long-duration anchor event with the bounded-gap event.
  filter_upwards [green_grid_long_cell_control P W hW Z hZ S T V C δ hcount htail,
    green_grid_short_cell_control P W hW Z hZ] with ω hlong hshort
  obtain ⟨hz, hlong⟩ := hlong
  refine ⟨hz, fun M ε hM hε => ?_⟩
  obtain ⟨NL, hNL⟩ := hlong M ε hM hε
  obtain ⟨NS, hNS⟩ := hshort (C + M) ε (by linarith) hε
  refine ⟨max NL NS, fun n hn => ⟨?_, ?_⟩⟩
  · intro p hp
    by_cases hgap : 1 ≤ p.1.2.2.1 - p.1.1
    · exact (hNL n ((le_max_left _ _).trans hn)).1 p hp hgap
    · -- The original source box lies in the larger common coordinate box.
      obtain ⟨_, _, _, ⟨_, hs, ht, hx, _⟩, _, hy⟩ := hp
      have hCM : C * (n : ℝ) ≤ (C + M) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hMC : M * (n : ℝ) ≤ (C + M) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact (hNS n ((le_max_right _ _).trans hn) p
        ((abs_le.mpr hs).trans hCM) ((abs_le.mpr hx).trans hCM)
        ((abs_le.mpr ht).trans hCM) (hy.trans hMC) (le_of_not_ge hgap)).1
  · intro p hp
    by_cases hgap : 1 ≤ p.1.2.2.1 - p.1.1
    · exact (hNL n ((le_max_left _ _).trans hn)).2 p hp hgap
    · -- The terminal box has the same time bounds and the other fixed spatial coordinate.
      obtain ⟨_, _, _, ⟨_, hs, ht, hy, _⟩, _, hx⟩ := hp
      have hCM : C * (n : ℝ) ≤ (C + M) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hMC : M * (n : ℝ) ≤ (C + M) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact (hNS n ((le_max_right _ _).trans hn) p
        ((abs_le.mpr hs).trans hCM) (hx.trans hMC)
        ((abs_le.mpr ht).trans hCM) ((abs_le.mpr hy).trans hCM) (le_of_not_ge hgap)).2

end KPZErgodicity

end
