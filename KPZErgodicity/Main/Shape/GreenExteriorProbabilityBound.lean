module

public import KPZErgodicity.Main.Shape.GreenExteriorExpectation
public import KPZErgodicity.Main.Shape.GreenExteriorCellBorelCantelli
import KPZErgodicity.Main.Shape.CghSpatialShift

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal

/-- A fixed exterior radius absorbs a prescribed quadratic exponential rate
in the cell estimate of `green_exterior_cell_mass_expectation_le` (aux0001, KE38). -/
theorem green_exterior_choose_radius (C A c : ℝ) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ M : ℕ, 0 < M ∧ C + 2 < (M : ℝ) ∧
      A + 1 ≤ c * ((M : ℝ) - C - 2) ^ 2 := by
  -- Choose a radius whose excess is at least one and dominates the rate ratio.
  obtain ⟨M, hM⟩ := exists_nat_gt (C + 3 + (A + 1) / c)
  have hratio : 0 ≤ (A + 1) / c := by positivity
  have hexcess : 1 ≤ (M : ℝ) - C - 2 := by linarith
  have hlinear : A + 1 ≤ c * ((M : ℝ) - C - 2) := by
    have hdiv := (div_le_iff₀ hc).mp (show (A + 1) / c ≤ (M : ℝ) - C - 2 by linarith)
    nlinarith only [hdiv]
  have hsquare : (M : ℝ) - C - 2 ≤ ((M : ℝ) - C - 2) ^ 2 := by
    nlinarith only [hexcess, sq_nonneg ((M : ℝ) - C - 2 - 1)]
  have hpos : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  exact ⟨M, hpos, by linarith, hlinear.trans (mul_le_mul_of_nonneg_left hsquare hc.le)⟩

/-- The cutoff in `green_exterior_cell_mass_expectation_le` retains the
chosen quadratic rate at every positive scale (aux0001, KE38). -/
theorem green_exterior_cutoff_rate (C A c M n : ℝ) (hc : 0 ≤ c)
    (hn : 1 ≤ n) (hM : C + 2 ≤ M)
    (hrate : A + 1 ≤ c * (M - C - 2) ^ 2) :
    0 ≤ (M - C) * n - 2 ∧
      (A + 1) * n ^ 2 ≤ c * ((M - C) * n - 2) ^ 2 := by
  -- The two rounding units cost at most two units per scale.
  have he : 0 ≤ M - C - 2 := by linarith
  have hsmall : 0 ≤ (M - C - 2) * n := mul_nonneg he (by linarith)
  have hcompare : (M - C - 2) * n ≤ (M - C) * n - 2 := by nlinarith only [hn]
  have hsquare : ((M - C - 2) * n) ^ 2 ≤ ((M - C) * n - 2) ^ 2 :=
    (sq_le_sq₀ hsmall (hsmall.trans hcompare)).2 hcompare
  -- Multiply the radius inequality by the square of the scale.
  have hscaled := mul_le_mul_of_nonneg_right hrate (sq_nonneg n)
  constructor
  · exact hsmall.trans hcompare
  · calc
      (A + 1) * n ^ 2 ≤ (c * (M - C - 2) ^ 2) * n ^ 2 := hscaled
      _ = c * (((M - C - 2) * n) ^ 2) := by ring
      _ ≤ c * ((M - C) * n - 2) ^ 2 := mul_le_mul_of_nonneg_left hsquare hc

-- Uniform finite-cell control at one fixed endpoint radius, from aux0001 and KE38.
private theorem green_exterior_fixed_radius_cells
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (C : ℝ) (hC : 0 < C) :
    ∃ M : ℕ, 0 < M ∧ ∃ D : ℕ, 4 * C + 3 < (D : ℝ) ∧
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        ∀ q ∈ (greenExteriorCellRange D n).product
          ((greenExteriorCellRange D n).product
            ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))),
        let a : ℝ := (q.1 : ℝ) / 4
        let b : ℝ := (q.2.1 : ℝ) / 4
        let d : ℝ := C * ((n + 1 : ℕ) : ℝ) + 1
        1 / 4 ≤ b - a → |(q.2.2.1 : ℝ)| ≤ d → |(q.2.2.2 : ℝ)| ≤ d →
        ∀ hab : a < b,
          greenExteriorCellMass Z a b q.2.2.1 q.2.2.2
              ((M : ℝ) * ((n + 1 : ℕ) : ℝ) - 1) hab ω <
            ENNReal.ofReal (Real.exp (-(2 * C ^ 2 + C + 1) *
              (((n + 1 : ℕ) : ℝ) ^ 2))) := by
  classical
  -- Choose the exponential threshold and a cutoff with one unit of rate to spare.
  let A : ℝ := 2 * C ^ 2 + C + 1
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨c, hc, K, hK, hmass⟩ := green_exterior_cell_mass_expectation_le P W hW Z hZ
  obtain ⟨M, hM, hMC, hrate⟩ := green_exterior_choose_radius C A c hC.le hA.le hc
  obtain ⟨D, hD⟩ := exists_nat_gt (4 * C + 3)
  have hDpos : 0 < D := by exact_mod_cast (show (0 : ℝ) < D by linarith)
  let valid (n : ℕ) (q : ℤ × (ℤ × (ℤ × ℤ))) : Prop :=
    1 / 4 ≤ (q.2.1 : ℝ) / 4 - (q.1 : ℝ) / 4 ∧
    |(q.2.2.1 : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) + 1 ∧
    |(q.2.2.2 : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) + 1
  let X (n : ℕ) (q : ℤ × (ℤ × (ℤ × ℤ))) (ω : Ω) : ℝ≥0∞ :=
    if h : valid n q then
      greenExteriorCellMass Z ((q.1 : ℝ) / 4) ((q.2.1 : ℝ) / 4)
        q.2.2.1 q.2.2.2
        ((C * ((n + 1 : ℕ) : ℝ) + 1) +
          (((M : ℝ) - C) * ((n + 1 : ℕ) : ℝ) - 2)) (by dsimp [valid] at h; linarith [h.1]) ω
    else 0
  have hmeas : ∀ n q, q ∈ (greenExteriorCellRange D n).product
      ((greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))) →
      AEMeasurable (X n q) P := by
    intro n q _
    dsimp only [X]
    split
    · exact (measurable_greenExteriorCellMass P W hW Z hZ _ _ _ _ _ _).aemeasurable
    · exact aemeasurable_const
  -- Apply the uniform expectation estimate on valid cells. Invalid cells have zero mass.
  have hbound : ∀ n q, q ∈ (greenExteriorCellRange D n).product
      ((greenExteriorCellRange D n).product
        ((greenExteriorCellRange D n).product (greenExteriorCellRange D n))) →
      ∫⁻ ω, X n q ω ∂P ≤ K * ENNReal.ofReal
        (Real.exp (-(A + 1) * ((n + 1 : ℝ) ^ 2))) := by
    intro n q _
    have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hr := green_exterior_cutoff_rate C A c M ((n + 1 : ℕ) : ℝ)
      hc.le hn hMC.le hrate
    by_cases hv : valid n q
    · have hv' := hv
      dsimp only [valid] at hv'
      have hd : 0 ≤ C * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hm := hmass ((q.1 : ℝ) / 4) ((q.2.1 : ℝ) / 4)
        q.2.2.1 q.2.2.2 (C * ((n + 1 : ℕ) : ℝ) + 1)
        (((M : ℝ) - C) * ((n + 1 : ℕ) : ℝ) - 2)
        hv'.1 hd hr.1 hv'.2.1 hv'.2.2 (by linarith [hv'.1])
      calc
        ∫⁻ ω, X n q ω ∂P ≤ K * ENNReal.ofReal
            (Real.exp (-c * (((M : ℝ) - C) * ((n + 1 : ℕ) : ℝ) - 2) ^ 2)) := by
              simpa only [X, dite_eq_left hv] using hm
        _ ≤ K * ENNReal.ofReal (Real.exp (-(A + 1) * ((n + 1 : ℝ) ^ 2))) := by
          apply mul_le_mul_right
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          push_cast at hr ⊢
          nlinarith only [hr.2]
    · simp only [X, dite_eq_right hv, lintegral_zero, zero_le]
  -- Markov and Borel–Cantelli apply to the finite carrier of valid and zero cells.
  have hevent := green_exterior_cells_eventually_below P D hDpos K hK (A + 1) A
    hA (by linarith) X hmeas hbound
  refine ⟨M, hM, D, hD, ?_⟩
  filter_upwards [hevent] with ω hω
  filter_upwards [hω] with n hn q hq
  dsimp only
  intro hgap hm hm' hab
  have hv : valid n q := ⟨hgap, hm, hm'⟩
  have hcut : C * ((n + 1 : ℕ) : ℝ) + 1 +
      (((M : ℝ) - C) * ((n + 1 : ℕ) : ℝ) - 2) =
      (M : ℝ) * ((n + 1 : ℕ) : ℝ) - 1 := by ring
  have h := hn q hq
  simp only [X, dite_eq_left hv, hcut] at h
  simpa only [A, Nat.cast_add, Nat.cast_one] using h

-- The physical three-kernel product is bounded by its cell mass (aux0001, KE38).
private theorem green_exterior_integral_le_cell
    {Ω : Type*} (Z : GreensCDRP.NormalizedGreenField Ω) (ω : Ω)
    (hz : green_positive (Z ω)) (M : ℕ) (hM : 0 < M) (n : ℕ+)
    (s x a b t y m m' : ℝ) (hsa : s < a) (hab : a < b) (hbt : b < t)
    (hs : s ∈ Set.Icc (a - 1 / 2) (a - 1 / 4))
    (hx : x ∈ Set.Icc m (m + 1))
    (ht : t ∈ Set.Icc (b + 1 / 4) (b + 1 / 2))
    (hy : y ∈ Set.Icc m' (m' + 1)) :
    (∫⁻ p in ⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
        max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
      Set.Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ
        Set.Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1),
      ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
        GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
        GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume)) ≤
      greenExteriorCellMass Z a b m m' ((M : ℝ) * (n : ℝ) - 1) hab ω := by
  let e : GreenEarlyEndpoints a m := ⟨(s, x), hs, hx⟩
  let l : GreenLateEndpoints b m' := ⟨(t, y), ht, hy⟩
  -- Each actual connector lies below the corresponding endpoint supremum.
  have hpoint (p : ℝ × ℝ) :
      ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
        GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
        GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ≤
      greenEarlySup Z a m ω p.1 *
        ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) *
        greenLateSup Z b m' ω p.2 := by
    have hlate := green_late_le_sup Z b m' ω p.2 l
    have hearly := green_early_le_sup Z a m ω p.1 e
    have hpos1 : 0 ≤ GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt := by
      dsimp [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
      exact mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hbt) _).le
        (hz ⟨(b, p.2, t, y), hbt.le⟩).le
    have hpos2 : 0 ≤ GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa := by
      dsimp [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
      exact mul_nonneg (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hsa) _).le
        (hz ⟨(s, x, a, p.1), hsa.le⟩).le
    rw [ENNReal.ofReal_mul (mul_nonneg hpos1 hpos2), ENNReal.ofReal_mul hpos1]
    calc
      _ = ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa) *
          ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) *
          ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt) := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' hearly le_rfl) hlate
  -- The exterior union lies in the square complement used by the cell mass.
  calc
    _ ≤ ∫⁻ p in (Set.Icc (-((M : ℝ) * (n : ℝ) - 1)) ((M : ℝ) * (n : ℝ) - 1) ×ˢ
        Set.Icc (-((M : ℝ) * (n : ℝ) - 1)) ((M : ℝ) * (n : ℝ) - 1))ᶜ,
        ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
          GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume) :=
      lintegral_mono_set (green_upper_exterior_union_outside M hM n)
    _ ≤ _ := lintegral_mono hpoint

-- The rounded cells control actual endpoints at one fixed radius (aux0001, KE38).
private theorem green_exterior_fixed_radius
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (C : ℝ) (hC : 0 < C) :
    ∃ M : ℕ, 0 < M ∧ ∀ᵐ ω ∂P, ∀ _ : green_positive (Z ω),
      ∀ᶠ n : ℕ+ in atTop, ∀ s t x y : ℝ,
        |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) →
        |x| ≤ C * (n : ℝ) → |y| ≤ C * (n : ℝ) → 1 < t - s →
        let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ (hsa : s < a) (hbt : b < t) (hab : a < b),
        (∫⁻ p in ⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
            max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
          Set.Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ
            Set.Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1),
          ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
            GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
            GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (Real.exp (-(y-x)^2/(2*(t-s))-(b-a)/24)) := by
  obtain ⟨M, hM, D, hD, hevent⟩ := green_exterior_fixed_radius_cells P W hW Z hZ C hC
  refine ⟨M, hM, ?_⟩
  filter_upwards [hevent] with ω hω
  intro hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (⟨N + 1, by omega⟩ : ℕ+)] with n hn
  intro s t x y hs ht hx hy hst
  dsimp only
  intro hsa hbt hab
  let j : ℕ := (n : ℕ) - 1
  have hj : j + 1 = (n : ℕ) := by have hp := n.pos; dsimp [j]; omega
  have hjN : N ≤ j := by change N + 1 ≤ (n : ℕ) at hn; dsimp [j]; omega
  let q : ℤ × (ℤ × (ℤ × ℤ)) :=
    (⌈4 * s⌉ + 1, ⌊4 * t⌋ - 1, ⌊x⌋, ⌊y⌋)
  -- Rounding places the endpoint tuple in the finite carrier with valid centers.
  have hq : q ∈ (greenExteriorCellRange D j).product
      ((greenExteriorCellRange D j).product
        ((greenExteriorCellRange D j).product (greenExteriorCellRange D j))) := by
    apply greenExteriorRoundedIndices_mem C hC D hD j s x t y <;>
      simpa only [hj] using ‹_›
  have hgeom := green_exterior_upper_indices C hC D hD n s x t y hs hx ht hy hst
  have hrect := green_upper_cut_rectangles n s x t y hst
  have hc : greenExteriorCellMass Z ((q.1 : ℝ) / 4) ((q.2.1 : ℝ) / 4)
      q.2.2.1 q.2.2.2 ((M : ℝ) * (n : ℝ) - 1) hab ω <
      ENNReal.ofReal (Real.exp (-(2 * C ^ 2 + C + 1) * (n : ℝ) ^ 2)) := by
    have hh := hN j hjN q hq hrect.2.2.2.2
      (by simpa only [hj] using hgeom.2.2.2.2.1)
      (by simpa only [hj] using hgeom.2.2.2.2.2) hab
    simpa only [hj] using hh
  have hsrect : s ∈ Set.Icc (((q.1 : ℝ) / 4) - 1 / 2) (((q.1 : ℝ) / 4) - 1 / 4) := by
    convert hrect.1 using 1; simp only [q, Int.cast_sub, Int.cast_ofNat]; ring_nf
  have htrect : t ∈ Set.Icc (((q.2.1 : ℝ) / 4) + 1 / 4) (((q.2.1 : ℝ) / 4) + 1 / 2) := by
    convert hrect.2.1 using 1; simp only [q, Int.cast_add, Int.cast_ofNat]; ring_nf
  -- The physical integral is bounded by the cell, then by the actual endpoint threshold.
  have hp := green_exterior_integral_le_cell Z ω hz M hM n s x
    ((q.1 : ℝ) / 4) ((q.2.1 : ℝ) / 4) t y q.2.2.1 q.2.2.2
    hsa hab hbt hsrect hrect.2.2.1 htrect hrect.2.2.2.1
  have hexp := (green_upper_exterior_exponential_comparison C hC n s x t y
    ((q.1 : ℝ) / 4) ((q.2.1 : ℝ) / 4) hs ht hx hy hst
    ⟨hsa.le, hab.le, hbt.le⟩).2
  exact (hp.trans hc.le).trans hexp

/-- The CDRP exterior integral obeys the actual endpoint exponential bound
simultaneously for all expanding boxes, by the cell estimate in aux0001 and KE38. -/
theorem green_exterior_probability_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ C : ℝ, 0 < C →
      ∃ M : ℕ, 0 < M ∧ ∀ᶠ n : ℕ+ in atTop, ∀ s t x y : ℝ,
        |s| ≤ C * (n : ℝ) → |t| ≤ C * (n : ℝ) →
        |x| ≤ C * (n : ℝ) → |y| ≤ C * (n : ℝ) → 1 < t - s →
        let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ (hsa : s < a) (hbt : b < t) (hab : a < b),
        (∫⁻ p in ⋃ ij : {ij : ℤ × ℤ // (M : ℝ) * (n : ℝ) <
            max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
          Set.Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ
            Set.Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1),
          ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
            GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
            GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (Real.exp (-(y-x)^2/(2*(t-s))-(b-a)/24)) := by
  classical
  -- Choose one cutoff for each positive integer radius and intersect their events.
  have hfixed (k : ℕ) := green_exterior_fixed_radius P W hW Z hZ ((k : ℝ) + 1) (by positivity)
  choose M hM hevent using hfixed
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ hz : green_positive (Z ω),
      ∀ᶠ n : ℕ+ in atTop, ∀ s t x y : ℝ,
        |s| ≤ ((k : ℝ) + 1) * (n : ℝ) → |t| ≤ ((k : ℝ) + 1) * (n : ℝ) →
        |x| ≤ ((k : ℝ) + 1) * (n : ℝ) → |y| ≤ ((k : ℝ) + 1) * (n : ℝ) →
        1 < t - s →
        let a : ℝ := (↑(⌈4 * s⌉ + 1 : ℤ) : ℝ) / 4
        let b : ℝ := (↑(⌊4 * t⌋ - 1 : ℤ) : ℝ) / 4
        ∀ (hsa : s < a) (hbt : b < t) (hab : a < b),
        (∫⁻ p in ⋃ ij : {ij : ℤ × ℤ // ((M k) : ℝ) * (n : ℝ) <
            max |(ij.1 : ℝ)| |(ij.2 : ℝ)|},
          Set.Icc (ij.1.1 : ℝ) ((ij.1.1 : ℝ) + 1) ×ˢ
            Set.Icc (ij.1.2 : ℝ) ((ij.1.2 : ℝ) + 1),
          ENNReal.ofReal (GreensCDRP.greenFunction (Z ω) 1 b p.2 t y hbt *
            GreensCDRP.greenFunction (Z ω) 1 s x a p.1 hsa *
            GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab) ∂(volume.prod volume)) ≤
          ENNReal.ofReal (Real.exp (-(y-x)^2/(2*(t-s))-(b-a)/24)) := by
    exact ae_all_iff.2 hevent
  filter_upwards [hall, cgh_green_positive_ae P W hW Z hZ] with ω hω hz
  intro C hC
  obtain ⟨k, hk⟩ := exists_nat_gt C
  refine ⟨M k, hM k, ?_⟩
  filter_upwards [hω k hz] with n hn
  intro s t x y hs ht hx hy hst
  have hscale : C * (n : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hn s t x y (hs.trans hscale) (ht.trans hscale) (hx.trans hscale)
    (hy.trans hscale) hst

end KPZErgodicity

end
