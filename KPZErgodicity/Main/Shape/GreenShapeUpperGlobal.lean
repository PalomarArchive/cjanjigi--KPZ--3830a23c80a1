module

public import KPZErgodicity.Main.Shape.GreenShapeUpperSum

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

/-- The estimate `green-upper-global-cell-cover` extends the accepted
`green-upper-finite-cell-cover` estimate to all integer cells of the plane. -/
theorem green_upper_global_cell_cover_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y α : ℝ),
      a - s ∈ Set.Icc (1 / 4) (1 / 2) →
      t - b ∈ Set.Icc (1 / 4) (1 / 2) → 1 / 4 ≤ b - a →
      ∀ (hab : a < b),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
      let F := fun p : ℝ × ℝ =>
        GreensCDRP.heat (t - b) (y - p.2) * GreensCDRP.heat (a - s) (p.1 - x) *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
      let B := fun ij : ℤ × ℤ =>
        ((2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
          α * (b - a) - E ((ij.1 : ℝ) + 1) (ij.2 : ℝ))) *
          (∫ u in Set.Icc (ij.1 : ℝ) ((ij.1 : ℝ) + 1), Real.exp (E u (ij.2 : ℝ))) *
          (∫ w in Set.Icc (ij.2 : ℝ) ((ij.2 : ℝ) + 1), Real.exp (E ((ij.1 : ℝ) + 1) w))
      (∫⁻ p, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
        ∑' ij : ℤ × ℤ, ENNReal.ofReal (B ij) := by
  classical
  -- The finite-cover estimate and positivity hold on one common event.
  filter_upwards [green_upper_finite_cell_cover_bound_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hc hp
  intro s a b t x y α hs ht hm hab
  dsimp only
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
    GreensCDRP.heat (a - s) (p.1 - x) *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let B := fun ij : ℤ × ℤ =>
    ((2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
      α * (b - a) - E ((ij.1 : ℝ) + 1) (ij.2 : ℝ))) *
      (∫ u in Set.Icc (ij.1 : ℝ) ((ij.1 : ℝ) + 1), Real.exp (E u (ij.2 : ℝ))) *
      (∫ w in Set.Icc (ij.2 : ℝ) ((ij.2 : ℝ) + 1), Real.exp (E ((ij.1 : ℝ) + 1) w))
  let D := fun n : ℕ => Finset.Icc (-(n : ℤ)) (n : ℤ)
  let I := fun n : ℕ => (D n).image (fun i : ℤ => (i : ℝ))
  let C := fun n : ℕ => ⋃ i ∈ I n, ⋃ j ∈ I n,
    Icc i (i + 1) ×ˢ Icc j (j + 1)
  let G := fun i j : ℝ =>
    ((2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
      α * (b - a) - E (i + 1) j)) *
      (∫ u in Icc i (i + 1), Real.exp (E u j)) *
      (∫ w in Icc j (j + 1), Real.exp (E (i + 1) w))
  -- The increasing finite unions of integer cells exhaust the plane.
  have hmono : Monotone C := by
    intro m n hmn p hp
    simp only [C, mem_iUnion] at hp ⊢
    obtain ⟨i, hi, j, hj, hp⟩ := hp
    have hsub : I m ⊆ I n := by
      apply Finset.image_subset_image
      intro z hz
      simp only [D, Finset.mem_Icc] at hz ⊢
      have hn : (m : ℤ) ≤ n := by exact_mod_cast hmn
      omega
    exact ⟨i, hsub hi, j, hsub hj, hp⟩
  have hcover : (⋃ n, C n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_ge (max |⌊p.1⌋| |⌊p.2⌋| : ℤ)
    have h1 : |⌊p.1⌋| ≤ (n : ℤ) := (le_max_left _ _).trans hn
    have h2 : |⌊p.2⌋| ≤ (n : ℤ) := (le_max_right _ _).trans hn
    have hm1 : ⌊p.1⌋ ∈ D n := by
      simp only [D, Finset.mem_Icc]
      exact abs_le.mp h1
    have hm2 : ⌊p.2⌋ ∈ D n := by
      simp only [D, Finset.mem_Icc]
      exact abs_le.mp h2
    simp only [mem_iUnion, C]
    refine ⟨n, (⌊p.1⌋ : ℝ), Finset.mem_image.mpr ⟨_, hm1, rfl⟩,
      (⌊p.2⌋ : ℝ), Finset.mem_image.mpr ⟨_, hm2, rfl⟩, ?_⟩
    exact ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
      ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩
  have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
    have hts : 0 < t - b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1
    have has : 0 < a - s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hs.1
    exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos hts _)
      (GreensCDRP.HeatKernel.heat_pos has _))
      (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
        (hp.1 ⟨(a, p.1, b, p.2), hab.le⟩))).le
  -- Convert finite-cover integrals and nonnegative weights to extended reals.
  have hG (i j : ℝ) : 0 ≤ G i j := by
    dsimp [G]
    positivity
  have hfinite (n : ℕ) :
      (∫⁻ p in C n, ENNReal.ofReal (F p) ∂(volume.prod volume)) ≤
        ∑' ij : ℤ × ℤ, ENNReal.ofReal (B ij) := by
    have h := hc s a b t x y α hs ht hm hab (I n) (I n)
    have hreal : (∫ p in C n, F p ∂(volume.prod volume)) ≤
        ∑ i ∈ I n, ∑ j ∈ I n, G i j := h.2.2
    calc
      _ = ENNReal.ofReal (∫ p in C n, F p ∂(volume.prod volume)) :=
        (ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall hnonneg)).symm
      _ ≤ ENNReal.ofReal (∑ i ∈ I n, ∑ j ∈ I n, G i j) := ENNReal.ofReal_le_ofReal hreal
      _ = ∑ i ∈ I n, ∑ j ∈ I n, ENNReal.ofReal (G i j) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl
          intro i _
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hG i j)]
        · intro i _
          exact Finset.sum_nonneg (fun j _ => hG i j)
      _ = ∑ ij ∈ (D n).product (D n), ENNReal.ofReal (B ij) := by
        simp only [I, Finset.sum_image (Int.cast_injective.injOn)]
        exact (Finset.sum_product (D n) (D n) (fun ij => ENNReal.ofReal (B ij))).symm
      _ ≤ _ := ENNReal.sum_le_tsum _
  -- Measure continuity from below passes the finite estimates to the plane.
  calc
    _ = ∫⁻ p in ⋃ n, C n, ENNReal.ofReal (F p) ∂(volume.prod volume) := by
      rw [hcover, Measure.restrict_univ]
    _ = ⨆ n, ∫⁻ p in C n, ENNReal.ofReal (F p) ∂(volume.prod volume) :=
      setLIntegral_iUnion_of_directed _ hmono.directed_le
    _ ≤ _ := iSup_le hfinite

end KPZErgodicity

end
