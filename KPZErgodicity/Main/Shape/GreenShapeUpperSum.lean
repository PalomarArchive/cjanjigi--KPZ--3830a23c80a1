module

public import KPZErgodicity.Main.Shape.GreenShapeUpperIntegral

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set

private theorem integral_finset_cover_le {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (s : Finset ι) (A : ι → Set X) (hi : ∀ i ∈ s, IntegrableOn f (A i) μ) :
    (∫ x in ⋃ i ∈ s, A i, f x ∂μ) ≤ ∑ i ∈ s, ∫ x in A i, f x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : IntegrableOn f (A a) μ := hi a (Finset.mem_insert_self _ _)
    have hfs : ∀ i ∈ s, IntegrableOn f (A i) μ := fun i h => hi i (Finset.mem_insert_of_mem h)
    have hfu : IntegrableOn f (⋃ i ∈ s, A i) μ := integrableOn_finset_iUnion.mpr hfs
    have hle : (∫ x in A a ∪ (⋃ i ∈ s, A i), f x ∂μ) ≤
        (∫ x in A a, f x ∂μ) + ∫ x in ⋃ i ∈ s, A i, f x ∂μ := by
      calc
        _ ≤ ∫ x, f x ∂(μ.restrict (A a) + μ.restrict (⋃ i ∈ s, A i)) :=
          integral_mono_measure (Measure.restrict_union_le _ _) (Filter.Eventually.of_forall hf)
            (integrable_add_measure.mpr ⟨hfa, hfu⟩)
        _ = _ := integral_add_measure hfa hfu
    simpa [ha] using
      hle.trans (add_le_add le_rfl (ih hfs))

/-- The estimate `green-upper-finite-cell-cover` sums the accepted
`green-upper-cell-integral` bound over a finite cover, allowing overlaps. -/
theorem green_upper_finite_cell_cover_bound_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s a b t x y α : ℝ),
      a - s ∈ Set.Icc (1 / 4) (1 / 2) →
      t - b ∈ Set.Icc (1 / 4) (1 / 2) → 1 / 4 ≤ b - a →
      ∀ (hab : a < b) (I J : Finset ℝ),
      let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
        α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
      let F := fun p : ℝ × ℝ =>
        GreensCDRP.heat (t - b) (y - p.2) * GreensCDRP.heat (a - s) (p.1 - x) *
          GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
      let C := ⋃ i ∈ I, ⋃ j ∈ J, (Set.Icc i (i + 1) ×ˢ Set.Icc j (j + 1))
      IntegrableOn F C (volume.prod volume) ∧
      (∀ i ∈ I, ∀ j ∈ J,
        IntegrableOn (fun u => Real.exp (E u j)) (Set.Icc i (i + 1)) ∧
        IntegrableOn (fun w => Real.exp (E (i + 1) w)) (Set.Icc j (j + 1))) ∧
      (∫ p in C, F p ∂(volume.prod volume)) ≤
        ∑ i ∈ I, ∑ j ∈ J,
          ((2 / Real.pi) * Real.exp (8 - (y - x) ^ 2 / (2 * (t - s)) +
            α * (b - a) - E (i + 1) j)) *
            (∫ u in Set.Icc i (i + 1), Real.exp (E u j)) *
            (∫ w in Set.Icc j (j + 1), Real.exp (E (i + 1) w)) := by
  -- The cell estimates and positivity hold on one common event.
  filter_upwards [green_upper_cell_integral_bound_ae P W hW Z hZ,
    green_lower_crossing_ae P W hW Z hZ] with ω hc hp
  intro s a b t x y α hs ht hm hab I J
  dsimp only
  let E := fun p q => Real.log (GreensCDRP.greenFunction (Z ω) 1 a p b q hab) -
    α * (b - a) + (q - p) ^ 2 / (2 * (b - a))
  let F := fun p : ℝ × ℝ => GreensCDRP.heat (t - b) (y - p.2) *
    GreensCDRP.heat (a - s) (p.1 - x) *
    GreensCDRP.greenFunction (Z ω) 1 a p.1 b p.2 hab
  let A := fun i j : ℝ => Icc i (i + 1) ×ˢ Icc j (j + 1)
  have hcell (i j : ℝ) := hc s a b t x y i j α hs ht hm hab
  have hfi (i j : ℝ) : IntegrableOn F (A i j) (volume.prod volume) := (hcell i j).1
  -- Finite unions preserve integrability, including empty covers.
  have hrow (i : ℝ) : IntegrableOn F (⋃ j ∈ J, A i j) (volume.prod volume) :=
    integrableOn_finset_iUnion.mpr (fun j _ => hfi i j)
  refine ⟨integrableOn_finset_iUnion.mpr (fun i _ => hrow i), ?_, ?_⟩
  · intro i _ j _
    exact ⟨(hcell i j).2.1, (hcell i j).2.2.1⟩
  · -- Nonnegative integrands give a cover bound even with overlaps.
    have hnonneg (p : ℝ × ℝ) : 0 ≤ F p := by
      have hts : 0 < t - b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) ht.1
      have has : 0 < a - s := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hs.1
      exact (mul_pos (mul_pos (GreensCDRP.HeatKernel.heat_pos hts _)
        (GreensCDRP.HeatKernel.heat_pos has _))
        (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
          (hp.1 ⟨(a, p.1, b, p.2), hab.le⟩))).le
    calc
      _ ≤ ∑ i ∈ I, ∫ p in ⋃ j ∈ J, A i j, F p ∂(volume.prod volume) :=
        integral_finset_cover_le _ F hnonneg I _ (fun i _ => hrow i)
      _ ≤ ∑ i ∈ I, ∑ j ∈ J, ∫ p in A i j, F p ∂(volume.prod volume) := by
        apply Finset.sum_le_sum
        intro i _
        exact integral_finset_cover_le _ F hnonneg J _ (fun j _ => hfi i j)
      -- Sum the accepted estimates cell by cell.
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact (hcell i j).2.2.2

end KPZErgodicity

end
