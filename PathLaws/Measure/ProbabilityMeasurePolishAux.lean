module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.MetricSpace.Polish

/-! Tightness of Cauchy sequences for the Lévy–Prokhorov metric. -/

@[expose] public section

open MeasureTheory Metric Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PathLaws

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- In the Cauchy-sequence proof of Prokhorov completeness, every fixed neighborhood radius
admits a compact set whose neighborhood carries uniformly almost all the mass.
Standard helper for task `KM-GEN-PMPOLISH`, using
`MeasureTheory.isTightMeasureSet_singleton` and
`MeasureTheory.left_measure_le_of_levyProkhorovEDist_lt`. -/
theorem exists_isCompact_uniform_thickening_of_cauchySeq
    (u : ℕ → LevyProkhorov (ProbabilityMeasure X)) (hu : CauchySeq u)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧
      ∀ n, (u n).toMeasure.toMeasure (thickening r K)ᶜ ≤ ENNReal.ofReal ε := by
  classical
  -- Choose a Cauchy tail with both displacement and mass error sufficiently small.
  let c := min r (ε / 2)
  have hc : 0 < c := lt_min hr (half_pos hε)
  have hcr : c ≤ r := min_le_left _ _
  have hcε : c + c ≤ ε := by
    have := min_le_right r (ε / 2)
    dsimp [c]
    linarith only [this]
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal c)
    (ENNReal.ofReal_pos.mpr hc)
  -- Include the finitely many initial measures and the reference measure of the tail.
  have hcompact (n : ℕ) : ∃ K : Set X, IsCompact K ∧
      (u n).toMeasure.toMeasure Kᶜ ≤ ENNReal.ofReal c := by
    obtain ⟨K, hK, hm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (u n).toMeasure.toMeasure))
      (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)
    exact ⟨K, hK, hm _ (mem_singleton _)⟩
  choose K hK hm using hcompact
  let L := ⋃ n ∈ Iic N, K n
  have hL : IsCompact L := (finite_Iic N).isCompact_biUnion (fun n _ => hK n)
  have hKL (n : ℕ) (hn : n ≤ N) : K n ⊆ L :=
    subset_biUnion_of_mem (mem_Iic.mpr hn)
  refine ⟨L, hL, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact (measure_mono (compl_subset_compl.mpr
      ((hKL n hn).trans (self_subset_thickening hr L)))).trans
      ((hm n).trans (ENNReal.ofReal_le_ofReal (by linarith only [hcε, hc])))
  · -- Transfer the reference compact's mass through the Lévy–Prokhorov inequality.
    have hdist : levyProkhorovEDist (u n).toMeasure.toMeasure
        (u N).toMeasure.toMeasure < ENNReal.ofReal c := hN n (by omega) N le_rfl
    have hsubset : thickening c (thickening r L)ᶜ ⊆ (K N)ᶜ := by
      apply (thickening_subset_of_subset c
        (compl_subset_compl.mpr ((thickening_subset_of_subset c (hKL N le_rfl)).trans
          (thickening_mono hcr L)))).trans
      exact thickening_compl_thickening_self_subset_compl c (K N)
    have hbound := left_measure_le_of_levyProkhorovEDist_lt hdist
      (isOpen_thickening (δ := r) (E := L)).isClosed_compl.measurableSet
    rw [ENNReal.toReal_ofReal hc.le] at hbound
    calc
      (u n).toMeasure.toMeasure (thickening r L)ᶜ
          ≤ (u N).toMeasure.toMeasure (thickening c (thickening r L)ᶜ) +
            ENNReal.ofReal c := hbound
      _ ≤ ENNReal.ofReal c + ENNReal.ofReal c :=
        add_le_add ((measure_mono hsubset).trans (hm N)) le_rfl
      _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hc.le hc.le]
        exact ENNReal.ofReal_le_ofReal hcε

/-- A Lévy–Prokhorov Cauchy sequence on a complete separable metric space is tight.
Standard helper for task `KM-GEN-PMPOLISH`, using
`PathLaws.exists_isCompact_uniform_thickening_of_cauchySeq` and
`MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le`
for the tightness step in the standard proof of Prokhorov completeness. -/
theorem isTightMeasureSet_range_of_cauchySeq
    (u : ℕ → LevyProkhorov (ProbabilityMeasure X)) (hu : CauchySeq u) :
    IsTightMeasureSet (range (fun n => (u n).toMeasure.toMeasure)) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨a, ha, haε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have ha' : 0 < a := ENNReal.coe_pos.mp ha
  let e : ℕ → ℝ≥0 := fun m => (a / 2) * (2⁻¹) ^ m
  have he (m : ℕ) : 0 < e m := mul_pos (half_pos ha') (pow_pos (by norm_num) _)
  obtain ⟨r, -, hr, hrtend⟩ : ∃ r : ℕ → ℝ,
      StrictAnti r ∧ (∀ m, 0 < r m) ∧ Tendsto r atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  -- At each scale, cover almost all the mass by a neighborhood of a compact set.
  have hcompact (m : ℕ) : ∃ K : Set X, IsCompact K ∧
      ∀ n, (u n).toMeasure.toMeasure (thickening (r m) K)ᶜ ≤ (e m : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using
      exists_isCompact_uniform_thickening_of_cauchySeq u hu (r m) (e m) (hr m) (he m)
  choose K hK hm using hcompact
  let L := ⋂ m, cthickening (r m) (K m)
  have hclosed : IsClosed L := isClosed_iInter (fun _ => isClosed_cthickening)
  -- Shrinking neighborhoods of compact sets make the closed intersection totally bounded.
  have htb : TotallyBounded L := by
    apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨m, hmδ⟩ := (hrtend.eventually (gt_mem_nhds (half_pos hδ))).exists
    obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp (hK m).totallyBounded
      (δ / 2) (half_pos hδ)
    refine ⟨t, ht, fun x hx => ?_⟩
    have hxK : x ∈ cthickening (r m) (K m) := mem_iInter.mp hx m
    rw [(hK m).cthickening_eq_biUnion_closedBall (hr m).le] at hxK
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hxK
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    exact (dist_triangle x y z).trans_lt
      (by have hxy' : dist x y ≤ r m := hxy
          have hyz' : dist y z < δ / 2 := hyz
          linarith only [hxy', hyz', hmδ])
  refine ⟨L, htb.isCompact_of_isClosed hclosed, ?_⟩
  rintro _ ⟨n, rfl⟩
  -- The complement is a union with a summable geometric bound on its mass.
  calc
    (u n).toMeasure.toMeasure Lᶜ
        = (u n).toMeasure.toMeasure (⋃ m, (cthickening (r m) (K m))ᶜ) := by
          simp only [L, compl_iInter]
    _ ≤ ∑' m, (u n).toMeasure.toMeasure (cthickening (r m) (K m))ᶜ := measure_iUnion_le _
    _ ≤ ∑' m, (e m : ℝ≥0∞) := ENNReal.tsum_le_tsum (fun m =>
      (measure_mono (compl_subset_compl.mpr (thickening_subset_cthickening _ _))).trans
        (hm m n))
    _ = (a : ℝ≥0∞) := by
      simp only [e, ENNReal.coe_mul,
        ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_pow,
        ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat,
        ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric_two]
      exact ENNReal.div_mul_cancel (a := 2) (by norm_num) (by norm_num)
    _ ≤ ε := haε.le

end PathLaws
