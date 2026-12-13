module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Order.PartialSups

/-!
# Compactly supported product tests

Finite-dimensional identification used in `prop:conv:weak`. Increasing coordinate
cutoffs identify open rectangles, and the rectangle π-system identifies the law.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped CompactlySupported BoundedContinuousFunction

namespace PathLaws

private theorem exists_monotone_compact_cutoffs {U : Set ℝ} (hU : IsOpen U) :
    ∃ f : ℕ → C_c(ℝ, ℝ),
      (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, Monotone (fun n => f n x)) ∧
      (∀ n x, x ∉ U → f n x = 0) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (U.indicator 1 x)) := by
  classical
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  -- Exhaust the open set by compact sets and apply the compact Urysohn lemma.
  have hex (n : ℕ) : ∃ f : C_c(ℝ, ℝ),
      EqOn f 1 (Subtype.val '' compactCovering U n) ∧
      tsupport f ⊆ U ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨g, hg, hgc, hgs, hgb⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen
        ((isCompact_compactCovering U n).image continuous_subtype_val) hU
        (by rintro x ⟨y, _, rfl⟩; exact y.property)
    exact ⟨⟨g, hgc⟩, hg, hgs, hgb⟩
  choose g hg hgs hgb using hex
  let f : ℕ → C_c(ℝ, ℝ) := partialSups g
  have hf_lower (n : ℕ) (x : ℝ) : 0 ≤ f n x :=
    (hgb n x).1.trans (le_partialSups g n x)
  have hf_upper (n : ℕ) (x : ℝ) : f n x ≤ 1 := by
    dsimp [f]
    rw [partialSups_apply, CompactlySupportedContinuousMap.finsetSup'_apply]
    exact Finset.sup'_le _ _ (fun i _ => (hgb i x).2)
  have hf_zero (n : ℕ) (x : ℝ) (hx : x ∉ U) : f n x = 0 := by
    apply le_antisymm _ (hf_lower n x)
    dsimp [f]
    rw [partialSups_apply, CompactlySupportedContinuousMap.finsetSup'_apply]
    apply Finset.sup'_le
    intro i _
    apply le_of_not_gt
    intro hi
    exact hx (hgs i (subset_tsupport _ hi.ne'))
  refine ⟨f, fun n x => ⟨hf_lower n x, hf_upper n x⟩,
    fun x a b hab => (partialSups g).monotone hab x, hf_zero, ?_⟩
  -- The running maxima are eventually one inside the open set and zero outside.
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨N, hN⟩ := exists_mem_compactCovering (⟨x, hx⟩ : U)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [indicator_of_mem hx, Pi.one_apply]
    symm
    apply le_antisymm (hf_upper n x)
    calc
      1 = g N x := (hg N ⟨⟨x, hx⟩, hN, rfl⟩).symm
      _ ≤ f n x := le_partialSups_of_le g hn x
  · simpa only [indicator_of_notMem hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr
        (fun n => (hf_zero n x hx).symm)

private noncomputable def compactProductTest {k : ℕ} (f : Fin k → C_c(ℝ, ℝ)) :
    (Fin k → ℝ) →ᵇ ℝ :=
  ∏ i, (f i).toBoundedContinuousFunction.compContinuous
    ⟨fun w => w i, continuous_apply i⟩

private theorem compactProductTest_apply {k : ℕ} (f : Fin k → C_c(ℝ, ℝ))
    (w : Fin k → ℝ) : compactProductTest f w = ∏ i, f i (w i) := by
  simp only [compactProductTest, BoundedContinuousFunction.prod_apply,
    BoundedContinuousFunction.compContinuous_apply,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
    ContinuousMap.coe_mk]

private theorem eq_of_compact_product_integrals {k : ℕ}
    (μ ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : Fin k → C_c(ℝ, ℝ),
      Integrable (fun w => ∏ i, f i (w i)) μ ∧
      Integrable (fun w => ∏ i, f i (w i)) ν ∧
      (∫ w, ∏ i, f i (w i) ∂μ) = ∫ w, ∏ i, f i (w i) ∂ν) : μ = ν := by
  classical
  -- Open rectangles generate the product Borel σ-algebra and form a π-system.
  let C : Fin k → Set (Set ℝ) := fun _ => {U | IsOpen U}
  have hgen : (inferInstance : MeasurableSpace (Fin k → ℝ)) =
      MeasurableSpace.generateFrom (pi univ '' pi univ C) :=
    (generateFrom_eq_pi (C := C)
      (fun _ => (BorelSpace.measurable_eq : _ = borel ℝ).symm)
      (fun i => ⟨fun _ : ℕ => univ, fun _ => by
        change IsOpen (univ : Set ℝ)
        exact isOpen_univ, iUnion_const _⟩)).symm
  have hpi : IsPiSystem (pi univ '' pi univ C) := by
    apply IsPiSystem.pi
    intro i U hU V hV _
    exact (show IsOpen U from hU).inter (show IsOpen V from hV)
  apply ext_of_generate_finite (pi univ '' pi univ C) hgen hpi _
    (by simp only [measure_univ])
  rintro _ ⟨U, hU, rfl⟩
  have hUopen (i : Fin k) : IsOpen (U i) := hU i (mem_univ i)
  -- Approximate every coordinate indicator by increasing compactly supported cutoffs.
  choose f hfb _ _ hfl using fun i => exists_monotone_compact_cutoffs (hUopen i)
  have hind (w : Fin k → ℝ) :
      (∏ i, (U i).indicator (1 : ℝ → ℝ) (w i)) = (pi univ U).indicator 1 w := by
    simpa only [Finset.coe_univ] using
      (Set.indicator_pi_one_apply (M₀ := ℝ) Finset.univ U w).symm
  have hlim (w : Fin k → ℝ) :
      Tendsto (fun n => ∏ i, f i n (w i)) atTop (𝓝 ((pi univ U).indicator 1 w)) := by
    rw [← hind w]
    exact tendsto_finsetProd Finset.univ (fun i _ => hfl i (w i))
  have hbound (n : ℕ) (w : Fin k → ℝ) : ‖∏ i, f i n (w i)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hfb i n (w i)).1))]
    exact Finset.prod_le_one₀ (fun i _ => (hfb i n (w i)).1)
      (fun i _ => (hfb i n (w i)).2)
  -- Bounded convergence recovers the probabilities of these open rectangles.
  have hconv (ρ : Measure (Fin k → ℝ)) [IsFiniteMeasure ρ] :
      Tendsto (fun n => ∫ w, ∏ i, f i n (w i) ∂ρ) atTop
        (𝓝 (∫ w, (pi univ U).indicator (1 : (Fin k → ℝ) → ℝ) w ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact (continuous_finsetProd _ (fun i _ =>
        (f i n).continuous.comp (continuous_apply i))).aestronglyMeasurable
    · exact integrable_const 1
    · exact fun n => ae_of_all ρ (hbound n)
    · exact ae_of_all ρ hlim
  have hreal : (μ (pi univ U)).toReal = (ν (pi univ U)).toReal := by
    have heq := tendsto_nhds_unique_of_forall (hconv μ) (hconv ν)
      (fun n => (h (fun i => f i n)).2.2)
    simpa only [integral_indicator_one (MeasurableSet.univ_pi
      (fun i => (hUopen i).measurableSet)), measureReal_def] using heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Tightness and convergence of compactly supported coordinate products imply weak
convergence of the finite-dimensional laws, as used in `prop:conv:weak`. -/
theorem tendsto_probabilityMeasure_pi_fin_of_isTight_of_compact_products
    {k : ℕ} (Q : ℕ → ProbabilityMeasure (Fin k → ℝ))
    (P : ProbabilityMeasure (Fin k → ℝ))
    (htight : IsTightMeasureSet (range (fun n => (Q n).toMeasure)))
    (htests : ∀ f : Fin k → ℝ → ℝ,
      (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) →
      (∀ n, Integrable (fun w => ∏ i, f i (w i)) (Q n).toMeasure) ∧
      Integrable (fun w => ∏ i, f i (w i)) P.toMeasure ∧
      Tendsto (fun n => ∫ w, ∏ i, f i (w i) ∂(Q n).toMeasure) atTop
        (𝓝 (∫ w, ∏ i, f i (w i) ∂P.toMeasure))) :
    Tendsto Q atTop (𝓝 P) := by
  classical
  -- The empty product space has only one probability law.
  cases k with
  | zero =>
    have heq (R : ProbabilityMeasure (Fin 0 → ℝ)) : R = P := by
      apply Subtype.ext
      apply Measure.ext
      intro s _
      change R.toMeasure s = P.toMeasure s
      rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
      · simp only [measure_empty]
      · have hs : s = univ := eq_univ_of_forall (fun v => (Subsingleton.elim w v) ▸ hw)
        simp only [hs, measure_univ]
    exact tendsto_const_nhds.congr (fun n => (heq (Q n)).symm)
  | succ k =>
    -- Prokhorov puts all possible cluster points in a compact closure.
    have hcompact : IsCompact (closure (range Q)) := by
      apply isCompact_closure_of_isTightMeasureSet
      change IsTightMeasureSet (ProbabilityMeasure.toMeasure '' range Q)
      rw [← Set.range_comp]
      exact htight
    have hmem : ∀ᶠ n in atTop, Q n ∈ closure (range Q) :=
      Eventually.of_forall (fun n => subset_closure (mem_range_self n))
    apply hcompact.tendsto_nhds_of_unique_mapClusterPt hmem
    intro R _ hR
    apply Subtype.ext
    apply eq_of_compact_product_integrals R.toMeasure P.toMeasure
    intro f
    have hf := htests (fun i => f i) (fun i => ⟨(f i).continuous, (f i).hasCompactSupport⟩)
    have hRint : Integrable (fun w => ∏ i, f i (w i)) R.toMeasure := by
      simpa only [← compactProductTest_apply] using (compactProductTest f).integrable R.toMeasure
    refine ⟨hRint, hf.2.1, ?_⟩
    -- Weak continuity of each bounded product test identifies its cluster value.
    let T : ProbabilityMeasure (Fin (k + 1) → ℝ) → ℝ :=
      fun M => ∫ w, compactProductTest f w ∂M.toMeasure
    have hT : Continuous T := ProbabilityMeasure.continuous_integral_boundedContinuousFunction _
    have hcluster : ClusterPt (T R) (Filter.map (T ∘ Q) atTop) :=
      hR.continuousAt_comp hT.continuousAt
    have htestlim : Tendsto (T ∘ Q) atTop
        (𝓝 (∫ w, ∏ i, f i (w i) ∂P.toMeasure)) := by
      simpa only [Function.comp_def, T, compactProductTest_apply] using hf.2.2
    have hne := (hcluster.mono htestlim).neBot
    have heq : T R = ∫ w, ∏ i, f i (w i) ∂P.toMeasure := by
      by_contra hneq
      exact hne.ne (disjoint_iff.mp (disjoint_nhds_nhds.mpr hneq))
    simpa only [T, compactProductTest_apply] using heq

end PathLaws
