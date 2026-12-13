module

public import KPZErgodicity.Main.Busemann.CesaroSlopeMarginal
public import KPZErgodicity.Main.Busemann.CesaroWindowGlue
public import HermiteSobolev.Space.DualBorel
import Mathlib

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- The literal Cesàro laws are tight on one window: the base and each slope
have the fixed probability marginals of `finiteStartCesaroLaw_map_fst` and
`finiteStartCesaroLaw_map_slope` (`lm:tight`). -/
theorem isTightMeasureSet_finiteStartCesaroLaw
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R))) :
    IsTightMeasureSet (range (finiteStartCesaroLaw P.1 BM D T U hreadout hkernel)) := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let S₀ : Set.Iio T := ⟨T - 1, sub_lt_self T zero_lt_one⟩
  let μ := finiteStartCesaroLaw P.1 BM D T U hreadout hkernel S₀
  let : IsProbabilityMeasure μ := finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel S₀
  let ν (i : D) := μ.map (fun q : FiniteStartLawSpace HermiteSobolev.HDual D T => q.2 i)
  have hp (i : D) : Measurable (fun q : FiniteStartLawSpace HermiteSobolev.HDual D T => q.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hν (i : D) : IsProbabilityMeasure (ν i) := (Measure.isProbabilityMeasure_map_iff (hp i).aemeasurable).2 inferInstance
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  -- Select a compact base and allocate a summable budget to the slopes.
  have hhalf : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by simp⟩
  obtain ⟨K₀, hK₀, hb⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := P.1)) (ε / 2) (hhalf)
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ne_of_gt (hhalf)) D
  have hex (i : D) : ∃ K : Set (FiniteStartIncrementPath T), IsCompact K ∧ ν i Kᶜ ≤ δ i := by
    let := hν i
    obtain ⟨K, hK, hbound⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := ν i)) (δ i) (hδ i)
    exact ⟨K, hK, hbound _ (by simp)⟩
  choose K hK hbound using hex
  refine ⟨K₀ ×ˢ {f | ∀ i, f i ∈ K i}, hK₀.prod (isCompact_pi_infinite hK), ?_⟩
  rintro _ ⟨S, rfl⟩
  -- The complement is covered by base failure and countably many slope failures.
  have hcover : (K₀ ×ˢ {f | ∀ i, f i ∈ K i})ᶜ ⊆
      (Prod.fst ⁻¹' K₀ᶜ) ∪ ⋃ i : D,
        (fun q : FiniteStartLawSpace HermiteSobolev.HDual D T => q.2 i) ⁻¹' (K i)ᶜ := by
    intro q hq
    simp only [mem_compl_iff, mem_prod, mem_ofPred_eq, not_and, not_forall, mem_union,
      mem_preimage, mem_iUnion] at hq ⊢
    by_cases h : q.1 ∈ K₀
    · exact Or.inr (hq h)
    · exact Or.inl h
  calc
    _ ≤ finiteStartCesaroLaw P.1 BM D T U hreadout hkernel S
        ((Prod.fst ⁻¹' K₀ᶜ) ∪ ⋃ i : D,
          (fun q : FiniteStartLawSpace HermiteSobolev.HDual D T => q.2 i) ⁻¹' (K i)ᶜ) := measure_mono hcover
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ∑' i : D, δ i := add_le_add (by
      rw [← Measure.map_apply measurable_fst hK₀.measurableSet.compl,
        finiteStartCesaroLaw_map_fst]
      exact hb _ (by simp)) (le_trans (measure_iUnion_le _) (ENNReal.tsum_le_tsum fun i => by
      rw [← Measure.map_apply (hp i) (hK i).measurableSet.compl,
        finiteStartCesaroLaw_map_slope P.1 W hW Z hZ BM hBM D T U hU hreadout hkernel S i,
        ← finiteStartCesaroLaw_map_slope P.1 W hW Z hZ BM hBM D T U hU hreadout hkernel S₀ i]
      exact hbound i))
    _ ≤ ε / 2 + ε / 2 := add_le_add_right hsum.le _
    _ = ε := ENNReal.add_halves ε

/-- Every sequence of literal Cesàro window laws has a weakly convergent
subsequence, by `isTightMeasureSet_finiteStartCesaroLaw` and Prokhorov compactness. -/
theorem exists_finiteStartCesaroLaw_window_subsequence
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (S : ℕ → Set.Iio T) :
    letI : IsProbabilityMeasure P.1 := P.2.1
    letI : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
    letI : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := ⟨⟩
    letI : BorelSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := inferInstance
    letI : TopologicalSpace (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) := inferInstance
    ∃ (Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))
      (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto ((fun n => (⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (S (φ n)),
        finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (S (φ n))⟩ :
          ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))) : ℕ → ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) inferInstance Q) := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := by constructor
  let Q : ℕ → ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    fun n => ⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (S n),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (S n)⟩
  -- Prokhorov compactness applies to the tight sequence of probability laws.
  have ht : IsTightMeasureSet (range (fun n => (Q n).toMeasure)) :=
    (isTightMeasureSet_finiteStartCesaroLaw ι P W hW Z hZ BM hBM D T U hU hreadout hkernel).subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨S n, rfl⟩)
  have hc : IsCompact (closure (range Q)) :=
    isCompact_closure_of_isTightMeasureSet (by
      simpa only [Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht)
  -- Sequential compactness provides a strictly increasing extraction.
  obtain ⟨q, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨q, φ, hφ, hlim⟩

end KPZErgodicity
end
