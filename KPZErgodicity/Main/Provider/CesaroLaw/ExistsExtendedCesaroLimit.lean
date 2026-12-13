module

public import KPZErgodicity.Main.Busemann.CesaroWindowTight
public import KPZErgodicity.Main.Busemann.StartLawKernel
public import KPZErgodicity.Main.Busemann.CesaroCutoffComparison
public import KPZErgodicity.Frozen.Main.CesaroLaw.CesaroWeakConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- Tightness `isTightMeasureSet_finiteStartCesaroLaw` extracts one subsequence
for any prescribed family of totalized starts on the integer windows. -/
theorem exists_finiteStartCesaroLaw_common_subsequence_of_starts
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T : ℝ,
      Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (s : ∀ i : ℕ, ℕ → Set.Iio (-(i : ℝ))) :
    letI : IsProbabilityMeasure P.1 := P.2.1
    letI : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
    letI : ∀ i : ℕ, PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))) :=
      fun _ => ⟨⟩
    ∃ (Q : ∀ i : ℕ, ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))))
      (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i : ℕ,
      Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM D (-(i : ℝ)) U
        (hreadout _) (hkernel _) (s i (φ n)),
        finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D _ U (hreadout _) (hkernel _) _⟩ :
        ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))))
        atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))) inferInstance (Q i)) := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : ∀ i : ℕ, PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))) := fun _ => ⟨⟩
  let q (k : ℕ) (i : ℕ) : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))) :=
    ⟨finiteStartCesaroLaw P.1 BM D _ U (hreadout _) (hkernel _) (s i k),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D _ U (hreadout _) (hkernel _) _⟩
  -- Tightness bounds each coordinate independently of the chosen starts.
  have hc (i : ℕ) : IsCompact (closure (range (fun k => q k i))) := by
    apply isCompact_closure_of_isTightMeasureSet
    have ht := isTightMeasureSet_finiteStartCesaroLaw ι P W hW Z hZ BM hBM D
      (-(i : ℝ)) U hU (hreadout _) (hkernel _)
    apply ht.subset
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨s i k, rfl⟩
  let : ∀ i : ℕ, FirstCountableTopology (ProbabilityMeasure
      (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))) := fun i => inferInstance
  -- Compactness of the countable product provides a common subsequence.
  have hp : IsCompact {x : ∀ i : ℕ, ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))) | ∀ i, x i ∈ closure (range (fun k => q k i))} :=
    isCompact_pi_infinite hc
  obtain ⟨Q, _, φ, hφ, hlim⟩ := hp.tendsto_subseq (fun k => by
    intro i
    exact subset_closure (mem_range_self k))
  refine ⟨Q, φ, hφ, ?_⟩
  intro i
  exact (continuous_apply i).continuousAt.tendsto.comp hlim

/-- The tightness result `isTightMeasureSet_finiteStartCesaroLaw` gives one
subsequence of the literal laws on all integer windows simultaneously. -/
theorem exists_finiteStartCesaroLaw_common_subsequence
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T : ℝ,
      Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R))) :
    letI : IsProbabilityMeasure P.1 := P.2.1
    letI : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
    letI : ∀ i : ℕ, PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))) :=
      fun _ => ⟨⟩
    ∃ (Q : ∀ i : ℕ, ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))))
      (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i : ℕ,
      Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM D (-(i : ℝ)) U
        (hreadout _) (hkernel _) ⟨-((max (φ n) i + 1 : ℕ) : ℝ), by
          have h : i < max (φ n) i + 1 := Nat.lt_succ_of_le (Nat.le_max_right _ _)
          exact neg_lt_neg (Nat.cast_lt.mpr h)⟩,
        finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D _ U (hreadout _) (hkernel _) _⟩ :
        ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))))) atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))) inferInstance (Q i)) := by
  -- The original integer starts are a special case of the common extraction.
  exact exists_finiteStartCesaroLaw_common_subsequence_of_starts ι P W hW Z hZ BM hBM D U
    hU hreadout hkernel (fun i k =>
      ⟨-((max k i + 1 : ℕ) : ℝ), neg_lt_neg (Nat.cast_lt.mpr
        (Nat.lt_succ_of_le (Nat.le_max_right _ _)))⟩)

/-- The actual window restriction is continuous, as used in
`actual_compatible_windows_homeomorph`. -/
theorem continuous_finiteStartLawRestriction {Ω : Type*} [TopologicalSpace Ω]
    (D : Set ℝ) (T R : ℝ) (h : T ≤ R) :
    Continuous (finiteStartLawRestriction (Ω := Ω) D T R h) := by
  -- Restriction preserves the base and precomposes each continuous field.
  apply continuous_fst.prodMk
  apply continuous_pi
  intro lam
  let g : C(BrownianFuturePoint R × BrownianFuturePoint R,
      BrownianFuturePoint T × BrownianFuturePoint T) :=
    ⟨fun q => ((⟨q.1.1.1, h.trans q.1.1.2⟩, q.1.2),
      (⟨q.2.1.1, h.trans q.2.1.2⟩, q.2.2)), by fun_prop⟩
  change Continuous (fun p : FiniteStartLawSpace Ω D T => (p.2 lam).comp g)
  exact (ContinuousMap.continuous_precomp g).comp ((continuous_apply lam).comp continuous_snd)

/-- The estimate `finiteStartCesaroLaw_cutoff_test` transfers an integral limit
between two windows whose starts eventually agree and tend to negative infinity. -/
theorem finiteStartCesaroLaw_cutoff_integral_tendsto
    (P : Measure HermiteSobolev.HDual) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure BM] (D : Set ℝ) [Countable D]
    (T R : ℝ) (hTR : T < R) (U : BrownianStartFamily HermiteSobolev.HDual)
    (hT : ∀ u : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U u) (P.prod BM))
    (hR : ∀ u : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U u) (P.prod BM))
    (kT : Measurable (fun u => finiteStartLaw P BM D T U u (hT u)))
    (kR : Measurable (fun u => finiteStartLaw P BM D R U u (hR u)))
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (sT : ℕ → Set.Iio T) (sR : ℕ → Set.Iio R)
    (hsT : ∀ᶠ k in atTop, (sT k : ℝ) = S k)
    (hsR : ∀ᶠ k in atTop, (sR k : ℝ) = S k)
    (f : BoundedContinuousFunction (FiniteStartLawSpace HermiteSobolev.HDual D R) ℝ) (a : ℝ)
    (hlim : Tendsto (fun k => ∫ x, f x ∂((finiteStartCesaroLaw P BM D T U hT kT (sT k)).map
      (finiteStartLawRestriction D T R hTR.le))) atTop (𝓝 a)) :
    (∀ k, Integrable f (finiteStartCesaroLaw P BM D R U hR kR (sR k)) ∧
      Integrable f ((finiteStartCesaroLaw P BM D T U hT kT (sT k)).map
        (finiteStartLawRestriction D T R hTR.le))) ∧
    Tendsto (fun k => ∫ x, f x ∂finiteStartCesaroLaw P BM D R U hR kR (sR k))
      atTop (𝓝 a) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  constructor
  · intro k
    have hm := (continuous_finiteStartLawRestriction (Ω := HermiteSobolev.HDual) D T R hTR.le).measurable
    let : IsProbabilityMeasure (finiteStartCesaroLaw P BM D R U hR kR (sR k)) :=
      finiteStartCesaroLaw_isProbabilityMeasure P BM D R U hR kR (sR k)
    let : IsProbabilityMeasure (finiteStartCesaroLaw P BM D T U hT kT (sT k)) :=
      finiteStartCesaroLaw_isProbabilityMeasure P BM D T U hT kT (sT k)
    let : IsProbabilityMeasure ((finiteStartCesaroLaw P BM D T U hT kT (sT k)).map
        (finiteStartLawRestriction D T R hTR.le)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    exact ⟨f.integrable _, f.integrable _⟩
  ·
    -- The common start sends the cutoff-error denominator to positive infinity.
    have hden : Tendsto (fun k => R - S k) atTop atTop := by
      simpa only [sub_eq_add_neg, Function.comp_def] using tendsto_atTop_add_const_left atTop R (tendsto_neg_atBot_atTop.comp hS)
    have herr : Tendsto (fun k => 2 * ‖f‖ * (R - T) / (R - S k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    -- For late indices the two subtype starts are the same real start.
    have hbound : ∀ᶠ k in atTop,
        |(∫ x, f x ∂finiteStartCesaroLaw P BM D R U hR kR (sR k)) -
          ∫ x, f x ∂((finiteStartCesaroLaw P BM D T U hT kT (sT k)).map
            (finiteStartLawRestriction D T R hTR.le))| ≤
          2 * ‖f‖ * (R - T) / (R - S k) := by
      filter_upwards [hsT, hsR] with k hkT hkR
      have hST : S k < T := by rw [← hkT]; exact (sT k).property
      have eT : sT k = ⟨S k, hST⟩ := Subtype.ext hkT
      have eR : sR k = ⟨S k, hST.trans hTR⟩ := Subtype.ext hkR
      rw [eT, eR]
      exact (finiteStartCesaroLaw_cutoff_test P BM D (S k) T R hST hTR U hT hR kT kR f).2.2
    -- The vanishing difference and the earlier-window limit give the new limit.
    have hdiff : Tendsto (fun k =>
        (∫ x, f x ∂finiteStartCesaroLaw P BM D R U hR kR (sR k)) -
          ∫ x, f x ∂((finiteStartCesaroLaw P BM D T U hT kT (sT k)).map
            (finiteStartLawRestriction D T R hTR.le))) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_abs_tendsto_zero _).2
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) hbound herr
    have hsum := hdiff.add hlim
    simpa only [zero_add, sub_add_cancel] using hsum

/-- Weak limits of the same starts are consistent under restriction, by
`finiteStartCesaroLaw_cutoff_integral_tendsto` and bounded-continuous separation. -/
theorem finiteStartCesaroLaw_weak_limits_consistent
    (P : Measure HermiteSobolev.HDual) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure BM] (D : Set ℝ) [Countable D]
    (T R : ℝ) (hTR : T < R) (U : BrownianStartFamily HermiteSobolev.HDual)
    (hT : ∀ u : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U u) (P.prod BM))
    (hR : ∀ u : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U u) (P.prod BM))
    (kT : Measurable (fun u => finiteStartLaw P BM D T U u (hT u)))
    (kR : Measurable (fun u => finiteStartLaw P BM D R U u (hR u)))
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (sT : ℕ → Set.Iio T) (sR : ℕ → Set.Iio R)
    (hsT : ∀ᶠ k in atTop, (sT k : ℝ) = S k)
    (hsR : ∀ᶠ k in atTop, (sR k : ℝ) = S k) :
    letI : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
    letI : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := ⟨⟩
    letI : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D R) := ⟨⟩
    ∀ (qT : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))
      (qR : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D R)),
    Tendsto (fun k => (⟨finiteStartCesaroLaw P BM D T U hT kT (sT k),
      finiteStartCesaroLaw_isProbabilityMeasure P BM D T U hT kT (sT k)⟩ :
      ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))) atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) inferInstance qT) →
    Tendsto (fun k => (⟨finiteStartCesaroLaw P BM D R U hR kR (sR k),
      finiteStartCesaroLaw_isProbabilityMeasure P BM D R U hR kR (sR k)⟩ :
      ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D R))) atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D R)) inferInstance qR) →
    Measure.map (finiteStartLawRestriction (Ω := HermiteSobolev.HDual) D T R hTR.le) (qT : Measure _) = (qR : Measure _) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := ⟨⟩
  let : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D R) := ⟨⟩
  intro qT qR hqT hqR
  let g : C(FiniteStartLawSpace HermiteSobolev.HDual D T,
      FiniteStartLawSpace HermiteSobolev.HDual D R) :=
    ⟨finiteStartLawRestriction D T R hTR.le, continuous_finiteStartLawRestriction D T R hTR.le⟩
  let μ : FiniteMeasure (FiniteStartLawSpace HermiteSobolev.HDual D R) :=
    ⟨Measure.map g qT, by infer_instance⟩
  let ν : FiniteMeasure (FiniteStartLawSpace HermiteSobolev.HDual D R) := qR.toFiniteMeasure
  -- Each later-window test has the same limit as its pullback to the earlier window.
  have heq : μ = ν := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hqT) (f.compContinuous g)
    change Tendsto (fun k => ∫ x, f (finiteStartLawRestriction D T R hTR.le x)
      ∂finiteStartCesaroLaw P BM D T U hT kT (sT k)) atTop
      (𝓝 (∫ x, f (finiteStartLawRestriction D T R hTR.le x) ∂(qT : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T)))) at ht
    have hr := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hqR) f
    have hmap (ρ : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T)) :
        (∫ x, f x ∂ρ.map (finiteStartLawRestriction D T R hTR.le)) =
          ∫ x, f (finiteStartLawRestriction D T R hTR.le x) ∂ρ :=
      integral_map g.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
    have hpulled : Tendsto (fun k => ∫ x, f x ∂((finiteStartCesaroLaw P BM D T U hT kT (sT k)).map
        (finiteStartLawRestriction D T R hTR.le))) atTop
        (𝓝 (∫ x, f x ∂(qT : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T)).map
          (finiteStartLawRestriction D T R hTR.le))) := by
      simpa only [hmap] using ht
    have hx := (finiteStartCesaroLaw_cutoff_integral_tendsto P BM D T R hTR U hT hR kT kR
      S hS sT sR hsT hsR f _ hpulled).2
    exact (tendsto_nhds_unique hx hr)
  -- Equality of finite measures is equality of their underlying measures.
  exact congrArg (fun m : FiniteMeasure (FiniteStartLawSpace HermiteSobolev.HDual D R) => (m : Measure (FiniteStartLawSpace HermiteSobolev.HDual D R))) heq


/-- Restrictions of actual windows compose, as in `actual_compatible_windows_homeomorph`. -/
theorem finiteStartLawRestriction_comp {Ω : Type*} (D : Set ℝ) (T R V : ℝ)
    (hTR : T ≤ R) (hRV : R ≤ V) (p : FiniteStartLawSpace Ω D T) :
    finiteStartLawRestriction D R V hRV (finiteStartLawRestriction D T R hTR p) =
      finiteStartLawRestriction D T V (hTR.trans hRV) p := by
  -- The base is unchanged and both maps evaluate the same field on the smaller window.
  apply Prod.ext
  · rfl
  · funext lam
    ext q
    rfl

/-- A window restricts to itself by the identity, as in `actual_compatible_windows_homeomorph`. -/
theorem finiteStartLawRestriction_self {Ω : Type*} (D : Set ℝ) (T : ℝ)
    (p : FiniteStartLawSpace Ω D T) : finiteStartLawRestriction D T T le_rfl p = p := by
  -- The restriction does not change either the base or any field value.
  apply Prod.ext
  · rfl
  · funext lam
    ext q
    rfl

/-- Compatible weak limits of the same starts glue to an actual extended law,
using `finiteStartCesaroLaw_weak_limits_consistent` and
`exists_unique_extended_future_window_law`. -/
theorem exists_extended_cesaro_limit_of_window_limits
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
      AEMeasurable (finiteStartLawReadout D T U R) (P.prod BM))
    (hkernel : ∀ T : ℝ,
      Measurable (fun R => finiteStartLaw P BM D T U R (hreadout T R)))
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (s : ∀ R : ℝ, ℕ → Set.Iio R)
    (hs : ∀ R : ℝ, ∀ᶠ k in atTop, (s R k : ℝ) = S k) :
    letI : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
    letI : ∀ T : ℝ, PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := fun _ => ⟨⟩
    ∀ (Q : ∀ i : ℕ, ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))),
    (∀ i : ℕ, Tendsto (fun k =>
      (⟨finiteStartCesaroLaw P BM D (-(i : ℝ)) U (hreadout _) (hkernel _)
        (s (-(i : ℝ)) k), finiteStartCesaroLaw_isProbabilityMeasure P BM D _ U
          (hreadout _) (hkernel _) _⟩ : ProbabilityMeasure
            (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))))) atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))) inferInstance (Q i))) →
    ∃ ν : Measure (ExtendedSpace HermiteSobolev.HDual D), IsProbabilityMeasure ν ∧
      ∀ T : ℝ, cesaro_weak_convergence P BM D T U (hreadout T) (hkernel T) ν S := by
  classical
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : ∀ T : ℝ, PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := fun _ => ⟨⟩
  intro Q hwindow
  -- The finite averages have different normalizations, but their cutoff error vanishes,
  -- so their weak limits agree after restriction.
  have hcons (i j : ℕ) (hij : i ≤ j) :
      Measure.map (finiteStartLawRestriction (Ω := HermiteSobolev.HDual) D
        (-(j : ℝ)) (-(i : ℝ)) (cut_le hij)) (Q j : Measure _) = (Q i : Measure _) := by
    rcases hij.eq_or_lt with rfl | hlt
    · have hid : finiteStartLawRestriction (Ω := HermiteSobolev.HDual) D (-(i : ℝ)) (-(i : ℝ))
          (cut_le (le_refl i)) = id := by
        funext p
        exact finiteStartLawRestriction_self D _ p
      rw [hid, Measure.map_id]
    · have hcut : -(j : ℝ) < -(i : ℝ) := neg_lt_neg (Nat.cast_lt.mpr hlt)
      exact finiteStartCesaroLaw_weak_limits_consistent P BM D _ _ hcut U
        (hreadout _) (hreadout _) (hkernel _) (hkernel _) S hS _ _ (hs _) (hs _)
        (Q j) (Q i) (hwindow j) (hwindow i)
  -- Every real window is restricted from one strictly earlier integer window.
  have hex (R : ℝ) : ∃ i : ℕ, -(i : ℝ) < R := by
    obtain ⟨i, hi⟩ := exists_nat_gt (-R)
    exact ⟨i, by linarith⟩
  choose idx hidx using hex
  let L (R : ℝ) : Measure (FiniteStartLawSpace HermiteSobolev.HDual D R) :=
    Measure.map (finiteStartLawRestriction D _ R (hidx R).le) (Q (idx R) : Measure _)
  have hLprob (R : ℝ) : IsProbabilityMeasure (L R) := by
    dsimp [L]
    apply (Measure.isProbabilityMeasure_map_iff ?_).2 inferInstance
    exact (continuous_finiteStartLawRestriction D _ R (hidx R).le).measurable.aemeasurable
  -- Comparing at a common earlier integer shows independence of the chosen window.
  have hL (R : ℝ) (j : ℕ) (hj : idx R ≤ j) :
      Measure.map (finiteStartLawRestriction D (-(j : ℝ)) R
        ((cut_le hj).trans (hidx R).le)) (Q j : Measure _) = L R := by
    dsimp [L]
    rw [← hcons (idx R) j hj, Measure.map_map
      (continuous_finiteStartLawRestriction D _ _ _).measurable
      (continuous_finiteStartLawRestriction D _ _ _).measurable]
    congr 1
  have hLcons (T R : ℝ) (hTR : T ≤ R) :
      Measure.map (finiteStartLawRestriction D T R hTR) (L T) = L R := by
    let j := max (idx T) (idx R)
    have hjT : idx T ≤ j := le_max_left _ _
    have hjR : idx R ≤ j := le_max_right _ _
    rw [← hL T j hjT, Measure.map_map
      (continuous_finiteStartLawRestriction D _ _ _).measurable
      (continuous_finiteStartLawRestriction D _ _ _).measurable]
    have heq : (finiteStartLawRestriction (Ω := HermiteSobolev.HDual) D T R hTR) ∘
        (finiteStartLawRestriction D (-(j : ℝ)) T ((cut_le hjT).trans (hidx T).le)) =
        finiteStartLawRestriction D (-(j : ℝ)) R ((cut_le hjR).trans (hidx R).le) := by
      funext p
      exact finiteStartLawRestriction_comp D _ _ _ _ _ p
    rw [heq]
    exact hL R j hjR
  -- Projective extension places all compatible window laws on the actual extended space.
  obtain ⟨ν, ⟨hνprob, hν⟩, _⟩ := exists_unique_extended_future_window_law D L hLprob hLcons
  let : IsProbabilityMeasure ν := hνprob
  refine ⟨ν, hνprob, ?_⟩
  intro R f
  -- Bounded tests are integrable under the limiting and finite probability laws.
  rw [hν R]
  let : IsProbabilityMeasure (L R) := hLprob R
  refine ⟨f.integrable _, ?_, ?_⟩
  · intro x
    let : IsProbabilityMeasure (finiteStartCesaroLaw P BM D R U (hreadout R) (hkernel R) x) :=
      finiteStartCesaroLaw_isProbabilityMeasure P BM D R U (hreadout R) (hkernel R) x
    exact f.integrable _
  · -- Pull the test back to the earlier integer window and transfer its limit.
    let i := idx R
    let g : C(FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)),
        FiniteStartLawSpace HermiteSobolev.HDual D R) :=
      ⟨finiteStartLawRestriction D _ R (hidx R).le,
        continuous_finiteStartLawRestriction D _ R (hidx R).le⟩
    have hmap (ρ : Measure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))) :
        (∫ x, f x ∂ρ.map g) = ∫ x, f (g x) ∂ρ :=
      integral_map g.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hwindow i)) (f.compContinuous g)
    have hpulled : Tendsto (fun k => ∫ x, f x ∂((finiteStartCesaroLaw P BM D _ U
        (hreadout _) (hkernel _) (s (-(i : ℝ)) k)).map g)) atTop (𝓝 (∫ x, f x ∂L R)) := by
      change Tendsto (fun k => ∫ x, f (g x) ∂finiteStartCesaroLaw P BM D _ U
        (hreadout _) (hkernel _) (s (-(i : ℝ)) k)) atTop
        (𝓝 (∫ x, f (g x) ∂(Q i : Measure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))))) at ht
      change Tendsto (fun k => ∫ x, f x ∂((finiteStartCesaroLaw P BM D _ U
        (hreadout _) (hkernel _) (s (-(i : ℝ)) k)).map g)) atTop
        (𝓝 (∫ x, f x ∂(Q i : Measure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))).map g))
      simpa only [hmap] using ht
    have hlimit := (finiteStartCesaroLaw_cutoff_integral_tendsto P BM D _ R (hidx R) U
      (hreadout _) (hreadout _) (hkernel _) (hkernel _) S hS _ _ (hs _) (hs _) f _ hpulled).2
    -- The subtype lift generates the frozen comap filter because it agrees eventually with S.
    have hfilter : cesaroSequenceFilter S R = Filter.map (s R) atTop := by
      unfold cesaroSequenceFilter
      have hmapS : Filter.map S atTop = Filter.map (Subtype.val ∘ s R) atTop :=
        Filter.map_congr (by filter_upwards [hs R] with k hk; exact hk.symm)
      rw [hmapS, ← Filter.map_map, Filter.comap_map Subtype.coe_injective]
    rw [hfilter]
    exact hlimit


/-- The limiting law on actual extended space and the common deterministic starts
in `lm:tight` and `eq:weaklim`, constructed from `exists_cesaro_start_law_kernel`. -/
theorem exists_extended_cesaro_limit_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      ∃ (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) (S : ℕ → ℝ),
        IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
        (∀ (T : ℝ) (R : Set.Iio T),
          IsProbabilityMeasure (finiteStartCesaroLaw P.1 BM D T U
            (hreadout T) (hkernel T) R)) ∧
        ∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U
          (hreadout T) (hkernel T) ν S := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : ∀ T : ℝ, PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := fun _ => ⟨⟩
  -- Choose the actual family and all its kernel certificates once.
  obtain ⟨U, hreadout, hkernel, hU, _, _, _⟩ :=
    exists_cesaro_start_law_kernel ι P W hW Z hZ BM hBM D hdense
  -- Extract one strictly increasing subsequence for the integer exhaustion.
  obtain ⟨Q, φ, hφ, hQ⟩ :=
    exists_finiteStartCesaroLaw_common_subsequence ι P W hW Z hZ BM hBM D U hU hreadout hkernel
  let S (k : ℕ) : ℝ := -((φ k + 1 : ℕ) : ℝ)
  have hS : Tendsto S atTop atBot := by
    have hc : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    simpa only [S, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) hc)
  let s (R : ℝ) (k : ℕ) : Set.Iio R :=
    if h : S k < R then ⟨S k, h⟩ else ⟨R - 1, sub_lt_self R zero_lt_one⟩
  have hs (R : ℝ) : ∀ᶠ k in atTop, (s R k : ℝ) = S k := by
    filter_upwards [hS.eventually (eventually_lt_atBot R)] with k hk
    simp only [s, dite_eq_left hk]
  -- The two totalizations eventually use exactly the same start in every fixed window.
  have hwindow (i : ℕ) : Tendsto (fun k =>
      (⟨finiteStartCesaroLaw P.1 BM D (-(i : ℝ)) U (hreadout _) (hkernel _)
        (s (-(i : ℝ)) k), finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D _ U
          (hreadout _) (hkernel _) _⟩ : ProbabilityMeasure
            (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ))))) atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D (-(i : ℝ)))) inferInstance (Q i)) := by
    apply (hQ i).congr'
    filter_upwards [hs (-(i : ℝ)), eventually_ge_atTop i] with k hk hki
    have hki' : i ≤ φ k := hki.trans (hφ.le_apply)
    congr 1
    apply congrArg (finiteStartCesaroLaw P.1 BM D (-(i : ℝ)) U (hreadout _) (hkernel _))
    apply Subtype.ext
    simpa only [S, max_eq_left hki'] using hk.symm
  obtain ⟨ν, hνprob, hν⟩ := exists_extended_cesaro_limit_of_window_limits
    P.1 BM D U hreadout hkernel S hS s hs Q hwindow
  exact ⟨U, hreadout, hkernel, hU, ν, S, hνprob, hS,
    fun T R => finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U
      (hreadout T) (hkernel T) R, hν⟩

end KPZErgodicity
end
