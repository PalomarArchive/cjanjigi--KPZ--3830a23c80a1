module

public import KPZErgodicity.Main.Busemann.CesaroEnlargedSlopeWindow
public import KPZErgodicity.Main.Busemann.CesaroDenseSpatialLaw
public import KPZErgodicity.Main.Busemann.CesaroDenseSlopeOrder
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- The fixed-slope marginal of a weak window limit is the terminal finite-start
law, by `finiteStartCesaroLaw_map_slope` (`lm:tight`). -/
theorem cesaro_window_subsequence_map_slope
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
    [IsProbabilityMeasure P.1] [PolishSpace HermiteSobolev.HDual]
    [PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    [BorelSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    (s : ℕ → Set.Iio T)
    (Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))
    (hQ : Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (s n),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (s n)⟩ :
      ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))) atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) inferInstance Q))
    (lam : D) :
    (Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T)).map (fun q => q.2 lam) =
      Measure.map (fun p : BrownianStartSample HermiteSobolev.HDual =>
        finiteStartIncrements T T le_rfl (U (T, lam) p)) (P.1.prod BM) := by
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let f : FiniteStartLawSpace HermiteSobolev.HDual D T → FiniteStartIncrementPath T :=
    fun q => q.2 lam
  have hf : Continuous f := (continuous_apply lam).comp continuous_snd
  -- Continuity sends the weakly convergent window laws to their slope marginals.
  have hmap := (ProbabilityMeasure.continuous_map hf).tendsto Q |>.comp hQ
  change Tendsto (fun n => ProbabilityMeasure.map (⟨finiteStartCesaroLaw P.1 BM D T U
    hreadout hkernel (s n), finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U
    hreadout hkernel (s n)⟩ : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) f)
    atTop (𝓝 (Q.map f)) at hmap
  -- All the prelimit marginals are the same terminal-start law.
  have heq (n : ℕ) : (ProbabilityMeasure.map (⟨finiteStartCesaroLaw P.1 BM D T U
      hreadout hkernel (s n), finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U
      hreadout hkernel (s n)⟩ : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) f) =
      Q.map f := by
    apply tendsto_nhds_unique ?_ hmap
    have hc : ∀ m : ℕ, (ProbabilityMeasure.map (⟨finiteStartCesaroLaw P.1 BM D T U
        hreadout hkernel (s m), finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U
        hreadout hkernel (s m)⟩ : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) f) =
        ProbabilityMeasure.map (⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (s n),
        finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (s n)⟩ :
        ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) f := by
      intro m
      apply Subtype.ext
      exact (finiteStartCesaroLaw_map_slope P.1 W hW Z hZ BM hBM D T U hU hreadout hkernel (s m) lam).trans
        (finiteStartCesaroLaw_map_slope P.1 W hW Z hZ BM hBM D T U hU hreadout hkernel (s n) lam).symm
    simp_rw [hc]
    exact tendsto_const_nhds
  exact (congrArg ProbabilityMeasure.toMeasure (heq 0)).symm.trans
    (finiteStartCesaroLaw_map_slope P.1 W hW Z hZ BM hBM D T U hU hreadout hkernel (s 0) lam)


/-- Spatial restriction of the constant slope marginal has the Brownian law,
by `cesaro_window_subsequence_map_slope` and
`finite_start_spatial_brownian_law_provider` (`lm:stat`, `blam-dist`). -/
theorem cesaro_window_subsequence_spatial_brownian_law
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
    [IsProbabilityMeasure P.1] [PolishSpace HermiteSobolev.HDual]
    [PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    [BorelSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    (s : ℕ → Set.Iio T)
    (Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))
    (hQ : Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (s n),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (s n)⟩ :
      ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))) atTop
      (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) inferInstance Q))
    (lam : D) :
    IdentDistrib
      (fun p : FiniteStartLawSpace HermiteSobolev.HDual D T =>
        (⟨fun q => p.2 lam ((⟨T, le_rfl⟩, q.1), (⟨T, le_rfl⟩, q.2)),
          (p.2 lam).continuous.comp (by fun_prop)⟩ : C(ℝ × ℝ, ℝ)))
      (fun B => brownianSpatialIncrements B lam) Q BM := by
  let g : C(ℝ × ℝ, BrownianFuturePoint T × BrownianFuturePoint T) :=
    ⟨fun q => ((⟨T, le_rfl⟩, q.1), (⟨T, le_rfl⟩, q.2)), by fun_prop⟩
  let f : FiniteStartIncrementPath T → C(ℝ × ℝ, ℝ) := fun p => p.comp g
  have hf : Continuous f := ContinuousMap.continuous_precomp g
  have heval : Measurable (fun p : FiniteStartLawSpace HermiteSobolev.HDual D T => p.2 lam) :=
    (measurable_pi_apply lam).comp measurable_snd
  have hm := cesaro_window_subsequence_map_slope ι P W hW Z hZ BM hBM D T U hU
    hreadout hkernel s Q hQ lam
  have hfinite := finite_start_spatial_brownian_law_provider P.1 W hW Z hZ BM hBM
    lam T T le_rfl (U (T, lam)) (hU T lam)
  have hb : Measurable (fun B : C(ℝ, ℝ) => brownianSpatialIncrements B lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    change Measurable (fun B : C(ℝ, ℝ) => B q.2 - B q.1 + (lam : ℝ) * (q.2 - q.1))
    fun_prop
  -- The spatial restriction of the terminal-start path has the finite-start law.
  have hspatial : IdentDistrib
      (fun p : FiniteStartLawSpace HermiteSobolev.HDual D T => f (p.2 lam))
      (fun p => finiteStartSpatialIncrements T T le_rfl (U (T, lam) p)) Q (P.1.prod BM) := by
    refine ⟨(hf.measurable.comp heval).aemeasurable, hfinite.aemeasurable_fst, ?_⟩
    change Measure.map (f ∘ (fun p : FiniteStartLawSpace HermiteSobolev.HDual D T => p.2 lam)) Q = _
    rw [← Measure.map_map hf.measurable heval, hm]
    rw [AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable ?_]
    · rfl
    · exact heval.comp_aemeasurable (hreadout ⟨T, le_rfl⟩)
  -- Remove the independent noise coordinate from the Brownian sample.
  have hproj : IdentDistrib (fun p : BrownianStartSample HermiteSobolev.HDual =>
      brownianSpatialIncrements p.2 lam) (fun B => brownianSpatialIncrements B lam)
      (P.1.prod BM) BM := by
    refine ⟨(hb.comp measurable_snd).aemeasurable, hb.aemeasurable, ?_⟩
    change Measure.map ((fun B => brownianSpatialIncrements B lam) ∘ Prod.snd) (P.1.prod BM) = _
    rw [← Measure.map_map hb measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  exact (hspatial.trans hfinite).trans hproj


/-- Closed almost-sure events pass to a weak window subsequence, by
`ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`. -/
private theorem closed_ae_of_weak_limit {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    (L : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X)
    (hL : Tendsto L atTop (@nhds (ProbabilityMeasure X) inferInstance Q))
    (A : Set X) (hA : IsClosed A) (h : ∀ n, ∀ᵐ x ∂(L n : Measure X), x ∈ A) :
    ∀ᵐ x ∂(Q : Measure X), x ∈ A := by
  -- Every prelimit assigns full mass to the closed event.
  have hmass (n : ℕ) : (L n : Measure X) A = 1 := by
    rw [measure_of_measure_compl_eq_zero (ae_iff.mp (h n)), measure_univ]
  -- Portmanteau makes the limiting mass at least one.
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL hA
  simp only [hmass, limsup_const] at hlim
  have hone : (Q : Measure X) A = 1 := le_antisymm (by simpa only [measure_univ] using (measure_mono (Set.subset_univ A) : (Q : Measure X) A ≤ (Q : Measure X) Set.univ)) hlim
  apply ae_iff.mpr
  change (Q : Measure X) Aᶜ = 0
  rw [measure_compl hA.measurableSet (by simp), measure_univ, hone, tsub_self]

/-- Finite-start monotonicity passes to a weak window subsequence at fixed
slopes and ordered spatial endpoints, using `finite_start_increments_mono_provider`. -/
theorem cesaro_window_subsequence_slope_order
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
    [IsProbabilityMeasure P.1] [PolishSpace HermiteSobolev.HDual]
    [PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    [BorelSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    (s : ℕ → Set.Iio T)
    (Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))
    (hQ : Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (s n),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (s n)⟩ :
      ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))) atTop
      (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) inferInstance Q))
    (l m : D) (hlm : (l : ℝ) ≤ m) (t : Set.Ici T) (x y : ℝ) (hxy : x ≤ y) :
    ∀ᵐ p ∂(Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T)),
      p.2 l ((t,x),(t,y)) ≤ p.2 m ((t,x),(t,y)) := by
  classical
  let A : Set (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    {p | p.2 l ((t,x),(t,y)) ≤ p.2 m ((t,x),(t,y))}
  have hA : IsClosed A := by
    apply isClosed_le <;> fun_prop
  -- The finite-start provider gives order on the common sample.
  have hstart (R : Set.Iic T) : ∀ᵐ p ∂finiteStartLaw P.1 BM D T U R (hreadout R), p ∈ A := by
    rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable (hreadout R).measurable_mk]
    apply (ae_map_iff (hreadout R).measurable_mk.aemeasurable hA.measurableSet).2
    by_cases hl : l = m
    · subst m
      filter_upwards with p
      exact le_rfl
    by_cases hx : x = y
    · subst y
      filter_upwards [(hreadout R).ae_eq_mk] with p hp
      rw [← hp]
      simp [finiteStartLawReadout, finiteStartIncrements]
    have hlt : (l : ℝ) < m := lt_of_le_of_ne hlm (fun h => hl (Subtype.ext h))
    have horder := finite_start_increments_mono_provider P.1 W hW Z hZ BM hBM R.1 m l hlt
    filter_upwards [(hreadout R).ae_eq_mk, horder, hU R.1 m, hU R.1 l] with p hp ho hu hv
    rw [← hp]
    have h := ho (U (R.1, m) p) (U (R.1, l) p) hu hv x y t.1
      (lt_of_le_of_ne hxy hx) (R.2.trans t.2)
    simpa only [A, Set.mem_ofPred_eq, finiteStartLawReadout, finiteStartIncrements,
      ContinuousMap.coe_mk] using h
  -- The normalized Cesàro bind preserves the almost-sure order event.
  have hces (R : Set.Iio T) : ∀ᵐ p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R, p ∈ A := by
    rw [ae_iff]
    change finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R Aᶜ = 0
    rw [finiteStartCesaroLaw, Measure.smul_apply, Measure.bind_apply hA.measurableSet.compl
      (finiteStartLawKernel P.1 BM D T U hreadout hkernel).aemeasurable]
    have hz : ∀ R : Set.Iic T, finiteStartLawKernel P.1 BM D T U hreadout hkernel R Aᶜ = 0 :=
      fun R => ae_iff.mp (hstart R)
    simp only [hz, lintegral_zero, smul_zero]
  -- The event is closed, so Portmanteau transfers it to Q.
  exact closed_ae_of_weak_limit _ Q hQ A hA (fun n => hces (s n))


/-- Finite-start antisymmetry passes to a weak window subsequence, using
`finiteStartIncrements` and Portmanteau (`eq:weaklim`). -/
theorem cesaro_window_subsequence_antisymm
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    [IsProbabilityMeasure P.1] [PolishSpace HermiteSobolev.HDual]
    [PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    [BorelSpace (FiniteStartLawSpace HermiteSobolev.HDual D T)]
    (s : ℕ → Set.Iio T)
    (Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))
    (hQ : Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (s n),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (s n)⟩ :
      ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T))) atTop
      (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T)) inferInstance Q))
    (lam : D) (a b : BrownianFuturePoint T) :
    ∀ᵐ p ∂(Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T)),
      p.2 lam (a,b) = -p.2 lam (b,a) := by
  let A : Set (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    {p | p.2 lam (a,b) = -p.2 lam (b,a)}
  have hA : IsClosed A := by
    apply isClosed_eq <;> fun_prop
  -- Literal finite-start increments reverse sign on exchanging endpoints.
  have hstart (R : Set.Iic T) : ∀ᵐ p ∂finiteStartLaw P.1 BM D T U R (hreadout R), p ∈ A := by
    rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable (hreadout R).measurable_mk]
    apply (ae_map_iff (hreadout R).measurable_mk.aemeasurable hA.measurableSet).2
    filter_upwards [(hreadout R).ae_eq_mk] with p hp
    rw [← hp]
    change finiteStartIncrements R.1 T R.2 (U (R.1, lam) p) (a,b) =
      -finiteStartIncrements R.1 T R.2 (U (R.1, lam) p) (b,a)
    simp only [finiteStartIncrements, ContinuousMap.coe_mk, neg_sub]
  -- The Cesàro kernel preserves the identity at every start.
  have hces (R : Set.Iio T) : ∀ᵐ p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R, p ∈ A := by
    rw [ae_iff]
    change finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R Aᶜ = 0
    rw [finiteStartCesaroLaw, Measure.smul_apply, Measure.bind_apply hA.measurableSet.compl
      (finiteStartLawKernel P.1 BM D T U hreadout hkernel).aemeasurable]
    have hz : ∀ R : Set.Iic T, finiteStartLawKernel P.1 BM D T U hreadout hkernel R Aᶜ = 0 :=
      fun R => ae_iff.mp (hstart R)
    simp only [hz, lintegral_zero, smul_zero]
  -- Closedness transfers antisymmetry to the same weak limit.
  exact closed_ae_of_weak_limit _ Q hQ A hA (fun n => hces (s n))


/-- A dense slope set admits deterministic strict approaches from either side,
by `Dense.exists_seq_strictMono_tendsto` and its right-sided counterpart. -/
theorem exists_dense_slope_strict_approaches (D : Set ℝ) (hdense : Dense D) (lam : ℝ) :
    ∃ (l r : ℕ → D), StrictMono l ∧ StrictAnti r ∧
      (∀ n, (l n : ℝ) < lam ∧ lam < (r n : ℝ)) ∧
      Tendsto l atTop (comap (fun a : D => (a : ℝ)) (𝓝[<] lam)) ∧
      Tendsto r atTop (comap (fun a : D => (a : ℝ)) (𝓝[>] lam)) := by
  -- Pick strict monotone real sequences in the dense set.
  obtain ⟨l, hlmono, hlmem, hllim⟩ := hdense.exists_seq_strictMono_tendsto lam
  obtain ⟨r, hranti, hrmem, hrlim⟩ := hdense.exists_seq_strictAnti_tendsto lam
  let lD : ℕ → D := fun n => ⟨l n, (hlmem n).2⟩
  let rD : ℕ → D := fun n => ⟨r n, (hrmem n).2⟩
  refine ⟨lD, rD, hlmono, hranti, fun n => ⟨(hlmem n).1, (hrmem n).1⟩, ?_, ?_⟩
  -- Their ordinary limits and strict bounds give the one-sided filter limits.
  · apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hllim, Filter.Eventually.of_forall fun n => (hlmem n).1⟩
  · apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hrlim, Filter.Eventually.of_forall fun n => (hrmem n).1⟩


/-- Literal left dense limits give an almost-everywhere measurable continuous
spatial increment profile on `extendedProbability`, using
`PathLaws.aemeasurable_continuousMap_of_eval` and `dense_signed_limit`. -/
theorem dense_left_spatial_profile_aemeasurable
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (t lam : ℝ) (F : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hlim : ∀ᵐ p ∂ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .minus ((t,x),(t,y)) (F p y - F p x)) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    AEMeasurable (fun p => (⟨fun q => F p q.2 - F p q.1, by fun_prop⟩ : C(ℝ × ℝ, ℝ)))
      (extendedProbability ν) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  obtain ⟨l, _, _, _, _, hl, _⟩ := exists_dense_slope_strict_approaches D hdense lam
  -- Each dense-slope evaluation is measurable before completion.
  have heval (n : ℕ) (x y : ℝ) : AEMeasurable
      (fun p : ExtendedSpace HermiteSobolev.HDual D =>
        extendedBusemann p (l n) ((t,x),(t,y))) ν := by
    change AEMeasurable (fun p : ExtendedSpace HermiteSobolev.HDual D =>
      p.2 (l n) ((t,x),(t,y))) ν
    exact ((ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply (l n)).comp measurable_snd)).aemeasurable
  have hevalc (n : ℕ) (x y : ℝ) := aemeasurable_on_completion ν (heval n x y)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  apply PathLaws.aemeasurable_continuousMap_of_eval
  intro q
  -- The deterministic left sequence converges to the given literal increment.
  apply aemeasurable_of_tendsto_metrizable_ae' (fun n => hevalc n q.1 q.2)
  change ∀ᵐ p ∂ν.completion, _
  rw [Measure.ae_completion]
  filter_upwards [hlim] with p hp
  exact (hp q.1 q.2).comp hl

/-- Literal right dense limits give an almost-everywhere measurable continuous
spatial increment profile on `extendedProbability`, using
`PathLaws.aemeasurable_continuousMap_of_eval` and `dense_signed_limit`. -/
theorem dense_right_spatial_profile_aemeasurable
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (t lam : ℝ) (F : ExtendedSpace HermiteSobolev.HDual D → C(ℝ, ℝ))
    (hlim : ∀ᵐ p ∂ν, ∀ x y : ℝ,
      dense_signed_limit D (extendedBusemann p) lam .plus ((t,x),(t,y)) (F p y - F p x)) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    AEMeasurable (fun p => (⟨fun q => F p q.2 - F p q.1, by fun_prop⟩ : C(ℝ × ℝ, ℝ)))
      (extendedProbability ν) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  obtain ⟨_, l, _, _, _, _, hl⟩ := exists_dense_slope_strict_approaches D hdense lam
  -- Each dense-slope evaluation is measurable before completion.
  have heval (n : ℕ) (x y : ℝ) : AEMeasurable
      (fun p : ExtendedSpace HermiteSobolev.HDual D =>
        extendedBusemann p (l n) ((t,x),(t,y))) ν := by
    change AEMeasurable (fun p : ExtendedSpace HermiteSobolev.HDual D =>
      p.2 (l n) ((t,x),(t,y))) ν
    exact ((ContinuousMap.measurable_eval _).comp
      ((measurable_pi_apply (l n)).comp measurable_snd)).aemeasurable
  have hevalc (n : ℕ) (x y : ℝ) := aemeasurable_on_completion ν (heval n x y)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  apply PathLaws.aemeasurable_continuousMap_of_eval
  intro q
  -- The deterministic right sequence converges to the given literal increment.
  apply aemeasurable_of_tendsto_metrizable_ae' (fun n => hevalc n q.1 q.2)
  change ∀ᵐ p ∂ν.completion, _
  rw [Measure.ae_completion]
  filter_upwards [hlim] with p hp
  exact (hp q.1 q.2).comp hl



/-- Equality of the projected laws transports a shared pointwise limit of two
measurable sequences, using `measurableSet_tendsto_fun` and the projection in
`exists_enlarged_slope_window_limit`. -/
theorem common_limit_of_equal_projection
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Y) (f : Ω → X) (g : Y → X)
    (hf : Measurable f) (hg : Measurable g) (hmap : μ.map f = ν.map g)
    (a b : ℕ → X → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hlim : ∀ᵐ ω ∂μ, ∃ z : ℝ,
      Tendsto (fun n => a n (f ω)) atTop (𝓝 z) ∧
      Tendsto (fun n => b n (f ω)) atTop (𝓝 z)) :
    ∀ᵐ y ∂ν, ∃ z : ℝ,
      Tendsto (fun n => a n (g y)) atTop (𝓝 z) ∧
      Tendsto (fun n => b n (g y)) atTop (𝓝 z) := by
  classical
  let L : X → ℝ := fun x => limUnder atTop (fun n => a n x)
  have hL : Measurable L := (StronglyMeasurable.limUnder
    (fun n => (ha n).stronglyMeasurable)).measurable
  let A : Set X := {x | Tendsto (fun n => a n x) atTop (𝓝 (L x)) ∧
    Tendsto (fun n => b n x) atTop (𝓝 (L x))}
  have hA : MeasurableSet A := (measurableSet_tendsto_fun ha hL).inter
    (measurableSet_tendsto_fun hb hL)
  -- The measurable limit representative equals the original common limit.
  have hsource : ∀ᵐ ω ∂μ, f ω ∈ A := by
    filter_upwards [hlim] with ω hω
    obtain ⟨z, hz₁, hz₂⟩ := hω
    have heq : L (f ω) = z := hz₁.limUnder_eq
    exact ⟨heq ▸ hz₁, heq ▸ hz₂⟩
  -- The exact common projection transports the event to the enlarged law.
  have htarget : ∀ᵐ y ∂ν, g y ∈ A := by
    apply (ae_map_iff hg.aemeasurable hA).1
    rw [← hmap]
    exact (ae_map_iff hf.aemeasurable hA).2 hsource
  filter_upwards [htarget] with y hy
  exact ⟨L (g y), hy.1, hy.2⟩


/-- The common projected limits and an almost-sure order sandwich identify
finite-vector laws, using `common_limit_of_equal_projection` and
`Measure.map_congr`. -/
theorem identDistrib_of_projected_sandwich
    {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Y) (f : Ω → X) (g : Y → X)
    (hf : Measurable f) (hg : Measurable g) (hmap : μ.map f = ν.map g)
    (d : ℕ) (a b : ℕ → X → Fin d → ℝ)
    (ha : ∀ n i, Measurable (fun x => a n x i))
    (hb : ∀ n i, Measurable (fun x => b n x i))
    (u : Ω → Fin d → ℝ) (v : Y → Fin d → ℝ)
    (hlim : ∀ᵐ ω ∂μ, ∀ i,
      Tendsto (fun n => a n (f ω) i) atTop (𝓝 (u ω i)) ∧
      Tendsto (fun n => b n (f ω) i) atTop (𝓝 (u ω i)))
    (hsand : ∀ᵐ y ∂ν, ∀ i,
      (∀ n, a n (g y) i ≤ v y i ∧ v y i ≤ b n (g y) i) ∨
      (∀ n, b n (g y) i ≤ v y i ∧ v y i ≤ a n (g y) i)) :
    IdentDistrib u v μ ν := by
  classical
  let L : X → Fin d → ℝ := fun x i => limUnder atTop (fun n => a n x i)
  have hL : Measurable L := by
    apply Measurable.of_eval
    intro i
    exact (StronglyMeasurable.limUnder (fun n => (ha n i).stronglyMeasurable)).measurable
  -- Each coordinate has a common limit under the enlarged projection.
  have hcommon : ∀ᵐ y ∂ν, ∀ i, ∃ z : ℝ,
      Tendsto (fun n => a n (g y) i) atTop (𝓝 z) ∧
      Tendsto (fun n => b n (g y) i) atTop (𝓝 z) := by
    apply ae_all_iff.mpr
    intro i
    apply common_limit_of_equal_projection μ ν f g hf hg hmap
      (fun n x => a n x i) (fun n x => b n x i) (fun n => ha n i) (fun n => hb n i)
    filter_upwards [hlim] with ω hω
    exact ⟨u ω i, (hω i).1, (hω i).2⟩
  have hu : u =ᵐ[μ] L ∘ f := by
    filter_upwards [hlim] with ω hω
    funext i
    exact ((hω i).1.limUnder_eq).symm
  -- In either spatial orientation, the sandwich pins the new coordinate to the common limit.
  have hv : v =ᵐ[ν] L ∘ g := by
    filter_upwards [hcommon, hsand] with y hy hs
    funext i
    obtain ⟨z, hza, hzb⟩ := hy i
    have heq : L (g y) i = z := hza.limUnder_eq
    have hvz : v y i = z := by
      rcases hs i with h | h
      · exact le_antisymm (ge_of_tendsto' hzb (fun n => (h n).2))
          (le_of_tendsto' hza (fun n => (h n).1))
      · exact le_antisymm (ge_of_tendsto' hza (fun n => (h n).2))
          (le_of_tendsto' hzb (fun n => (h n).1))
    exact hvz.trans heq.symm
  -- The measurable limit vector factors through the common projected law.
  refine ⟨((hL.comp hf).aemeasurable.congr hu.symm),
    ((hL.comp hg).aemeasurable.congr hv.symm), ?_⟩
  calc
    μ.map u = μ.map (L ∘ f) := Measure.map_congr hu
    _ = (μ.map f).map L := (Measure.map_map hL hf).symm
    _ = (ν.map g).map L := by rw [hmap]
    _ = ν.map (L ∘ g) := Measure.map_map hL hg
    _ = ν.map v := (Measure.map_congr hv).symm


/-- The two deterministic dense approaches sandwich the inserted tilt on one
window event, by `cesaro_window_subsequence_slope_order`. -/
theorem cesaro_window_inserted_slope_sandwich
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (lam T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S l : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 l S (U (S, l) p))
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout (insert lam D) T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM (insert lam D) T U R (hreadout R)))
    [Countable ↥(insert lam D)] [IsProbabilityMeasure P.1] [PolishSpace HermiteSobolev.HDual]
    [PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)]
    [BorelSpace (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)]
    (s : ℕ → Set.Iio T)
    (Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T))
    (hQ : Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM (insert lam D) T U hreadout hkernel (s n),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM (insert lam D) T U hreadout hkernel (s n)⟩ :
      ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T))) atTop
      (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)) inferInstance Q))
    (l r : ℕ → D) (hlr : ∀ n, (l n : ℝ) ≤ lam ∧ lam ≤ (r n : ℝ))
    (x y : ℝ) (hxy : x ≤ y) :
    ∀ᵐ p ∂(Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)),
      ∀ n, p.2 ⟨l n, Set.subset_insert lam D (l n).2⟩ ((⟨T, le_rfl⟩,x),(⟨T, le_rfl⟩,y)) ≤
        p.2 ⟨lam, Set.mem_insert lam D⟩ ((⟨T, le_rfl⟩,x),(⟨T, le_rfl⟩,y)) ∧
        p.2 ⟨lam, Set.mem_insert lam D⟩ ((⟨T, le_rfl⟩,x),(⟨T, le_rfl⟩,y)) ≤
        p.2 ⟨r n, Set.subset_insert lam D (r n).2⟩ ((⟨T, le_rfl⟩,x),(⟨T, le_rfl⟩,y)) := by
  -- Intersect only the countably many fixed-pair events used by the approaches.
  apply ae_all_iff.mpr
  intro n
  filter_upwards [cesaro_window_subsequence_slope_order ι P W hW Z hZ BM hBM (insert lam D) T
    U hU hreadout hkernel s Q hQ ⟨l n, Set.subset_insert lam D (l n).2⟩
      ⟨lam, Set.mem_insert lam D⟩ (hlr n).1 ⟨T, le_rfl⟩ x y hxy,
    cesaro_window_subsequence_slope_order ι P W hW Z hZ BM hBM (insert lam D) T
    U hU hreadout hkernel s Q hQ ⟨lam, Set.mem_insert lam D⟩
      ⟨r n, Set.subset_insert lam D (r n).2⟩ (hlr n).2 ⟨T, le_rfl⟩ x y hxy] with p hp hq
  exact ⟨hp, hq⟩

end KPZErgodicity
end
