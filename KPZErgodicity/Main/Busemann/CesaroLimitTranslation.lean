module

public import KPZErgodicity.Main.Busemann.CesaroExtendedLimit
public import KPZErgodicity.Main.Busemann.CesaroWindowTranslation
public import KPZErgodicity.Main.Busemann.CesaroWindowGlue
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import HermiteSobolev.Measure.CompletedEvents

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open scoped BoundedContinuousFunction

/-- The cutoff mixture `finiteStartCesaroLaw_cutoff_combination` bounds the effect
of moving the lower endpoint of a fixed window (`lm:tight`). -/
theorem finiteStartCesaroLaw_start_test_lt
    (P : Measure HermiteSobolev.HDual) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure BM] (D : Set ℝ) [Countable D]
    (p q T : ℝ) (hpq : p < q) (hqT : q < T)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (h : ∀ t : ℝ, ∀ u : Set.Iic t,
      AEMeasurable (finiteStartLawReadout D t U u) (P.prod BM))
    (k : ∀ t : ℝ, Measurable (fun u => finiteStartLaw P BM D t U u (h t u)))
    (f : FiniteStartLawSpace HermiteSobolev.HDual D T →ᵇ ℝ) :
    Integrable f (finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨p, hpq.trans hqT⟩) ∧
    Integrable f (finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨q, hqT⟩) ∧
    |(∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨p, hpq.trans hqT⟩) -
      ∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨q, hqT⟩| ≤
      2 * ‖f‖ * (q - p) / (T - p) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.HDual.polishSpace
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  let μ := (finiteStartCesaroLaw P BM D q U (h q) (k q) ⟨p, hpq⟩).map
    (finiteStartLawRestriction D q T hqT.le)
  let ν := finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨q, hqT⟩
  let ρ := finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨p, hpq.trans hqT⟩
  let a := ENNReal.ofReal (q - p) / ENNReal.ofReal (T - p)
  let b := ENNReal.ofReal (T - q) / ENNReal.ofReal (T - p)
  -- Split the average into the earlier interval and the later window law.
  let : IsProbabilityMeasure (finiteStartCesaroLaw P BM D q U (h q) (k q) ⟨p, hpq⟩) :=
    finiteStartCesaroLaw_isProbabilityMeasure P BM D q U (h q) (k q) _
  let : IsProbabilityMeasure μ := inferInstance
  let : IsProbabilityMeasure ν := finiteStartCesaroLaw_isProbabilityMeasure P BM D T U (h T) (k T) _
  let : IsProbabilityMeasure ρ := finiteStartCesaroLaw_isProbabilityMeasure P BM D T U (h T) (k T) _
  have hfμ : Integrable f μ := f.integrable μ
  have hfν : Integrable f ν := f.integrable ν
  refine ⟨f.integrable ρ, hfν, ?_⟩
  have ha : a ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hpq.trans hqT))))
  have hb : b ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hpq.trans hqT))))
  have hm : ρ = a • μ + b • ν :=
    finiteStartCesaroLaw_cutoff_combination P BM D p q T hpq hqT U (h q) (h T) (k q) (k T)
  have hA : a.toReal = (q - p) / (T - p) := by
    simp [a, ENNReal.toReal_div, sub_nonneg.mpr hpq.le, sub_nonneg.mpr (hpq.trans hqT).le]
  have hB : b.toReal = (T - q) / (T - p) := by
    simp [b, ENNReal.toReal_div, sub_nonneg.mpr hqT.le, sub_nonneg.mpr (hpq.trans hqT).le]
  have hsum : a.toReal + b.toReal = 1 := by
    rw [hA, hB, ← add_div]
    have hn : q - p + (T - q) = T - p := by ring
    rw [hn, div_self (ne_of_gt (sub_pos.mpr (hpq.trans hqT)))]
  -- Integrate the mixture and bound the two probability means by the sup norm.
  have hμ : |∫ x, f x ∂μ| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_integral_le_norm μ
  have hν : |∫ x, f x ∂ν| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_integral_le_norm ν
  have hmix : (∫ x, f x ∂ρ) = a.toReal * (∫ x, f x ∂μ) +
      b.toReal * (∫ x, f x ∂ν) := by
    rw [hm, integral_add_measure (hfμ.smul_measure ha) (hfν.smul_measure hb),
      integral_smul_measure, integral_smul_measure]
    rfl
  change |(∫ x, f x ∂ρ) - ∫ x, f x ∂ν| ≤ _
  rw [hmix]
  have heq : a.toReal * (∫ x, f x ∂μ) + b.toReal * (∫ x, f x ∂ν) -
      (∫ x, f x ∂ν) = a.toReal * ((∫ x, f x ∂μ) - ∫ x, f x ∂ν) := by
    have hbeq : b.toReal = 1 - a.toReal := by linarith only [hsum]
    rw [hbeq]
    ring
  rw [heq, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, hA]
  have hdiff : |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ 2 * ‖f‖ := by
    calc
      _ ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂ν| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by linarith only [hμ, hν]
  have hnonneg : 0 ≤ (q - p) / (T - p) :=
    div_nonneg (sub_nonneg.mpr hpq.le) (sub_nonneg.mpr (hpq.trans hqT).le)
  calc
    _ ≤ ((q - p) / (T - p)) * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hdiff hnonneg
    _ = 2 * ‖f‖ * (q - p) / (T - p) := by ring

/-- Moving either lower endpoint of a fixed Cesàro window changes bounded tests
by the interval-length estimate from `finiteStartCesaroLaw_cutoff_combination`. -/
theorem finiteStartCesaroLaw_start_test
    (P : Measure HermiteSobolev.HDual) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure BM] (D : Set ℝ) [Countable D]
    (p q T : ℝ) (hp : p < T) (hq : q < T)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (h : ∀ t : ℝ, ∀ u : Set.Iic t,
      AEMeasurable (finiteStartLawReadout D t U u) (P.prod BM))
    (k : ∀ t : ℝ, Measurable (fun u => finiteStartLaw P BM D t U u (h t u)))
    (f : FiniteStartLawSpace HermiteSobolev.HDual D T →ᵇ ℝ) :
    Integrable f (finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨p, hp⟩) ∧
    Integrable f (finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨q, hq⟩) ∧
    |(∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨p, hp⟩) -
      ∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨q, hq⟩| ≤
      2 * ‖f‖ * |p - q| / (T - min p q) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.HDual.polishSpace
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  let : IsProbabilityMeasure (finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨p, hp⟩) :=
    finiteStartCesaroLaw_isProbabilityMeasure P BM D T U (h T) (k T) _
  let : IsProbabilityMeasure (finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨q, hq⟩) :=
    finiteStartCesaroLaw_isProbabilityMeasure P BM D T U (h T) (k T) _
  refine ⟨f.integrable _, f.integrable _, ?_⟩
  -- Order the endpoints and apply the interval decomposition in the appropriate direction.
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · simpa only [min_eq_left hpq.le, abs_of_nonpos (sub_nonpos.mpr hpq.le), neg_sub] using
      (finiteStartCesaroLaw_start_test_lt P BM D p q T hpq hq U h k f).2.2
  · simp only [sub_self, abs_zero, mul_zero, zero_div, le_refl]
  · rw [min_eq_right hqp.le, abs_of_nonneg (sub_nonneg.mpr hqp.le)]
    rw [abs_sub_comm (∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) ⟨p, hp⟩)]
    exact (finiteStartCesaroLaw_start_test_lt P BM D q p T hqp hp U h k f).2.2

/-- A fixed translation of the starts has a vanishing effect on bounded tests,
by `finiteStartCesaroLaw_start_test` and the common limit at negative infinity. -/
theorem finiteStartCesaroLaw_shifted_start_integral_tendsto
    (P : Measure HermiteSobolev.HDual) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure BM] (D : Set ℝ) [Countable D]
    (T r : ℝ) (U : BrownianStartFamily HermiteSobolev.HDual)
    (h : ∀ t : ℝ, ∀ u : Set.Iic t,
      AEMeasurable (finiteStartLawReadout D t U u) (P.prod BM))
    (k : ∀ t : ℝ, Measurable (fun u => finiteStartLaw P BM D t U u (h t u)))
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (s t : ℕ → Set.Iio T)
    (hs : ∀ᶠ n in atTop, (s n : ℝ) = S n)
    (ht : ∀ᶠ n in atTop, (t n : ℝ) = S n - r)
    (f : FiniteStartLawSpace HermiteSobolev.HDual D T →ᵇ ℝ) (a : ℝ)
    (hlim : Tendsto (fun n => ∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (s n))
      atTop (𝓝 a)) :
    Tendsto (fun n => ∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (t n))
      atTop (𝓝 a) := by
  -- Both translated lower endpoints have the same diverging denominator.
  have hmin (x : ℝ) : min (x - r) x = x + min (-r) 0 := by
    rw [sub_eq_add_neg, ← min_add_add_left]
    simp only [add_zero]
  have hden : Tendsto (fun n => T - min (S n - r) (S n)) atTop atTop := by
    have hc : Tendsto (fun n => (T - min (-r) 0) + -(S n)) atTop atTop :=
      tendsto_atTop_add_const_left atTop _ (tendsto_neg_atBot_atTop.comp hS)
    convert hc using 1
    funext n
    rw [hmin]
    ring
  have herr : Tendsto (fun n => 2 * ‖f‖ * |r| / (T - min (S n - r) (S n)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  -- Apply the fixed-window estimate once the totalized starts agree with S.
  have hbound : ∀ᶠ n in atTop,
      |(∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (t n)) -
        ∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (s n)| ≤
        2 * ‖f‖ * |r| / (T - min (S n - r) (S n)) := by
    filter_upwards [hs, ht] with n hsn htn
    have hb := (finiteStartCesaroLaw_start_test P BM D (t n) (s n) T (t n).2 (s n).2 U h k f).2.2
    change |(∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (t n)) -
      ∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (s n)| ≤ _ at hb
    have heq : S n - r - S n = -r := by ring
    simpa only [htn, hsn, heq, abs_neg] using hb
  -- The vanishing difference transfers the known integral limit.
  have hdiff : Tendsto (fun n =>
      (∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (t n)) -
        ∫ x, f x ∂finiteStartCesaroLaw P BM D T U (h T) (k T) (s n)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _) hbound herr
  have hsum := hdiff.add hlim
  simpa only [zero_add, sub_add_cancel] using hsum

/-- The actual common Cesàro limit is invariant under the window translation,
using `finiteStartCesaroLaw_map_windowTranslation` and `cesaro_weak_convergence`. -/
theorem finiteStartCesaroLaw_weak_limit_windowTranslation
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
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (h : ∀ t : ℝ, ∀ u : Set.Iic t,
      AEMeasurable (finiteStartLawReadout D t U u) (P.1.prod BM))
    (k : ∀ t : ℝ, Measurable (fun u => finiteStartLaw P.1 BM D t U u (h t u)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hw : ∀ t : ℝ, cesaro_weak_convergence P.1 BM D t U (h t) (k t) ν S)
    (T r z : ℝ) :
    (ν.map (extendedFutureRestriction D (T + r))).map (finiteStartWindowTranslation R D T r z) =
      ν.map (extendedFutureRestriction D T) := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici (T + r)) := isClosed_Ici.locallyCompactSpace
  -- Totalize the starts and identify their mapped filter with the frozen sequence filter.
  let s (v : ℝ) (n : ℕ) : Set.Iio v :=
    if hn : S n < v then ⟨S n, hn⟩ else ⟨v - 1, sub_lt_self v zero_lt_one⟩
  have hs (v : ℝ) : ∀ᶠ n in atTop, (s v n : ℝ) = S n := by
    filter_upwards [hS.eventually (eventually_lt_atBot v)] with n hn
    simp only [s, dite_eq_left hn]
  have hfilter (v : ℝ) : cesaroSequenceFilter S v = Filter.map (s v) atTop := by
    unfold cesaroSequenceFilter
    have hm : Filter.map S atTop = Filter.map (Subtype.val ∘ s v) atTop :=
      Filter.map_congr (by filter_upwards [hs v] with n hn; exact hn.symm)
    rw [hm, ← Filter.map_map, Filter.comap_map Subtype.coe_injective]
  let t (n : ℕ) : Set.Iio T :=
    if hn : S n - r < T then ⟨S n - r, hn⟩ else ⟨T - 1, sub_lt_self T zero_lt_one⟩
  have ht : ∀ᶠ n in atTop, (t n : ℝ) = S n - r := by
    filter_upwards [hS.eventually (eventually_lt_atBot (T + r))] with n hn
    have hn' : S n - r < T := by linarith
    simp only [t, dite_eq_left hn']
  let g : C(FiniteStartLawSpace HermiteSobolev.HDual D (T + r),
      FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    ⟨finiteStartWindowTranslation R D T r z, continuous_finiteStartWindowTranslation R D T r z⟩
  let μ : FiniteMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    ⟨(ν.map (extendedFutureRestriction D (T + r))).map g, by infer_instance⟩
  let ρ : FiniteMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    ⟨ν.map (extendedFutureRestriction D T), by infer_instance⟩
  -- Bounded continuous tests determine the two finite window laws.
  have heq : μ = ρ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    have htarget := (hw T f).2.2
    rw [hfilter T, Filter.tendsto_map'_iff] at htarget
    have hshift := finiteStartCesaroLaw_shifted_start_integral_tendsto P.1 BM D T r U h k
      S hS (s T) t (hs T) ht f _ htarget
    have hsource := (hw (T + r) (f.compContinuous g)).2.2
    rw [hfilter (T + r), Filter.tendsto_map'_iff] at hsource
    have hmap (m : Measure (FiniteStartLawSpace HermiteSobolev.HDual D (T + r))) :
        (∫ x, f x ∂m.map g) = ∫ x, f (g x) ∂m :=
      integral_map g.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
    -- Translate the same finite-start law after the starts become admissible.
    have hcov : ∀ᶠ n in atTop,
        (finiteStartCesaroLaw P.1 BM D (T + r) U (h (T + r)) (k (T + r)) (s (T + r) n)).map g =
          finiteStartCesaroLaw P.1 BM D T U (h T) (k T) (t n) := by
      filter_upwards [hs (T + r), ht] with n hsn htn
      have he : s (T + r) n = ⟨(t n : ℝ) + r, by change (t n : ℝ) + r < T + r; have hlt : (t n : ℝ) < T := (t n).2; linarith only [hlt]⟩ := by
        apply Subtype.ext
        change (s (T + r) n : ℝ) = (t n : ℝ) + r
        linarith
      rw [he]
      exact finiteStartCesaroLaw_map_windowTranslation ι A R P W hW hrecall Z hZ BM hBM D U hU
        T r z (t n) (h T) (h (T + r)) (k T) (k (T + r))
    have hpull : Tendsto (fun n => ∫ x, f x ∂finiteStartCesaroLaw P.1 BM D T U (h T) (k T) (t n))
        atTop (𝓝 (∫ x, f x ∂(ν.map (extendedFutureRestriction D (T + r))).map g)) := by
      have hh : Tendsto (fun n => ∫ x, f x ∂(finiteStartCesaroLaw P.1 BM D (T + r) U
          (h (T + r)) (k (T + r)) (s (T + r) n)).map g) atTop
          (𝓝 (∫ x, f x ∂(ν.map (extendedFutureRestriction D (T + r))).map g)) := by
        simpa only [hmap, Function.comp_def, BoundedContinuousFunction.compContinuous_apply] using hsource
      apply hh.congr'
      filter_upwards [hcov] with n hn
      rw [hn]
    exact tendsto_nhds_unique hpull hshift
  exact congrArg (fun m : FiniteMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) => (m : Measure (FiniteStartLawSpace HermiteSobolev.HDual D T))) heq

/-- The action `extendedTranslation` is continuous by the canonical dual symmetry
and `ContinuousMap.continuous_precomp`. -/
theorem continuous_extendedTranslation
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ) (r z : ℝ) :
    Continuous (extendedTranslation R D r z) := by
  let i : C((ℝ × ℝ) × (ℝ × ℝ), (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun q => ((r + q.1.1, z + q.1.2), (r + q.2.1, z + q.2.2)), by fun_prop⟩
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι A R
  have hcoe : (G (.shift r z) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shift r z) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG _)
  -- The dual coordinate is continuous and each path is precomposed with i.
  apply Continuous.prodMk
  · rw [← hcoe]
    exact (G (.shift r z)).continuous.comp continuous_fst
  · apply continuous_pi
    intro lam
    change Continuous (fun p : ExtendedSpace HermiteSobolev.HDual D => (p.2 lam).comp i)
    exact (ContinuousMap.continuous_precomp i).comp ((continuous_apply lam).comp continuous_snd)

/-- The map `extendedFutureRestriction` is continuous by
`ContinuousMap.continuous_precomp`. -/
theorem continuous_extendedFutureRestriction
    (D : Set ℝ) (T : ℝ) :
    Continuous (extendedFutureRestriction (Ω := HermiteSobolev.HDual) D T) := by
  let i : C(BrownianFuturePoint T × BrownianFuturePoint T, (ℝ × ℝ) × (ℝ × ℝ)) :=
    ⟨fun q => ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)), by fun_prop⟩
  -- Restriction is precomposition with the inclusion of future points.
  apply Continuous.prodMk continuous_fst
  apply continuous_pi
  intro lam
  change Continuous (fun p : ExtendedSpace HermiteSobolev.HDual D => (p.2 lam).comp i)
  exact (ContinuousMap.continuous_precomp i).comp ((continuous_apply lam).comp continuous_snd)

/-- Window invariance lifts to the completed extended law by
`exists_unique_extended_future_window_law` and `MeasurePreserving.completion_self`. -/
theorem extendedTranslation_measurePreserving_of_windows
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (r z : ℝ)
    (hw : ∀ T : ℝ,
      (ν.map (extendedFutureRestriction D (T + r))).map (finiteStartWindowTranslation R D T r z) =
        ν.map (extendedFutureRestriction D T)) :
    @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D)
      (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) (extendedSigma ν)
      (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  let L (T : ℝ) := ν.map (extendedFutureRestriction D T)
  have hprob (T : ℝ) : IsProbabilityMeasure (L T) := by dsimp [L]; infer_instance
  have hcons (T V : ℝ) (hTV : T ≤ V) :
      (L T).map (finiteStartLawRestriction D T V hTV) = L V := by
    -- Restricting first to T and then to V equals direct restriction to V.
    dsimp [L]
    rw [Measure.map_map (measurable_finiteStartLawRestriction D T V hTV)
      (continuous_extendedFutureRestriction D T).measurable]
    congr 1
  obtain ⟨Q, hQ, huniq⟩ := exists_unique_extended_future_window_law D L hprob hcons
  have hν : ν = Q := huniq ν ⟨inferInstance, fun _ => rfl⟩
  let F := extendedTranslation R D r z
  have hF : Measurable F := (continuous_extendedTranslation R D r z).measurable
  have hwin (T : ℝ) : (ν.map F).map (extendedFutureRestriction D T) = L T := by
    -- Translation and restriction commute, so the assumed window identity applies.
    rw [Measure.map_map (continuous_extendedFutureRestriction D T).measurable hF]
    have heq : extendedFutureRestriction D T ∘ F =
        finiteStartWindowTranslation R D T r z ∘ extendedFutureRestriction D (T + r) := by
      funext p
      exact (extendedFutureRestriction_translation R D T r z p).symm
    rw [heq, ← Measure.map_map (measurable_finiteStartWindowTranslation R D T r z)
      (continuous_extendedFutureRestriction D (T + r)).measurable]
    exact hw T
  have hFprob : IsProbabilityMeasure (ν.map F) := by infer_instance
  have hmap : ν.map F = ν := (huniq (ν.map F) ⟨hFprob, hwin⟩).trans hν.symm
  -- Complete the ordinary measure-preserving map without changing its action.
  exact (show MeasurePreserving F ν ν from ⟨hF, hmap⟩).completion_self

/-- Every actual common Cesàro limit satisfies the completed spacetime translation
clause in `exists_extended_probability_law`. -/
theorem extended_cesaro_limit_translation_measurePreserving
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
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (h : ∀ t : ℝ, ∀ u : Set.Iic t,
      AEMeasurable (finiteStartLawReadout D t U u) (P.1.prod BM))
    (k : ∀ t : ℝ, Measurable (fun u => finiteStartLaw P.1 BM D t U u (h t u)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hw : ∀ t : ℝ, cesaro_weak_convergence P.1 BM D t U (h t) (k t) ν S)
    (r z : ℝ) :
    @MeasurePreserving (ExtendedSpace HermiteSobolev.HDual D)
      (ExtendedSpace HermiteSobolev.HDual D) (extendedSigma ν) (extendedSigma ν)
      (extendedTranslation R D r z) (extendedProbability ν) (extendedProbability ν) := by
  -- Identify all translated windows, then use uniqueness and completion.
  apply extendedTranslation_measurePreserving_of_windows R D ν r z
  intro T
  exact finiteStartCesaroLaw_weak_limit_windowTranslation ι A R P W hW hrecall Z hZ
    BM hBM D U hU h k ν S hS hw T r z

end KPZErgodicity

end
