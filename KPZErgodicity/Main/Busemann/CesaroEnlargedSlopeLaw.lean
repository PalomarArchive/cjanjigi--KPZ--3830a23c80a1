module

public import KPZErgodicity.Main.Provider.CesaroLaw.ExistsExtendedCesaroLimit
public import KPZErgodicity.Main.Busemann.CesaroEnlargedSlopeWindow
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- Extract a common subsequence of prescribed starts and glue their weak limits.
This is the auxiliary prescribed-start form of the construction from tightness
(`lm:tight`) and the weak-limit identification (`eq:weaklim`), using
`exists_finiteStartCesaroLaw_common_subsequence_of_starts` and
`exists_extended_cesaro_limit_of_window_limits`. -/
theorem exists_extended_cesaro_limit_subsequence
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T : ℝ,
      Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)),
      StrictMono φ ∧ IsProbabilityMeasure ν ∧
      ∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν (S ∘ φ) := by
  classical
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : ∀ T : ℝ, PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := fun _ => ⟨⟩
  -- Totalize only the early starts outside each window.
  let s (R : ℝ) (k : ℕ) : Set.Iio R :=
    if h : S k < R then ⟨S k, h⟩ else ⟨R - 1, sub_lt_self R zero_lt_one⟩
  have hs (R : ℝ) : ∀ᶠ k in atTop, (s R k : ℝ) = S k := by
    filter_upwards [hS.eventually (eventually_lt_atBot R)] with k hk
    simp only [s, dite_eq_left hk]
  -- Tightness extracts one subsequence simultaneously at all integer cuts.
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_finiteStartCesaroLaw_common_subsequence_of_starts
    ι P W hW Z hZ BM hBM D U hU hreadout hkernel (fun i => s (-(i : ℝ)))
  have hsub : Tendsto (S ∘ φ) atTop atBot := hS.comp hφ.tendsto_atTop
  have hss (R : ℝ) : ∀ᶠ k in atTop, (s R (φ k) : ℝ) = (S ∘ φ) k :=
    hφ.tendsto_atTop.eventually (hs R)
  -- The compatible limits glue, and their real-cut laws remain weak limits.
  obtain ⟨ν, hν, hw⟩ := exists_extended_cesaro_limit_of_window_limits P.1 BM D U
    hreadout hkernel (S ∘ φ) hsub (fun R k => s R (φ k)) hss Q hQ
  exact ⟨φ, ν, hφ, hν, hw⟩

/-- The full slope restriction is measurable, coordinate by coordinate, as in
`finiteStartSlopeProjection`. -/
theorem measurable_extendedSlopeProjection {Ω : Type*} [MeasurableSpace Ω]
    (D E : Set ℝ) (hDE : D ⊆ E) :
    Measurable (fun p : ExtendedSpace Ω E =>
      ((p.1, fun lam : D => p.2 ⟨lam.1, hDE lam.2⟩) : ExtendedSpace Ω D)) := by
  -- Keep the base coordinate and select the retained slope coordinates.
  exact measurable_fst.prodMk (Measurable.of_eval fun lam =>
    (measurable_pi_apply (⟨lam.1, hDE lam.2⟩ : E)).comp measurable_snd)

/-- Weak limits along common starts have matching cut laws under slope projection,
by `finiteStartCesaroLaw_map_slopeProjection`. -/
theorem cesaro_limit_window_slopeProjection
    (P : Measure HermiteSobolev.HDual) (BM : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure P] [IsProbabilityMeasure BM]
    (D E : Set ℝ) [Countable D] [Countable E] (hDE : D ⊆ E)
    (T : ℝ) (U : BrownianStartFamily HermiteSobolev.HDual)
    (hD : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U R) (P.prod BM))
    (hE : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout E T U R) (P.prod BM))
    (kD : Measurable (fun R => finiteStartLaw P BM D T U R (hD R)))
    (kE : Measurable (fun R => finiteStartLaw P BM E T U R (hE R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (μ : Measure (ExtendedSpace HermiteSobolev.HDual E)) [IsProbabilityMeasure μ]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hν : cesaro_weak_convergence P BM D T U hD kD ν S)
    (hμ : cesaro_weak_convergence P BM E T U hE kE μ (S ∘ φ)) :
    (μ.map (extendedFutureRestriction E T)).map (finiteStartSlopeProjection D E hDE T) =
      ν.map (extendedFutureRestriction D T) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual D T) := ⟨⟩
  let : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual E T) := ⟨⟩
  -- Both comap filters are represented by the same eventually valid starts.
  let s (n : ℕ) : Set.Iio T :=
    if hn : S n < T then ⟨S n, hn⟩ else ⟨T - 1, sub_lt_self T zero_lt_one⟩
  have hs : ∀ᶠ n in atTop, (s n : ℝ) = S n := by
    filter_upwards [hS.eventually (eventually_lt_atBot T)] with n hn
    simp only [s, dite_eq_left hn]
  have hf : cesaroSequenceFilter S T = Filter.map s atTop := by
    unfold cesaroSequenceFilter
    have hm : Filter.map S atTop = Filter.map (Subtype.val ∘ s) atTop :=
      Filter.map_congr (by filter_upwards [hs] with n hn; exact hn.symm)
    rw [hm, ← Filter.map_map, Filter.comap_map Subtype.coe_injective]
  have hf' : cesaroSequenceFilter (S ∘ φ) T = Filter.map (s ∘ φ) atTop := by
    unfold cesaroSequenceFilter
    have hm : Filter.map (S ∘ φ) atTop = Filter.map (Subtype.val ∘ (s ∘ φ)) atTop :=
      Filter.map_congr (by
        filter_upwards [hφ.tendsto_atTop.eventually hs] with n hn
        exact hn.symm)
    rw [hm, ← Filter.map_map, Filter.comap_map Subtype.coe_injective]
  let f := finiteStartSlopeProjection (Ω := HermiteSobolev.HDual) D E hDE T
  let Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual E T) :=
    ⟨μ.map (extendedFutureRestriction E T), by infer_instance⟩
  let L : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    ⟨ν.map (extendedFutureRestriction D T), by infer_instance⟩
  let q (n : ℕ) : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual E T) :=
    ⟨finiteStartCesaroLaw P BM E T U hE kE (s (φ n)),
      finiteStartCesaroLaw_isProbabilityMeasure P BM E T U hE kE _⟩
  let l (n : ℕ) : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    ⟨finiteStartCesaroLaw P BM D T U hD kD (s (φ n)),
      finiteStartCesaroLaw_isProbabilityMeasure P BM D T U hD kD _⟩
  -- The two weak certificates supply limits along the same subsequence.
  have hq : Tendsto q atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro b
    have hb := (hμ b).2.2
    rw [hf', Filter.tendsto_map'_iff] at hb
    exact hb
  have hl : Tendsto l atTop (𝓝 L) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro b
    have hb := (hν b).2.2
    rw [hf, Filter.tendsto_map'_iff] at hb
    exact hb.comp hφ.tendsto_atTop
  -- Continuity and the exact finite-start projection identify the two limits.
  have hm := ((ProbabilityMeasure.continuous_map
    (continuous_finiteStartSlopeProjection D E hDE T)).tendsto Q).comp hq
  have heq : (fun n => (q n).map f) = l := by
    funext n
    apply Subtype.ext
    exact finiteStartCesaroLaw_map_slopeProjection P BM D E hDE T U hD hE kD kE _
  change Tendsto (fun n => (q n).map f) atTop (𝓝 (Q.map f)) at hm
  rw [heq] at hm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm hl)


/-- A constructed Cesàro law extends to one additional slope along a strict
subsequence of its own starts. The projection identity follows from
`cesaro_limit_window_slopeProjection` and `exists_unique_extended_future_window_law`. -/
theorem exists_cesaro_limit_law_enlarged_slope
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (hD : D.Countable) (hdense : Dense D) (lam : ℝ)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
      (hE : ∀ (T : ℝ) (R : Set.Iic T),
        AEMeasurable (finiteStartLawReadout (insert lam D) T U R) (P.1.prod BM))
      (kE : ∀ T : ℝ,
        Measurable (fun R => finiteStartLaw P.1 BM (insert lam D) T U R (hE T R)))
      (S : ℕ → ℝ) (φ : ℕ → ℕ)
      (μ : Measure (ExtendedSpace HermiteSobolev.HDual (insert lam D))),
      (∀ S l : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 l S (U (S, l) p)) ∧
      IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
      (∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S) ∧
      StrictMono φ ∧ IsProbabilityMeasure μ ∧
      (∀ T, cesaro_weak_convergence P.1 BM (insert lam D) T U (hE T) (kE T) μ (S ∘ φ)) ∧
      is_cesaro_limit_law P BM (insert lam D) Z μ ∧
      μ.map (fun p => (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)) = ν := by
  classical
  let : Countable D := hD.to_subtype
  let : Countable ↥(insert lam D) := (hD.insert lam).to_subtype
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  -- Package the same physical family on the enlarged slope set at every cut.
  have hp (T : ℝ) := finite_start_law_measurable_provider P.1 W hW Z hZ BM hBM
    (insert lam D) (hD.insert lam) (hdense.mono (subset_insert lam D)) T U hU
  choose hE kE _ using hp
  -- Extract common starts and glue the enlarged window limits.
  obtain ⟨φ, μ, hφ, hμ, hweak⟩ := exists_extended_cesaro_limit_subsequence
    ι P W hW Z hZ BM hBM (insert lam D) U hU hE kE S hS
  let : IsProbabilityMeasure μ := hμ
  have hsub : Tendsto (S ∘ φ) atTop atBot := hS.comp hφ.tendsto_atTop
  have hconstructedE : is_cesaro_limit_law P BM (insert lam D) Z μ :=
    ⟨U, hE, kE, hU, S ∘ φ, hμ, hsub, hweak⟩
  let F : ExtendedSpace HermiteSobolev.HDual (insert lam D) →
      ExtendedSpace HermiteSobolev.HDual D :=
    fun p => (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩)
  have hF : Measurable F := measurable_extendedSlopeProjection D (insert lam D) (subset_insert lam D)
  -- At each cut, both limiting laws are limits of the same projected finite laws.
  have hcuts (T : ℝ) :
      (μ.map (extendedFutureRestriction (insert lam D) T)).map
        (finiteStartSlopeProjection D (insert lam D) (subset_insert lam D) T) =
        ν.map (extendedFutureRestriction D T) :=
    cesaro_limit_window_slopeProjection P.1 BM D (insert lam D) (subset_insert lam D)
      T U (hreadout T) (hE T) (hkernel T) (kE T) ν μ S hS φ hφ (hw T) (hweak T)
  -- Uniqueness of the global law upgrades equality at all cuts to equality of laws.
  let L (T : ℝ) := ν.map (extendedFutureRestriction D T)
  have hprob (T : ℝ) : IsProbabilityMeasure (L T) := by dsimp [L]; infer_instance
  have hcons (T R : ℝ) (hTR : T ≤ R) :
      (L T).map (finiteStartLawRestriction D T R hTR) = L R := by
    dsimp [L]
    rw [Measure.map_map (measurable_finiteStartLawRestriction D T R hTR)
      (continuous_extendedFutureRestriction D T).measurable]
    congr 1
  obtain ⟨Q, _, huniq⟩ := exists_unique_extended_future_window_law D L hprob hcons
  have hνQ : ν = Q := huniq ν ⟨hν, fun _ => rfl⟩
  have hmapprob : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 hμ
  have hmapcuts (T : ℝ) : (μ.map F).map (extendedFutureRestriction D T) = L T := by
    rw [Measure.map_map (continuous_extendedFutureRestriction D T).measurable hF]
    have heq : extendedFutureRestriction D T ∘ F =
        finiteStartSlopeProjection D (insert lam D) (subset_insert lam D) T ∘
          extendedFutureRestriction (insert lam D) T := by
      funext p
      exact (extendedFutureRestriction_slopeProjection D (insert lam D) (subset_insert lam D) T p).symm
    rw [heq, ← Measure.map_map (measurable_finiteStartSlopeProjection D (insert lam D)
      (subset_insert lam D) T) (continuous_extendedFutureRestriction (insert lam D) T).measurable]
    exact hcuts T
  have hmap : μ.map F = ν := (huniq (μ.map F) ⟨hmapprob, hmapcuts⟩).trans hνQ.symm
  exact ⟨U, hreadout, hkernel, hE, kE, S, φ, μ, hU, hν, hS, hw, hφ, hμ,
    hweak, hconstructedE, hmap⟩


end KPZErgodicity
end
