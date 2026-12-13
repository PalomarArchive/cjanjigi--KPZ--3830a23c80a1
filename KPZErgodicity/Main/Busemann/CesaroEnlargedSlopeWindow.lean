module

public import KPZErgodicity.Main.Busemann.CesaroWindowTight
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs
public import KPZErgodicity.Main.Busemann.CesaroLimitTranslation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- Restrict the slope coordinates of the window carrier, preserving its base
coordinate, as in `finiteStartLawReadout`. -/
def finiteStartSlopeProjection {Ω : Type*} (D E : Set ℝ) (hDE : D ⊆ E) (T : ℝ)
    (p : FiniteStartLawSpace Ω E T) : FiniteStartLawSpace Ω D T :=
  (p.1, fun lam => p.2 ⟨lam.1, hDE lam.2⟩)

/-- The coordinate restriction in `finiteStartSlopeProjection` is continuous,
using `continuous_fst.prodMk`, `continuous_pi`, and `continuous_apply`. -/
theorem continuous_finiteStartSlopeProjection {Ω : Type*} [TopologicalSpace Ω]
    (D E : Set ℝ) (hDE : D ⊆ E) (T : ℝ) :
    Continuous (finiteStartSlopeProjection (Ω := Ω) D E hDE T) := by
  -- Both the base and each retained slope are coordinate projections.
  exact continuous_fst.prodMk (continuous_pi fun lam =>
    (continuous_apply (⟨lam.1, hDE lam.2⟩ : E)).comp continuous_snd)

/-- The coordinate restriction in `finiteStartSlopeProjection` is measurable,
using `measurable_fst.prodMk`, `Measurable.of_eval`, and `measurable_pi_apply`. -/
theorem measurable_finiteStartSlopeProjection {Ω : Type*} [MeasurableSpace Ω]
    (D E : Set ℝ) (hDE : D ⊆ E) (T : ℝ) :
    Measurable (finiteStartSlopeProjection (Ω := Ω) D E hDE T) := by
  -- Measurability follows coordinate by coordinate.
  exact measurable_fst.prodMk (Measurable.of_eval fun lam =>
    (measurable_pi_apply (⟨lam.1, hDE lam.2⟩ : E)).comp measurable_snd)

/-- The literal `finiteStartLawReadout` commutes with slope restriction. -/
theorem finiteStartLawReadout_slopeProjection {Ω : Type*} (D E : Set ℝ)
    (hDE : D ⊆ E) (T : ℝ) (U : BrownianStartFamily Ω) (S : Set.Iic T) :
    finiteStartSlopeProjection D E hDE T ∘ finiteStartLawReadout E T U S =
      finiteStartLawReadout D T U S := by
  -- Each coordinate uses the same start and the same physical solution.
  rfl

 /-- Slope projection commutes with `extendedFutureRestriction` on every path. -/
theorem extendedFutureRestriction_slopeProjection {Ω : Type*} (D E : Set ℝ)
    (hDE : D ⊆ E) (T : ℝ) (p : ExtendedSpace Ω E) :
    finiteStartSlopeProjection D E hDE T (extendedFutureRestriction E T p) =
      extendedFutureRestriction D T (p.1, fun lam => p.2 ⟨lam.1, hDE lam.2⟩) := by
  -- Both sides retain the same paths and restrict their time coordinates.
  rfl

/-- The `finiteStartLaw` at a guarded start projects to the original slope law. -/
theorem finiteStartLaw_map_slopeProjection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (BM : Measure C(ℝ, ℝ)) (D E : Set ℝ) (hDE : D ⊆ E)
    (T : ℝ) (U : BrownianStartFamily Ω) (S : Set.Iic T)
    (hD : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM))
    (hE : AEMeasurable (finiteStartLawReadout E T U S) (P.prod BM)) :
    (finiteStartLaw P BM E T U S hE).map (finiteStartSlopeProjection D E hDE T) =
      finiteStartLaw P BM D T U S hD := by
  -- Replace measurable representatives by their almost everywhere equal readouts.
  rw [finiteStartLaw, Measure.mapₗ_mk_apply_of_aemeasurable hE,
    finiteStartLaw, Measure.mapₗ_mk_apply_of_aemeasurable hD]
  -- Composition is literally the original readout.
  rw [AEMeasurable.map_map_of_aemeasurable
    (measurable_finiteStartSlopeProjection D E hDE T).aemeasurable hE,
    finiteStartLawReadout_slopeProjection]

/-- The `finiteStartCesaroLaw` projects to the original Cesàro window law. -/
theorem finiteStartCesaroLaw_map_slopeProjection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (BM : Measure C(ℝ, ℝ)) (D E : Set ℝ) (hDE : D ⊆ E)
    (T : ℝ) (U : BrownianStartFamily Ω)
    (hD : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U R) (P.prod BM))
    (hE : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout E T U R) (P.prod BM))
    (kD : Measurable (fun R => finiteStartLaw P BM D T U R (hD R)))
    (kE : Measurable (fun R => finiteStartLaw P BM E T U R (hE R)))
    (S : Set.Iio T) :
    (finiteStartCesaroLaw P BM E T U hE kE S).map
      (finiteStartSlopeProjection D E hDE T) = finiteStartCesaroLaw P BM D T U hD kD S := by
  let f := finiteStartSlopeProjection (Ω := Ω) D E hDE T
  have hf : Measurable f := measurable_finiteStartSlopeProjection D E hDE T
  -- The time measure and normalizing weight are unchanged by slope restriction.
  rw [finiteStartCesaroLaw, Measure.map_smul _ hf.aemeasurable, finiteStartCesaroLaw]
  congr 1
  ext A hA
  rw [Measure.map_apply hf hA,
    Measure.bind_apply (hf hA) (finiteStartLawKernel P BM E T U hE kE).aemeasurable,
    Measure.bind_apply hA (finiteStartLawKernel P BM D T U hD kD).aemeasurable]
  -- Equality of the guarded laws identifies the integrands at every start.
  apply lintegral_congr
  intro R
  change finiteStartLaw P BM E T U R (hE R) (f ⁻¹' A) =
    finiteStartLaw P BM D T U R (hD R) A
  rw [← Measure.map_apply hf hA, finiteStartLaw_map_slopeProjection]

/-- The fixed-window enlargement retains the original weak limit along a
subsequence of its original starts, by `exists_finiteStartCesaroLaw_window_subsequence`
and `cesaro_weak_convergence` (`eq:weaklim`). -/
theorem exists_enlarged_slope_window_limit
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (hD : D.Countable) (hdense : Dense D) (lam T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S l : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 l S (U (S, l) p))
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν S) :
    letI : Countable D := hD.to_subtype
    letI : IsProbabilityMeasure P.1 := P.2.1
    letI : Countable ↥(insert lam D) := (hD.insert lam).to_subtype
    letI : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
    letI : PolishSpace (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T) := ⟨⟩
    letI : BorelSpace (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T) := inferInstance
    letI : TopologicalSpace (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)) := inferInstance
    ∃ (hE : ∀ R : Set.Iic T,
        AEMeasurable (finiteStartLawReadout (insert lam D) T U R) (P.1.prod BM))
      (kE : Measurable (fun R => finiteStartLaw P.1 BM (insert lam D) T U R (hE R)))
      (s : ℕ → Set.Iio T) (φ : ℕ → ℕ)
      (Q : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)),
      (∀ᶠ n in atTop, (s n : ℝ) = S n) ∧ StrictMono φ ∧
      Tendsto (fun n => (⟨finiteStartCesaroLaw P.1 BM (insert lam D) T U hE kE (s (φ n)),
        finiteStartCesaroLaw_isProbabilityMeasure P.1 BM (insert lam D) T U hE kE (s (φ n))⟩ :
        ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)))
        atTop (@nhds (ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)) inferInstance Q) ∧
      (Q : Measure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)).map
        (finiteStartSlopeProjection D (insert lam D) (subset_insert lam D) T) =
        ν.map (extendedFutureRestriction D T) := by
  classical
  let : Countable D := hD.to_subtype
  let : Countable ↥(insert lam D) := (hD.insert lam).to_subtype
  let : IsProbabilityMeasure P.1 := P.2.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- The provider constructs the enlarged readout from the same physical family.
  obtain ⟨hE, kE, _⟩ := finite_start_law_measurable_provider P.1 W hW Z hZ BM hBM
    (insert lam D) (hD.insert lam) (hdense.mono (subset_insert lam D)) T U hU
  -- Totalize the finitely many starts outside the window.
  let s (n : ℕ) : Set.Iio T :=
    if hn : S n < T then ⟨S n, hn⟩ else ⟨T - 1, sub_lt_self T zero_lt_one⟩
  have hs : ∀ᶠ n in atTop, (s n : ℝ) = S n := by
    filter_upwards [hS.eventually (eventually_lt_atBot T)] with n hn
    simp only [s, dite_eq_left hn]
  have hfilter : cesaroSequenceFilter S T = Filter.map s atTop := by
    unfold cesaroSequenceFilter
    have hm : Filter.map S atTop = Filter.map (Subtype.val ∘ s) atTop :=
      Filter.map_congr (by filter_upwards [hs] with n hn; exact hn.symm)
    rw [hm, ← Filter.map_map, Filter.comap_map Subtype.coe_injective]
  -- Tightness extracts a subsequence of these same starts in the enlarged window.
  obtain ⟨Q, φ, hφ, hQ⟩ := exists_finiteStartCesaroLaw_window_subsequence
    ι P W hW Z hZ BM hBM (insert lam D) T U hU hE kE s
  let f := finiteStartSlopeProjection (Ω := HermiteSobolev.HDual) D (insert lam D) (subset_insert lam D) T
  let μ : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    ⟨ν.map (extendedFutureRestriction D T),
      (Measure.isProbabilityMeasure_map_iff
        (continuous_extendedFutureRestriction D T).measurable.aemeasurable).2 inferInstance⟩
  let L (n : ℕ) : ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual D T) :=
    ⟨finiteStartCesaroLaw P.1 BM D T U hreadout hkernel (s (φ n)),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM D T U hreadout hkernel (s (φ n))⟩
  -- The weak certificate supplies the D-side limit along the extracted subsequence.
  have hL : Tendsto L atTop (𝓝 μ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro b
    have hb := (hweak b).2.2
    rw [hfilter, Filter.tendsto_map'_iff] at hb
    exact hb.comp hφ.tendsto_atTop
  -- Continuity passes the enlarged limit through the projection.
  have hmap := (ProbabilityMeasure.continuous_map
    (continuous_finiteStartSlopeProjection D (insert lam D) (subset_insert lam D) T)).tendsto Q |>.comp hQ
  have heq : (fun n => ProbabilityMeasure.map (⟨finiteStartCesaroLaw P.1 BM (insert lam D) T U hE kE (s (φ n)),
      finiteStartCesaroLaw_isProbabilityMeasure P.1 BM (insert lam D) T U hE kE (s (φ n))⟩ :
        ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)) f) = L := by
    funext n
    apply Subtype.ext
    exact finiteStartCesaroLaw_map_slopeProjection P.1 BM D (insert lam D)
      (subset_insert lam D) T U hreadout hE hkernel kE (s (φ n))
  change Tendsto (fun n => ProbabilityMeasure.map (⟨finiteStartCesaroLaw P.1 BM
    (insert lam D) T U hE kE (s (φ n)),
    finiteStartCesaroLaw_isProbabilityMeasure P.1 BM (insert lam D) T U hE kE (s (φ n))⟩ :
    ProbabilityMeasure (FiniteStartLawSpace HermiteSobolev.HDual (insert lam D) T)) f)
    atTop (𝓝 (Q.map f)) at hmap
  rw [heq] at hmap
  have hlimit : Q.map f = μ := tendsto_nhds_unique hmap hL
  refine ⟨hE, kE, s, φ, Q, hs, hφ, hQ, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure hlimit

end KPZErgodicity
end
