module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GaussianAnalysis.Isonormal.MeasurePreserving
public import GaussianAnalysis.Isonormal.Completion
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
attribute [local instance_reducible] NullMeasurableSpace

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω}

/-- White noise pulls back along a measure-preserving map. This transport helper follows
from the CDRP white-noise definition in `sec:setting`. -/
theorem isWhiteNoise_comp_measurePreserving (hπ : MeasurePreserving π P' P)
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} (hW : IsWhiteNoise P W) :
    IsWhiteNoise P' (fun h => W h ∘ π) :=
  GaussianAnalysis.isIsonormalProcess_comp_measurePreserving hπ hW

/-- Multiple integrals pull back along a measure-preserving map. This transport helper
follows from the multiple-integral definition used in CDRP `eq:SHEchaos`. -/
theorem isMultipleWienerIntegral_comp_measurePreserving (hπ : MeasurePreserving π P' P)
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {k : ℕ}
    {I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P}
    (hI : IsMultipleWienerIntegral P W k I) :
    IsMultipleWienerIntegral P' (fun h => W h ∘ π) k
      ((Lp.compMeasurePreservingₗᵢ ℝ π hπ).toContinuousLinearMap.comp I) := by
  -- Pull the rectangle identity back and identify the L² representative.
  intro A hA hAf hAp hd
  exact (Lp.coeFn_compMeasurePreserving _ hπ).trans
    (hπ.quasiMeasurePreserving.ae_eq_comp (hI A hA hAf hAp hd))

/-- Continuous pullback preserves the chaos-series limit. This transport helper follows
from the CDRP chaos expansions `eq:SHEchaos` and `eq:rnchaos`. -/
theorem hasChaosSeriesSum_comp_measurePreserving (hπ : MeasurePreserving π P' P)
    {I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P}
    {β : ℝ} {f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ} {V : Lp ℝ 2 P}
    (hV : HasChaosSeriesSum P I β f V) :
    HasChaosSeriesSum P'
      (fun k => (Lp.compMeasurePreservingₗᵢ ℝ π hπ).toContinuousLinearMap.comp (I k))
      β f (Lp.compMeasurePreservingₗᵢ ℝ π hπ V) := by
  -- Keep the deterministic kernels and transport the limit continuously.
  obtain ⟨g, hg, hlim⟩ := hV
  refine ⟨g, hg, ?_⟩
  have h := ((Lp.compMeasurePreservingₗᵢ ℝ π hπ).continuous.tendsto V).comp hlim
  apply h.congr
  intro n
  simp only [Function.comp_apply, map_sum, map_smul]
  rfl

/-- The normalized Green field pulls back with its chaos witnesses. This transport helper
follows from CDRP `sec:setting`, `eq:SHEchaos` and `eq:rnchaos`. -/
theorem isNormalizedGreenField_comp_measurePreserving (hπ : MeasurePreserving π P' P)
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)}
    (hZ : IsNormalizedGreenField P W Z) :
    IsNormalizedGreenField P' (fun h => W h ∘ π) (Z ∘ π) := by
  -- Pull back the same integral family and all fixed-parameter identities.
  obtain ⟨hZm, I, hI, hZ⟩ := hZ
  refine ⟨hZm.comp hπ.measurable,
    fun k => (Lp.compMeasurePreservingₗᵢ ℝ π hπ).toContinuousLinearMap.comp (I k),
    fun k => isMultipleWienerIntegral_comp_measurePreserving hπ (hI k), ?_⟩
  intro s y t x β hst
  obtain ⟨hstrict, heq, hzero⟩ := hZ s y t x β hst
  refine ⟨?_, fun h => hπ.quasiMeasurePreserving.ae (heq h),
    fun h => hπ.quasiMeasurePreserving.ae (hzero h)⟩
  intro hlt
  obtain ⟨V, hV, hrep⟩ := hstrict hlt
  refine ⟨Lp.compMeasurePreservingₗᵢ ℝ π hπ V,
    hasChaosSeriesSum_comp_measurePreserving hπ hV, ?_⟩
  filter_upwards [hπ.quasiMeasurePreserving.ae_eq_comp hrep,
    Lp.coeFn_compMeasurePreserving V hπ] with ω h₁ h₂
  exact h₁.trans (congrArg (fun v : ℝ => 1 + v) h₂.symm)

/-- The identity from the completion preserves measure. This measure-theoretic helper
is used to transport the CDRP definitions in `sec:setting` to a complete space. -/
theorem measurePreserving_completion_id (P : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω P) Ω
      (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P)
      ‹MeasurableSpace Ω› id P.completion P := by
  have hm : @Measurable (NullMeasurableSpace Ω P) Ω
      (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P)
      ‹MeasurableSpace Ω› id := by
    intro s hs
    exact hs.nullMeasurableSet
  refine @MeasurePreserving.mk (NullMeasurableSpace Ω P) Ω
    (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P)
    ‹MeasurableSpace Ω› id P.completion P hm ?_
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs]
  exact Measure.completion_apply P s

/-- Completion preserves white noise. This transport helper follows from the CDRP
white-noise definition in `sec:setting`. -/
theorem isWhiteNoise_completion
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} (hW : IsWhiteNoise P W) :
    letI : MeasurableSpace Ω :=
      @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P
    IsWhiteNoise P.completion W :=
  GaussianAnalysis.isIsonormalProcess_completion P W hW

/-- Completion preserves the given Green field, including its chaos witnesses. This
transport helper follows from CDRP `sec:setting`, `eq:SHEchaos` and `eq:rnchaos`. -/
theorem isNormalizedGreenField_completion
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z) :
    letI : MeasurableSpace Ω :=
      @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P
    IsNormalizedGreenField P.completion W Z :=
  @isNormalizedGreenField_comp_measurePreserving Ω (NullMeasurableSpace Ω P)
    ‹MeasurableSpace Ω›
    (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P)
    P P.completion id (measurePreserving_completion_id P) W Z hZ

/-- Adding an independent probability coordinate preserves the given Green field. This
transport helper follows from CDRP `sec:setting`, `eq:SHEchaos` and `eq:rnchaos`. -/
theorem isNormalizedGreenField_prod_fst
    {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z) :
    IsNormalizedGreenField (P.prod Q) (fun h ω => W h ω.1) (fun ω => Z ω.1) :=
  isNormalizedGreenField_comp_measurePreserving measurePreserving_fst hZ

/-- Completing the independent product preserves the original Green field. This transport
helper follows from CDRP `sec:setting`, `eq:SHEchaos` and `eq:rnchaos`. -/
theorem isNormalizedGreenField_completed_prod_fst
    {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z) :
    letI : MeasurableSpace (Ω × Ξ) :=
      @NullMeasurableSpace.instMeasurableSpace (Ω × Ξ) inferInstance (P.prod Q)
    IsNormalizedGreenField (P.prod Q).completion
      (fun h ω => W h ω.1) (fun ω => Z ω.1) :=
  isNormalizedGreenField_completion (isNormalizedGreenField_prod_fst Q hZ)

end GreensCDRP
