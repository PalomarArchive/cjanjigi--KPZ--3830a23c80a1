module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Probability.Independence.Basic
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.Main.State.MeasurableRadonState
import KPZErgodicity.Main.State.VagueMeasureEvaluation
import KPZErgodicity.Main.Evolution.SheEvolutionMeasurableKernel
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.BandIndep

/-! The quotient action on the original noise slabs in `Sst`, `SHE-kernel`, and
the strict-time independence step of `lm:SHE-MC.i`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `Sst`: the literal normalized spatial Green coefficient, with source and
target coordinates in that order, on a strictly positive time slab. -/
def normalizedGreenTimeSlab (z : GreensCDRP.NormalizedGreenFunction)
    (s t : ℝ) (hst : s < t) : C(ℝ × ℝ, ℝ) :=
  ⟨fun xy => GreensCDRP.normalizedGreen z 1 s xy.1 t xy.2 hst.le, by
    change Continuous (fun xy : ℝ × ℝ => z (⟨(s, xy.1, t, xy.2), hst.le⟩, (1 : ℝ)))
    fun_prop⟩

/-- `Sst`, `lm:SHE-MC.i`: the original normalized spatial coefficient is
measurable in the noise on its actual time slab. -/
theorem measurable_normalizedGreenTimeSlab_noiseSigma
    (M : AppendixCExtension.SHEModel Ω) (s t : ℝ) (hst : s < t) :
    Measurable[GreensCDRP.noiseSigma M.probability M.noise (s : EReal) (t : EReal)
      (EReal.coe_lt_coe_iff.mpr hst)]
      (fun ω => normalizedGreenTimeSlab (M.green ω) s t hst) := by
  -- Spatial evaluations generate the Borel field of continuous coefficients.
  refine (@ContinuousMap.measurable_iff_eval (ℝ × ℝ) ℝ _ _ _ _ _ _ _ _ Ω
    (GreensCDRP.noiseSigma M.probability M.noise (s : EReal) (t : EReal)
      (EReal.coe_lt_coe_iff.mpr hst)) _).mpr fun xy => ?_
  exact GreensCDRP.measurable_noiseSigma_rnField_apply M.probability M.noise M.green
    M.rnField s xy.1 t xy.2 1 hst

-- Forget only time and temperature; retain source then target position.
private def greenSpatialProjection : C(↥GreensCDRP.timeOrderedQuadruples × ℝ, ℝ × ℝ) :=
  ⟨fun p => (p.1.1.2.1, p.1.1.2.2.2), by fun_prop⟩

-- This deterministic extension is used only by the fixed-time superposition map.
private def spatialGreenExtension (g : C(ℝ × ℝ, ℝ)) : GreensCDRP.NormalizedGreenFunction :=
  g.comp greenSpatialProjection

private theorem sheEvolution_spatialGreenExtension
    (z : GreensCDRP.NormalizedGreenFunction) (s t : ℝ) (hst : s < t) (μ : Measure ℝ) :
    sheEvolution (spatialGreenExtension (normalizedGreenTimeSlab z s t hst))
      t s hst.le μ = sheEvolution z t s hst.le μ := by
  -- The physical integrand agrees pointwise, including its original heat factor.
  have hkernel (x y : ℝ) :
      GreensCDRP.heat (t - s) (x - y) *
        spatialGreenExtension (normalizedGreenTimeSlab z s t hst)
          (⟨(s, y, t, x), hst.le⟩, (1 : ℝ)) =
      GreensCDRP.heat (t - s) (x - y) * z (⟨(s, y, t, x), hst.le⟩, (1 : ℝ)) := rfl
  simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hst]
  apply congrArg (volume.withDensity)
  funext x
  unfold GreensCDRP.superposition
  exact lintegral_congr (fun y => congrArg ENNReal.ofReal (hkernel x y))

private theorem radonEvolution_spatialGreenExtension
    (z : GreensCDRP.NormalizedGreenFunction) (s t : ℝ) (hst : s < t)
    (f : AppendixD.Radon) :
    radonEvolution (spatialGreenExtension (normalizedGreenTimeSlab z s t hst))
      ⟨(s, t), hst.le⟩ f = radonEvolution z ⟨(s, t), hst.le⟩ f := by
  cases f with
  | inl μ => exact congrArg radonState (sheEvolution_spatialGreenExtension z s t hst μ.1.1)
  | inr _ => rfl

private theorem measurable_spatial_radonEvolution (s t : ℝ) (hst : s < t) :
    Measurable (fun p : C(ℝ × ℝ, ℝ) × AppendixD.Radon =>
      radonEvolution (spatialGreenExtension p.1) ⟨(s, t), hst.le⟩ p.2) := by
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : MeasurableSpace AppendixD.PositiveRadonMeasure := borel AppendixD.PositiveRadonMeasure
  let : BorelSpace AppendixD.PositiveRadonMeasure := ⟨rfl⟩
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  let : MeasurableSpace AppendixD.FullSupportMeasure := borel AppendixD.FullSupportMeasure
  let : BorelSpace AppendixD.FullSupportMeasure := ⟨rfl⟩
  -- Forget the certificates measurably, and apply the fixed-time measure operator.
  have hval : Continuous (Subtype.val : AppendixD.FullSupportMeasure →
      AppendixD.PositiveRadonMeasure) := continuous_induced_dom
  have hmeasure : Measurable (fun μ : AppendixD.FullSupportMeasure => μ.1.1) :=
    AppendixD.measurable_positiveRadon_to_measure.comp hval.measurable
  have hextension : Measurable spatialGreenExtension :=
    (ContinuousMap.continuous_precomp greenSpatialProjection).measurable
  have hleft : Measurable (fun p : C(ℝ × ℝ, ℝ) × AppendixD.FullSupportMeasure =>
      radonEvolution (spatialGreenExtension p.1) ⟨(s, t), hst.le⟩ (Sum.inl p.2)) :=
    measurable_radonState.comp
      (measurable_sheEvolution_of_measurable_measure (hextension.comp measurable_fst)
        (hmeasure.comp measurable_snd) (fun p => p.2.1.2) s t hst.le)
  have hright : Measurable (fun p : C(ℝ × ℝ, ℝ) × Unit =>
      radonEvolution (spatialGreenExtension p.1) ⟨(s, t), hst.le⟩ (Sum.inr p.2)) :=
    measurable_const
  -- Assemble the two closed branches with exactly the frozen Radon Borel field.
  have hinl : MeasurableEmbedding (Sum.inl : AppendixD.FullSupportMeasure →
      AppendixD.Radon) := Topology.IsClosedEmbedding.inl.measurableEmbedding
  have hinr : MeasurableEmbedding (Sum.inr : Unit → AppendixD.Radon) :=
    Topology.IsClosedEmbedding.inr.measurableEmbedding
  have hcover : univ ⊆
      range (Prod.map (id : C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
        (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon)) ∪
      range (Prod.map (id : C(ℝ × ℝ, ℝ) → C(ℝ × ℝ, ℝ))
        (Sum.inr : Unit → AppendixD.Radon)) := by
    rintro ⟨g, μ | u⟩ _
    · exact Or.inl ⟨(g, μ), rfl⟩
    · exact Or.inr ⟨(g, u), rfl⟩
  exact Measurable.of_union_range_cover (MeasurableEmbedding.id.prodMap hinl)
    (MeasurableEmbedding.id.prodMap hinr) hcover hleft hright

/-- `Sst`, `SHE-kernel`: any realization of the literal quotient graph is jointly
measurable in its original noise slab and an arbitrary initial class. -/
theorem measurable_quotient_evolution_noiseSigma
    (M : AppendixCExtension.SHEModel Ω) (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (s t : ℝ) (hst : s < t) :
    Measurable[(GreensCDRP.noiseSigma M.probability M.noise (s : EReal) (t : EReal)
      (EReal.coe_lt_coe_iff.mpr hst)).prod
        (inferInstance : MeasurableSpace AppendixD.RadonQuotient)]
      (fun p : Ω × AppendixD.RadonQuotient => S p.1 ⟨(s, t), hst.le⟩ p.2) := by
  -- One Borel representative computes the graph at every sample and input class.
  obtain ⟨σ, hσ, hsection⟩ := exists_borel_radon_section_provider
  have hvalue (ω : Ω) (q : AppendixD.RadonQuotient) :
      S ω ⟨(s, t), hst.le⟩ q =
        AppendixD.quotientProjection (radonEvolution (M.green ω) ⟨(s, t), hst.le⟩ (σ q)) :=
    (hS ω _ q _).mp ⟨σ q, hsection q, rfl⟩
  -- Feed only the observed spatial slab and the representative to the Borel action.
  have hinput : Measurable[(GreensCDRP.noiseSigma M.probability M.noise
      (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.mpr hst)).prod
        (inferInstance : MeasurableSpace AppendixD.RadonQuotient)]
      (fun p : Ω × AppendixD.RadonQuotient =>
        (normalizedGreenTimeSlab (M.green p.1) s t hst, σ p.2)) :=
    ((measurable_normalizedGreenTimeSlab_noiseSigma M s t hst).comp measurable_fst).prodMk
      (hσ.comp measurable_snd)
  have hprojection : Continuous AppendixD.quotientProjection := continuous_coinduced_rng
  have hmeasurable := hprojection.measurable.comp
    ((measurable_spatial_radonEvolution s t hst).comp hinput)
  convert hmeasurable using 1
  funext p
  change S p.1 ⟨(s, t), hst.le⟩ p.2 = AppendixD.quotientProjection
    (radonEvolution (spatialGreenExtension (normalizedGreenTimeSlab (M.green p.1) s t hst))
      ⟨(s, t), hst.le⟩ (σ p.2))
  rw [radonEvolution_spatialGreenExtension]
  exact hvalue p.1 p.2

/-- `lm:SHE-MC.i`: the early quotient state and the literal future normalized
spatial slab are independent, as are their two original noise sigma fields. -/
theorem indep_quotient_evolution_future_slab
    (M : AppendixCExtension.SHEModel Ω) (S : QuotientEvolution Ω)
    (hS : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (r s t : ℝ) (hrs : r < s) (hst : s < t) (q : AppendixD.RadonQuotient) :
    Indep
      (GreensCDRP.noiseSigma M.probability M.noise (r : EReal) (s : EReal)
        (EReal.coe_lt_coe_iff.mpr hrs))
      (GreensCDRP.noiseSigma M.probability M.noise (s : EReal) (t : EReal)
        (EReal.coe_lt_coe_iff.mpr hst)) M.probability ∧
      IndepFun (fun ω => S ω ⟨(r, s), hrs.le⟩ q)
        (fun ω => normalizedGreenTimeSlab (M.green ω) s t hst) M.probability := by
  let := M.isProbability
  -- Adjacent bands share only a space-time null boundary; restrict the future half-line.
  have hind := indep_of_indep_of_le_right
    (GreensCDRP.indep_noiseSigma_noiseSigma_top M.probability M.noise M.whiteNoise
      (r : EReal) s (EReal.coe_lt_coe_iff.mpr hrs))
    (GreensCDRP.noiseSigma_mono M.probability M.noise
      (EReal.coe_lt_coe_iff.mpr hst) (EReal.coe_lt_top s) le_rfl le_top)
  -- Specialize joint measurability at the fixed early input, retaining the actual slab.
  have hearly : Measurable[GreensCDRP.noiseSigma M.probability M.noise
      (r : EReal) (s : EReal) (EReal.coe_lt_coe_iff.mpr hrs)]
      (fun ω => S ω ⟨(r, s), hrs.le⟩ q) :=
    (measurable_quotient_evolution_noiseSigma M S hS r s hrs).comp
      (measurable_id.prodMk measurable_const)
  have hfuture := measurable_normalizedGreenTimeSlab_noiseSigma M s t hst
  refine ⟨hind, (IndepFun_iff_Indep _ _ _).mpr ?_⟩
  exact indep_of_indep_of_le hind hearly.comap_le hfuture.comap_le

end KPZErgodicity

end
