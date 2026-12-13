module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.FormalTV
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Polymer.Provider.P2PMarkov
public import GreensCDRP.Polymer.MixtureIntegralBounded


@[expose] public section
namespace GreensCDRP
open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- In `prop:m2mbasic(iv)`, conditioning a CDRP mixture law on the outside path
gives the segment's endpoint law, with integrable test and prediction functions. -/
theorem m2mPolymer_condExp_segment_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s u₀ v₀ t : ℝ) (hsu : s < u₀) (huv : u₀ < v₀) (hvt : v₀ < t)
      (μ ζ : Measure ℝ), (μ, ζ) ∈ icmm 4 → ∀ M : PathLaw s t,
        (∃ Q, IsM2MPolymer (Z ω) β s t (hsu.trans (huv.trans hvt)) μ ζ Q M) →
      ∀ (Qseg : ℝ → ℝ → PathLaw u₀ v₀),
        (∀ a b : ℝ, IsP2PPolymer (Z ω) β u₀ a v₀ b huv (Qseg a b)) →
      ∀ F : Path u₀ v₀ → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        let ambient : MeasurableSpace (Path s t) := inferInstance
        let outside := outsidePathSigma hsu huv hvt
        letI : MeasurableSpace (Path s t) := ambient
        let test : Path s t → ℝ := fun X => F (restrictPath hsu.le hvt.le X)
        let predicted : Path s t → ℝ := fun X =>
          ∫ Y, F Y ∂(Qseg (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
            (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩)).toMeasure
        outside ≤ ambient ∧ (∀ a b : ℝ, Integrable F (Qseg a b).toMeasure) ∧
        Integrable test M.toMeasure ∧ @Measurable _ _ outside inferInstance predicted ∧
        condExp outside M.toMeasure test =ᵐ[M.toMeasure] predicted := by
  classical
  -- Use the simultaneous P2P Markov event for every endpoint law.
  filter_upwards [p2pPolymer_condExp_segment_ae_provider Ω P W hW Z hZ] with ω hω
  intro β s u₀ v₀ t hsu huv hvt μ ζ _ M hM Qseg hseg F hF hbound
  obtain ⟨Q, hQ⟩ := hM
  dsimp only
  let ambient : MeasurableSpace (Path s t) := inferInstance
  let outside := outsidePathSigma hsu huv hvt
  let : MeasurableSpace (Path s t) := ambient
  let test : Path s t → ℝ := fun X => F (restrictPath hsu.le hvt.le X)
  let predicted : Path s t → ℝ := fun X =>
    ∫ Y, F Y ∂(Qseg (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
      (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩)).toMeasure
  have hdata := fun y x => hω β s y u₀ v₀ t x hsu huv hvt (Q y x)
    (hQ.2.1 y x) Qseg hseg F hF hbound
  have hout : outside ≤ ambient := (hdata 0 0).1
  have hp : @Measurable _ _ outside inferInstance predicted := (hdata 0 0).2.2.2.1
  have hpa : Measurable predicted := hp.mono hout le_rfl
  have ht : Measurable test := hF.comp (ContinuousMap.continuous_precomp
    (⟨fun r : ↥(Icc u₀ v₀) => (⟨r.1, hsu.le.trans r.2.1,
      r.2.2.trans hvt.le⟩ : ↥(Icc s t)),
      continuous_subtype_val.subtype_mk _⟩)).measurable
  obtain ⟨C, hC⟩ := hbound
  have hC₀ : 0 ≤ C := (abs_nonneg (F 0)).trans (hC 0)
  have htb : ∀ X, |test X| ≤ C := fun X => hC _
  have hpb : ∀ X, |predicted X| ≤ C := by
    intro X
    have hb := norm_integral_le_of_norm_le_const
      (μ := (Qseg (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
        (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩)).toMeasure)
      (ae_of_all _ fun Y => (show ‖F Y‖ ≤ C from hC Y))
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one,
      Real.norm_eq_abs] using hb
  have htM := integral_isM2MPolymer_of_bounded (Z ω) β s t
    (hsu.trans (huv.trans hvt)) μ ζ Q M hQ test ⟨ht, C, htb⟩
  have hpM := integral_isM2MPolymer_of_bounded (Z ω) β s t
    (hsu.trans (huv.trans hvt)) μ ζ Q M hQ predicted ⟨hpa, C, hpb⟩
  refine ⟨hout, (hdata 0 0).2.1, htM.2.1, hp, ?_⟩
  -- Integrate each outside-event tested identity against the endpoint weights.
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hout htM.2.1
  · intro A _ _
    exact hpM.2.1.integrableOn
  · intro A hA _
    have hAa : MeasurableSet A := hout A hA
    have hind (g : Path s t → ℝ) (hg : Measurable g) (hb : ∀ X, |g X| ≤ C) :
        Measurable (A.indicator g) ∧ ∃ D : ℝ, ∀ X, |A.indicator g X| ≤ D := by
      refine ⟨hg.indicator hAa, C, ?_⟩
      intro X
      by_cases hx : X ∈ A
      · simpa only [Set.indicator_of_mem hx] using hb X
      · simpa only [Set.indicator_of_notMem hx, abs_zero] using hC₀
    have hmixp := integral_isM2MPolymer_of_bounded (Z ω) β s t
      (hsu.trans (huv.trans hvt)) μ ζ Q M hQ (A.indicator predicted) (hind _ hpa hpb)
    have hmixt := integral_isM2MPolymer_of_bounded (Z ω) β s t
      (hsu.trans (huv.trans hvt)) μ ζ Q M hQ (A.indicator test) (hind _ ht htb)
    rw [← integral_indicator hAa, ← integral_indicator hAa,
      hmixp.2.2.2.2, hmixt.2.2.2.2]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    apply integral_congr_ae
    filter_upwards [] with x
    congr 1
    rw [integral_indicator hAa, integral_indicator hAa]
    have heq := (hdata y x).2.2.2.2
    calc
      ∫ X in A, predicted X ∂(Q y x).toMeasure =
          ∫ X in A, condExp outside (Q y x).toMeasure test X ∂(Q y x).toMeasure :=
        setIntegral_congr_ae hAa (heq.symm.mono fun X hX _ => hX)
      _ = ∫ X in A, test X ∂(Q y x).toMeasure :=
        setIntegral_condExp hout (hdata y x).2.2.1 hA
  · exact hp.stronglyMeasurable.aestronglyMeasurable

end GreensCDRP
end
