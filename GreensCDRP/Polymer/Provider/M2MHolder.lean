module

public import GreensCDRP.Polymer.Provider.P2PHolderEndpoints
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Polymer.HolderMeasurable

/-! # Hölder support under endpoint mixing -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:m2mbasic(ii)`. Every characterized measure-to-measure law is supported on Hölder paths. -/
theorem m2mPolymer_holder_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t η : ℝ) (h : s < t) (μ ζ : Measure ℝ),
      (μ, ζ) ∈ icmm 4 → η ∈ Ioo 0 (1 / 2) → ∀ M : PathLaw s t,
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ ζ Q M) → M.toMeasure {X | pathHolderSeminorm η X < ∞} = 1 := by
  -- Work on the single environment event supplying every P2P support statement.
  filter_upwards [isP2PPolymer_holder_endpoints_ae_provider Ω P W hW Z hZ] with ω hω
  intro β s t η h μ ζ _hμζ hη M hM
  obtain ⟨Q, hQ⟩ := hM
  -- The Hölder event is measurable, so the characterized mixture applies to it.
  have hA : MeasurableSet {X : Path s t | pathHolderSeminorm η X < ∞} :=
    measurableSet_lt (measurable_pathHolder s t η) measurable_const
  have hsupport (y x : ℝ) :
      (Q y x).toMeasure {X | pathHolderSeminorm η X < ∞} = 1 :=
    (hω β s y t x η h hη (Q y x) (hQ.2.1 y x)).1
  -- Every component gives the event the same mass as the whole path space.
  rw [(hQ.2.2.2.2 _ hA).2]
  have huniv := (hQ.2.2.2.2 Set.univ MeasurableSet.univ).2
  simpa only [hsupport, measure_univ] using huniv.symm

end GreensCDRP
