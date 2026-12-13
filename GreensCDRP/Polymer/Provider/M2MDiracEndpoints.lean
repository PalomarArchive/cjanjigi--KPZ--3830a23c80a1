module

public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer

/-! # Dirac endpoint support for measure-to-measure polymers -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:m2mbasic(iii)`. A Dirac boundary pins the corresponding initial or terminal path coordinate. -/
theorem m2mPolymer_dirac_endpoints_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t x y : ℝ) (h : s < t) (μ ζ : ↥icm)
      (forward backward : PathLaw s t), (∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y) ζ.1 Q forward) →
      (∃ Q, IsM2MPolymer (Z ω) β s t h μ.1 (Measure.dirac x) Q backward) →
      forward.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      backward.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1 := by
  filter_upwards [isP2PPolymer_pins_ae Ω P W hW Z hZ] with ω hpins
  intro β s t x y h μ ζ forward backward hf hb
  obtain ⟨Qf, hQf⟩ := hf
  obtain ⟨Qb, hQb⟩ := hb
  -- Both pinned events are Borel coordinate events.
  have hs : MeasurableSet {X : Path s t | X ⟨s, le_rfl, h.le⟩ = y} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have ht : MeasurableSet {X : Path s t | X ⟨t, h.le, le_rfl⟩ = x} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  constructor
  · -- Evaluate the initial Dirac integral and use the point-to-point pin.
    rw [(hQf.2.2.2.2 _ hs).2, lintegral_dirac]
    simp_rw [(hpins β s y t _ h _ (hQf.2.1 y _)).1, mul_one]
    -- The same mixture on the whole path space supplies normalization.
    have hmass := (hQf.2.2.2.2 univ MeasurableSet.univ).2
    simpa only [lintegral_dirac, measure_univ, mul_one] using hmass.symm
  · -- Evaluate the terminal Dirac integral and use the point-to-point pin.
    rw [(hQb.2.2.2.2 _ ht).2]
    simp_rw [lintegral_dirac]
    simp_rw [(hpins β s _ t x h _ (hQb.2.1 _ x)).2, mul_one]
    -- Whole-space mass is the normalized partition integral.
    have hmass := (hQb.2.2.2.2 univ MeasurableSet.univ).2
    simpa only [lintegral_dirac, measure_univ, mul_one] using hmass.symm

end GreensCDRP

end
