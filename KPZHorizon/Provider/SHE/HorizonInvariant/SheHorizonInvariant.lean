module

public import KPZHorizon.SHE.HorizonInvariant

/-! Provider for H `thm:SHEinvar`, with KH-E53–54. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.Queues

namespace KPZHorizon

/-- H `thm:SHEinvar`, `873`, KH-E53–54: the given independent horizon
has the invariant law under normalized SHE evolution driven by the given Green field. -/
theorem she_horizon_invariant_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hHZ : IndepFun H (fun ω => GreensCDRP.sheGreen (Z ω) β.1) P)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ U : S → C(ℝ, Fin k → ℝ), Measurable U ∧
          (∀ ω : S, is_normalized_she_boundary (Z ω.1) β t ht
            (horizonExpProjection β lam.1 (H ω.1)) (U ω)) ∧
          IdentDistrib U (horizonExpProjection β lam.1) PS μ :=
by
  exact she_horizon_invariant_impl P β μ hμ H hH hHlaw W hW Z hZ hHZ t ht k lam

end KPZHorizon

end
