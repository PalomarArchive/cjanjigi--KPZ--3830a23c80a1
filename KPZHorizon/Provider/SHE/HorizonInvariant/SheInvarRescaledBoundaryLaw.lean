module

public import KPZHorizon.SHE.RescaledBoundary

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `872`, KH-E53–54: the fixed-N centered boundary vector has the
exponentiated horizon law and both exact boundary integral representations. -/
theorem she_invar_rescaled_boundary_law_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) (N : ℕ+)
    (hlevel : (1 : ℤ) ≤ ⌊t * (N : ℝ)⌋)
    (hdrift : ∀ i : Fin k, 0 < sheInvarDrift β N (lam.1 i))
    (μN : Measure HorizonPath) (hμN : is_kpz_horizon_law (sheInvarTemperature β N) μN)
    (HN : Ω → HorizonPath) (hHN : Measurable HN) (hHNlaw : Measure.map HN P = μN)
    (B : Ω → Environment)
    (hBmeas : ∀ r : ℤ, Measurable (fun ω => B ω r))
    (hB : ∀ r : ℤ, PathLaws.IsTwoSidedBrownianReal (fun ω => B ω r) P)
    (hBind : iIndepFun (fun (r : ℤ) ω => B ω r) P)
    (hBH : IndepFun B HN P) :
    IdentDistrib (fun ω => sheInvarRescaledProjection β N lam.1 (HN ω))
      (horizonExpProjection β lam.1) P μ ∧
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ U : S → C(ℝ, Fin k → ℝ), Measurable U ∧
          (∀ ω : S, is_rescaled_sd_boundary (B ω.1) β N t lam.1 (HN ω.1) (U ω)) ∧
          (∀ ω : S, is_normalized_scaled_ocy_boundary (B ω.1)
            (sheInvarTemperature β N) N t ht
            (sheInvarRescaledProjection β N lam.1 (HN ω.1)) (U ω)) ∧
          IdentDistrib U (horizonExpProjection β lam.1) PS μ := by
  exact she_invar_rescaled_boundary_law_impl P β μ hμ t ht k lam N hlevel hdrift
    μN hμN HN hHN hHNlaw B hBmeas hB hBind hBH

end KPZHorizon
