module

public import KPZHorizon.SHE.RescaledHorizonLaw
public import KPZHorizon.SHE.RescaledBoundaryChange
public import KPZHorizon.SemiDiscreteInvariant

/-! The fixed-N rescaled boundary law of H `872`, with KH-E53–54. -/

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `872`: semi-discrete invariance, spatial translation and scaling give
the constant rescaled path law. The same realization satisfies the ratio of
finite boundary integrals against the full scaled OCY kernel. -/
theorem she_invar_rescaled_boundary_law_impl {Ω : Type*} [MeasurableSpace Ω]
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
  -- First scale the complete horizon family, then take its finite exponential vector.
  have hHNdist : IdentDistrib HN id P μN :=
    ⟨hHN.aemeasurable, measurable_id.aemeasurable,
      by simpa only [Measure.map_id] using hHNlaw⟩
  have hinitial := (hHNdist.comp (measurable_sheInvarRescaledProjection β N lam.1)).trans
    (sheInvarRescaledProjection_identDistrib β N lam.1 μ μN hμ hμN)
  refine ⟨hinitial, ?_⟩
  -- Only the level is floored. Restrict all environment rows and independence
  -- measurably to the natural indices used by semi-discrete invariance.
  let n := (⌊t * (N : ℝ)⌋ : ℤ).toNat
  have hn : 0 ≤ ⌊t * (N : ℝ)⌋ := le_trans (by norm_num) hlevel
  have hncast : (n : ℤ) = ⌊t * (N : ℝ)⌋ := Int.toNat_of_nonneg hn
  let drift : OrderedDrifts k := ⟨fun i => sheInvarDrift β N (lam.1 i),
    (strictMono_sheInvarDrift β N).comp lam.2⟩
  have hBindNat : iIndepFun (fun (j : ℕ) ω => B ω (j : ℤ)) P :=
    hBind.precomp Nat.cast_injective
  have hBHNat : IndepFun (fun ω (j : ℕ) => B ω (j : ℤ)) HN P :=
    hBH.comp (Measurable.of_eval fun j : ℕ => measurable_pi_apply (j : ℤ)) measurable_id
  obtain ⟨S, mS, hS, PS, hPS, hPSmap, Q, mQ, hQ, hQlaw⟩ :=
    semi_discrete_horizon_invariant_provider P (sheInvarTemperature β N) μN hμN
      HN hHN hHNlaw B (fun j => hBmeas j) (fun j => hB j) hBindNat hBHNat
      n k drift hdrift
  -- The original integral domain and its positive denominator imply positivity
  -- of Q at the real spatial center, on this same full subtype.
  have hnorm (ω : S) (i : Fin k) :
      is_normalized_sd_boundary (sheInvarTemperature β N) (B ω.1)
        ⌊t * (N : ℝ)⌋
        (expProfile (sheInvarTemperature β N) ((HN ω.1).1
          (sheInvarDrift β N (lam.1 i))))
        (PathLaws.WholeLine.profileCoordinate i (Q ω)) := by
    simpa only [hncast] using hQ ω i
  have hpos (ω : S) (i : Fin k) : 0 < Q ω (t * (N : ℝ)) i := by
    obtain ⟨d, hden, hval⟩ := hnorm ω i
    change 0 < PathLaws.WholeLine.profileCoordinate i (Q ω) (t * (N : ℝ))
    rw [hval]
    exact div_pos (zBoundary_pos_provider _ _ _ _ _ (d _) (fun x => Real.exp_pos _)) hden
  let U : S → C(ℝ, Fin k → ℝ) := rescaledBoundaryPath β N t ∘ Q
  have mU : Measurable U := (measurable_rescaledBoundaryPath β N t).comp mQ
  have hrescaled (ω : S) :
      is_rescaled_sd_boundary (B ω.1) β N t lam.1 (HN ω.1) (U ω) :=
    ⟨Q ω, hnorm ω, hpos ω, fun _ _ => rfl⟩
  refine ⟨S, mS, hS, PS, hPS, hPSmap, U, mU, hrescaled, ?_, ?_⟩
  · -- The change of variables gives the second relation without changing the measure.
    intro ω
    exact rescaled_sd_boundary_is_normalized_scaled_ocy_boundary
      (B ω.1) β N t ht lam.1 (HN ω.1) (U ω) hn (hrescaled ω)
  · -- Reanchor at tN, and apply the same finite-vector scaling law as initially.
    exact (hQlaw.comp (measurable_rescaledBoundaryPath β N t)).trans
      (rescaledBoundaryPath_horizon_identDistrib β N t lam.1 μ μN hμ hμN)

end KPZHorizon
