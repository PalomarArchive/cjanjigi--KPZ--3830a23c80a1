module

public import KPZInvariance.Invariance.MainTheorem.ContinuousDriftReanchor
public import KPZInvariance.Invariance.DriftBridge.DriftNormalization
public import KPZInvariance.Provider.MainTheorem.ContinuousDriftReanchor

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- The finite normalized shear laws determine the compact-open profile law;
the continuous-path uniqueness step of [BI-7.2]. -/
theorem normalized_superposition_shear_identDistrib
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U₀ U : Ω → PositiveProfile)
    (hU₀m : Measurable U₀) (hUm : Measurable U)
    (hU₀ : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U₀ ω).1)
    (hU : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω).1) :
    IdentDistrib (fun ω => (U ω).1)
      (fun ω => driftReanchor lam (t - s) (U₀ ω)) P P := by
  have hUm' : Measurable (fun ω => (U ω).1) := measurable_subtype_coe.comp hUm
  have hRm : Measurable (fun ω => driftReanchor lam (t - s) (U₀ ω)) :=
    (continuous_driftReanchor_provider lam (t - s)).2.comp hU₀m
  refine ⟨hUm'.aemeasurable, hRm.aemeasurable, ?_⟩
  -- Rational finite evaluations determine the continuous-path measures.
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _
    (Set.range ((↑) : ℚ → ℝ)) Rat.isDenseEmbedding_coe_real.dense
  intro F
  let e : Fin (Fintype.card ↥F) ≃ ↥F := (Fintype.equivFin ↥F).symm
  have hlaw := (normalized_superposition_shear_fin_eval_identDistrib P S Z hZ
    lam s t hst U₀ U hU₀m hUm hU₀ hU (Fintype.card ↥F)
    (fun i => (e i).1.1)).comp
      (measurable_pi_iff.mpr fun j : F => measurable_pi_apply (e.symm j))
  have heval : Measurable (fun v : C(ℝ, ℝ) => fun j : F => v j.1.1) :=
    measurable_pi_iff.mpr fun j => ContinuousMap.measurable_eval j.1.1
  rw [Measure.map_map heval hUm', Measure.map_map heval hRm]
  simpa only [Function.comp_def, Equiv.apply_symm_apply, driftReanchor,
    ContinuousMap.coe_mk] using hlaw.map_eq

end KPZInvariance
