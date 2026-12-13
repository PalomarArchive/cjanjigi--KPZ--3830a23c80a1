module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Invariance.MainTheorem.DriftShearLaw
public import KPZInvariance.Invariance.PinnedHeight

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Measurable centered and drifted outputs satisfy the shear and Brownian profile laws; [BI-7.2]. -/
theorem exists_brownian_drift_shear_law_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ U₀ U : Ω → PositiveProfile, Measurable U₀ ∧ Measurable U ∧
      (∀ᵐ ω ∂P,
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U₀ ω).1 ∧
        IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω).1) ∧
      IdentDistrib (fun ω => (U ω).1)
        (fun ω => driftReanchor lam (t - s) (U₀ ω)) P P ∧
      IdentDistrib (fun ω => driftReanchor lam (t - s) (U₀ ω))
        (fun ω => initialProfile (S.B ω) lam) P P := by
  -- The centered output has the pinned-height law of [BI-7.1].
  obtain ⟨V₀, _, hV₀, hheight, hU₀m, _⟩ :=
    exists_brownian_pinnedHeight_profile_law_provider P S Z hZ s t hst
  -- Construct a positive drifted output and normalize on the same defining event.
  obtain ⟨V, hVm, hV⟩ :=
    exists_positive_brownian_superposition_version P S Z hZ lam s t hst
  have hUm := continuous_pinnedProfile_provider.2.comp hVm
  have hU₀ := hV₀.mono (fun _ h => h.2)
  have hU : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
        (pinnedProfile (V ω)).1 :=
    hV.mono fun ω h => normalizedBrownianSuperpositionProfile_pinnedProfile
      _ _ _ _ _ hst (V ω) h
  refine ⟨(fun ω => pinnedProfile (V₀ ω)), (fun ω => pinnedProfile (V ω)),
    hU₀m, hUm, hU₀.and hU,
    normalized_superposition_shear_identDistrib P S Z hZ lam s t hst
      _ _ hU₀m hUm hU₀ hU, ?_⟩
  -- Push the height law through reanchoring; the Brownian input law is invariant.
  have hlaw := hheight.comp ((continuous_initialProfile lam).measurable.comp
    (PathLaws.continuous_reanchorPath_provider (lam * (t - s))).measurable)
  have hB := (S.brownian.reanchor_provider (lam * (t - s))).2.comp
    (continuous_initialProfile lam).measurable
  simpa only [Function.comp_def, driftReanchor_pinnedProfile_eq_initialProfile] using
    hlaw.trans hB

end KPZInvariance
