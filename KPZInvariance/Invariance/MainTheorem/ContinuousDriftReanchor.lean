module

public import KPZInvariance.Invariance.PinnedHeight
public import KPZInvariance.Invariance.MainPrep.ProfileAdapters
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Pinning a positive superposition gives its guarded normalized relation;
the deterministic normalization step of [BI-7.2]. -/
theorem normalizedBrownianSuperpositionProfile_pinnedProfile
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam s t : ℝ) (hst : s < t) (V : PositiveProfile)
    (hV : IsBrownianSuperpositionProfile z B lam s t hst V.1) :
    IsNormalizedBrownianSuperpositionProfile z B lam s t hst (pinnedProfile V).1 := by
  refine ⟨hV.1, fun x => ?_⟩
  change V.1 x / V.1 0 = _
  rw [hV.2 x, hV.2 0]

/-- Drifting a pinned profile exponentiates the reanchored pinned height;
the deterministic identity used for the second law in [BI-7.2]. -/
theorem driftReanchor_pinnedProfile_eq_initialProfile
    (lam T : ℝ) (V : PositiveProfile) :
    driftReanchor lam T (pinnedProfile V) =
      initialProfile (PathLaws.reanchorPath (lam * T) (pinnedHeight V)) lam := by
  -- The two occurrences of the original anchoring constant cancel.
  apply ContinuousMap.ext
  intro x
  change Real.exp (lam * x) * (V.1 (x + lam * T) / V.1 0) /
      (V.1 (lam * T) / V.1 0) =
    Real.exp ((Real.log (V.1 (x + lam * T)) - Real.log (V.1 0)) -
      (Real.log (V.1 (lam * T)) - Real.log (V.1 0)) + lam * x)
  rw [sub_sub_sub_cancel_right, Real.exp_add, Real.exp_sub,
    Real.exp_log (V.2 _), Real.exp_log (V.2 _)]
  field_simp [(V.2 0).ne', (V.2 (lam * T)).ne']

end KPZInvariance
