module

public import KPZInvariance.Invariance.DriftBridge.PositiveVersion
public import KPZInvariance.Invariance.DriftBridge.DriftIntegralLaw

/-! Finite-dimensional normalization of the Brownian shear law, [BI-7.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- A normalized superposition equals the ratio of any matching unnormalized
version to its value at zero; the guarded normalization step in [BI-7.2]. -/
theorem normalized_superposition_eq_ratio
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam s t : ℝ) (hst : s < t) (U V : ℝ → ℝ)
    (hU : IsNormalizedBrownianSuperpositionProfile z B lam s t hst U)
    (hV : IsBrownianSuperpositionProfile z B lam s t hst V) (x : ℝ) :
    U x = V x / V 0 := by
  rw [hU.2 x, hV.2 x, hV.2 0]

/-- Include the original endpoint zero before dividing the shear law.
The common scalar cancels and the zero-drift profile is anchored at the
shifted endpoint, in every finite family; [BI-7.2]. -/
theorem normalized_superposition_shear_fin_eval_identDistrib
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U₀ U : Ω → PositiveProfile)
    (hU₀m : Measurable U₀) (hUm : Measurable U)
    (hU₀ : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U₀ ω).1)
    (hU : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (U ω).1)
    (n : ℕ) (x : Fin n → ℝ) :
    IdentDistrib
      (fun ω i => (U ω).1 (x i))
      (fun ω i => Real.exp (lam * x i) * (U₀ ω).1 (x i + lam * (t - s)) /
        (U₀ ω).1 (lam * (t - s))) P P := by
  -- Obtain positive unnormalized versions with the same integral characterizations.
  obtain ⟨V₀, hV₀m, hV₀⟩ := exists_positive_brownian_superposition_version P S Z hZ 0 s t hst
  obtain ⟨V, hVm, hV⟩ := exists_positive_brownian_superposition_version P S Z hZ lam s t hst
  have hV₀cm : Measurable (fun ω => (V₀ ω).1) := measurable_subtype_coe.comp hV₀m
  have hVcm : Measurable (fun ω => (V ω).1) := measurable_subtype_coe.comp hVm
  -- Zero is retained as the first coordinate of the unnormalized finite law.
  have hlaw := brownian_superposition_shear_fin_eval_identDistrib P S Z hZ lam s t hst
    (fun ω => (V₀ ω).1) (fun ω => (V ω).1) hV₀cm hVcm hV₀ hV
    (n + 1) (Fin.cons 0 x)
  have hdivide : Measurable (fun v : Fin (n + 1) → ℝ => fun i : Fin n => v i.succ / v 0) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).div (measurable_pi_apply 0)
  have hnorm := hlaw.comp hdivide
  have hleft : IdentDistrib (fun ω i => (U ω).1 (x i))
      (fun ω i => (V ω).1 (x i) / (V ω).1 0) P P := by
    apply IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i =>
        (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp hUm)).aemeasurable
    filter_upwards [hU, hV] with ω hu hv
    funext i
    exact normalized_superposition_eq_ratio _ _ _ _ _ hst _ _ hu hv (x i)
  have hright : IdentDistrib
      (fun ω i => (Real.exp (lam * x i + lam ^ 2 * (t - s) / 2) *
        (V₀ ω).1 (x i + lam * (t - s))) /
        (Real.exp (lam ^ 2 * (t - s) / 2) * (V₀ ω).1 (lam * (t - s))))
      (fun ω i => Real.exp (lam * x i) * (U₀ ω).1 (x i + lam * (t - s)) /
        (U₀ ω).1 (lam * (t - s))) P P := by
    apply IdentDistrib.symm
    apply IdentDistrib.of_ae_eq
      (measurable_pi_iff.mpr fun i =>
        (((ContinuousMap.measurable_eval _).comp
          (measurable_subtype_coe.comp hU₀m)).const_mul _).div
          ((ContinuousMap.measurable_eval _).comp
            (measurable_subtype_coe.comp hU₀m))).aemeasurable
    filter_upwards [hU₀, hV₀] with ω hu hv
    funext i
    dsimp only [Function.comp_def, Pi.div_apply]
    rw [normalized_superposition_eq_ratio _ _ _ _ _ hst _ _ hu hv
      (x i + lam * (t - s)),
      normalized_superposition_eq_ratio _ _ _ _ _ hst _ _ hu hv (lam * (t - s)),
      Real.exp_add]
    -- All denominators are strictly positive, so ordinary scalar cancellation applies.
    field_simp [(Real.exp_pos (lam ^ 2 * (t - s) / 2)).ne',
      ((V₀ ω).2 0).ne', ((V₀ ω).2 (lam * (t - s))).ne']
  have hnorm' : IdentDistrib
      (fun ω i => (V ω).1 (x i) / (V ω).1 0)
      (fun ω i => (Real.exp (lam * x i + lam ^ 2 * (t - s) / 2) *
        (V₀ ω).1 (x i + lam * (t - s))) /
        (Real.exp (lam ^ 2 * (t - s) / 2) * (V₀ ω).1 (lam * (t - s)))) P P := by
    simpa only [Function.comp_def, Fin.cons_succ, Fin.cons_zero, mul_zero, zero_add] using hnorm
  exact hleft.trans (hnorm'.trans hright)

end KPZInvariance
