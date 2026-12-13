module

public import KPZHorizon.HorizonAux
public import KPZHorizon.SHE.InitialProfiles
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection
public import KPZHorizon.Frozen.OCY.BoundaryLimit.BoundaryMeanGrowth

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.Queues

namespace KPZHorizon

/-- H `873`, KH-E54: horizon exponentials have the exact Brownian mean,
exponentially bounded means, and almost surely admissible initial profiles. -/
theorem she_horizon_exponential_data_core (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) :
    (∀ (i : Fin k) (x : ℝ),
      Integrable (fun H => horizonExpProjection β lam.1 H x i) μ ∧
      (∫ H, horizonExpProjection β lam.1 H x i ∂μ) =
        Real.exp (β.1 * lam.1 i * x + β.1 ^ 2 * |x| / 2)) ∧
    (∀ i : Fin k, boundary_mean_growth μ
      (fun H x => horizonExpProjection β lam.1 H x i)) ∧
    (∀ᵐ H ∂μ, ∀ i : Fin k, GreensCDRP.she_initial_data
      (fun x => horizonExpProjection β lam.1 H x i)) := by
  let : IsProbabilityMeasure μ := hμ.1
  -- Center each deterministic coordinate using its variance-one Brownian law.
  let B := fun (i : Fin k) (H : HorizonPath) =>
    PathLaws.Cadlag.eval (lam.1 i) H - PathLaws.linearDriftPath (lam.1 i)
  have hB (i : Fin k) : PathLaws.IsTwoSidedBrownianReal (B i) μ := by
    have h := (horizon_brownian β μ hμ (lam.1 i)).2
    simpa only [Real.sqrt_one, inv_one, one_smul] using h
  have hprofile (i : Fin k) (H : HorizonPath) :
      (fun x => horizonExpProjection β lam.1 H x i) =
        sheBrownianInitialProfile β (B i H) (lam.1 i) := by
    funext x
    change Real.exp (β.1 * (H.1 (lam.1 i)) x) =
      Real.exp (β.1 * (((H.1 (lam.1 i)) x - lam.1 i * x) + lam.1 i * x))
    rw [sub_add_cancel]
  -- Apply the exact exponential moment at p = 1, retaining integrability.
  have hmom (i : Fin k) (x : ℝ) :
      Integrable (fun H => horizonExpProjection β lam.1 H x i) μ ∧
      (∫ H, horizonExpProjection β lam.1 H x i ∂μ) =
        Real.exp (β.1 * lam.1 i * x + β.1 ^ 2 * |x| / 2) := by
    have h := she_brownian_initial_moments_core μ (B i) (hB i) β (lam.1 i) 1
      zero_lt_one x
    simp only [one_mul] at h
    change Integrable (fun H => sheBrownianInitialProfile β (B i H) (lam.1 i) x) μ ∧
      (∫ H, sheBrownianInitialProfile β (B i H) (lam.1 i) x ∂μ) = _ at h
    simpa only [← hprofile i] using h
  refine ⟨hmom, ?_, ?_⟩
  · -- A positive linear exponent bounds the drift contribution on both half-lines.
    intro i
    refine ⟨1 + β.1 * |lam.1 i| + β.1 ^ 2 / 2, by have := β.2; positivity, fun x => ?_⟩
    refine ⟨(hmom i x).1, ?_⟩
    rw [(hmom i x).2]
    apply Real.exp_le_exp.mpr
    have hl : lam.1 i * x ≤ |lam.1 i| * |x| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    have hb := mul_le_mul_of_nonneg_left hl β.2.le
    nlinarith only [hb, abs_nonneg x]
  · -- Intersect the finitely many coordinate admissibility events, including k = 0.
    apply (ae_all_iff).mpr
    intro i
    have h := (she_brownian_initial_data_core μ (B i) (hB i) β (lam.1 i)).1
    simpa only [← hprofile i] using h

end KPZHorizon

end
