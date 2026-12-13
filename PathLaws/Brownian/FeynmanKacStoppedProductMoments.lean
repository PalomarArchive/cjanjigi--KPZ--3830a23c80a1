module

public import PathLaws.Brownian.FeynmanKacStoppedProductSpecified

@[expose] public section

/-! # Stopped-product moments for specified drift and integral versions

The moment stage of [BI-4.5], after stopped Itô has established J = A + M.
The drift, corrected Brownian motion, integrands and integral versions are
supplied by the caller and retained throughout the calculation.
-/

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A bounded continuous adapted drift and bounded integrands give L² drift
and stopped functionals. The specified integral versions have mean zero,
variance-two isometry on the ordered intervals, and zero cross moment for
disjoint coordinate pairs. The same J = A + M event identifies the integrable
products; this is the moment calculation of [BI-4.5]. -/
theorem stopped_pair_moments_of_decomposition
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {Q : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hβ : IsBrownianVectorOn ℱ (1 : Matrix ι ι ℝ) T B Q)
    (p : Fin 2 → Fin 2 → ι) (hp : Function.Injective (Function.uncurry p))
    (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hUa : ∀ u, Measurable[ℱ u.1] (fun w => U w u))
    (CU : ℝ) (hCU : 0 ≤ CU) (hUbound : ∀ w u i, |U w u i| ≤ CU)
    (H : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hH : ∀ j, IsContinuousAdaptedOn ℱ T Q (H j))
    (hHc : ∀ j w, Continuous (fun u : Iic T => H j u.1 w))
    (C : Fin 2 → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hbound : ∀ j (u : Iic T) w, |H j u.1 w| ≤ C j)
    (σ τ : Fin 2 → Ω → Iic T)
    (hσ : ∀ j, IsStoppingTime ℱ (fun w => ((σ j w).1 : WithTop ℝ≥0)))
    (hτ : ∀ j, IsStoppingTime ℱ (fun w => ((τ j w).1 : WithTop ℝ≥0)))
    (f : Fin 2 → elementaryIntegralDomain ℱ T Q)
    (I : Fin 2 → Fin 2 → Iic T → Ω → ℝ)
    (hf : ∀ j, ∀ᵐ z ∂timeProbabilityMeasure T Q,
      (f j).1 z = stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2)
    (hI : ∀ j k, IsContinuousBrownianIntegral hβ (p j k) (f j) (I j k))
    (A J : Fin 2 → Ω → ℝ)
    (hA : ∀ j w, A j w = ∫ v in Ioc (σ j w) (τ j w),
      H j v.1 w * (U w v (p j 1) - U w v (p j 0)) ∂occupationTimeMeasure T)
    (hdecomp : ∀ j, ∀ᵐ w ∂Q, J j w =
      A j w + (I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w)) :
    let M := fun j w => I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w
    (∀ j w, Integrable (fun v : Iic T =>
      H j v.1 w * (U w v (p j 1) - U w v (p j 0)))
      ((occupationTimeMeasure T).restrict (Ioc (σ j w) (τ j w)))) ∧
    (∀ j, MemLp (A j) 2 Q ∧ MemLp (M j) 2 Q ∧ MemLp (J j) 2 Q) ∧
    (∀ j, Integrable (M j) Q ∧ (∫ w, M j w ∂Q) = 0) ∧
    (∀ j,
      (∀ w, Integrable (fun v : Iic T => (H j v.1 w) ^ 2)
        ((occupationTimeMeasure T).restrict (Ioc (σ j w) (τ j w)))) ∧
      Integrable (fun w => ∫ v in Ioc (σ j w) (τ j w),
        (H j v.1 w) ^ 2 ∂occupationTimeMeasure T) Q ∧
      Integrable (fun w => (M j w) ^ 2) Q ∧
      (∫ w, (M j w) ^ 2 ∂Q) = 2 * ∫ w, (∫ v in Ioc (σ j w) (τ j w),
        (H j v.1 w) ^ 2 ∂occupationTimeMeasure T) ∂Q) ∧
    Integrable (fun w => M 0 w * M 1 w) Q ∧
    (∫ w, M 0 w * M 1 w ∂Q) = 0 ∧
    Integrable (fun w => J 0 w * J 1 w) Q ∧
    Integrable (fun w => (A 0 w + M 0 w) * (A 1 w + M 1 w)) Q ∧
    (∫ w, J 0 w * J 1 w ∂Q) =
      ∫ w, (A 0 w + M 0 w) * (A 1 w + M 1 w) ∂Q := by
  let := hβ.probability
  let M := fun j w => I j 1 ⟨T, le_rfl⟩ w - I j 0 ⟨T, le_rfl⟩ w
  -- The same masked integral versions supply their means and covariances.
  obtain ⟨hMm, hMsq, hMM, hMMzero⟩ :=
    stopped_pair_moments_of_integrals hβ p hp H σ τ f I hf hI
  -- Adapt the drift integrand and bound its coordinate difference.
  let DU := fun j w => (⟨fun v : Iic T => U w v (p j 1) - U w v (p j 0),
    ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 1)).comp (U w).continuous).sub
      ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 0)).comp (U w).continuous)⟩ :
        C(Iic T, ℝ))
  let HA := fun j (v : ℝ≥0) w => if hv : v ≤ T then
    H j v w * DU j w ⟨v, hv⟩ else 0
  have hHAnative j (u : Iic T) w : HA j u.1 w = H j u.1 w * DU j w u := by
    dsimp only [HA]
    split
    · rfl
    · rename_i hn
      exact (hn u.2).elim
  have hHA j : IsContinuousAdaptedOn ℱ T Q (HA j) := by
    constructor
    · intro u
      rw [show HA j u.1 = fun w => H j u.1 w * DU j w u from funext (hHAnative j u)]
      exact ((hH j).1 u).mul
        ((((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 1)).measurable).comp (hUa u)).sub
          (((PiLp.continuous_apply 2 (fun _ : ι => ℝ) (p j 0)).measurable).comp (hUa u)))
    · exact Filter.Eventually.of_forall fun w => by
        simp only [hHAnative]
        exact (hHc j w).mul (DU j w).continuous
  have hHAbound j (u : Iic T) w : |HA j u.1 w| ≤ C j * (2 * CU) := by
    rw [hHAnative, abs_mul]
    have hs : |DU j w u| ≤ 2 * CU :=
      (abs_sub _ _).trans
        ((add_le_add (hUbound w u _) (hUbound w u _)).trans_eq (by ring))
    exact mul_le_mul (hbound j u w) hs (abs_nonneg _) (hC j)
  have hAint j w : Integrable (fun v : Iic T =>
      H j v.1 w * (U w v (p j 1) - U w v (p j 0)))
      ((occupationTimeMeasure T).restrict (Ioc (σ j w) (τ j w))) :=
    (((hHc j w).mul (DU j w).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).restrict
  -- Bounded drift integrals are in L²; the supplied decomposition gives J in L².
  have hAmem j : MemLp (A j) 2 Q := by
    have hh := memLp_stopped_time_integral_of_bound Q T (HA j) (hHA j)
      (C j * (2 * CU)) (mul_nonneg (hC j) (mul_nonneg (by norm_num) hCU))
      (hHAbound j) (σ j) (τ j) (hσ j) (hτ j)
    have heq : A j = fun w => ∫ v in Ioc (σ j w) (τ j w),
        HA j v.1 w ∂occupationTimeMeasure T := by
      funext w
      rw [hA j w]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => (hHAnative j v w).symm
    rwa [heq]
  have hJmem j : MemLp (J j) 2 Q := ((hAmem j).add (hMm j).1).ae_eq
    (Filter.EventuallyEq.symm
      (show J j =ᵐ[Q] (fun w => A j w + M j w) from hdecomp j))
  have hJJ : Integrable (fun w => J 0 w * J 1 w) Q :=
    (hJmem 0).integrable_mul (hJmem 1)
  have hAM : Integrable (fun w => (A 0 w + M 0 w) * (A 1 w + M 1 w)) Q :=
    ((hAmem 0).add (hMm 0).1).integrable_mul ((hAmem 1).add (hMm 1).1)
  -- Convert the masked isometry to the same literal random intervals.
  have htime j w : (∫ v : Iic T,
      (stoppedIntervalIntegrand (H j) (σ j) (τ j) v.1 w) ^ 2 ∂occupationTimeMeasure T) =
      ∫ v in Ioc (σ j w) (τ j w), (H j v.1 w) ^ 2 ∂occupationTimeMeasure T := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun v => by
      simp only [stoppedIntervalIntegrand, Set.indicator, mem_Ioc,
        Subtype.coe_lt_coe, Subtype.coe_le_coe]
      split
      · rfl
      · simp only [zero_pow two_ne_zero]
  have hiso j : Integrable (fun w => ∫ v in Ioc (σ j w) (τ j w),
      (H j v.1 w) ^ 2 ∂occupationTimeMeasure T) Q ∧
      (∫ w, (M j w) ^ 2 ∂Q) = 2 * ∫ w, (∫ v in Ioc (σ j w) (τ j w),
        (H j v.1 w) ^ 2 ∂occupationTimeMeasure T) ∂Q := by
    have ht := integral_timeProbabilityMeasure_occupation Q T
      (fun z => (stoppedIntervalIntegrand (H j) (σ j) (τ j) z.1 z.2) ^ 2) (hMsq j).2.1
    refine ⟨ht.1.congr (Filter.Eventually.of_forall (htime j)), ?_⟩
    rw [(hMsq j).2.2.2, ht.2]
    exact congrArg (fun a : ℝ => 2 * a)
      (integral_congr_ae (Filter.Eventually.of_forall (htime j)))
  refine ⟨hAint, fun j => ⟨hAmem j, (hMm j).1, hJmem j⟩,
    fun j => ⟨(hMm j).2.1, (hMm j).2.2⟩, ?_, hMM, hMMzero, hJJ, hAM, ?_⟩
  · intro j
    refine ⟨fun w => ?_, (hiso j).1, (hMsq j).2.2.1, (hiso j).2⟩
    exact (((hHc j w).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).restrict
  · apply integral_congr_ae
    filter_upwards [hdecomp 0, hdecomp 1] with w h0 h1
    rw [h0, h1]

end PathLaws
