module

public import KPZErgodicity.Frozen.Main.CrossTimeBounds.IsFlankRecoverySum
public import KPZErgodicity.Frozen.Main.GreenGrid.GreenPositive
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpointCompact
import GreensCDRP.GaussianAdapters.HeatKernel
import Mathlib.Tactic
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.RatioEndpointBox
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- The common-flank recovery sum is the full recovery mass, as in `pr:buslim`. -/
theorem common_flank_recovery_sum_eq_exp
    (z : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (q : RecoveryEndpoint) (v : ℝ)
    (hrec : Integrable (signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1
      q.1.2.2.1 q.1.2.2.2 q.2) ∧
      (∫ w, signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1
        q.1.2.2.1 q.1.2.2.2 q.2 w) =
        Real.exp (b ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))))
    (h : is_flank_recovery_sum z b b q v) :
    v = Real.exp (b ((q.1.1, q.1.2.1), (q.1.2.2.1, q.1.2.2.2))) := by
  -- The shared endpoint is null, so the two closed half-lines split the mass.
  obtain ⟨right, left, hr, hl, rfl⟩ := h
  dsimp [is_right_recovery_integral] at hr
  dsimp [is_left_recovery_integral] at hl
  rw [hr.2, hl.2, integral_Ici_eq_integral_Ioi]
  rw [add_comm]
  rw [← hrec.2]
  simpa only [Set.compl_Iic] using integral_add_compl measurableSet_Iic hrec.1

/-- Quotients of point-source ratios with a shared denominator retain their guards (`pr:buslim`). -/
theorem point_source_ratio_div_shared
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (r w a u s x t y v₁ v₂ : ℝ)
    (h₁ : is_point_source_ratio z r w a u s x v₁)
    (h₂ : is_point_source_ratio z r w a u t y v₂) :
    is_point_source_ratio z r w s x t y (v₂ / v₁) ∧ 0 < v₁ := by
  -- Positivity makes the first numerator a valid new denominator.
  obtain ⟨hra, hrs, ha, hv₁⟩ := h₁
  obtain ⟨_, hrt, _, hv₂⟩ := h₂
  have hs : 0 < AppendixC.green z r w s x hrs := by
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrs) _)
      (hz ⟨(r,w,s,x), hrs.le⟩)
  refine ⟨⟨hrs, hrt, hs, ?_⟩, ?_⟩
  · rw [hv₁, hv₂]
    field_simp
  · rw [hv₁]
    exact div_pos hs ha

/-- The cocycle exponential is bounded on the full endpoint box (`pr:buslim`). -/
theorem cocycle_exp_bounded_on_ratio_box (b : ContinuousCocycle) (C : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ ratioEndpointBox C, Real.exp (b q) ≤ M := by
  -- Compactness controls all four endpoint coordinates simultaneously.
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Icc (-C) C ×ˢ Set.Icc (-C) C) ×ˢ
      (Set.Icc (-C) C ×ˢ Set.Icc (-C) C)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (fun q => Real.exp (b q)) := Real.continuous_exp.comp b.continuous
  obtain ⟨M, hM⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro q hq
  have hqK : q ∈ K := by
    rcases hq with ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨abs_le.mp h₁, abs_le.mp h₂⟩, abs_le.mp h₃, abs_le.mp h₄⟩
  exact (hM ⟨q, hqK, rfl⟩).trans (by linarith [le_max_left M 0])

/-- Dividing two positive relative bounds gives the quotient bounds (`pr:buslim`). -/
theorem quotient_relative_bounds
    (A B X Y u v : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hX : 0 < X) (hY : 0 < Y)
    (hu : B * X ≤ u ∧ u ≤ A * X)
    (hv : B * Y ≤ v ∧ v ≤ A * Y) :
    (B / A) * (Y / X) ≤ v / u ∧ v / u ≤ (A / B) * (Y / X) := by
  -- The lower bound for the denominator also gives its strict positivity.
  have hup : 0 < u := lt_of_lt_of_le (mul_pos hB hX) hu.1
  constructor
  · have h := div_le_div₀ (le_of_lt (lt_of_lt_of_le (mul_pos hB hY) hv.1)) hv.1 hup hu.2
    convert h using 1; field_simp
  · have h := div_le_div₀ (mul_nonneg hA.le hY.le)
      hv.2 (mul_pos hB hX) hu.1
    convert h using 1; field_simp

/-- Each endpoint of the full box lies at gap at least one from the common anchor
`(-C-2,0)`, inside one positive-gap recovery box (`pr:buslim`). -/
theorem anchored_endpoint_in_recovery_box
    (C s x : ℝ) (hC : 0 < C) (hs : |s| ≤ C) (hx : |x| ≤ C) :
    ∃ q : RecoveryEndpoint, q.1.1 = -C - 2 ∧ q.1.2.1 = 0 ∧
      q.1.2.2.1 = s ∧ q.1.2.2.2 = x ∧ q ∈ recoveryEndpointCompact (C + 2) 1 := by
  -- The common anchor is strictly before every time in the original box.
  have hst : -C - 2 < s := by have := (abs_le.mp hs).1; linarith
  refine ⟨⟨(-C - 2, 0, s, x), hst⟩, rfl, rfl, rfl, rfl, ?_⟩
  -- The enlarged box contains the anchor and provides the unit time gap.
  dsimp [recoveryEndpointCompact]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonpos (by linarith : -C - 2 ≤ 0)]
    linarith
  · simp only [abs_zero]; linarith
  · linarith
  · linarith
  · have := (abs_le.mp hs).1; linarith

/-- A bounded positive target and relative quotient bounds give absolute control
(`pr:buslim`). -/
theorem absolute_error_of_relative_bounds
    (K M e X v : ℝ) (hK : 1 ≤ K)
    (hX : 0 < X) (hXM : X ≤ M) (hsmall : (K - 1) * M < e)
    (hlow : (1 / K) * X ≤ v) (hhigh : v ≤ K * X) : |v - X| < e := by
  -- Compare the reciprocal factor with the linear lower bound.
  have hKpos : 0 < K := by linarith
  have hrec : 2 - K ≤ 1 / K := by
    apply (le_div_iff₀ hKpos).2
    nlinarith [sq_nonneg (K - 1)]
  have hrecX := mul_le_mul_of_nonneg_right hrec hX.le
  have hdiff : (K - 1) * X ≤ (K - 1) * M :=
    mul_le_mul_of_nonneg_left hXM (by linarith)
  rw [abs_lt]
  constructor <;> nlinarith

/-- The positive-gap cone estimates imply the full point-source ratio limit
on each compact endpoint box (`pr:buslim`). -/
theorem extended_point_ratio_from_cone
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (b : ContinuousCocycle) (lam : ℝ)
    (hadd : ∀ p q r, b (p,q) + b (q,r) = b (p,r))
    (hrec : ∀ s x t y (hst : s < t),
      Integrable (signedRecoveryIntegrand z b s x s t y hst) ∧
      (∫ w, signedRecoveryIntegrand z b s x s t y hst w) =
        Real.exp (b ((s,x),(t,y))))
    (hcone : ∀ C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
      ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
        ∀ r : ℝ, r ≤ R → ∀ w : ℝ, |w / r + lam| < delta →
          ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
            is_point_source_ratio z r w q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
            is_flank_recovery_sum z b b q upper ∧
            is_flank_recovery_sum z b b q lower ∧
            ratio ≤ (1 + eps) ^ 2 * upper ∧
            (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio) :
    ∀ C eps : ℝ, 0 < C → 0 < eps →
      ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
        ∀ r : ℝ, r ≤ R → ∀ w : ℝ, |w / r + lam| < delta →
          ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
            is_point_source_ratio z r w q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
            |ratio - Real.exp (b q)| < eps := by
  intro C eps hC heps
  -- A compact box bounds the limiting cocycle exponential uniformly.
  obtain ⟨M, hM, hbound⟩ := cocycle_exp_bounded_on_ratio_box b C
  have hcont : ContinuousAt (fun e : ℝ => (1 + e) ^ 5) 0 := by fun_prop
  obtain ⟨d, hd, hdsmall⟩ := (Metric.continuousAt_iff.mp hcont) (eps / M)
    (div_pos heps hM)
  let e := d / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hed : dist e 0 < d := by rw [Real.dist_eq, sub_zero, abs_of_pos he]; dsimp [e]; linarith
  have hclose := hdsmall hed
  have hclose' : (1 + e) ^ 5 - 1 < eps / M := by
    simpa only [Real.dist_eq, add_zero, one_pow, sub_zero] using (abs_lt.mp hclose).2
  have hsmall : ((1 + e) ^ 5 - 1) * M < eps :=
    (lt_div_iff₀ hM).mp hclose'
  -- Use a single cone for both endpoints, with a unit gap from the anchor.
  obtain ⟨R, delta, hR, hdelta, hcone'⟩ := hcone (C + 2) e 1 (by linarith) he (by norm_num)
  refine ⟨R, delta, hR, hdelta, ?_⟩
  intro r hr w hw q hq
  rcases q with ⟨⟨s,x⟩,⟨t,y⟩⟩
  rcases hq with ⟨hs,hx,ht,hy⟩
  obtain ⟨q₁, hq₁a, hq₁b, hq₁c, hq₁d, hq₁⟩ := anchored_endpoint_in_recovery_box C s x hC hs hx
  obtain ⟨q₂, hq₂a, hq₂b, hq₂c, hq₂d, hq₂⟩ := anchored_endpoint_in_recovery_box C t y hC ht hy
  obtain ⟨v₁, u₁, l₁, hv₁, hu₁, hl₁, hv₁u, hv₁l⟩ := hcone' r hr w hw q₁ hq₁
  obtain ⟨v₂, u₂, l₂, hv₂, hu₂, hl₂, hv₂u, hv₂l⟩ := hcone' r hr w hw q₂ hq₂
  -- Full recovery identifies both flank sums at each endpoint.
  have hu₁' := common_flank_recovery_sum_eq_exp z b q₁ u₁ (hrec _ _ _ _ q₁.2) hu₁
  have hl₁' := common_flank_recovery_sum_eq_exp z b q₁ l₁ (hrec _ _ _ _ q₁.2) hl₁
  have hu₂' := common_flank_recovery_sum_eq_exp z b q₂ u₂ (hrec _ _ _ _ q₂.2) hu₂
  have hl₂' := common_flank_recovery_sum_eq_exp z b q₂ l₂ (hrec _ _ _ _ q₂.2) hl₂
  rw [hu₁'] at hv₁u
  rw [hl₁'] at hv₁l
  rw [hu₂'] at hv₂u
  rw [hl₂'] at hv₂l
  simp only [hq₁a, hq₁b, hq₁c, hq₁d] at hv₁ hv₁u hv₁l
  simp only [hq₂a, hq₂b, hq₂c, hq₂d] at hv₂ hv₂u hv₂l
  -- Divide the two guarded ratios and identify the exponential by additivity.
  obtain ⟨hquot, _⟩ := point_source_ratio_div_shared z hz r w (-C-2) 0 s x t y v₁ v₂ hv₁ hv₂
  refine ⟨v₂ / v₁, hquot, ?_⟩
  have hrel := quotient_relative_bounds ((1+e)^2) ((1+e)^(-3:ℤ))
    (Real.exp (b ((-C-2,0),(s,x)))) (Real.exp (b ((-C-2,0),(t,y)))) v₁ v₂
    (by positivity) (by positivity) (Real.exp_pos _) (Real.exp_pos _)
    ⟨hv₁l,hv₁u⟩ ⟨hv₂l,hv₂u⟩
  have hexp : Real.exp (b ((-C-2,0),(t,y))) /
      Real.exp (b ((-C-2,0),(s,x))) = Real.exp (b ((s,x),(t,y))) := by
    rw [← Real.exp_sub]
    congr 1
    have h := hadd (-C-2,0) (s,x) (t,y)
    linarith
  have hfactor : (1+e)^(-3:ℤ) = 1 / (1+e)^3 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  rw [hfactor, hexp] at hrel
  have hp : 0 < 1 + e := by linarith
  have hlow : (1 / (1+e)^5) * Real.exp (b ((s,x),(t,y))) ≤ v₂ / v₁ := by
    convert hrel.1 using 1; field_simp
  have hhigh : v₂ / v₁ ≤ (1+e)^5 * Real.exp (b ((s,x),(t,y))) := by
    convert hrel.2 using 1; field_simp
  apply absolute_error_of_relative_bounds ((1+e)^5) M eps _ _
    (one_le_pow₀ (by linarith)) (Real.exp_pos _) (hbound _ ⟨hs,hx,ht,hy⟩) hsmall hlow hhigh
end KPZErgodicity

end
