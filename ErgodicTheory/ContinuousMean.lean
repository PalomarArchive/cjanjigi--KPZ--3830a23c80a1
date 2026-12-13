module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal

noncomputable section

namespace ErgodicTheory

/-- Positive averaging radii for the continuous averages in `dz-erg104`. -/
abbrev PositiveRadius := {R : ℝ // 0 < R}

/-- Averaging radii tending to infinity, as in `dz-erg104`. -/
def radiusAtTop : Filter PositiveRadius :=
  Filter.comap (fun R : PositiveRadius => (R : ℝ)) atTop

/-- The Hilbert-space time average on a positive interval, with its orbit integrability
guard; used in `dz-erg104`. -/
noncomputable def hilbertAverage
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : ℝ≥0 → H →L[ℝ] H) (v : H) (R : PositiveRadius)
    (_h : IntegrableOn (fun t => U (Real.toNNReal t) v) (Icc 0 (R : ℝ)) volume) : H :=
  (R : ℝ)⁻¹ • ∫ t in Icc 0 (R : ℝ), U (Real.toNNReal t) v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem orbit_continuous
    (U : ℝ≥0 → H →L[ℝ] H) (hc : ∀ v, Continuous (fun t => U t v))
    (v : H) : Continuous (fun t : ℝ => U (Real.toNNReal t) v) :=
  (hc v).comp continuous_real_toNNReal

-- Strong continuity supplies the guard at every positive radius.
private def continuousAverage
    (U : ℝ≥0 → H →L[ℝ] H) (hc : ∀ v, Continuous (fun t => U t v))
    (v : H) (R : PositiveRadius) : H :=
  hilbertAverage U v R (orbit_continuous U hc v |>.continuousOn.integrableOn_Icc)

private theorem average_eq_interval (U : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ v, Continuous (fun t => U t v))
    (v : H) (R : PositiveRadius) :
    continuousAverage U hc v R =
      (R : ℝ)⁻¹ • ∫ t in (0 : ℝ)..(R : ℝ), U (Real.toNNReal t) v := by
  rw [continuousAverage, hilbertAverage, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le R.2.le]

private theorem average_add (U : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ v, Continuous (fun t => U t v)) (v w : H) (R : PositiveRadius) :
    continuousAverage U hc (v + w) R = continuousAverage U hc v R + continuousAverage U hc w R := by
  simp only [average_eq_interval, map_add]
  rw [intervalIntegral.integral_add
    ((orbit_continuous U hc v).intervalIntegrable _ _)
    ((orbit_continuous U hc w).intervalIntegrable _ _), smul_add]

private theorem average_smul (U : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ v, Continuous (fun t => U t v))
    (c : ℝ) (v : H) (R : PositiveRadius) :
    continuousAverage U hc (c • v) R = c • continuousAverage U hc v R := by
  simp only [average_eq_interval, map_smul, intervalIntegral.integral_smul,
    smul_comm (R : ℝ)⁻¹ c]

private theorem average_sub (U : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ v, Continuous (fun t => U t v)) (v w : H) (R : PositiveRadius) :
    continuousAverage U hc (v - w) R = continuousAverage U hc v R - continuousAverage U hc w R := by
  rw [sub_eq_add_neg, average_add U hc, ← neg_one_smul ℝ w,
    average_smul, neg_one_smul, ← sub_eq_add_neg]

private theorem average_norm_le (U : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ v, Continuous (fun t => U t v))
    (hcon : ∀ t, ‖U t‖ ≤ 1) (v : H) (R : PositiveRadius) :
    ‖continuousAverage U hc v R‖ ≤ ‖v‖ := by
  rw [average_eq_interval, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos R.2]
  calc
    (R : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..(R : ℝ), U (Real.toNNReal t) v‖ ≤
        (R : ℝ)⁻¹ * (‖v‖ * |(R : ℝ) - 0|) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr R.2.le)
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => by simpa only [one_mul] using
          (U (Real.toNNReal t)).le_of_opNorm_le (hcon _) v)
    _ = ‖v‖ := by
      rw [sub_zero, abs_of_pos R.2, mul_comm ‖v‖, ← mul_assoc,
        inv_mul_cancel₀ R.2.ne', one_mul]

private theorem average_coboundary_bound (U : ℝ≥0 → H →L[ℝ] H)
    (hadd : ∀ s t, U (s + t) = (U t).comp (U s))
    (hcon : ∀ t, ‖U t‖ ≤ 1)
    (hc : ∀ v, Continuous (fun t => U t v))
    (v : H) (a : ℝ≥0) (R : PositiveRadius) :
    ‖continuousAverage U hc (v - U a v) R‖ ≤
      (R : ℝ)⁻¹ * (2 * (a : ℝ) * ‖v‖) := by
  let f : ℝ → H := fun t => U (Real.toNNReal t) v
  have hf : Continuous f := orbit_continuous U hc v
  -- Translation turns the second orbit integral into a translated interval.
  have hshift : (∫ t in (0 : ℝ)..(R : ℝ), U (Real.toNNReal t) (U a v)) =
      ∫ t in (a : ℝ)..(R : ℝ) + a, f t := by
    calc
      _ = ∫ t in (0 : ℝ)..(R : ℝ), f (t + a) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le R.2.le] at ht
        dsimp [f]
        have htadd : Real.toNNReal (t + (a : ℝ)) = a + Real.toNNReal t := by
          exact (Real.toNNReal_add (r := t) (p := (a : ℝ)) ht.1 a.2).trans
            (by rw [Real.toNNReal_coe, add_comm])
        rw [htadd, hadd]
        rfl
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
  -- The common part cancels, leaving two intervals of length a.
  have hcancel : (∫ t in (0 : ℝ)..(R : ℝ), f t) -
      (∫ t in (a : ℝ)..(R : ℝ) + a, f t) =
      (∫ t in (0 : ℝ)..(a : ℝ), f t) -
      ∫ t in (R : ℝ)..(R : ℝ) + a, f t :=
    intervalIntegral.integral_interval_sub_interval_comm
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hbound (b : ℝ) : ‖∫ t in b..b + a, f t‖ ≤ ‖v‖ * (a : ℝ) := by
    simpa only [add_sub_cancel_left, NNReal.abs_eq, one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := b) (b := b + a)
        (fun t _ => (U (Real.toNNReal t)).le_of_opNorm_le (hcon _) v)
  rw [average_eq_interval]
  simp only [map_sub]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    ((orbit_continuous U hc (U a v)).intervalIntegrable _ _), hshift]
  change ‖(R : ℝ)⁻¹ • ((∫ t in (0 : ℝ)..(R : ℝ), f t) - _)‖ ≤ _
  rw [hcancel, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos R.2]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr R.2.le)
  calc
    _ ≤ ‖∫ t in (0 : ℝ)..(a : ℝ), f t‖ +
        ‖∫ t in (R : ℝ)..(R : ℝ) + a, f t‖ := norm_sub_le _ _
    _ ≤ ‖v‖ * (a : ℝ) + ‖v‖ * (a : ℝ) :=
      add_le_add (by simpa only [zero_add] using hbound 0) (hbound R)
    _ = _ := by ring

private theorem average_fixed [CompleteSpace H] (U : ℝ≥0 → H →L[ℝ] H)
    (hc : ∀ v, Continuous (fun t => U t v))
    (p : H) (hp : ∀ t, U t p = p) (R : PositiveRadius) :
    continuousAverage U hc p R = p := by
  rw [average_eq_interval]
  simp_rw [hp]
  rw [intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ R.2.ne', one_smul]

/-- Continuous contraction-semigroup averages converge to the orthogonal projection
onto the common fixed space; the Hilbert-space argument for `dz-erg104`. -/
theorem continuous_mean
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (U : ℝ≥0 → H →L[ℝ] H)
    (h0 : U 0 = 1)
    (hadd : ∀ s t, U (s + t) = (U t).comp (U s))
    (hcon : ∀ t, ‖U t‖ ≤ 1)
    (hc : ∀ v, Continuous (fun t => U t v))
    (v : H) :
    (∀ R : PositiveRadius,
      IntegrableOn (fun t => U (Real.toNNReal t) v)
        (Icc 0 (R : ℝ)) volume) ∧
    ∃ p : H,
      (∀ t, U t p = p) ∧
      (∀ w : H, (∀ t, U t w = w) → inner ℝ (v - p) w = 0) ∧
      Tendsto (fun R : PositiveRadius =>
        (R : ℝ)⁻¹ • ∫ t in Icc 0 (R : ℝ), U (Real.toNNReal t) v)
        radiusAtTop (𝓝 p) := by
  constructor
  · intro R
    exact (orbit_continuous U hc v).continuousOn.integrableOn_Icc
  -- The cancellation bound sends each coboundary average to zero.
  have hgen (x : H) (a : ℝ≥0) :
      Tendsto (continuousAverage U hc (x - U a x)) radiusAtTop (𝓝 0) := by
    have hR : Tendsto (fun R : PositiveRadius => (R : ℝ)) radiusAtTop atTop :=
      tendsto_comap
    have hb : Tendsto (fun R : PositiveRadius =>
        (R : ℝ)⁻¹ * (2 * (a : ℝ) * ‖x‖)) radiusAtTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using
        (tendsto_inv_atTop_zero.comp hR).mul_const (2 * (a : ℝ) * ‖x‖)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (average_coboundary_bound U hadd hcon hc x a) hb
  -- Linearity and contraction extend convergence to the closed span M.
  let Z : Submodule ℝ H :=
    { carrier := {x | Tendsto (continuousAverage U hc x) radiusAtTop (𝓝 0)}
      zero_mem' := by
        change Tendsto (fun R => continuousAverage U hc 0 R) radiusAtTop (𝓝 0)
        simpa only [continuousAverage, hilbertAverage, map_zero, integral_zero, smul_zero]
          using (tendsto_const_nhds : Tendsto (fun _ : PositiveRadius => (0 : H))
            radiusAtTop (𝓝 0))
      add_mem' := fun hx hy => by
        change Tendsto (fun R => continuousAverage U hc _ R) radiusAtTop (𝓝 0)
        simpa only [average_add U hc, add_zero] using hx.add hy
      smul_mem' := fun c x hx => by
        change Tendsto (fun R => continuousAverage U hc (c • x) R) radiusAtTop (𝓝 0)
        simpa only [average_smul, smul_zero] using hx.const_smul c }
  have hZ : IsClosed (Z : Set H) := by
    apply Equicontinuous.isClosed_setOfPred_tendsto _ continuous_const
    apply Metric.equicontinuous_of_continuity_modulus id tendsto_id
    intro x y R
    simpa only [id_eq, dist_eq_norm, ← average_sub U hc] using
      average_norm_le U hc hcon (x - y) R
  let S : Set H := {z | ∃ x : H, ∃ a : ℝ≥0, z = x - U a x}
  let M : Submodule ℝ H := (Submodule.span ℝ S).topologicalClosure
  have hMZ : M ≤ Z := by
    apply Submodule.topologicalClosure_minimal _ _ hZ
    apply Submodule.span_le.mpr
    rintro z ⟨x, a, rfl⟩
    exact hgen x a
  -- Orthogonality to coboundaries is equivalent to being a common fixed vector.
  have horth (w : H) : w ∈ Mᗮ ↔ ∀ t, U t w = w := by
    constructor
    · intro hw a
      have hpair : inner ℝ (w - U a w) w = 0 := by
        apply M.inner_right_of_mem_orthogonal _ hw
        exact (Submodule.span ℝ S).le_topologicalClosure
          (Submodule.subset_span ⟨w, a, rfl⟩)
      apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
      · simpa only [one_mul] using (U a).le_of_opNorm_le (hcon a) w
      · simp only [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hpair
        simpa only [RCLike.re_to_real] using hpair.symm
    · intro hw
      have hadj (a : ℝ≥0) : ContinuousLinearMap.adjoint (U a) w = w := by
        apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
        · have ha : ‖ContinuousLinearMap.adjoint (U a)‖ ≤ 1 := by
            simpa only [ContinuousLinearMap.adjoint.norm_map] using hcon a
          simpa only [one_mul] using
            (ContinuousLinearMap.adjoint (U a)).le_of_opNorm_le ha w
        · simp only [ContinuousLinearMap.adjoint_inner_left, hw,
            real_inner_self_eq_norm_sq, RCLike.re_to_real]
      change w ∈ (Submodule.span ℝ S).topologicalClosureᗮ
      rw [Submodule.orthogonal_closure]
      have hspan : Submodule.span ℝ S ≤ (ℝ ∙ w)ᗮ := by
        apply Submodule.span_le.mpr
        rintro z ⟨x, a, rfl⟩
        apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        rw [inner_sub_left, ← (U a).adjoint_inner_right, hadj, sub_self]
      exact (Submodule.mem_orthogonal _ _).mpr fun x hx =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan hx)
  -- Decompose v into its coboundary component and its fixed component.
  have hMc : IsClosed (M : Set H) :=
    (Submodule.span ℝ S).isClosed_topologicalClosure
  let : CompleteSpace M := hMc.completeSpace_coe
  obtain ⟨y, hy, p, hp, hv⟩ := M.exists_add_mem_mem_orthogonal v
  have hpfix : ∀ t, U t p = p := by
    intro t
    by_cases ht : t = 0
    · rw [ht, h0]; rfl
    · exact (horth p).mp hp t
  refine ⟨p, hpfix, ?_, ?_⟩
  · intro w hw
    rw [hv, add_sub_cancel_right]
    exact M.inner_right_of_mem_orthogonal hy ((horth w).mpr hw)
  · change Tendsto (continuousAverage U hc v) radiusAtTop (𝓝 p)
    have heq : continuousAverage U hc v = fun R => continuousAverage U hc y R + p := by
      funext R
      rw [hv, average_add U hc, average_fixed U hc p hpfix]
    rw [heq]
    simpa only [zero_add] using (hMZ hy).add
      (tendsto_const_nhds : Tendsto (fun _ : PositiveRadius => p) radiusAtTop (𝓝 p))

end ErgodicTheory
