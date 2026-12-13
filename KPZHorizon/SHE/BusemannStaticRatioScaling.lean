module

public import KPZHorizon.Frozen.SHE.Green.SheUnitTemperatureGreen
public import KPZHorizon.SHE.BusemannStaticScaling
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Deterministic scaling of the static ratios in H `Zbeq` and `itm:conv`.
The full unit-temperature ratio estimate remains an explicit input (KH-E33).
-/

@[expose] public section

open MeasureTheory KPZErgodicity KPZErgodicity.AppendixC

namespace KPZHorizon

/-- H `Zbeq` (KH-E31): the spatial Jacobian cancels the Green multiplier.
Integrability transfers in both directions, and the real masses agree whenever
the scaled mass is integrable. This change of variables needs no regularity
assumption on the positive density. -/
theorem she_static_mass_unit_temperature_scale
    (z : GreensCDRP.NormalizedGreenFunction) (β : ℝ) (hβ : 0 < β)
    (r t y : ℝ) (hrt : r < t) (f : ℝ → PositiveReal) :
    let hscaled := mul_lt_mul_of_pos_left hrt (pow_pos hβ 4)
    (Integrable (fun x => (f x : ℝ) *
        sheUnitTemperatureGreen z β hβ ⟨(r,x,t,y), hrt⟩) ↔
      Integrable (fun u => (f (u / β ^ 2) : ℝ) *
        GreensCDRP.sheGreen z 1 ⟨(β ^ 4 * r,u,β ^ 4 * t,β ^ 2 * y), hscaled⟩)) ∧
    (Integrable (fun u => (f (u / β ^ 2) : ℝ) *
        GreensCDRP.sheGreen z 1 ⟨(β ^ 4 * r,u,β ^ 4 * t,β ^ 2 * y), hscaled⟩) →
      (∫ x, (f x : ℝ) * sheUnitTemperatureGreen z β hβ ⟨(r,x,t,y), hrt⟩) =
        ∫ u, (f (u / β ^ 2) : ℝ) *
          GreensCDRP.sheGreen z 1
            ⟨(β ^ 4 * r,u,β ^ 4 * t,β ^ 2 * y), hscaled⟩) := by
  dsimp only
  let a := β ^ 2
  have ha : 0 < a := sq_pos_of_pos hβ
  have hane : a ≠ 0 := ha.ne'
  let F := fun u => (f (u / a) : ℝ) * GreensCDRP.sheGreen z 1
    ⟨(β ^ 4 * r,u,β ^ 4 * t,a * y), mul_lt_mul_of_pos_left hrt (pow_pos hβ 4)⟩
  -- On the strict time domain the original integrand is a * F(a*x).
  have hintegrand : (fun x => (f x : ℝ) *
      sheUnitTemperatureGreen z β hβ ⟨(r,x,t,y), hrt⟩) =
        (fun x => a * F (a * x)) := by
    funext x
    simp only [sheUnitTemperatureGreen, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul, F, a,
      mul_div_cancel_left₀ x hane]
    ring
  rw [hintegrand]
  constructor
  · -- Nonzero scalar multiplication and positive dilation preserve L¹.
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hane) _).trans
      (integrable_comp_mul_left_iff F hane)
  · -- The positive inverse Jacobian cancels a, preserving the exact real value.
    intro _
    change (∫ x, a * F (a * x)) = ∫ u, F u
    rw [integral_const_mul, Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hane,
      one_mul]

/-- H `itm:conv` under `Zbeq` (KH-E31, KH-E33): a compact-uniform unit
static ratio estimate transfers to the scaled Green representative and the
scaled endpoint cocycle. The full unit estimate is a premise, and neither
an ordering of terminal times nor a joint field law is assumed. -/
theorem she_static_ratio_unit_temperature_limit
    (z : GreensCDRP.NormalizedGreenFunction) (β : ℝ) (hβ : 0 < β)
    (b : C((ℝ × ℝ) × (ℝ × ℝ), ℝ)) (lam : ℝ)
    (f : ℝ → PositiveReal) (hf : f ∈ staticInitialDataClass lam)
    (hunit : ∀ g : ℝ → PositiveReal, g ∈ staticInitialDataClass (lam / β ^ 2) →
      ∀ K : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact K → ∀ eps : ℝ, 0 < eps →
        ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ∀ q ∈ K, ∃ v : ℝ,
          (∃ (hrs : r < q.1.1) (hrt : r < q.2.1),
            let num := fun x => (g x : ℝ) *
              GreensCDRP.sheGreen z 1 ⟨(r,x,q.2.1,q.2.2), hrt⟩
            let den := fun x => (g x : ℝ) *
              GreensCDRP.sheGreen z 1 ⟨(r,x,q.1.1,q.1.2), hrs⟩
            Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
              v = (∫ x, num x) / (∫ x, den x)) ∧
          |v - Real.exp (b q)| < eps) :
    ∀ K : Set ((ℝ × ℝ) × (ℝ × ℝ)), IsCompact K → ∀ eps : ℝ, 0 < eps →
      ∃ R : ℝ, ∀ r : ℝ, r ≤ R → ∀ q ∈ K, ∃ v : ℝ,
        (∃ (hrs : r < q.1.1) (hrt : r < q.2.1),
          let num := fun x => (f x : ℝ) *
            sheUnitTemperatureGreen z β hβ ⟨(r,x,q.2.1,q.2.2), hrt⟩
          let den := fun x => (f x : ℝ) *
            sheUnitTemperatureGreen z β hβ ⟨(r,x,q.1.1,q.1.2), hrs⟩
          Integrable num ∧ Integrable den ∧ 0 < ∫ x, num x ∧ 0 < ∫ x, den x ∧
            v = (∫ x, num x) / (∫ x, den x)) ∧
        |v - Real.exp (b ((β ^ 4 * q.1.1, β ^ 2 * q.1.2),
          (β ^ 4 * q.2.1, β ^ 2 * q.2.2)))| < eps := by
  let a := β ^ 2
  let c := β ^ 4
  have hc : 0 < c := pow_pos hβ 4
  let D : ℝ × ℝ → ℝ × ℝ := fun p => (c * p.1, a * p.2)
  let E : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun q => (D q.1, D q.2)
  let g : ℝ → PositiveReal := fun u => f (u / a)
  -- The accepted static-class scaling provides precisely the unit datum.
  have hg : g ∈ staticInitialDataClass (lam / β ^ 2) :=
    she_static_initial_data_scale_impl ⟨β, hβ⟩ lam f hf
  intro K hK eps heps
  -- Apply the unit estimate to the continuous image of the compact terminal set.
  have hE : Continuous E := by fun_prop
  obtain ⟨R', hR'⟩ := hunit g hg (E '' K) (hK.image hE) eps heps
  refine ⟨R' / c, ?_⟩
  intro r hr q hq
  have hcr : c * r ≤ R' := by
    simpa only [mul_comm] using (le_div_iff₀ hc).mp hr
  obtain ⟨v, ⟨hrs', hrt', hnum, hden, hnumpos, hdenpos, hv⟩, hclose⟩ :=
    hR' (c * r) hcr (E q) ⟨q, hq, rfl⟩
  -- Positive time dilation reflects both strict source-to-endpoint inequalities.
  have hrs : r < q.1.1 := (mul_lt_mul_iff_right₀ hc).mp hrs'
  have hrt : r < q.2.1 := (mul_lt_mul_iff_right₀ hc).mp hrt'
  -- The two mass identities transfer all guards and the quotient on this witness.
  have hnumscale := she_static_mass_unit_temperature_scale z β hβ r q.2.1 q.2.2 hrt f
  have hdenscale := she_static_mass_unit_temperature_scale z β hβ r q.1.1 q.1.2 hrs f
  have hnumint := hnumscale.1.mpr hnum
  have hdenint := hdenscale.1.mpr hden
  have hnumeq := hnumscale.2 hnum
  have hdeneq := hdenscale.2 hden
  refine ⟨v, ⟨hrs, hrt, hnumint, hdenint, ?_, ?_, ?_⟩, hclose⟩
  · rw [hnumeq]
    exact hnumpos
  · rw [hdeneq]
    exact hdenpos
  · rw [hnumeq, hdeneq]
    exact hv

end KPZHorizon

end
