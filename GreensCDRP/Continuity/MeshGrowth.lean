module

public import GreensCDRP.Continuity.FieldPointMoments
public import GreensCDRP.Continuity.MeshRounding
public import GreensCDRP.Continuity.ClosedBoxHolderTail
import GreensCDRP.Continuity.MeshGrowthAux
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

@[expose] public section
namespace GreensCDRP
open MeasureTheory Filter Set
open scoped ENNReal Topology
universe u

/-- D3 (`cor:growth`): on each fixed window the normalized field eventually lies
between the prescribed dyadic powers throughout the closed box. -/
theorem rnField_eventually_box_bounds_provider
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ T B : ℕ, 2 ≤ T → 2 ≤ B → ∀ e : ℝ, 0 < e → e ≤ 1 →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        ∀ p : ↥(timeSpaceBox T ((2 : ℝ)^n) ×ˢ Icc (-(B : ℝ)) B),
          ((2 : ℝ)^n)^(-e) ≤ Z ω (⟨p.1.1, p.2.1.1⟩, p.1.2) ∧
          Z ω (⟨p.1.1, p.2.1.1⟩, p.1.2) ≤ ((2 : ℝ)^n)^e + 1 := by
  classical
  intro T B hT hB e he he1
  -- Choose the moment order and the finite meshes before the realization.
  let q : ℝ := 603 / e
  have hq : 0 < q := div_pos (by norm_num) he
  have heq : 602 < e*q := by
    have hid : e*q = 603 := by dsimp [q]; field_simp [he.ne']
    rw [hid]
    norm_num
  obtain ⟨C, hC, hmom⟩ := rnField_point_moments_le Ω P W hW Z hZ T B q
    (by exact_mod_cast (show 1 ≤ T by omega))
    (by exact_mod_cast (show 1 ≤ B by omega)) hq
  obtain ⟨c, hc, hmesh⟩ := exists_field_box_mesh T B
  let F := fun n => (hmesh n).choose
  have hF := fun n => (hmesh n).choose_spec
  let z := fun n (p : ↥(timeSpaceBox T ((2 : ℝ)^n) ×ˢ Icc (-(B : ℝ)) B)) ω =>
    Z ω (⟨p.1.1, p.2.1.1⟩, p.1.2)
  have hz : ∀ n p, Measurable (z n p) := fun n p =>
    (continuous_eval_const _).measurable.comp hZ.1
  have hmoment : ∀ n p,
      (∫⁻ ω, ENNReal.ofReal (abs (z n p ω)^q) ∂P) ≤ ENNReal.ofReal C.toReal ∧
      (∫⁻ ω, ENNReal.ofReal ((z n p ω)⁻¹^q) ∂P) ≤ ENNReal.ofReal C.toReal := by
    intro n p
    rw [ENNReal.ofReal_toReal hC.ne]
    exact hmom p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.1.2 p.2.1.1
      p.2.1.2.1 p.2.1.2.2.1 p.2.2
  -- The positive and reciprocal moments give both mesh bounds by a union bound.
  have hupper := field_mesh_eventually_lt P F (fun n p ω => abs (z n p ω))
    (fun n p => continuous_abs.measurable.comp (hz n p))
    c C.toReal e q hc.le ENNReal.toReal_nonneg hq heq
    (fun n => (hF n).1) (fun n p _ => (hmoment n p).1)
  have hlower := field_mesh_eventually_lt P F (fun n p ω => (z n p ω)⁻¹)
    (fun n p => (hz n p).inv)
    c C.toReal e q hc.le ENNReal.toReal_nonneg hq heq
    (fun n => (hF n).1) (fun n p _ => (hmoment n p).2)
  -- The mesh error is at most the lower power and at most one eventually.
  have hlarge : ∀ᶠ n : ℕ in atTop, (5 : ℝ) ≤ (2 : ℝ)^n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop 5)
  filter_upwards [hupper, hlower,
    rnField_eventually_holder_box_le_provider Ω P W hW Z hZ T B hT hB,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hu hl hh hp
  filter_upwards [hu, hl, hh, hlarge] with n hu hl hh hn
  intro p
  have hk : 0 < (2 : ℝ)^n := by positivity
  have hk1 : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hke : 0 < ((2 : ℝ)^n)^e := Real.rpow_pos_of_pos hk _
  obtain ⟨r, hr, hdist⟩ := (hF n).2 (Z ω) p
  have hd : abs (z n p ω - z n r ω) ≤ 5 * ((2 : ℝ)^n)^(-2 : ℝ) := by
    have hb : ENNReal.ofReal (abs (z n p ω - z n r ω)) ≤
        ENNReal.ofReal (5 * ((2 : ℝ)^n)^(-4 : ℝ)) *
          ENNReal.ofReal (((2 : ℝ)^n)^2) := hdist.trans (by gcongr)
    rw [← ENNReal.ofReal_mul (by positivity)] at hb
    have hid : 5 * ((2 : ℝ)^n)^(-4 : ℝ) * ((2 : ℝ)^n)^2 =
        5 * ((2 : ℝ)^n)^(-2 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, mul_assoc, ← Real.rpow_add hk]
      norm_num
    rw [hid] at hb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb
  have herr : 5 * ((2 : ℝ)^n)^(-2 : ℝ) ≤ ((2 : ℝ)^n)^(-e) := by
    have hpow : ((2 : ℝ)^n)^e ≤ (2 : ℝ)^n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk1 he1
    rw [Real.rpow_neg hk.le, Real.rpow_neg hk.le, Real.rpow_two]
    rw [← one_div (((2 : ℝ)^n)^e)]
    apply (le_div_iff₀ hke).mpr
    calc
      5 * (((2 : ℝ)^n)^2)⁻¹ * ((2 : ℝ)^n)^e ≤
          5 * (((2 : ℝ)^n)^2)⁻¹ * (2 : ℝ)^n := by gcongr
      _ = 5 / (2 : ℝ)^n := by field_simp [hk.ne']
      _ ≤ 1 := (div_le_one hk).mpr hn
  have herr1 : 5 * ((2 : ℝ)^n)^(-2 : ℝ) ≤ 1 := by
    exact herr.trans (Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith))
  have hrpos : 0 < z n r ω := hp _ _ _ _ _ _
  have hlow : 2 * ((2 : ℝ)^n)^(-e) ≤ z n r ω := by
    have hi := (hl r hr).le
    have ht : (z n r ω)⁻¹ ≤ ((2 : ℝ)^n)^e / 2 := hi
    have hm := mul_le_mul_of_nonneg_right ht hrpos.le
    rw [inv_mul_cancel₀ hrpos.ne'] at hm
    rw [Real.rpow_neg hk.le, ← div_eq_mul_inv]
    apply (div_le_iff₀ hke).mpr
    nlinarith only [hm]
  have hup : z n r ω ≤ ((2 : ℝ)^n)^e / 2 :=
    (le_abs_self _).trans (hu r hr).le
  have had := abs_le.mp hd
  constructor
  · dsimp [z] at had hlow
    linarith
  · dsimp [z] at had hup
    linarith

end GreensCDRP
end
