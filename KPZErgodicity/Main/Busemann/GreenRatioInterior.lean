module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! The deterministic interior estimate for CDRP Green ratios. -/

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

/-- The deterministic interior estimate in `cor:what->w` and `bus-shear` bounds
    the weighted bracket error by the endpoint ratio error times the full base integral. -/
theorem green_ratio_interior_estimate
    (μ : MeasureTheory.Measure ℝ) (a b ε : ℝ) (hab : a ≤ b) (hε : 0 ≤ ε)
    (K L M H : ℝ → ℝ)
    (hL : ∀ u ∈ Set.Icc a b, 0 < L u)
    (hmono : MonotoneOn (fun u => H u / L u) (Set.Icc a b))
    (ha : |H a / L a - 1| ≤ ε) (hb : |H b / L b - 1| ≤ ε)
    (hbracket : ∀ᵐ u ∂(μ.restrict (Set.Icc a b)),
      |M u - L u| ≤ |H u - L u|)
    (hK : ∀ᵐ u ∂μ, 0 ≤ K u)
    (hKL : ∀ᵐ u ∂μ, 0 ≤ K u * L u)
    (herr : MeasureTheory.Integrable (fun u => K u * |M u - L u|) μ)
    (hbase : MeasureTheory.Integrable (fun u => K u * L u) μ) :
    (∫ u in Set.Icc a b, K u * |M u - L u| ∂μ) ≤
      ε * ∫ u, K u * L u ∂μ := by
  -- Monotonicity sandwiches every interior ratio between the endpoint ratios.
  have hratio : ∀ u ∈ Set.Icc a b, |H u / L u - 1| ≤ ε := by
    intro u hu
    have hlo := hmono ⟨le_rfl, hab⟩ hu hu.1
    have hhi := hmono hu ⟨hab, le_rfl⟩ hu.2
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith [ha.1, hb.2]
  -- Positive L converts the ratio estimate into an absolute profile estimate.
  have hprofile : ∀ u ∈ Set.Icc a b, |H u - L u| ≤ ε * L u := by
    intro u hu
    have hp := hL u hu
    have heq : (H u / L u - 1) * L u = H u - L u := by
      field_simp
    have hh := mul_le_mul_of_nonneg_right (hratio u hu) hp.le
    have habs : |(H u / L u - 1) * L u| = |H u / L u - 1| * L u := by
      rw [abs_mul, abs_of_pos hp]
    rw [← habs, heq] at hh
    exact hh
  -- Integrate the bracket using only the assumed integrability of the products.
  have hpoint : ∀ᵐ u ∂(μ.restrict (Set.Icc a b)),
      K u * |M u - L u| ≤ ε * (K u * L u) := by
    filter_upwards [hbracket, ae_restrict_of_ae hK,
      ae_restrict_mem measurableSet_Icc] with u hbnd hk hu
    calc
      K u * |M u - L u| ≤ K u * |H u - L u| :=
        mul_le_mul_of_nonneg_left hbnd hk
      _ ≤ K u * (ε * L u) := mul_le_mul_of_nonneg_left (hprofile u hu) hk
      _ = ε * (K u * L u) := by ring
  have hint := integral_mono_ae (herr.mono_measure Measure.restrict_le_self)
    ((hbase.mono_measure Measure.restrict_le_self).const_mul ε) hpoint
  rw [integral_const_mul] at hint
  -- The nonnegative base integral over the interval is at most its full integral.
  exact hint.trans (mul_le_mul_of_nonneg_left
    (integral_mono_measure Measure.restrict_le_self hKL hbase) hε)

end KPZErgodicity
