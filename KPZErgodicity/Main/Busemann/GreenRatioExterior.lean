module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The deterministic exterior estimate for Green ratios. -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace KPZErgodicity

/-- The deterministic exterior estimate used in `cor:what->w` and `bus-shear`:
a fixed ratio gap controls the bracket error by the signed terminal difference. -/
theorem green_ratio_exterior_estimate
    {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (O : Set X) (hO : MeasurableSet O)
    (K J q L M H : X → ℝ) (q₀ δ : ℝ) (hδ : 0 < δ)
    (hK : ∀ᵐ u ∂μ, 0 ≤ K u)
    (hJ : ∀ᵐ u ∂μ, J u = q u * K u)
    (hbracket : ∀ᵐ u ∂μ, |M u - L u| ≤ |H u - L u|)
    (horient : ∀ᵐ u ∂μ, 0 ≤ (q u - q₀) * (H u - L u))
    (hgap : ∀ᵐ u ∂(μ.restrict O), δ ≤ |q u - q₀|)
    (herr : MeasureTheory.Integrable (fun u => K u * |M u - L u|) μ)
    (hD : MeasureTheory.Integrable
      (fun u => (J u - q₀ * K u) * (H u - L u)) μ) :
    (∫ u in O, K u * |M u - L u| ∂μ) ≤
      (1 / δ) * ∫ u, (J u - q₀ * K u) * (H u - L u) ∂μ := by
  -- Orientation identifies the signed difference with a nonnegative product.
  have hidentity : ∀ᵐ u ∂μ,
      (J u - q₀ * K u) * (H u - L u) =
        K u * |q u - q₀| * |H u - L u| := by
    filter_upwards [hJ, horient] with u hj ho
    calc
      (J u - q₀ * K u) * (H u - L u) =
          K u * ((q u - q₀) * (H u - L u)) := by rw [hj]; ring
      _ = K u * |(q u - q₀) * (H u - L u)| := by rw [abs_of_nonneg ho]
      _ = K u * |q u - q₀| * |H u - L u| := by rw [abs_mul]; ring
  have hnonneg : ∀ᵐ u ∂μ, 0 ≤ (J u - q₀ * K u) * (H u - L u) := by
    filter_upwards [hidentity, hK] with u hi hk
    rw [hi]
    positivity
  -- On the exterior, the fixed gap and the bracket bound the weighted error.
  have hgap' : ∀ᵐ u ∂μ, u ∈ O → δ ≤ |q u - q₀| := (ae_restrict_iff' hO).1 hgap
  have hpoint : ∀ᵐ u ∂(μ.restrict O),
      δ * (K u * |M u - L u|) ≤ (J u - q₀ * K u) * (H u - L u) := by
    filter_upwards [ae_restrict_of_ae hK, ae_restrict_of_ae hbracket,
      ae_restrict_of_ae hidentity, (ae_restrict_iff' hO).2 hgap'] with u hk hb hi hg
    rw [hi]
    have ha : 0 ≤ |M u - L u| := abs_nonneg _
    have hc : 0 ≤ |q u - q₀| := abs_nonneg _
    nlinarith [mul_nonneg hk (mul_nonneg (sub_nonneg.mpr hg) ha),
      mul_nonneg hk (mul_nonneg hc (sub_nonneg.mpr hb))]
  -- Integrate on the exterior and compare with the full nonnegative integral.
  have hint : δ * (∫ u in O, K u * |M u - L u| ∂μ) ≤
      ∫ u, (J u - q₀ * K u) * (H u - L u) ∂μ := by
    calc
      δ * (∫ u in O, K u * |M u - L u| ∂μ) =
          ∫ u in O, δ * (K u * |M u - L u|) ∂μ := by
            rw [integral_const_mul]
      _ ≤ ∫ u in O, (J u - q₀ * K u) * (H u - L u) ∂μ :=
        integral_mono_ae (herr.restrict.const_mul δ) hD.restrict hpoint
      _ ≤ ∫ u, (J u - q₀ * K u) * (H u - L u) ∂μ :=
        setIntegral_le_integral hD hnonneg
  have hdiv := (le_div_iff₀ hδ).2 (show
    (∫ u in O, K u * |M u - L u| ∂μ) * δ ≤
      ∫ u, (J u - q₀ * K u) * (H u - L u) ∂μ by
        simpa only [mul_comm] using hint)
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hdiv

end KPZErgodicity
