module

public import KPZErgodicity.Main.Busemann.GreenRatioInterior
public import KPZErgodicity.Main.Busemann.GreenRatioExterior

/-! The integrated Green ratio error. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The integrated error vanishes in step 3 of the limit transfer for
`cor:what->w` and `bus-shear`, using the interior and exterior estimates. -/
theorem green_ratio_integrated_error_tendsto_zero
    (μ : Measure ℝ) (a b q₀ δ B : ℝ) (hab : a ≤ b) (hδ : 0 < δ)
    (ε : ℕ → ℝ) (K J q L M H : ℕ → ℝ → ℝ)
    (hε : ∀ n, 0 ≤ ε n)
    (hL : ∀ n u, u ∈ Set.Icc a b → 0 < L n u)
    (hmono : ∀ n, MonotoneOn (fun u => H n u / L n u) (Set.Icc a b))
    (ha : ∀ n, |H n a / L n a - 1| ≤ ε n)
    (hb : ∀ n, |H n b / L n b - 1| ≤ ε n)
    (hbracket : ∀ n, ∀ᵐ u ∂μ, |M n u - L n u| ≤ |H n u - L n u|)
    (hK : ∀ n, ∀ᵐ u ∂μ, 0 ≤ K n u)
    (hKL : ∀ n, ∀ᵐ u ∂μ, 0 ≤ K n u * L n u)
    (hJ : ∀ n, ∀ᵐ u ∂μ, J n u = q n u * K n u)
    (horient : ∀ n, ∀ᵐ u ∂μ, 0 ≤ (q n u - q₀) * (H n u - L n u))
    (hgap : ∀ n, ∀ᵐ u ∂(μ.restrict (Set.Icc a b)ᶜ), δ ≤ |q n u - q₀|)
    (herr : ∀ n, Integrable (fun u => K n u * |M n u - L n u|) μ)
    (hbase : ∀ n, Integrable (fun u => K n u * L n u) μ)
    (hD : ∀ n, Integrable (fun u => (J n u - q₀ * K n u) * (H n u - L n u)) μ)
    (hB : ∀ n, (∫ u, K n u * L n u ∂μ) ≤ B)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hDlim : Tendsto (fun n => ∫ u, (J n u - q₀ * K n u) * (H n u - L n u) ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u, K n u * |M n u - L n u| ∂μ) atTop (𝓝 0) := by
  -- The interior and exterior bounds control the two pieces of the error.
  have hbound : ∀ n, (∫ u, K n u * |M n u - L n u| ∂μ) ≤
      ε n * B + (1 / δ) * ∫ u, (J n u - q₀ * K n u) * (H n u - L n u) ∂μ := by
    intro n
    have hi := green_ratio_interior_estimate μ a b (ε n) hab (hε n) (K n) (L n) (M n)
      (H n) (hL n) (hmono n) (ha n) (hb n) (ae_restrict_of_ae (hbracket n))
      (hK n) (hKL n) (herr n) (hbase n)
    have ho := green_ratio_exterior_estimate μ (Set.Icc a b)ᶜ measurableSet_Icc.compl
      (K n) (J n) (q n) (L n) (M n) (H n) q₀ δ hδ (hK n) (hJ n)
      (hbracket n) (horient n) (hgap n) (herr n) (hD n)
    rw [← integral_add_compl measurableSet_Icc (herr n)]
    exact add_le_add (hi.trans (mul_le_mul_of_nonneg_left (hB n) (hε n))) ho
  -- The error is nonnegative and its upper bound tends to zero.
  have hnonneg : ∀ n, 0 ≤ ∫ u, K n u * |M n u - L n u| ∂μ := by
    intro n
    apply integral_nonneg_of_ae
    filter_upwards [hK n] with u hk
    exact mul_nonneg hk (abs_nonneg _)
  have hlim : Tendsto (fun n => ε n * B + (1 / δ) *
      ∫ u, (J n u - q₀ * K n u) * (H n u - L n u) ∂μ) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((hεlim.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hDlim))
  exact squeeze_zero hnonneg hbound hlim

end KPZErgodicity
