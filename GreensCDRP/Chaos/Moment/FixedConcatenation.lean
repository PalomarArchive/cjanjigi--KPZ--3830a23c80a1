module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.MildSolutions.GreenComposition
import GreensCDRP.InitialConditions.HeatConvolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Fixed-parameter Brownian-bridge concatenation

The fixed-parameter identity in `MildSolutions.GreenComposition` has no dependency on
`Continuity.RnFieldHolderInverse`. We use that accepted identity, rather than the later
simultaneous Chapman–Kolmogorov theorem, for the amendment of E13/D2.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- The one-time Brownian-bridge density is a probability density (`lem:ChaKol`,
arXiv:2208.11255v3; E13/D2, amended 2026-12-08). -/
theorem isProbabilityMeasure_bridge_split (s y r t x : ℝ) (hsr : s < r) (hrt : r < t) :
    IsProbabilityMeasure ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal
      (heat (t - r) (x - z) * heat (r - s) (z - y) / heat (t - s) (x - y)))) := by
  -- Heat convolution normalizes the density by the full transition density.
  have hden := HeatKernel.heat_pos (sub_pos.mpr (hsr.trans hrt)) (x - y)
  obtain ⟨hi, he⟩ := integral_heat_mul_heat (t - r) (r - s)
    (sub_pos.mpr hrt) (sub_pos.mpr hsr) x y
  have hsum : t - r + (r - s) = t - s := by ring
  rw [hsum] at he
  have hnonneg (z : ℝ) : 0 ≤
      heat (t - r) (x - z) * heat (r - s) (z - y) / heat (t - s) (x - y) :=
    div_nonneg (mul_nonneg (HeatKernel.heat_pos (sub_pos.mpr hrt) _).le
      (HeatKernel.heat_pos (sub_pos.mpr hsr) _).le) hden.le
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (ae_of_all _ hnonneg),
    integral_div, he, div_self hden.ne', ENNReal.ofReal_one]

/-- At fixed strict times and nonzero temperature, the normalized CDRP kernel is the
Brownian-bridge average of the two interval kernels (`lem:ChaKol`, arXiv:2208.11255v3,
E13/D2, amended 2026-12-08). The integral is integrable. -/
theorem isRnField_bridge_split {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z)
    (s y r t x β : ℝ) (hsr : s < r) (hrt : r < t) (hβ : β ≠ 0) :
    let μ := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal
      (heat (t - r) (x - z) * heat (r - s) (z - y) / heat (t - s) (x - y)))
    ∀ᵐ ω ∂P,
      Integrable (fun z => Z ω (⟨(r, z, t, x), hrt.le⟩, β) *
        Z ω (⟨(s, y, r, z), hsr.le⟩, β)) μ ∧
      Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β) =
        ∫ z, Z ω (⟨(r, z, t, x), hrt.le⟩, β) *
          Z ω (⟨(s, y, r, z), hsr.le⟩, β) ∂μ := by
  intro μ
  -- Reuse the accepted fixed-parameter identity; its import graph is independent of
  -- the reciprocal Hölder theorem that will consume the negative-moment estimate.
  have hCK := isRnField_integral_green_mul_green_fixed Ω P W hW Z hZ s y β r hsr hβ
  have hden := HeatKernel.heat_pos (sub_pos.mpr (hsr.trans hrt)) (x - y)
  let d : ℝ → ℝ := fun z =>
    heat (t - r) (x - z) * heat (r - s) (z - y) / heat (t - s) (x - y)
  have hd : Measurable (fun z => ENNReal.ofReal (d z)) :=
    ((((HeatKernel.continuous_heat_space _).comp (continuous_const.sub continuous_id)).mul
      ((HeatKernel.continuous_heat_space _).comp (continuous_id.sub continuous_const))).div_const
        _).measurable.ennreal_ofReal
  have hd0 (z : ℝ) : 0 ≤ d z :=
    div_nonneg (mul_nonneg (HeatKernel.heat_pos (sub_pos.mpr hrt) _).le
      (HeatKernel.heat_pos (sub_pos.mpr hsr) _).le) hden.le
  filter_upwards [hCK] with ω hω
  obtain ⟨hi, he⟩ := hω t x hrt
  let f : ℝ → ℝ := fun z => Z ω (⟨(r, z, t, x), hrt.le⟩, β) *
    Z ω (⟨(s, y, r, z), hsr.le⟩, β)
  have hfactor : (fun z => (ENNReal.ofReal (d z)).toReal • f z) =
      fun z => ((heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
        (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β))) /
          heat (t - s) (x - y) := by
    funext z
    rw [ENNReal.toReal_ofReal (hd0 z), smul_eq_mul]
    dsimp only [d, f]
    ring
  -- Divide the integrable Green product by the positive deterministic normalization.
  have hint : Integrable f μ := by
    apply (integrable_withDensity_iff_integrable_smul' hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    rw [hfactor]
    exact hi.div_const _
  refine ⟨hint, ?_⟩
  change Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β) =
    ∫ z, f z ∂(volume.withDensity (fun z => ENNReal.ofReal (d z)))
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hfactor, integral_div, ← he,
    mul_div_cancel_left₀ _ hden.ne']

end GreensCDRP

end
