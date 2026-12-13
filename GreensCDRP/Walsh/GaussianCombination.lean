module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# W10: the law of a linear combination of white-noise values, and its moments

Interface of helper item W10 (Run 035 plan, revision 2.1, §4.2). For a white noise `W`, real
coefficients `x_i` and `f_i ∈ L²(ℝ²)`, the combination `∑ x_i W(f_i)` has the law
`N(0, ‖∑ x_i f_i‖²)`, and its absolute moment of every real order `p` is
`γ_p^p ‖∑ x_i f_i‖^p`, computed in `ℝ≥0∞`, with `γ_p^p = ∫ |u|^p N(0,1)(du)` written inline.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- W10, law. `∑ x_i W(f_i) ~ N(0, ‖∑ x_i f_i‖²)`. -/
theorem map_sum_mul_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (n : ℕ) (x : Fin n → ℝ)
    (f : Fin n → Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
    P.map (fun ω => ∑ i, x i * W (f i) ω) = gaussianReal 0 (‖∑ i, x i • f i‖₊ ^ 2) := by
  classical
  obtain ⟨hmeas, hgauss, hmean, hlin, hcov⟩ := hW
  have hsum : ∀ (k : ℕ) (a : Fin k → ℝ)
      (v : Fin k → Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
      ∀ᵐ ω ∂P, (∑ i, a i * W (v i) ω) = W (∑ i, a i • v i) ω := by
    intro k
    induction k with
    | zero =>
      intro a v
      filter_upwards [hlin 0 0 0 0] with ω h
      simpa using h.symm
    | succ k ih =>
      intro a v
      filter_upwards [ih (fun i => a i.succ) (fun i => v i.succ),
        hlin (a 0) 1 (v 0) (∑ i : Fin k, a i.succ • v i.succ)] with ω h₁ h₂
      simpa only [Fin.sum_univ_succ, one_smul, one_mul, ← h₁] using h₂.symm
  let g := ∑ i, x i • f i
  rw [Measure.map_congr (hsum n x f), (hgauss.hasGaussianLaw_eval g).map_eq_gaussianReal,
    (hmean g).2]
  have hv : Var[W g; P] = ‖g‖ ^ 2 := by
    rw [variance_eq_integral (hmeas g).aemeasurable, (hmean g).2]
    simpa only [sub_zero, pow_two, real_inner_self_eq_norm_sq] using (hcov g g).2
  rw [hv, Real.toNNReal_pow (norm_nonneg g)]
  simp only [Real.toNNReal_coe, ← coe_nnnorm]
  rfl

/-- W10, moments. `𝔼|∑ x_i W(f_i)|^p = γ_p^p (‖∑ x_i f_i‖²)^{p/2}` in `ℝ≥0∞`, for every real `p`
(the zero-variance case included). -/
theorem lintegral_enorm_sum_mul_rpow_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (n : ℕ) (x : Fin n → ℝ)
    (f : Fin n → Lp ℝ 2 (volume : Measure (ℝ × ℝ))) (p : ℝ) :
    ∫⁻ ω, ‖∑ i, x i * W (f i) ω‖ₑ ^ p ∂P =
      (∫⁻ u, ‖u‖ₑ ^ p ∂(gaussianReal 0 1)) * ENNReal.ofReal (‖∑ i, x i • f i‖ ^ 2) ^ (p / 2) :=
  by
  classical
  let g := ∑ i, x i • f i
  have hm : Measurable (fun ω => ∑ i, x i * W (f i) ω) := by
    exact Finset.measurable_sum _ (fun i _ => (hW.1 (f i)).const_mul (x i))
  have hp : Measurable (fun u : ℝ => ‖u‖ₑ ^ p) := measurable_enorm.pow_const p
  rw [← lintegral_map hp hm, map_sum_mul_eq_gaussianReal P W hW n x f]
  have hscale : (gaussianReal 0 1).map (fun u : ℝ => ‖g‖ * u) =
      gaussianReal 0 (‖g‖₊ ^ 2) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp
  rw [← hscale, lintegral_map hp (show Measurable (fun u : ℝ => ‖g‖ * u) from measurable_const.mul measurable_id)]
  have hr : ENNReal.ofReal (‖g‖ ^ 2) ^ (p / 2) = ‖(‖g‖ : ℝ)‖ₑ ^ p := by
    rw [ENNReal.ofReal_pow (norm_nonneg g), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
    congr 1
    ring
  rw [hr]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_ne_top enorm_ne_top enorm_ne_top]
  rw [lintegral_const_mul _ hp, mul_comm]

end GreensCDRP

end
