module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import GaussianAnalysis.Concentration.Rotation
import GaussianAnalysis.Concentration.Covariance
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Run 080 intake: ga_C3

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Concentration.SmoothBounded`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C1), with C^1 hypotheses (audit fix); calibration written in the audit
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

/-- The covariance bound `Cov(f, e^{l f}) ≤ l E e^{l f}` for `l ≥ 0`, from the rotation
derivative. -/
private theorem integral_mul_exp_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith 1 f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) (l : ℝ) (hl : 0 ≤ l) :
    (∫ x, f x * Real.exp (l * f x) ∂stdGaussian E) ≤
      (∫ x, f x ∂stdGaussian E) * (∫ x, Real.exp (l * f x) ∂stdGaussian E) +
        l * ∫ x, Real.exp (l * f x) ∂stdGaussian E := by
  set P := (stdGaussian E).prod (stdGaussian E) with hP
  let g : E → ℝ := fun x => Real.exp (l * f x)
  have hgd : ∀ x, HasFDerivAt g (Real.exp (l * f x) • (l • fderiv ℝ f x)) x := fun x =>
    ((hf.differentiable one_ne_zero x).hasFDerivAt.const_mul l).exp
  have hgfd : ∀ x, fderiv ℝ g x = Real.exp (l * f x) • (l • fderiv ℝ f x) := fun x =>
    (hgd x).fderiv
  have hg : ContDiff ℝ 1 g := Real.contDiff_exp.comp (contDiff_const.mul hf)
  have hgc : Continuous g := hg.continuous
  have hdf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ 1 := fun x => by
    simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
  have hngrad : ∀ x, ‖gradient f x‖ ≤ 1 := fun x => by
    have : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
      rw [← toDual_gradient (𝕜 := ℝ), LinearIsometryEquiv.norm_map]
    rw [this]; exact hdf1 x
  set K := Real.exp (l * C) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hgK : ∀ x, g x ≤ K := fun x =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x)) hl)
  have hg0 : ∀ x, 0 < g x := fun x => Real.exp_pos _
  have hdg : ∀ x, ‖fderiv ℝ g x‖ ≤ K * l := by
    intro x
    rw [hgfd, norm_smul, norm_smul, Real.norm_of_nonneg (hg0 x).le, Real.norm_of_nonneg hl]
    calc g x * (l * ‖fderiv ℝ f x‖) ≤ K * (l * 1) :=
          mul_le_mul (hgK x) (mul_le_mul_of_nonneg_left (hdf1 x) hl)
            (mul_nonneg hl (norm_nonneg _)) hK0.le
      _ = K * l := by ring
  have hKl : 0 ≤ K * l := mul_nonneg hK0.le hl
  have hbd : ∃ C' : ℝ, ∀ x, |f x| ≤ C' ∧ |g x| ≤ C' ∧ ‖fderiv ℝ f x‖ ≤ C' ∧
      ‖fderiv ℝ g x‖ ≤ C' := by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine ⟨C + 1 + K + K * l, fun x => ⟨?_, ?_, ?_, ?_⟩⟩
    · linarith [hC x]
    · rw [abs_of_pos (hg0 x)]; linarith [hgK x]
    · linarith [hdf1 x]
    · linarith [hdg x]
  have hcov := fun θ => stdGaussian_covariance_rotation_deriv f g hf hg hbd θ
  set M := ∫ x, g x ∂stdGaussian E with hM
  have hpt : ∀ x z, ⟪gradient f x, gradient g z⟫_ℝ ≤ l * g z := by
    intro x z
    rw [real_inner_comm, inner_gradient_left, hgfd]
    simp only [smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ f z (gradient f x) ≤ 1 := by
      calc fderiv ℝ f z (gradient f x) ≤ ‖fderiv ℝ f z (gradient f x)‖ := Real.le_norm_self _
        _ ≤ ‖fderiv ℝ f z‖ * ‖gradient f x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * 1 := mul_le_mul (hdf1 z) (hngrad x) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc Real.exp (l * f z) * (l * fderiv ℝ f z (gradient f x))
        ≤ Real.exp (l * f z) * (l * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hl) (hg0 z).le
      _ = l * g z := by ring
  have hI : ∀ θ, (∫ p : E × E, ⟪gradient f p.1,
      gradient g (Real.cos θ • p.1 + Real.sin θ • p.2)⟫_ℝ ∂P) ≤ l * M := by
    intro θ
    have hZ : Continuous fun p : E × E => Real.cos θ • p.1 + Real.sin θ • p.2 :=
      (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
    have hint : Integrable (fun p : E × E => l * g (Real.cos θ • p.1 + Real.sin θ • p.2)) P :=
      (integrable_const (l * K)).mono' (continuous_const.mul (hgc.comp hZ)).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (hg0 _).le)]
          exact mul_le_mul_of_nonneg_left (hgK _) hl)
    have hmap : ∫ p : E × E, g (Real.cos θ • p.1 + Real.sin θ • p.2) ∂P = M := by
      calc ∫ p : E × E, g (Real.cos θ • p.1 + Real.sin θ • p.2) ∂P
          = ∫ x, g x ∂(P.map fun p : E × E => Real.cos θ • p.1 + Real.sin θ • p.2) :=
            (integral_map hZ.aemeasurable hgc.aestronglyMeasurable).symm
        _ = M := by rw [hP, map_cos_sin_stdGaussian θ]
    calc _ ≤ ∫ p : E × E, l * g (Real.cos θ • p.1 + Real.sin θ • p.2) ∂P :=
          integral_mono (hcov θ).2.2.1 hint (fun p => hpt _ _)
      _ = l * ∫ p : E × E, g (Real.cos θ • p.1 + Real.sin θ • p.2) ∂P := integral_const_mul _ _
      _ = l * M := by rw [hmap]
  let H : ℝ → ℝ := fun t => ∫ p : E × E, f p.1 * g (Real.cos t • p.1 + Real.sin t • p.2) ∂P
  let I : ℝ → ℝ := fun t => ∫ p : E × E, ⟪gradient f p.1,
      gradient g (Real.cos t • p.1 + Real.sin t • p.2)⟫_ℝ ∂P
  let Kf : ℝ → ℝ := fun t => H t - l * M * Real.cos t
  have hKd : ∀ t, HasDerivAt Kf (-Real.sin t * I t - l * M * (-Real.sin t)) t := fun t =>
    (hcov t).2.2.2.sub ((Real.hasDerivAt_cos t).const_mul (l * M))
  have hmono : MonotoneOn Kf (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hKd t).continuousAt.continuousWithinAt)
      (fun t _ => (hKd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hKd t).deriv]
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
    have hIt : I t ≤ l * M := hI t
    nlinarith
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have h0 : Kf 0 ≤ Kf (Real.pi / 2) :=
    hmono ⟨le_refl 0, hpi⟩ ⟨hpi, le_refl _⟩ hpi
  have hH0 : H 0 = ∫ x, f x * g x ∂stdGaussian E := by
    simp only [H, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    have := integral_fun_fst (μ := stdGaussian E) (ν := stdGaussian E) (fun x => f x * g x)
    simpa using this
  have hHpi : H (Real.pi / 2) = (∫ x, f x ∂stdGaussian E) * M := by
    simp only [H, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, zero_add]
    exact integral_prod_mul (fun x => f x) g
  simp only [Kf, hH0, hHpi, Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero,
    sub_zero] at h0
  linarith

/-- The exponential moment bound for a centered bounded `C¹` unit-Lipschitz function and a
nonnegative parameter. -/
private theorem mgf_le_of_integral_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith 1 f)
    (C : ℝ) (hC : ∀ x, |f x| ≤ C) (h0 : ∫ x, f x ∂stdGaussian E = 0) (l : ℝ) (hl : 0 ≤ l) :
    mgf f (stdGaussian E) l ≤ Real.exp (l ^ 2 / 2) := by
  have hfc : Continuous f := hf.continuous
  have hexp : ∀ s, Integrable (fun x => Real.exp (s * f x)) (stdGaussian E) := fun s =>
    (integrable_const (Real.exp (|s| * C))).mono'
      (Real.continuous_exp.comp (continuous_const.mul hfc)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg s))
  have hset : integrableExpSet f (stdGaussian E) = Set.univ := Set.eq_univ_of_forall hexp
  have hM' : ∀ s, HasDerivAt (mgf f (stdGaussian E))
      (∫ x, f x * Real.exp (s * f x) ∂stdGaussian E) s := fun s =>
    hasDerivAt_mgf (by rw [hset, interior_univ]; exact Set.mem_univ s)
  let ψ : ℝ → ℝ := fun s => mgf f (stdGaussian E) s * Real.exp (-(s ^ 2 / 2))
  have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-s) s := fun s => by
    have := ((hasDerivAt_pow 2 s).div_const 2).neg
    convert this using 1
    ring
  have hψd : ∀ s, HasDerivAt ψ ((∫ x, f x * Real.exp (s * f x) ∂stdGaussian E) *
      Real.exp (-(s ^ 2 / 2)) + mgf f (stdGaussian E) s * (Real.exp (-(s ^ 2 / 2)) * (-s))) s :=
    fun s => (hM' s).mul (h2 s).exp
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hψd s).continuousAt.continuousWithinAt)
      (fun s _ => (hψd s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [(hψd s).deriv]
    have hcov := integral_mul_exp_le f hf hlip C hC s (le_of_lt hs)
    rw [h0, zero_mul, zero_add] at hcov
    have hmgf : mgf f (stdGaussian E) s = ∫ x, Real.exp (s * f x) ∂stdGaussian E := rfl
    rw [hmgf]
    have he := Real.exp_pos (-(s ^ 2 / 2))
    have hp := mul_le_mul_of_nonneg_right hcov he.le
    nlinarith
  have hψl := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hl) hl
  simp only [ψ, mgf_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Real.exp_zero, mul_one] at hψl
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hψl
  exact hψl

theorem stdGaussian_hasSubgaussianMGF_of_smooth_bounded {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hlip : LipschitzWith 1 f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable f (stdGaussian E) ∧
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) 1
      (stdGaussian E) := by
  obtain ⟨C, hC⟩ := hb
  have hfc := hf.continuous
  have hfi : Integrable f (stdGaussian E) :=
    (integrable_const C).mono' hfc.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  refine ⟨hfi, ?_⟩
  set a := ∫ y, f y ∂stdGaussian E with ha
  have hcen : ∫ x, (f x - a) ∂stdGaussian E = 0 := by
    rw [integral_sub hfi (integrable_const a), integral_const]
    simp [ha]
  have hcen' : ∫ x, -(f x - a) ∂stdGaussian E = 0 := by rw [integral_neg, hcen, neg_zero]
  have hlip1 : LipschitzWith 1 (fun x => f x - a) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_sub_right]; exact hlip.dist_le_mul x y
  have hlip2 : LipschitzWith 1 (fun x => -(f x - a)) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_neg_neg, dist_sub_right]; exact hlip.dist_le_mul x y
  have hb1 : ∀ x, |f x - a| ≤ C + |a| := fun x =>
    (abs_sub _ _).trans (by linarith [hC x])
  have hb2 : ∀ x, |-(f x - a)| ≤ C + |a| := fun x => by rw [abs_neg]; exact hb1 x
  have hc1 : ContDiff ℝ 1 (fun x => f x - a) := hf.sub contDiff_const
  have hc2 : ContDiff ℝ 1 (fun x => -(f x - a)) := hc1.neg
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (integrable_const (Real.exp (|t| * (C + |a|)))).mono'
      (Real.continuous_exp.comp (continuous_const.mul (hfc.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb1 x) (abs_nonneg t)
  · rw [NNReal.coe_one, one_mul]
    rcases le_total 0 t with ht | ht
    · exact mgf_le_of_integral_eq_zero _ hc1 hlip1 _ hb1 hcen t ht
    · have h := mgf_le_of_integral_eq_zero _ hc2 hlip2 _ hb2 hcen' (-t) (neg_nonneg.2 ht)
      have heq : mgf (fun x => -(f x - a)) (stdGaussian E) (-t) =
          mgf (fun x => f x - a) (stdGaussian E) t := by
        simp only [mgf, neg_mul_neg]
      rw [heq, neg_sq] at h
      exact h

end GaussianAnalysis
end
