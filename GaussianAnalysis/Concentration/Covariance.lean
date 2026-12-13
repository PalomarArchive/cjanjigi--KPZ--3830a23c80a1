module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.Gradient.Basic
import GaussianAnalysis.IntegrationByParts.FiniteDimensional
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# Run 080 intake: ga_C2

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.Concentration.Covariance`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C1), first-order form (audit fix); calibration written in the audit
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

theorem stdGaussian_covariance_rotation_deriv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f g : E → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C ∧ |g x| ≤ C ∧
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖fderiv ℝ g x‖ ≤ C) (θ : ℝ) :
    (∀ t : ℝ, Integrable
      (fun p : E × E => f p.1 * g (Real.cos t • p.1 + Real.sin t • p.2))
      ((stdGaussian E).prod (stdGaussian E))) ∧
    Integrable (fun p : E × E => f p.1 *
      fderiv ℝ g (Real.cos θ • p.1 + Real.sin θ • p.2)
        (-Real.sin θ • p.1 + Real.cos θ • p.2))
      ((stdGaussian E).prod (stdGaussian E)) ∧
    Integrable (fun p : E × E => ⟪gradient f p.1,
      gradient g (Real.cos θ • p.1 + Real.sin θ • p.2)⟫_ℝ)
      ((stdGaussian E).prod (stdGaussian E)) ∧
    HasDerivAt (fun t => ∫ p : E × E,
      f p.1 * g (Real.cos t • p.1 + Real.sin t • p.2)
        ∂((stdGaussian E).prod (stdGaussian E)))
      (-Real.sin θ * ∫ p : E × E, ⟪gradient f p.1,
        gradient g (Real.cos θ • p.1 + Real.sin θ • p.2)⟫_ℝ
          ∂((stdGaussian E).prod (stdGaussian E))) θ := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  set P := (stdGaussian E).prod (stdGaussian E) with hP
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hgrad : ∀ h : E → ℝ,
      gradient h = fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h x) := by
    intro h
    funext x
    rw [← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
  have hgfc : Continuous (gradient f) := by
    rw [hgrad]; exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hdf
  have hggc : Continuous (gradient g) := by
    rw [hgrad]; exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hdg
  have hngrad : ∀ (h : E → ℝ) x, ‖gradient h x‖ = ‖fderiv ℝ h x‖ := by
    intro h x
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  have hnorm : Integrable (fun x : E => ‖x‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  have hnP : Integrable (fun p : E × E => ‖p.1‖ + ‖p.2‖) P :=
    (hnorm.comp_fst (stdGaussian E)).add (hnorm.comp_snd (stdGaussian E))
  have hrot : P.map (ContinuousLinearMap.rotation θ) = P :=
    IsGaussian.map_rotation_eq_self (μ := stdGaussian E)
      (by simpa only [id_eq] using integral_id_stdGaussian (E := E)) θ
  have hrotint : ∀ Φ : E × E → ℝ, Continuous Φ →
      ∫ p, Φ (Real.cos θ • p.1 + Real.sin θ • p.2, -Real.sin θ • p.1 + Real.cos θ • p.2) ∂P =
        ∫ p, Φ p ∂P := by
    intro Φ hΦ
    conv_rhs => rw [← hrot]
    rw [integral_map (ContinuousLinearMap.rotation θ).continuous.aemeasurable
      hΦ.aestronglyMeasurable]
    simp only [ContinuousLinearMap.rotation_apply]
  have hinv : ∀ x y : E, Real.cos θ • (Real.cos θ • x + Real.sin θ • y) -
      Real.sin θ • (-Real.sin θ • x + Real.cos θ • y) = x := by
    intro x y
    have h1 := Real.cos_sq_add_sin_sq θ
    linear_combination (norm := module) h1 • x
  have hZc : ∀ t : ℝ, Continuous fun p : E × E => Real.cos t • p.1 + Real.sin t • p.2 :=
    fun t => (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  have hVc : ∀ t : ℝ, Continuous fun p : E × E => -Real.sin t • p.1 + Real.cos t • p.2 :=
    fun t => (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  -- integrability of the covariance integrand at every angle
  have hI1 : ∀ t : ℝ, Integrable
      (fun p : E × E => f p.1 * g (Real.cos t • p.1 + Real.sin t • p.2)) P := by
    intro t
    refine (integrable_const (C * C)).mono'
      ((hfc.comp continuous_fst).mul (hgc.comp (hZc t))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hC _).1 (hC _).2.1 (abs_nonneg _) hC0
  -- the raw derivative integrand
  let F' : ℝ → E × E → ℝ := fun t p => f p.1 *
    fderiv ℝ g (Real.cos t • p.1 + Real.sin t • p.2) (-Real.sin t • p.1 + Real.cos t • p.2)
  have hF'c : ∀ t, Continuous (F' t) := fun t =>
    (hfc.comp continuous_fst).mul ((hdg.comp (hZc t)).clm_apply (hVc t))
  have hF'b : ∀ t (p : E × E), ‖F' t p‖ ≤ C * C * (‖p.1‖ + ‖p.2‖) := by
    intro t p
    have hv : ‖-Real.sin t • p.1 + Real.cos t • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
      calc ‖-Real.sin t • p.1 + Real.cos t • p.2‖
          ≤ ‖-Real.sin t • p.1‖ + ‖Real.cos t • p.2‖ := norm_add_le _ _
        _ = |Real.sin t| * ‖p.1‖ + |Real.cos t| * ‖p.2‖ := by
          rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖p.1‖ + 1 * ‖p.2‖ := by
          gcongr
          · exact Real.abs_sin_le_one t
          · exact Real.abs_cos_le_one t
        _ = ‖p.1‖ + ‖p.2‖ := by ring
    have hd : ‖fderiv ℝ g (Real.cos t • p.1 + Real.sin t • p.2)
        (-Real.sin t • p.1 + Real.cos t • p.2)‖ ≤ C * (‖p.1‖ + ‖p.2‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC _).2.2.2 hv (norm_nonneg _) hC0)
    have hf1 : ‖f p.1‖ ≤ C := by rw [Real.norm_eq_abs]; exact (hC _).1
    calc ‖F' t p‖ ≤ C * (C * (‖p.1‖ + ‖p.2‖)) := by
          simp only [F', norm_mul]
          exact mul_le_mul hf1 hd (norm_nonneg _) hC0
      _ = C * C * (‖p.1‖ + ‖p.2‖) := by ring
  have hderiv : ∀ t (p : E × E), HasDerivAt
      (fun s => f p.1 * g (Real.cos s • p.1 + Real.sin s • p.2)) (F' t p) t := by
    intro t p
    have hz : HasDerivAt (fun s : ℝ => Real.cos s • p.1 + Real.sin s • p.2)
        (-Real.sin t • p.1 + Real.cos t • p.2) t :=
      ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)
    exact ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hz).const_mul (f p.1)
  obtain ⟨hI2, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun t p => f p.1 * g (Real.cos t • p.1 + Real.sin t • p.2)) (F' := F') (x₀ := θ)
    (bound := fun p => C * C * (‖p.1‖ + ‖p.2‖)) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hI1 t).aestronglyMeasurable) (hI1 θ)
    (hF'c θ).aestronglyMeasurable (ae_of_all _ fun p t _ => hF'b t p) (hnP.const_mul _)
    (ae_of_all _ fun p t _ => hderiv t p)
  -- integrability of the gradient term
  have hΨc : Continuous fun p : E × E =>
      ⟪gradient f (Real.cos θ • p.1 - Real.sin θ • p.2), gradient g p.1⟫_ℝ :=
    (hgfc.comp ((continuous_const.smul continuous_fst).sub
      (continuous_const.smul continuous_snd))).inner (hggc.comp continuous_fst)
  have hΨb : ∀ x y : E, ‖⟪gradient f x, gradient g y⟫_ℝ‖ ≤ C * C := by
    intro x y
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hngrad, hngrad]
    exact mul_le_mul (hC _).2.2.1 (hC _).2.2.2 (norm_nonneg _) hC0
  have hI3 : Integrable (fun p : E × E => ⟪gradient f p.1,
      gradient g (Real.cos θ • p.1 + Real.sin θ • p.2)⟫_ℝ) P :=
    (integrable_const (C * C)).mono'
      ((hgfc.comp continuous_fst).inner (hggc.comp (hZc θ))).aestronglyMeasurable
      (ae_of_all _ fun p => hΨb _ _)
  refine ⟨hI1, hI2, hI3, ?_⟩
  convert hD using 1
  -- the identity, by rotation invariance and integration by parts in the second variable
  let Φ : E × E → ℝ := fun p => f (Real.cos θ • p.1 - Real.sin θ • p.2) * fderiv ℝ g p.1 p.2
  let Ψ : E × E → ℝ := fun p =>
    ⟪gradient f (Real.cos θ • p.1 - Real.sin θ • p.2), gradient g p.1⟫_ℝ
  have hΦc : Continuous Φ :=
    (hfc.comp ((continuous_const.smul continuous_fst).sub
      (continuous_const.smul continuous_snd))).mul ((hdg.comp continuous_fst).clm_apply
        continuous_snd)
  have hΦint : Integrable Φ P := by
    refine (hnP.const_mul (C * C)).mono' hΦc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hd : ‖fderiv ℝ g p.1 p.2‖ ≤ C * (‖p.1‖ + ‖p.2‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC _).2.2.2
        (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) hC0)
    have hf1 : ‖f (Real.cos θ • p.1 - Real.sin θ • p.2)‖ ≤ C := by
      rw [Real.norm_eq_abs]; exact (hC _).1
    calc ‖Φ p‖ ≤ C * (C * (‖p.1‖ + ‖p.2‖)) := by
          simp only [Φ, norm_mul]
          exact mul_le_mul hf1 hd (norm_nonneg _) hC0
      _ = C * C * (‖p.1‖ + ‖p.2‖) := by ring
  have hΨint : Integrable Ψ P :=
    (integrable_const (C * C)).mono' hΨc.aestronglyMeasurable (ae_of_all _ fun p => hΨb _ _)
  have hslice : ∀ z : E, (∫ v, Φ (z, v) ∂stdGaussian E) =
      -Real.sin θ * ∫ v, Ψ (z, v) ∂stdGaussian E := by
    intro z
    let q : E → ℝ := fun v => f (Real.cos θ • z - Real.sin θ • v)
    have hlin : ∀ v : E, HasFDerivAt (fun v : E => Real.cos θ • z - Real.sin θ • v)
        (-(Real.sin θ • ContinuousLinearMap.id ℝ E)) v := fun v =>
      ((hasFDerivAt_id v).const_smul (Real.sin θ)).const_sub (Real.cos θ • z)
    have hqd : ∀ v : E, fderiv ℝ q v = (fderiv ℝ f (Real.cos θ • z - Real.sin θ • v)).comp
        (-(Real.sin θ • ContinuousLinearMap.id ℝ E)) := fun v =>
      ((hf.differentiable one_ne_zero _).hasFDerivAt.comp v (hlin v)).fderiv
    have hq : ContDiff ℝ 1 q :=
      hf.comp (contDiff_const.sub (contDiff_id.const_smul (Real.sin θ)))
    have hqb : ∃ C' : ℝ, ∀ v, |q v| ≤ C' ∧ ‖fderiv ℝ q v‖ ≤ C' := by
      refine ⟨C, fun v => ⟨(hC _).1, ?_⟩⟩
      rw [hqd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hs : ‖-(Real.sin θ • ContinuousLinearMap.id ℝ E)‖ ≤ 1 := by
        rw [norm_neg]
        refine (norm_smul_le (Real.sin θ) (ContinuousLinearMap.id ℝ E)).trans ?_
        rw [Real.norm_eq_abs]
        exact (mul_le_mul (Real.abs_sin_le_one θ) ContinuousLinearMap.norm_id_le
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      calc ‖fderiv ℝ f (Real.cos θ • z - Real.sin θ • v)‖ *
            ‖-(Real.sin θ • ContinuousLinearMap.id ℝ E)‖ ≤ C * 1 :=
            mul_le_mul (hC _).2.2.1 hs (norm_nonneg _) hC0
        _ = C := mul_one C
    obtain ⟨-, -, hibp⟩ := stdGaussian_integral_fderiv q hq hqb (gradient g z)
    calc (∫ v, Φ (z, v) ∂stdGaussian E) = ∫ v, ⟪v, gradient g z⟫_ℝ * q v ∂stdGaussian E := by
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          simp only [Φ, q]
          rw [← inner_gradient_left, real_inner_comm, mul_comm]
      _ = ∫ v, fderiv ℝ q v (gradient g z) ∂stdGaussian E := hibp.symm
      _ = ∫ v, -Real.sin θ * Ψ (z, v) ∂stdGaussian E := by
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          simp only [Ψ, hqd, ContinuousLinearMap.comp_apply, neg_apply,
            smul_apply, ContinuousLinearMap.id_apply, map_neg, map_smul,
            smul_eq_mul, inner_gradient_left]
          ring
      _ = -Real.sin θ * ∫ v, Ψ (z, v) ∂stdGaussian E := integral_const_mul _ _
  calc (-Real.sin θ * ∫ p : E × E, ⟪gradient f p.1,
        gradient g (Real.cos θ • p.1 + Real.sin θ • p.2)⟫_ℝ ∂P)
      = -Real.sin θ * ∫ p, Ψ p ∂P := by
        rw [← hrotint Ψ hΨc]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [Ψ, hinv]
    _ = -Real.sin θ * ∫ z, ∫ v, Ψ (z, v) ∂stdGaussian E ∂stdGaussian E := by
        rw [integral_prod _ hΨint]
    _ = ∫ z, ∫ v, Φ (z, v) ∂stdGaussian E ∂stdGaussian E := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun z => (hslice z).symm)
    _ = ∫ p, Φ p ∂P := (integral_prod _ hΦint).symm
    _ = ∫ p, F' θ p ∂P := by
        rw [← hrotint Φ hΦc]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [Φ, F', hinv]

end GaussianAnalysis
end
