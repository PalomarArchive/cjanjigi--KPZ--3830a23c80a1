module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import GaussianAnalysis.IntegrationByParts.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Run 080 intake: ga_C1b

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GaussianAnalysis.IntegrationByParts.FiniteDimensional`.

Origin: Run 079 (drafting), audited in Run 080 (group GA-C1); calibration written in the audit
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal InnerProductSpace

public section
namespace GaussianAnalysis

/-- The scalar Stein identity along the line through `x` in direction `v`, `‖v‖ ≤ 1`. -/
private theorem slice_integral_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E → ℝ) (hq : ContDiff ℝ 1 q) (C : ℝ) (hC : ∀ x, |q x| ≤ C ∧ ‖fderiv ℝ q x‖ ≤ C)
    (v : E) (hv : ‖v‖ ≤ 1) (x : E) :
    (∫ z, fderiv ℝ q (x + z • v) v ∂gaussianReal 0 1) =
      ∫ z, z * q (x + z • v) ∂gaussianReal 0 1 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x).1
  have hline : ContDiff ℝ 1 (fun z : ℝ => x + z • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hsd : deriv (fun z : ℝ => q (x + z • v)) = fun z => fderiv ℝ q (x + z • v) v := by
    funext z
    have h1 : HasDerivAt (fun z : ℝ => x + z • v) v z := by
      simpa using ((hasDerivAt_id z).smul_const v).const_add x
    exact ((hq.differentiable one_ne_zero (x + z • v)).hasFDerivAt.comp_hasDerivAt z h1).deriv
  have key := integral_deriv_gaussianReal_standard (fun z : ℝ => q (x + z • v))
    (hq.comp hline) ⟨C, fun z => ⟨by simpa [Real.norm_eq_abs] using (hC (x + z • v)).1, by
      rw [hsd]
      calc ‖fderiv ℝ q (x + z • v) v‖ ≤ ‖fderiv ℝ q (x + z • v)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * 1 := mul_le_mul (hC _).2 hv (norm_nonneg _) hC0
        _ = C := mul_one C⟩⟩
  rw [hsd] at key
  exact key.2.2

/-- The Stein identity in the direction of one vector of an orthonormal basis. -/
private theorem coord_integral_fderiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (q : E → ℝ) (hq : ContDiff ℝ 1 q) (C : ℝ) (hC : ∀ x, |q x| ≤ C ∧ ‖fderiv ℝ q x‖ ≤ C) :
    ∀ {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (i : Fin n),
      (∫ x, fderiv ℝ q x (b i) ∂stdGaussian E) = ∫ x, ⟪x, b i⟫_ℝ * q x ∂stdGaussian E
  | 0, _, i => i.elim0
  | m + 1, b, i => by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    let S : (Fin (m + 1) → ℝ) → E := fun y => ∑ k, y k • b k
    have hSc : Continuous S :=
      continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const
    have hfc : Continuous fun x => fderiv ℝ q x (b i) :=
      (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hgc : Continuous fun x => ⟪x, b i⟫_ℝ * q x :=
      (continuous_id.inner continuous_const).mul hq.continuous
    rw [stdGaussian_eq_map_pi_orthonormalBasis b,
      integral_map hSc.aemeasurable hfc.aestronglyMeasurable,
      integral_map hSc.aemeasurable hgc.aestronglyMeasurable]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) i
    let w : (Fin m → ℝ) → E := fun z => ∑ j, z j • b (i.succAbove j)
    have hwc : Continuous w :=
      continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
    have hSe : ∀ p : ℝ × (Fin m → ℝ), S (e.symm p) = w p.2 + p.1 • b i := by
      intro p
      simp only [S, e, w, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succAbove _ i,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      exact add_comm _ _
    have hinner : ∀ y, ⟪S y, b i⟫_ℝ = y i := by
      intro y
      simpa using b.orthonormal.inner_left_fintype y i
    have hL : (∫ y, fderiv ℝ q (S y) (b i) ∂Measure.pi fun _ => gaussianReal 0 1) =
        ∫ p, fderiv ℝ q (w p.2 + p.1 • b i) (b i)
          ∂(gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1) := by
      rw [← hmp.integral_comp' (fun p => fderiv ℝ q (w p.2 + p.1 • b i) (b i))]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [← hSe, e.symm_apply_apply]
    have hR : (∫ y, ⟪S y, b i⟫_ℝ * q (S y) ∂Measure.pi fun _ => gaussianReal 0 1) =
        ∫ p, p.1 * q (w p.2 + p.1 • b i)
          ∂(gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1) := by
      rw [← hmp.integral_comp' (fun p => p.1 * q (w p.2 + p.1 • b i))]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [← hSe, e.symm_apply_apply, hinner]
      congr 1
    have hlinec : Continuous fun p : ℝ × (Fin m → ℝ) => w p.2 + p.1 • b i :=
      (hwc.comp continuous_snd).add (continuous_fst.smul continuous_const)
    have hI1 : Integrable (fun p : ℝ × (Fin m → ℝ) => fderiv ℝ q (w p.2 + p.1 • b i) (b i))
        ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
      refine (integrable_const C).mono' ((hfc.comp hlinec).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      calc ‖fderiv ℝ q (w p.2 + p.1 • b i) (b i)‖
          ≤ ‖fderiv ℝ q (w p.2 + p.1 • b i)‖ * ‖b i‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C := by rw [hbi, mul_one]; exact (hC _).2
    have hid : Integrable (fun s : ℝ => |s| * C) (gaussianReal 0 1) :=
      (IsGaussian.integrable_id (μ := gaussianReal 0 1)).abs.mul_const C
    have hI2 : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 * q (w p.2 + p.1 • b i))
        ((gaussianReal 0 1).prod (Measure.pi fun _ => gaussianReal 0 1)) := by
      refine (hid.comp_fst _).mono'
        ((continuous_fst.mul (hq.continuous.comp hlinec)).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _).1 (abs_nonneg _)
    simp only [hinner] at hR ⊢
    rw [hL, hR, integral_prod_symm _ hI1, integral_prod_symm _ hI2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact slice_integral_fderiv q hq C hC (b i) hbi.le (w z)

theorem stdGaussian_integral_fderiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (q : E → ℝ) (hq : ContDiff ℝ 1 q)
    (hb : ∃ C : ℝ, ∀ x, |q x| ≤ C ∧ ‖fderiv ℝ q x‖ ≤ C) (v : E) :
    Integrable (fun x => fderiv ℝ q x v) (stdGaussian E) ∧
    Integrable (fun x => ⟪x, v⟫_ℝ * q x) (stdGaussian E) ∧
    (∫ x, fderiv ℝ q x v ∂stdGaussian E) =
      ∫ x, ⟪x, v⟫_ℝ * q x ∂stdGaussian E := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0).1
  have hint1 : ∀ u : E, Integrable (fun x => fderiv ℝ q x u) (stdGaussian E) := by
    intro u
    refine (integrable_const (C * ‖u‖)).mono'
      ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC x).2 (norm_nonneg _))
  have hnorm : Integrable (fun x : E => ‖x‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  have hint2 : ∀ u : E, Integrable (fun x => ⟪x, u⟫_ℝ * q x) (stdGaussian E) := by
    intro u
    refine (hnorm.mul_const (‖u‖ * C)).mono'
      ((continuous_id.inner continuous_const).mul hq.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (q x)]
    calc ‖⟪x, u⟫_ℝ‖ * |q x| ≤ (‖x‖ * ‖u‖) * C :=
          mul_le_mul (norm_inner_le_norm x u) (hC x).1 (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖x‖ * (‖u‖ * C) := by ring
  refine ⟨hint1 v, hint2 v, ?_⟩
  let b := stdOrthonormalBasis ℝ E
  have h1 : (fun x => fderiv ℝ q x v) = fun x => ∑ i, ⟪b i, v⟫_ℝ * fderiv ℝ q x (b i) := by
    funext x
    conv_lhs => rw [← b.sum_repr' v]
    simp [map_sum, map_smul]
  have h2 : (fun x => ⟪x, v⟫_ℝ * q x) =
      fun x => ∑ i, ⟪b i, v⟫_ℝ * (⟪x, b i⟫_ℝ * q x) := by
    funext x
    conv_lhs => rw [← b.sum_repr' v]
    simp [inner_sum, inner_smul_right, Finset.sum_mul, mul_assoc]
  rw [h1, h2, integral_finsetSum _ (fun i _ => (hint1 (b i)).const_mul _),
    integral_finsetSum _ (fun i _ => (hint2 (b i)).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, coord_integral_fderiv q hq C hC b i]

end GaussianAnalysis
end
