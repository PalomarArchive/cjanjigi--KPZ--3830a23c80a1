module

public import HermiteSobolev.Gaussian.FiniteDensity
public import HermiteSobolev.Measure.ScheffeVariation
public import Mathlib.Topology.Instances.Matrix

/-!
# Gaussian covariance limits in total variation

Entrywise convergence of finite covariance matrices to the identity gives
determinant convergence and eventual positive definiteness. Continuity of the
inverse then gives convergence of Gaussian densities;
Scheffé's theorem gives full signed variation convergence. This is the finite
dimensional limit step in `prop:mixing` of `sec:WNsetting`.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- Covariance convergence to the identity gives eventual positive definiteness
and full signed variation convergence of the centered Gaussian laws
(`prop:mixing`, `sec:WNsetting`). -/
theorem _root_.ProbabilityTheory.tendsto_totalVariation_multivariateGaussian_of_tendsto_covariance
    {I : Type*} [Fintype I] [DecidableEq I]
    (S : ℕ → Matrix I I ℝ)
    (hS : ∀ n, (S n).PosSemidef)
    (hlim : ∀ i j, Tendsto (fun n => S n i j)
      atTop (𝓝 ((1 : Matrix I I ℝ) i j))) :
    (∀ᶠ n in atTop, (S n).PosDef) ∧
    Tendsto (fun n =>
      (((multivariateGaussian (0 : EuclideanSpace ℝ I) (S n)).toSignedMeasure -
        (stdGaussian (EuclideanSpace ℝ I)).toSignedMeasure).totalVariation Set.univ))
      atTop (𝓝 0) := by
  classical
  -- Matrix convergence gives determinant convergence and eventual nondegeneracy.
  have hmatrix : Tendsto S atTop (𝓝 (1 : Matrix I I ℝ)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hlim i)
  have hdet : Tendsto (fun n => (S n).det) atTop (𝓝 (1 : ℝ)) := by
    simpa only [id_eq, Matrix.det_one, Function.comp_def] using
      (continuous_id.matrix_det.tendsto (1 : Matrix I I ℝ)).comp hmatrix
  have hpd : ∀ᶠ n in atTop, (S n).PosDef := by
    filter_upwards [hdet.eventually_ne one_ne_zero] with n hn
    exact (hS n).posDef_iff_det_ne_zero.mpr hn
  refine ⟨hpd, ?_⟩
  -- Work on a tail where every covariance has its nondegenerate density.
  obtain ⟨N, hN⟩ := eventually_atTop.mp hpd
  have htail (n : ℕ) : (S (n + N)).PosDef := hN (n + N) (Nat.le_add_left N n)
  let f : ℕ → EuclideanSpace ℝ I → ℝ := fun n z =>
    Real.rpow (2 * Real.pi) (-(Fintype.card I : ℝ) / 2) *
      (Real.sqrt (S (n + N)).det)⁻¹ *
      Real.exp (-(∑ i, ∑ j, z i * (S (n + N))⁻¹ i j * z j) / 2)
  let g : EuclideanSpace ℝ I → ℝ := fun z =>
    Real.rpow (2 * Real.pi) (-(Fintype.card I : ℝ) / 2) *
      (Real.sqrt (1 : Matrix I I ℝ).det)⁻¹ *
      Real.exp (-(∑ i, ∑ j, z i * (1 : Matrix I I ℝ)⁻¹ i j * z j) / 2)
  have hf (n) := multivariateGaussian_density (S (n + N)) (htail n)
  have hg := multivariateGaussian_density (1 : Matrix I I ℝ) Matrix.PosDef.one
  -- Reuse the determinant limit on this tail; inverse continuity controls the exponent.
  have hdet_tail : Tendsto (fun n => (S (n + N)).det) atTop (𝓝 (1 : ℝ)) :=
    hdet.comp (tendsto_add_atTop_nat N)
  have hcont : ContinuousAt (fun A : Matrix I I ℝ => A⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv', Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero
  have hinv : Tendsto (fun n => (S (n + N))⁻¹)
      atTop (𝓝 (1 : Matrix I I ℝ)⁻¹) :=
    hcont.tendsto.comp (hmatrix.comp (tendsto_add_atTop_nat N))
  have hdensity (z : EuclideanSpace ℝ I) :
      Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    have hquad : Tendsto
        (fun n => ∑ i, ∑ j, z i * (S (n + N))⁻¹ i j * z j) atTop
        (𝓝 (∑ i, ∑ j, z i * (1 : Matrix I I ℝ)⁻¹ i j * z j)) := by
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro j _
      exact (tendsto_const_nhds.mul
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinv i) j)).mul tendsto_const_nhds
    have hnorm := hdet_tail.sqrt.inv₀ (by norm_num : Real.sqrt (1 : ℝ) ≠ 0)
    simpa only [f, g, Matrix.det_one, Function.comp_def] using
      ((tendsto_const_nhds (x :=
        Real.rpow (2 * Real.pi) (-(Fintype.card I : ℝ) / 2))).mul hnorm).mul
        (Real.continuous_exp.tendsto _ |>.comp (hquad.neg.div_const 2))
  -- Apply the accepted Scheffé variation theorem to these probability densities.
  have hvariation := MeasureTheory.tendsto_totalVariation_of_density volume
    (fun n => ⟨multivariateGaussian (0 : EuclideanSpace ℝ I) (S (n + N)), inferInstance⟩)
    ⟨stdGaussian (EuclideanSpace ℝ I), inferInstance⟩ f g
    (fun n => (hf n).1) hg.1
    (fun n => ae_of_all _ (hf n).2.1) (ae_of_all _ hg.2.1)
    (fun n => (hf n).2.2.2)
    (by change stdGaussian (EuclideanSpace ℝ I) = _
        simpa only [multivariateGaussian_zero_one] using hg.2.2.2)
    (ae_of_all _ hdensity)
  exact (tendsto_add_atTop_iff_nat N).mp hvariation

end HermiteSobolev
