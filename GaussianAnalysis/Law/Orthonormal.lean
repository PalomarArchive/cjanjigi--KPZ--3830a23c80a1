module
public import GaussianAnalysis.Isonormal.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Standard Gaussian law on an orthonormal family
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- An isonormal process evaluated on an orthonormal family has the standard Gaussian
law (Nualart 2006, Definition 1.1.1). -/
theorem isIsonormalProcess_hasLaw_orthonormal {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (n : ℕ) (f : Fin n → H) (hf : Orthonormal ℝ f) :
    HasLaw (fun ω => WithLp.toLp 2 (fun j => W (f j) ω))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
  have := hW.2.1.isProbabilityMeasure
  have hY : Measurable (fun ω j => W (f j) ω) := measurable_pi_iff.2 fun j => hW.1 (f j)
  have hX : Measurable (fun ω => WithLp.toLp 2 (fun j => W (f j) ω)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp hY
  refine ⟨hX.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_eq_charFun_map_inner_one hX.aemeasurable t, charFun_stdGaussian]
  set h : H := ∑ j, t j • f j with h_def
  have e : (fun ω => inner ℝ (WithLp.toLp 2 (fun j => W (f j) ω)) t) =ᵐ[P] W h := by
    filter_upwards [hW.sum_ae Finset.univ (fun j => t j) f] with ω hω
    rw [hω]
    simp [PiLp.inner_apply, mul_comm]
  have hv : ∫ ω, W h ω ^ 2 ∂P = ‖t‖ ^ 2 := by
    simp only [sq]
    rw [(hW.2.2.2.2 h h).2, h_def, hf.inner_sum, ← sq, EuclideanSpace.real_norm_sq_eq]
    simp [sq]
  rw [Measure.map_congr e, (hW.2.1.hasGaussianLaw_eval h).map_eq_gaussianReal,
    variance_of_integral_eq_zero (hW.1 h).aemeasurable (hW.2.2.1 h).2, (hW.2.2.1 h).2, hv,
    charFun_gaussianReal]
  congr 1
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  push_cast
  ring

/-- The orthonormal coordinates of an isonormal process form a standard Gaussian
vector, as used in [BI-4.3]. -/
theorem finiteNoiseCoordinates_hasLaw {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : IsIsonormalProcess P W)
    (K : Submodule ℝ H) [FiniteDimensional ℝ K]
    (n : ℕ) (e : OrthonormalBasis (Fin n) ℝ K) :
    HasLaw (fun ω => ∑ i, W (e i) ω • e i) (stdGaussian K) P := by
  -- The ambient orthonormal family gives a standard coordinate vector.
  have hf : Orthonormal ℝ (fun i => (e i : H)) :=
    e.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hl := isIsonormalProcess_hasLaw_orthonormal P W hW n _ hf
  -- The inverse basis isometry carries that vector to the same subspace sum.
  have he : HasLaw e.repr.symm (stdGaussian K)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨e.repr.symm.continuous.measurable.aemeasurable, stdGaussian_map e.repr.symm⟩
  have hm := he.comp hl
  convert hm using 1
  funext ω
  simpa only [Function.comp_apply] using
    e.sum_repr_symm (WithLp.toLp 2 (fun i => W (e i) ω))

end GaussianAnalysis
end
