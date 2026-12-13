module
public import GaussianAnalysis.Isonormal.Basic
public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Finite-dimensional law of an isonormal process
-/

@[expose] public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- One coordinate of an isonormal process has a law that depends only on the index. -/
private theorem isIsonormalProcess_map_eq {H Ω Ω' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {W : H → Ω → ℝ} {W' : H → Ω' → ℝ}
    (hW : IsIsonormalProcess P W) (hW' : IsIsonormalProcess P' W') (h : H) :
    P.map (W h) = P'.map (W' h) := by
  rw [(hW.2.1.hasGaussianLaw_eval h).map_eq_gaussianReal,
    (hW'.2.1.hasGaussianLaw_eval h).map_eq_gaussianReal,
    variance_of_integral_eq_zero (hW.1 h).aemeasurable (hW.2.2.1 h).2,
    variance_of_integral_eq_zero (hW'.1 h).aemeasurable (hW'.2.2.1 h).2,
    (hW.2.2.1 h).2, (hW'.2.2.1 h).2]
  simp only [sq, (hW.2.2.2.2 h h).2, (hW'.2.2.2.2 h h).2]

/-- A continuous linear functional of a finite vector of an isonormal process is a.s. the
process at the corresponding linear combination. -/
private theorem isIsonormalProcess_dual_comp_ae {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] {P : Measure Ω} {W : H → Ω → ℝ}
    (hW : IsIsonormalProcess P W) {n : ℕ} (f : Fin n → H) (L : StrongDual ℝ (Fin n → ℝ)) :
    (L ∘ fun ω j => W (f j) ω) =ᵐ[P]
      W (∑ j, L (fun i => if j = i then 1 else 0) • f j) := by
  filter_upwards [hW.sum_ae Finset.univ
    (fun j => L (fun i => if j = i then 1 else 0)) f] with ω hω
  rw [hω, Function.comp_apply]
  have := (L : (Fin n → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ (fun j => W (f j) ω)
  simpa [mul_comm] using this

/-- Isonormal processes on the same inner product space have identical finite-dimensional
laws, as determined by their means and covariances (Nualart 2006, Definition 1.1.1). -/
theorem isIsonormalProcess_joint_identDistrib {H Ω Ω' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (W : H → Ω → ℝ) (W' : H → Ω' → ℝ)
    (hW : IsIsonormalProcess P W) (hW' : IsIsonormalProcess P' W')
    (n : ℕ) (f : Fin n → H) :
    IdentDistrib (fun ω j => W (f j) ω) (fun ω j => W' (f j) ω) P P' := by
  have := hW.2.1.isProbabilityMeasure
  have := hW'.2.1.isProbabilityMeasure
  have hX : Measurable (fun ω j => W (f j) ω) := measurable_pi_iff.2 fun j => hW.1 (f j)
  have hX' : Measurable (fun ω j => W' (f j) ω) := measurable_pi_iff.2 fun j => hW'.1 (f j)
  refine ⟨hX.aemeasurable, hX'.aemeasurable, ?_⟩
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hX, Measure.map_map L.continuous.measurable hX',
    Measure.map_congr (isIsonormalProcess_dual_comp_ae hW f L),
    Measure.map_congr (isIsonormalProcess_dual_comp_ae hW' f L), isIsonormalProcess_map_eq hW hW']

end GaussianAnalysis
end
