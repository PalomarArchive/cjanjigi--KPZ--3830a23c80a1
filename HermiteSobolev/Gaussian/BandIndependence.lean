module

public import HermiteSobolev.Frozen.Space.Plane
public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.ProbabilitySpace.NullSigma
public import HermiteSobolev.Measure.CompletedEvents
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Independence of noise fields on disjoint supports

For `sec:WNsetting`, orthogonality of supported tests makes the jointly Gaussian
fields independent. Adjoining ambient null events preserves independence.
-/

@[expose] public section

noncomputable section

namespace HermiteSobolev

open MeasureTheory ProbabilityTheory

/-- White-noise fields supported on sets with null overlaps are independent,
including their ambient null augmentation (`sec:WNsetting`). -/
theorem independent_noise_fields
    {K Ω : Type*} [Finite K] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : L2 → Ω → ℝ) (hW : IsWhiteNoise P W)
    (S : K → Set Plane)
    (hS : ∀ k, MeasurableSet (S k))
    (hdisj : Pairwise (fun i j => (volume : Measure Plane) (S i ∩ S j) = 0)) :
    iIndep (fun k =>
      (⨆ f : {f : L2 // ∀ᵐ z ∂(volume : Measure Plane), z ∉ S k → f z = 0},
        MeasurableSpace.comap (W f.val) (borel ℝ)) ⊔ nullSigma P) P := by
  classical
  let T (k : K) := {f : L2 // ∀ᵐ z ∂(volume : Measure Plane), z ∉ S k → f z = 0}
  let m (k : K) := ⨆ f : T k, MeasurableSpace.comap (W f.val) (borel ℝ)
  -- Tests belonging to different support subspaces are orthogonal.
  have horth (i j : K) (hij : i ≠ j) (f : T i) (g : T j) :
      inner ℝ f.val g.val = 0 := by
    have havoid : ∀ᵐ z ∂(volume : Measure Plane), z ∉ S i ∩ S j := by
      apply (ae_restrict_iff' ((hS i).inter (hS j))).mp
      rw [Measure.restrict_eq_zero.mpr (hdisj hij)]
      simp only [ae_zero, Filter.eventually_bot]
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [f.property, g.property, havoid] with z hf hg hz
    by_cases hi : z ∈ S i
    · have hj : z ∉ S j := fun hj => hz ⟨hi, hj⟩
      simp only [hg hj, inner_zero_right, Pi.zero_apply]
    · simp only [hf hi, inner_zero_left, Pi.zero_apply]
  -- Reindex the single Gaussian process by all tests in all support subspaces.
  have hgauss : IsGaussianProcess
      (fun (p : (k : K) × T k) ω => W p.2.val ω) P :=
    hW.2.1.comp_right (fun p : (k : K) × T k => p.2.val)
  -- Centering turns the covariance identity into orthogonality.
  have hcov (i j : K) (hij : i ≠ j) (f : T i) (g : T j) :
      covariance (W f.val) (W g.val) P = 0 := by
    rw [covariance_eq_sub (hW.2.1.hasGaussianLaw_eval f.val).memLp_two
      (hW.2.1.hasGaussianLaw_eval g.val).memLp_two]
    change (∫ ω, W f.val ω * W g.val ω ∂P) -
      (∫ ω, W f.val ω ∂P) * (∫ ω, W g.val ω ∂P) = 0
    rw [(hW.2.2.2.2 f.val g.val).2, (hW.2.2.1 f.val).2,
      (hW.2.2.1 g.val).2, horth i j hij f g, mul_zero, sub_zero]
  -- Gaussian block independence includes the passage from cylinders to fields.
  have hindFun : iIndepFun (fun k ω (f : T k) => W f.val ω) P :=
    hgauss.iIndepFun_of_covariance_eq_zero
      (fun _ f => (hW.1 f.val).aemeasurable) hcov
  have hind : iIndep m P := by
    simpa only [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def, m, BorelSpace.measurable_eq] using hindFun.iIndep
  -- Finally adjoin the ambient measurable null events.
  exact iIndep_sup_null P m
    (fun k => iSup_le fun f => (hW.1 f.val).comap_le) hind

end HermiteSobolev
