module

public import GreensCDRP.CanonicalNoise.Identification
public import GaussianAnalysis.Isonormal.Completion
public import HermiteSobolev.Symmetry.NoiseCovariance
public import HermiteSobolev.Symmetry.PlaneActions
public import GreensCDRP.Frozen.Assumptions.S7Shift
public import GreensCDRP.Frozen.Assumptions.S7TimeReflection
public import GreensCDRP.Frozen.Assumptions.S7SpaceReflection
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.S7Dilation
public import GreensCDRP.Frozen.Assumptions.S7Negation

/-!
# CDRP covariance on the canonical completion

The fixed-test covariance identity identifies each prescribed L² representative.
Inverse parameters give the signs in CDRP S7, lem:cov and prop:cov; each event
retains the per-test and per-parameter scope of D11/D12.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

/-- All six CDRP covariance inputs hold on the canonical completion
(CDRP S7, lem:cov, prop:cov; D11/D12). -/
theorem canonical_cdrp_covariances_aux
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (hrecall : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    let P := completedMeasure μ.val
    IsProbabilityMeasure P ∧ P.IsComplete ∧ IsWhiteNoise P W ∧
    (∀ q : Symmetry, MeasurePreserving (G q) P P) ∧
    (∀ (u z : ℝ) (f g : L2),
      (g : Plane → ℝ) =ᵐ[volume] shiftFun u z f →
      (fun ω => W f (G (.shift (-u) (-z)) ω)) =ᵐ[P] W g) ∧
    (∀ f g : L2,
      (g : Plane → ℝ) =ᵐ[volume] timeReflectionFun f →
      (fun ω => W f (G .timeReflection ω)) =ᵐ[P] W g) ∧
    (∀ f g : L2,
      (g : Plane → ℝ) =ᵐ[volume] spaceReflectionFun f →
      (fun ω => W f (G .spaceReflection ω)) =ᵐ[P] W g) ∧
    (∀ (r ν : ℝ) (f g : L2),
      (g : Plane → ℝ) =ᵐ[volume] shearFun r ν f →
      (fun ω => W f (G (.shear r (-ν)) ω)) =ᵐ[P] W g) ∧
    (∀ (l : ℝ) (hl : 0 < l) (f g : L2),
      (g : Plane → ℝ) =ᵐ[volume] dilationFun (l ^ 2) l f →
      (fun ω => W f (G (inverseSymmetry (.dilation (l ^ 2) l (pow_pos hl 2) hl)) ω)) =ᵐ[P] W g) ∧
    (∀ f g : L2,
      (g : Plane → ℝ) =ᵐ[volume] negationFun f →
      (fun ω => W f (G .negation ω)) =ᵐ[P] W g) := by
  -- Complete the unchanged white-noise process and its probability law.
  have hWc := GaussianAnalysis.isIsonormalProcess_completion μ.val W
    ((hermiteSobolev_isIsonormalProcess_iff μ.val W).mp hW)
  have hcov := white_noise_symmetry_completion ι U R μ W hW hrecall G hG
  have hpres := generated_dual_group_measurePreserving_completion ι U R μ G hG
  let : MeasurableSpace HDual := completedSigma μ.val
  let P := completedMeasure μ.val
  have hprob : IsProbabilityMeasure P := ⟨μ.property.1.measure_univ⟩
  have hcomplete : P.IsComplete := by
    change μ.val.completion.IsComplete
    infer_instance
  have hwhite : IsWhiteNoise P W :=
    (hermiteSobolev_isWhiteNoise_iff_aux P W).mp
      ((hermiteSobolev_isIsonormalProcess_iff P W).mpr hWc)
  -- A prescribed representative determines exactly the transformed L² class.
  have hadapt (q : Symmetry) (f g : L2)
      (hg : (g : Plane → ℝ) =ᵐ[volume] planeAction (inverseSymmetry q) f) :
      (fun ω => W f (G q ω)) =ᵐ[P] W g := by
    have heq : U.val (inverseSymmetry q) f = g :=
      Lp.ext ((U.property (inverseSymmetry q) f).trans hg.symm)
    have hc := hcov q f
    rw [heq] at hc
    exact hc
  refine ⟨hprob, hcomplete, hwhite, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Every generator belongs to the preserved symmetry group.
    intro q
    exact hpres _ (Subgroup.subset_closure ⟨q, rfl⟩)
  · -- The negative shift on samples gives the positive shift on tests.
    intro u z f g hg
    apply hadapt (.shift (-u) (-z)) f g
    have hformula : planeAction (inverseSymmetry (.shift (-u) (-z))) f = shiftFun u z f := by
      funext ⟨t, x⟩
      simp only [inverseSymmetry, neg_neg, planeAction, shiftFun]
    rw [hformula]
    exact hg
  · -- Time reflection is its own inverse.
    intro f g hg
    apply hadapt .timeReflection f g
    have hformula : planeAction (inverseSymmetry .timeReflection) f = timeReflectionFun f := by
      funext ⟨t, x⟩
      simp only [inverseSymmetry, planeAction, timeReflectionFun]
    rw [hformula]
    exact hg
  · -- Space reflection is its own inverse.
    intro f g hg
    apply hadapt .spaceReflection f g
    have hformula : planeAction (inverseSymmetry .spaceReflection) f = spaceReflectionFun f := by
      funext ⟨t, x⟩
      simp only [inverseSymmetry, planeAction, spaceReflectionFun]
    rw [hformula]
    exact hg
  · -- The negative shear on samples gives the positive shear on tests.
    intro r ν f g hg
    apply hadapt (.shear r (-ν)) f g
    have hformula : planeAction (inverseSymmetry (.shear r (-ν))) f = shearFun r ν f := by
      funext ⟨t, x⟩
      simp only [inverseSymmetry, neg_neg, planeAction, shearFun]
    rw [hformula]
    exact hg
  · -- Inverting the sample dilation twice restores the prescribed test dilation.
    intro l hl f g hg
    apply hadapt (inverseSymmetry (.dilation (l ^ 2) l (pow_pos hl 2) hl)) f g
    have hformula : planeAction (inverseSymmetry (inverseSymmetry (.dilation (l ^ 2) l (pow_pos hl 2) hl))) f = dilationFun (l ^ 2) l f := by
      funext ⟨t, x⟩
      rw [inverseSymmetry_involutive (.dilation (l ^ 2) l (pow_pos hl 2) hl)]
      rfl
    rw [hformula]
    exact hg
  · -- Negation is its own inverse.
    intro f g hg
    apply hadapt .negation f g
    have hformula : planeAction (inverseSymmetry .negation) f = negationFun f := by
      funext ⟨t, x⟩
      simp only [inverseSymmetry, planeAction, negationFun]
    rw [hformula]
    exact hg

end GreensCDRP
