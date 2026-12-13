module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import GreensCDRP.Frozen.Assumptions.S7Shift
public import GreensCDRP.Frozen.Assumptions.S7TimeReflection
public import GreensCDRP.Frozen.Assumptions.S7SpaceReflection
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.S7Dilation
public import GreensCDRP.Frozen.Assumptions.S7Negation
public import GreensCDRP.CanonicalNoise.Covariances

/-!
Reserved provider for `GreensCDRP.canonical_cdrp_covariances` in
`GreensCDRP/Frozen/CanonicalNoise/CanonicalCdrpCovariances.lean` (sec:setting, S7, lem:cov, prop:cov, D11/D12).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

/-- The six CDRP symmetry inputs hold on the canonical completion (`sec:setting`, S7, `lem:cov`, `prop:cov`, D11/D12). -/
theorem canonical_cdrp_covariances_provider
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
      (fun ω => W f (G .negation ω)) =ᵐ[P] W g) :=
  canonical_cdrp_covariances_aux ι U R μ W G hW hrecall hG

end GreensCDRP

end
