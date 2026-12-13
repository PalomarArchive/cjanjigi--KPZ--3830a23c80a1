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
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.CanonicalNoise.ProductCovariances

/-!
Reserved provider for `GreensCDRP.canonical_product_cdrp_covariances` in
`GreensCDRP/Frozen/CanonicalNoise/CanonicalProductCdrpCovariances.lean` (sec:setting, S7, lem:cov, prop:cov, D11/D12).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

/-- All six CDRP symmetry inputs hold after completing the whole Borel product
with any Polish probability factor (CDRP S7, lem:cov, prop:cov; D11/D12). -/
theorem canonical_product_cdrp_covariances_provider
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (hrecall : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [PolishSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    let P₀ := μ.val.prod Q
    letI : MeasurableSpace (HDual × Ξ) :=
      inferInstanceAs (MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀))
    let P : Measure (HDual × Ξ) := P₀.completion
    let Wp : SpaceTimeNoise (HDual × Ξ) := fun f ω => W f ω.1
    IsProbabilityMeasure P ∧ P.IsComplete ∧ IsWhiteNoise P Wp ∧
    (∀ q : Symmetry, MeasurePreserving (fun ω : HDual × Ξ => (G q ω.1, ω.2)) P P) ∧
    (∀ (u z : ℝ) (f g : L2),
      (g : Plane → ℝ) =ᵐ[volume] shiftFun u z f →
      (fun ω => Wp f (G (.shift (-u) (-z)) ω.1, ω.2)) =ᵐ[P] Wp g) ∧
    (∀ f g : L2,
      (g : Plane → ℝ) =ᵐ[volume] timeReflectionFun f →
      (fun ω => Wp f (G .timeReflection ω.1, ω.2)) =ᵐ[P] Wp g) ∧
    (∀ f g : L2,
      (g : Plane → ℝ) =ᵐ[volume] spaceReflectionFun f →
      (fun ω => Wp f (G .spaceReflection ω.1, ω.2)) =ᵐ[P] Wp g) ∧
    (∀ (r ν : ℝ) (f g : L2),
      (g : Plane → ℝ) =ᵐ[volume] shearFun r ν f →
      (fun ω => Wp f (G (.shear r (-ν)) ω.1, ω.2)) =ᵐ[P] Wp g) ∧
    (∀ (l : ℝ) (hl : 0 < l) (f g : L2),
      (g : Plane → ℝ) =ᵐ[volume] dilationFun (l ^ 2) l f →
      (fun ω => Wp f (G (inverseSymmetry (.dilation (l ^ 2) l (pow_pos hl 2) hl)) ω.1, ω.2)) =ᵐ[P] Wp g) ∧
    (∀ f g : L2,
      (g : Plane → ℝ) =ᵐ[volume] negationFun f →
      (fun ω => Wp f (G .negation ω.1, ω.2)) =ᵐ[P] Wp g) :=
  canonical_product_cdrp_covariances_aux ι U R μ W G hW hrecall hG Q

end GreensCDRP

end
