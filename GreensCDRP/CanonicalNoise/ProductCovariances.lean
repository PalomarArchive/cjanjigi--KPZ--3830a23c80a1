module

public import GreensCDRP.CanonicalNoise.Covariances
public import GaussianAnalysis.Isonormal.MeasurePreserving
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.MeasureTheory.Measure.Prod

/-! # CDRP covariance on the completed product

Pullback and whole-product completion preserve the CDRP S7 covariance events.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory HermiteSobolev
attribute [local instance_reducible] NullMeasurableSpace

namespace GreensCDRP

/-- All six CDRP symmetry inputs hold after completing the whole Borel product
with any Polish probability factor (CDRP S7, lem:cov, prop:cov; D11/D12). -/
theorem canonical_product_cdrp_covariances_aux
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
      (fun ω => Wp f (G .negation ω.1, ω.2)) =ᵐ[P] Wp g) := by
  -- Pull back the Borel process and complete the whole product.
  let : IsProbabilityMeasure μ.val := μ.property.1
  have hfst : MeasurePreserving Prod.fst (μ.val.prod Q) μ.val :=
    measurePreserving_fst
  have hWp := GaussianAnalysis.isIsonormalProcess_comp_measurePreserving hfst
    ((hermiteSobolev_isIsonormalProcess_iff μ.val W).mp hW)
  have hWpc := GaussianAnalysis.isIsonormalProcess_completion (μ.val.prod Q)
    (fun f ω => W f ω.1) hWp
  -- Product preservation lifts each fixed symmetry to the completion.
  have hpres (q : Symmetry) : MeasurePreserving
      (fun ω : HDual × Ξ => (G q ω.1, ω.2)) (μ.val.prod Q) (μ.val.prod Q) := by
    have hq := generated_dual_group_measurePreserving ι U R μ G hG _
      (Subgroup.subset_closure ⟨q, rfl⟩)
    exact hq.prod (MeasurePreserving.id Q)
  have hpresc (q : Symmetry) := HermiteSobolev.MeasurePreserving.completion' (hpres q)
  -- Pull back the per-test events; completion leaves the a.e. filter unchanged.
  obtain ⟨_, _, _, _, hshift, htime, hspace, hshear, hscale, hneg⟩ :=
    canonical_cdrp_covariances_aux ι U R μ W G hW hrecall hG
  have hlift {F K : HDual → ℝ} (h : F =ᵐ[completedMeasure μ.val] K) :
      (fun ω : HDual × Ξ => F ω.1) =ᵐ[(μ.val.prod Q).completion]
        (fun ω => K ω.1) := by
    have hb : F =ᵐ[μ.val] K := h
    exact hfst.quasiMeasurePreserving.ae hb
  let P₀ := μ.val.prod Q
  let : MeasurableSpace (HDual × Ξ) :=
    inferInstanceAs (MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀))
  let P : Measure (HDual × Ξ) := P₀.completion
  have hwhite : IsWhiteNoise P (fun f ω => W f ω.1) :=
    (hermiteSobolev_isWhiteNoise_iff_aux P _).mp
      ((hermiteSobolev_isIsonormalProcess_iff P _).mpr hWpc)
  have hprob : IsProbabilityMeasure P := ⟨(inferInstance : IsProbabilityMeasure P₀).measure_univ⟩
  have hcomplete : P.IsComplete := Measure.completion.isComplete P₀
  refine ⟨hprob, hcomplete, hwhite, hpresc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u z f g hg => hlift (hshift u z f g hg)
  · exact fun f g hg => hlift (htime f g hg)
  · exact fun f g hg => hlift (hspace f g hg)
  · exact fun r ν f g hg => hlift (hshear r ν f g hg)
  · exact fun l hl f g hg => hlift (hscale l hl f g hg)
  · exact fun f g hg => hlift (hneg f g hg)

end GreensCDRP
