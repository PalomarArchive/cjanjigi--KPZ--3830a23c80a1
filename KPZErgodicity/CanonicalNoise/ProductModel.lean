module

public import KPZErgodicity.CanonicalNoise.ProductHypotheses
public import KPZErgodicity.CanonicalNoise.SHEModel
public import KPZErgodicity.CanonicalNoise.WhiteNoiseBase
public import HermiteSobolev.Symmetry.ShiftGroupLaws
public import KPZErgodicity.AppendixE.NoiseMixingAux
public import GreensCDRP.Frozen.Setting.ExistsRegularNormalizedGreenField

/-! # Ergodicity models on the completed canonical product

The bases of sec:prob-space, S7, S9 and app:RDS share a completed product.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory HermiteSobolev Filter
open scoped Topology NNReal ENNReal
attribute [local instance_reducible] NullMeasurableSpace

namespace KPZErgodicity

/-- The Appendix C and E bases share the completed product, with noise-field
mixing (sec:prob-space, S7, S9, app:RDS). -/
theorem exists_canonical_product_ergodicity_models_aux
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
    let Wp : GreensCDRP.SpaceTimeNoise (HDual × Ξ) := fun f ω => W f ω.1
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    SatisfiesProbabilitySpaceHypotheses (Ω := HDual × Ξ) P Wp U
      (fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl Ξ)) ∧
    ∃ (M : AppendixCExtension.SHEModel (HDual × Ξ)) (B : AppendixE.WhiteNoiseBase P),
      M.topology = (inferInstance : TopologicalSpace (HDual × Ξ)) ∧
      M.probability = P ∧ M.noise = Wp ∧
      (∀ (u : ℝ) (ω : HDual × Ξ), M.noiseShift u ω = (G (.shift u 0) ω.1, ω.2)) ∧
      (∀ (u : ℝ) (ω : HDual × Ξ), B.theta u ω = (G (.shift u 0) ω.1, ω.2)) ∧
      (∀ (a b : EReal) (hab : a < b),
        B.slab a b = GreensCDRP.noiseSigma P Wp a b hab) ∧
      (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
      B.noiseField = HermiteSobolev.noiseSigma P Wp ∧
      B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ := by
  let : IsProbabilityMeasure μ.val := μ.property.1
  let : PolishSpace HDual := polishSpace_HDual
  let P₀ := μ.val.prod Q
  have hle : (inferInstance : MeasurableSpace (HDual × Ξ)) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀)) :=
    fun _ hs => hs.nullMeasurableSet
  have hborel := (OpensMeasurableSpace.borel_le (α := HDual × Ξ)).trans hle
  have hinv (u : ℝ) := HermiteSobolev.MeasurePreserving.completion'
    ((generated_dual_group_measurePreserving ι U R μ G hG
      ((G (.shift u 0)).toHomeomorph⁻¹)
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨.shift u 0, rfl⟩))).prod
      (MeasurePreserving.id Q))
  have hcovs := GreensCDRP.canonical_product_cdrp_covariances_aux
    ι U R μ W G hW hrecall hG Q
  have hprobability := canonical_product_probability_hypotheses
    ι U R μ W G hW hrecall hG Q
  let : MeasurableSpace (HDual × Ξ) :=
    inferInstanceAs (MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀))
  let P : Measure (HDual × Ξ) := P₀.completion
  let Wp : GreensCDRP.SpaceTimeNoise (HDual × Ξ) := fun f ω => W f ω.1
  obtain ⟨hP, hc, hw, hp, hs, _⟩ := hcovs
  let : IsProbabilityMeasure P := hP
  -- The temporal maps and their inverses preserve the completed law.
  let e (u : ℝ) := (G (.shift u 0)).toHomeomorph.prodCongr (Homeomorph.refl Ξ)
  have he (u : ℝ) : MeasurePreserving (e u) P P := hp (.shift u 0)
  have hei (u : ℝ) : MeasurePreserving (e u).symm P P :=
    hinv u
  let θ (u : ℝ) : (HDual × Ξ) ≃ᵐ (HDual × Ξ) :=
    { (e u).toEquiv with
      measurable_toFun := (he u).measurable
      measurable_invFun := (hei u).measurable }
  -- H2 gives pointwise action laws on both coordinates.
  have hlaws := dual_shift_zero_add ι U R G hG
  have hz (ω : HDual × Ξ) : θ 0 ω = ω := Prod.ext (hlaws.1 ω.1) rfl
  have ha (u v : ℝ) (ω : HDual × Ξ) : θ (u + v) ω = θ u (θ v ω) := by
    change (G (.shift (u + v) 0) ω.1, ω.2) =
      (G (.shift u 0) (G (.shift v 0) ω.1), ω.2)
    exact Prod.ext (by simpa only [zero_add] using hlaws.2 u 0 v 0 ω.1) rfl
  have hcov (u : ℝ) (f g : L2)
      (hg : (g : Plane → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-u) 0 f) :
      (fun ω => Wp f (θ u ω)) =ᵐ[P] Wp g := by
    change (fun ω : HDual × Ξ => W f (G (.shift u 0) ω.1)) =ᵐ[P] (fun ω => W g ω.1)
    simpa only [neg_neg, neg_zero] using hs (-u) 0 f g hg
  -- Choose the accepted Green field and assemble H11 and H10 with one action.
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.exists_regular_normalizedGreenField
    (HDual × Ξ) P Wp hw
  obtain ⟨M, htop, hMP, hMW, _, hMθ⟩ := exists_sheModel_with_green
    P hc hborel Wp hw Z hZ θ hz ha (fun u => (e u).continuous) he hcov
  obtain ⟨B, hBθ, hproper, hother⟩ := exists_whiteNoiseBase_of_timeShifts
    P Wp hw θ hz ha he hcov
  -- H1 identifies the full slab; Appendix E supplies real-time mixing there.
  have hfield : B.noiseField = HermiteSobolev.noiseSigma P Wp :=
    (hproper ⊥ ⊤ bot_lt_top).trans
      (GreensCDRP.hermiteSobolev_noiseSigma_eq_aux P Wp).symm
  exact ⟨hP, hc, hprobability, M, B, htop, hMP, hMW, hMθ, hBθ,
    hproper, hother, hfield, B.noiseField_is_mixing_on⟩

end KPZErgodicity
