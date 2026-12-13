module

public import HermiteSobolev.Space.ProbabilitySpaceModel
public import HermiteSobolev.Symmetry.ShiftGroupLaws
public import GreensCDRP.CanonicalNoise.Covariances
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import KPZErgodicity.CanonicalNoise.SHEModel
public import KPZErgodicity.CanonicalNoise.WhiteNoiseBase
public import KPZErgodicity.AppendixE.NoiseMixingAux
public import Mathlib.Dynamics.Ergodic.Ergodic

/-! # Canonical completed ergodicity models

Assemble the Appendix C and E bases on the canonical completion
(sec:prob-space, S7, S9, app:RDS). Noise generation identifies the ambient field.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory HermiteSobolev Filter
open scoped Topology NNReal ENNReal

namespace KPZErgodicity

/-- The canonical completed space carries the actual Appendix C and E bases;
the full noise field generates its ambient sigma algebra, and positive time
shifts are ergodic (sec:prob-space, S7, S9, app:RDS). -/
theorem exists_canonical_ergodicity_models_aux
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (hrecall : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    let P := completedMeasure μ.val
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
    ∃ (M : AppendixCExtension.SHEModel HDual) (B : AppendixE.WhiteNoiseBase P),
      M.topology = (inferInstance : TopologicalSpace HDual) ∧
      M.probability = P ∧ M.noise = W ∧
      (∀ (u : ℝ) (ω : HDual), M.noiseShift u ω = G (.shift u 0) ω) ∧
      (∀ (u : ℝ) (ω : HDual), B.theta u ω = G (.shift u 0) ω) ∧
      (∀ (a b : EReal) (hab : a < b),
        B.slab a b = GreensCDRP.noiseSigma P W a b hab) ∧
      (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
      B.noiseField = HermiteSobolev.noiseSigma P W ∧
      B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ ∧
      B.noiseField = completedSigma μ.val ∧
      (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P) := by
  -- Complete the unchanged noise and symmetry laws.
  have hc := GreensCDRP.canonical_cdrp_covariances_aux ι U R μ W G hW hrecall hG
  have hinv := generated_dual_group_measurePreserving_completion ι U R μ G hG
  have hS9 := white_noise_symmetry_completion ι U R μ W hW hrecall G hG
  have hmix := canonical_generator_mixing ι U R μ G hG
  have hn := noiseSigma_eq_completion ι μ W hW hrecall
  have hlaw := dual_shift_zero_add ι U R G hG
  let : MeasurableSpace HDual := completedSigma μ.val
  let P := completedMeasure μ.val
  obtain ⟨hP, hcomplete, hwhite, hpres, hcov, _⟩ := hc
  let := hP
  let : PolishSpace HDual := polishSpace_HDual
  have hborel : borel HDual ≤ completedSigma μ.val :=
    fun _ hs => (show @MeasurableSet HDual instMeasurableSpaceHDual _ from hs).nullMeasurableSet
  -- Preservation of inverse group elements supplies completed measurability.
  let θ : ℝ → HDual ≃ᵐ HDual := fun u =>
    { toEquiv := (G (.shift u 0)).toEquiv
      measurable_toFun := (hpres (.shift u 0)).measurable
      measurable_invFun := (hinv _ (Subgroup.inv_mem _
        (Subgroup.subset_closure ⟨.shift u 0, rfl⟩))).measurable }
  have hzero : ∀ ω, θ 0 ω = ω := hlaw.1
  have hadd : ∀ u v ω, θ (u + v) ω = θ u (θ v ω) := by
    intro u v ω
    change G (.shift (u + v) 0) ω = G (.shift u 0) (G (.shift v 0) ω)
    simpa only [add_zero] using hlaw.2 u 0 v 0 ω
  have hθpres : ∀ u, MeasurePreserving (θ u) P P := fun u => hpres (.shift u 0)
  have hθcov : ∀ (u : ℝ) (f g : L2),
      (g : Plane → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-u) 0 f →
      (fun ω => W f (θ u ω)) =ᵐ[P] W g := by
    intro u f g hg
    change (fun ω => W f (G (.shift u 0) ω)) =ᵐ[P] W g
    simpa only [neg_neg, neg_zero] using hcov (-u) 0 f g hg
  -- Apply the Green-field existence theorem and the two factories.
  obtain ⟨Z, hZ, _⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField HDual P W hwhite
  obtain ⟨M, hMt, hMP, hMW, _, hMθ⟩ := exists_sheModel_with_green P hcomplete
    hborel W hwhite Z hZ θ hzero hadd (fun u => (G (.shift u 0)).continuous) hθpres hθcov
  obtain ⟨B, hBθ, hproper, hother⟩ := exists_whiteNoiseBase_of_timeShifts P W hwhite
    θ hzero hadd hθpres hθcov
  have hfield : B.noiseField = HermiteSobolev.noiseSigma P W :=
    (hproper ⊥ ⊤ bot_lt_top).trans (GreensCDRP.hermiteSobolev_noiseSigma_eq_aux P W).symm
  -- Noise generation makes trimming the identity.
  have htrim : ∃ hFW : HermiteSobolev.noiseSigma P W ≤ completedSigma μ.val,
      (∀ g ∈ symmetryGroup (fun q => (G q).toHomeomorph),
        @MeasurePreserving HDual HDual (HermiteSobolev.noiseSigma P W)
          (HermiteSobolev.noiseSigma P W) g (P.trim hFW) (P.trim hFW)) ∧
      (∀ s y : ℝ, (s, y) ≠ (0, 0) →
        @IsStronglyMixing HDual (HermiteSobolev.noiseSigma P W) (P.trim hFW) (G (.shift s y))) ∧
      (∀ s a : ℝ, a ≠ 0 →
        @IsStronglyMixing HDual (HermiteSobolev.noiseSigma P W) (P.trim hFW) (G (.shear s a))) := by
    rw [hn]
    refine ⟨le_rfl, ?_⟩
    rw [trim_eq_self]
    exact ⟨hinv, hmix⟩
  have hhyp : SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) :=
    ⟨inferInstance, hborel, hcomplete, hP, hwhite, hinv, hS9, htrim⟩
  refine ⟨hP, hcomplete, hhyp, M, B, hMt, hMP, hMW, hMθ, hBθ,
    hproper, hother, hfield, B.noiseField_is_mixing_on, hfield.trans hn, ?_⟩
  -- A positive temporal translation is a nonzero mixing generator.
  intro t ht
  have ht0 : ((t : ℝ), (0 : ℝ)) ≠ (0, 0) := by
    intro he
    exact (ne_of_gt ht) (NNReal.coe_eq_zero.mp (congrArg Prod.fst he))
  have hm := hmix.1 (t : ℝ) 0 ht0
  have he : Ergodic (G (.shift (t : ℝ) 0)) P := by
    refine ⟨hm.2.1, ⟨?_⟩⟩
    intro A hA hAinv
    have hi (n : ℕ) : (G (.shift (t : ℝ) 0))^[n] ⁻¹' A = A :=
      Function.IsFixedPt.preimage_iterate hAinv n
    have hcst : Tendsto (fun n : ℕ => P (A ∩ (G (.shift (t : ℝ) 0))^[n] ⁻¹' A))
        atTop (𝓝 (P A)) := by
      simpa only [hi, Set.inter_self] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => P A) atTop (𝓝 (P A)))
    have heq := tendsto_nhds_unique hcst (hm.2.2 A A hA hA)
    have hr := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_mul] at hr
    have hh : (P A).toReal * ((P A).toReal - 1) = 0 := by nlinarith only [hr]
    have hz : P A = 0 ∨ P A = 1 := by
      rcases mul_eq_zero.mp hh with h | h
      · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top P A))
      · exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp h))
    rcases hz with hz | hz
    · exact Filter.eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr hz))
    · exact Filter.eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr (by
        rw [measure_compl hA (measure_ne_top P A), measure_univ, hz, tsub_self])))
  have hfun : B.theta (t : ℝ) = G (.shift (t : ℝ) 0) := funext (hBθ _)
  rw [hfun]
  exact he

/-- The standing noise bundles of Appendix C and E are inhabited without
assumptions, on the same canonical completion (sec:prob-space, app:RDS). -/
theorem exists_completed_ergodicity_model_aux :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual),
      HermiteSobolev.IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       IsProbabilityMeasure P ∧ P.IsComplete ∧
       SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
       ∃ (M : AppendixCExtension.SHEModel HDual) (B : AppendixE.WhiteNoiseBase P),
         M.topology = (inferInstance : TopologicalSpace HDual) ∧
         M.probability = P ∧ M.noise = W ∧
         (∀ (u : ℝ) (ω : HDual), M.noiseShift u ω = G (.shift u 0) ω) ∧
         (∀ (u : ℝ) (ω : HDual), B.theta u ω = G (.shift u 0) ω) ∧
         (∀ (a b : EReal) (hab : a < b),
           B.slab a b = GreensCDRP.noiseSigma P W a b hab) ∧
         (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
         B.noiseField = HermiteSobolev.noiseSigma P W ∧
         B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ ∧
         B.noiseField = completedSigma μ.val ∧
         (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P)) := by
  -- Choose all canonical witnesses once.
  obtain ⟨ι, U, R, μ, W, G, hW, hrecall, hG, _⟩ := exists_probability_space_model_provider
  exact ⟨ι, U, R, μ, W, G, hW, hrecall, hG,
    exists_canonical_ergodicity_models_aux ι U R μ W G hW hrecall hG⟩

end KPZErgodicity
