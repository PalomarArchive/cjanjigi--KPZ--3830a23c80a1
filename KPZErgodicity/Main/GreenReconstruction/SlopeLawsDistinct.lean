module

public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShearJointLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace KPZErgodicity
open MeasureTheory ProbabilityTheory Filter

private theorem measurable_unit_eval (a : ℝ) :
    @Measurable _ _ signedCocycleSigma _
      (fun B : SignedCocycle => B a .minus ((0, 0), (0, 1))) := by
  have h : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun B : SignedCocycle => B a .minus) :=
    Measurable.of_comap_le (le_iSup_of_le a (le_iSup_of_le .minus le_rfl))
  exact (ContinuousMap.measurable_eval _).comp h

/-- The unit-edge laws at distinct slopes differ: `busemann_shear_joint_law_provider`
shifts slope `a` to `b` and subtracts `b - a` on this edge. -/
theorem busemann_unit_edge_laws_distinct
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (a b : ℝ) (hab : a ≠ b) :
    @Measure.map _ ℝ (HermiteSobolev.completedSigma P.1) _
      (fun ω => B ω a .minus ((0,0),(0,1))) (HermiteSobolev.completedMeasure P.1) ≠
    @Measure.map _ ℝ (HermiteSobolev.completedSigma P.1) _
      (fun ω => B ω b .minus ((0,0),(0,1))) (HermiteSobolev.completedMeasure P.1) := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  let X : HermiteSobolev.HDual → ℝ := fun ω => B ω b .minus ((0,0),(0,1))
  have hX : Measurable X := (measurable_unit_eval b).comp hB.1
  -- The shear law gives the law of the corrected unit-edge evaluation.
  have hs := (busemann_shear_joint_law_provider ι P W hW hrecall Z hZ B hB 0 (b-a)).comp
    (measurable_unit_eval a)
  have hs' : IdentDistrib (fun ω => X ω - (b-a))
      (fun ω => B ω a .minus ((0,0),(0,1))) μ μ := by
    convert hs using 1 <;> funext ω <;> simp [signedCocycleShear, X]
  intro hlaw
  have hid : IdentDistrib (fun ω => X ω - (b-a)) X μ μ :=
    hs'.trans ⟨((measurable_unit_eval a).comp hB.1).aemeasurable, hX.aemeasurable, hlaw⟩
  have hint (c : ℝ) : Integrable (fun ω => Real.arctan (X ω - c)) μ := by
    apply (integrable_const (Real.pi / 2)).mono'
      ((Real.continuous_arctan.measurable.comp (hX.sub_const c)).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  -- Bounded strictly increasing arctangent detects either sign of the correction.
  have heq : (∫ ω, Real.arctan (X ω - (b-a)) ∂μ) =
      ∫ ω, Real.arctan (X ω - 0) ∂μ := by
    simpa [Function.comp_def] using (hid.comp Real.continuous_arctan.measurable).integral_eq
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hab)) with hc | hc
  · have hle : (fun ω => Real.arctan (X ω - 0)) ≤ᵐ[μ]
        (fun ω => Real.arctan (X ω - (b-a))) :=
      Eventually.of_forall fun ω => (Real.arctan_strictMono (by linarith : X ω - 0 < X ω - (b-a))).le
    have hae := (integral_eq_iff_of_ae_le (hint 0) (hint (b-a)) hle).mp heq.symm
    obtain ⟨ω, hω⟩ := hae.exists
    exact (ne_of_lt (Real.arctan_strictMono (by linarith : X ω - 0 < X ω - (b-a)))) hω
  · have hle : (fun ω => Real.arctan (X ω - (b-a))) ≤ᵐ[μ]
        (fun ω => Real.arctan (X ω - 0)) :=
      Eventually.of_forall fun ω => (Real.arctan_strictMono (by linarith : X ω - (b-a) < X ω - 0)).le
    have hae := (integral_eq_iff_of_ae_le (hint (b-a)) (hint 0) hle).mp heq
    obtain ⟨ω, hω⟩ := hae.exists
    exact (ne_of_lt (Real.arctan_strictMono (by linarith : X ω - (b-a) < X ω - 0))) hω

/-- Distinct slopes cannot have almost surely equal cocycles: by
`busemann_shear_joint_law_provider` the unit-edge shear correction is `b - a`. -/
theorem busemann_slopes_not_ae_equal
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (a b : ℝ) (hab : a ≠ b) :
    ¬ (∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω a .minus = B ω b .minus) := by
  intro h
  apply busemann_unit_edge_laws_distinct ι P W hW hrecall Z hZ B hB a b hab
  apply Measure.map_congr
  filter_upwards [h] with ω hω
  exact congrArg (fun f : ContinuousCocycle => f ((0,0),(0,1))) hω

end KPZErgodicity
end
