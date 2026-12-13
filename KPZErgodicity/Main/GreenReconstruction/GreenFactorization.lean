module

public import KPZErgodicity.Main.GreenReconstruction.GreenSignedFamily
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The total signed factor of `cor:what->w`, using the lift of `eq:buslimhat`. -/
noncomputable def greenFactor (a : CountableGreenReadout) : SignedCocycle :=
  fun lam sig => greenSignedFamily sig lam a

-- Factor measurability uses the coordinate-generated sigma algebra.
private theorem measurable_greenFactor_coordinate (lam : ℝ) (sig : BusemannSign) :
    Measurable (fun a => greenFactor a lam sig) := by
  exact measurable_greenSignedLift (fun n => greenSignedApprox sig n lam)

/-- The factor in `cor:what->w` is measurable for the signed cocycle sigma algebra. -/
theorem measurable_greenFactor :
    @Measurable _ _ inferInstance signedCocycleSigma greenFactor := by
  apply Measurable.of_comap_le
  simp only [signedCocycleSigma, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro lam
  apply iSup_le
  intro sig
  rw [MeasurableSpace.comap_comp]
  exact (measurable_greenFactor_coordinate lam sig).comap_le

-- Compose the factor with the countable noise readout.
/-- The concrete factor in `cor:what->w` is measurable for the original noise. -/
theorem measurable_originalNoise_greenFactor (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    @Measurable _ _ (originalNoiseSigma P W) signedCocycleSigma
      (fun ω => greenFactor (countableGreenReadout (Z ω))) :=
  measurable_greenFactor.comp (measurable_originalNoise_countableGreenReadout P W Z hZ)

/-- The concrete factor in `cor:what->w` is measurable for completed noise. -/
theorem measurable_completed_greenFactor (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma
      (fun ω => greenFactor (countableGreenReadout (Z ω))) :=
  measurable_greenFactor.comp (measurable_completed_countableGreenReadout P W Z hZ)

-- Identify rational lifts and then the signed family pathwise.
/-- The limits in `eq:buslimhat` identify the factor of `cor:what->w` pathwise. -/
theorem greenFactor_eq_of_limits (z : GreensCDRP.NormalizedGreenFunction) (b : SignedCocycle)
    (hr : ∀ lam : ℚ, is_dense_green_ratio_limit z lam (b (lam : ℝ) .minus))
    (hs : ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus)
        lam sig q (b lam sig q)) :
    greenFactor (countableGreenReadout z) = b := by
  funext lam sig
  apply greenSignedFamily_eq_of_dense_signed_limit lam sig (countableGreenReadout z)
    (b lam sig) (fun mu => b mu.1 .minus)
  · intro n
    exact (rationalCocycleLift_countableGreenReadout z _ _ (hr _)).symm
  · intro q
    exact hs lam sig (rationalCocycleEndpoint q)

/-- Two simultaneous witnesses for `eq:buslimhat` agree by the factor in `cor:what->w`. -/
theorem greenFactor_witness_unique (z : GreensCDRP.NormalizedGreenFunction)
    (b c : SignedCocycle)
    (hbr : ∀ lam : ℚ, is_dense_green_ratio_limit z lam (b (lam : ℝ) .minus))
    (hbs : ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus) lam sig q (b lam sig q))
    (hcr : ∀ lam : ℚ, is_dense_green_ratio_limit z lam (c (lam : ℝ) .minus))
    (hcs : ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit rationalBusemannSlopes (fun mu => c mu.1 .minus) lam sig q (c lam sig q)) :
    b = c :=
  (greenFactor_eq_of_limits z b hbr hbs).symm.trans (greenFactor_eq_of_limits z c hcr hcs)

-- Assemble the frozen predicate from simultaneous pointwise witnesses.
/-- Simultaneous limiting witnesses yield the concrete factor in `cor:what->w` and
`eq:buslimhat`, without a measurable choice of witness. -/
theorem greenFactor_is_original_noise_busemann (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (h : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ∃ b : SignedCocycle,
      (∀ lam : ℚ, is_dense_green_ratio_limit (Z ω) lam (b (lam : ℝ) .minus)) ∧
      ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
        dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus) lam sig q (b lam sig q)) :
    is_original_noise_busemann P W Z (fun ω => greenFactor (countableGreenReadout (Z ω))) := by
  refine ⟨measurable_completed_greenFactor P W Z hZ, measurable_originalNoise_greenFactor P W Z hZ,
    ⟨greenFactor, measurable_greenFactor, fun _ => rfl⟩, ?_⟩
  filter_upwards [h] with ω hω
  obtain ⟨b, hr, hs⟩ := hω
  rw [greenFactor_eq_of_limits (Z ω) b hr hs]
  exact ⟨hr, hs⟩

end KPZErgodicity
end
