module

public import KPZErgodicity.Main.GreenReconstruction.SlopeLawsDistinct
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShift

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The event of equality of the full minus cocycles, for the zero-one application in
run `KM-PROVE-SLOPE-EQUALITY-EVENT`. -/
def slopeEqualityEvent (a b : ℝ) : Set SignedCocycle :=
  {v | v a .minus = v b .minus}

/-- Fixed-slope equality is measurable in `signedCocycleSigma`, as required by run
`KM-PROVE-SLOPE-EQUALITY-EVENT`. -/
theorem measurableSet_slopeEqualityEvent (a b : ℝ) :
    MeasurableSet[signedCocycleSigma] (slopeEqualityEvent a b) := by
  -- Both fixed-slope projections are measurable.
  have hm (c : ℝ) : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun v : SignedCocycle => v c .minus) :=
    Measurable.of_comap_le (le_iSup_of_le c (le_iSup_of_le .minus le_rfl))
  exact measurableSet_eq_fun (hm a) (hm b)

/-- Equality of full cocycles is invariant under `signedCocycleShift`; see run
`KM-PROVE-SLOPE-EQUALITY-EVENT`. -/
theorem signedCocycleShift_preimage_slopeEqualityEvent (a b r z : ℝ) :
    signedCocycleShift r z ⁻¹' slopeEqualityEvent a b = slopeEqualityEvent a b := by
  -- Translate endpoints and translate them back.
  ext v
  constructor
  · intro h
    change signedCocycleShift r z v a .minus = signedCocycleShift r z v b .minus at h
    change v a .minus = v b .minus
    ext ⟨⟨s, x⟩, ⟨t, y⟩⟩
    have he := congrArg (fun f : ContinuousCocycle => f (((s-r,x-z),(t-r,y-z)))) h
    simpa [signedCocycleShift] using he
  · intro h
    change v a .minus = v b .minus at h
    change signedCocycleShift r z v a .minus = signedCocycleShift r z v b .minus
    ext q
    exact congrArg (fun f : ContinuousCocycle => f
      ((q.1.1+r,q.1.2+z),(q.2.1+r,q.2.2+z))) h

/-- Under the stated invariant-event zero-one premise, `busemann_slopes_not_ae_equal`
forces equality at distinct slopes to have probability zero; see
`signedCocycleShift` and run `KM-PROVE-SLOPE-EQUALITY-EVENT`. -/
theorem busemann_slopes_ae_ne_of_zero_one
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (hzero : ∀ A : Set SignedCocycle, MeasurableSet[signedCocycleSigma] A →
      (∀ r z : ℝ, signedCocycleShift r z ⁻¹' A = A) →
      @Measure.map _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma B (HermiteSobolev.completedMeasure P.1) A = 0 ∨
      @Measure.map _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma B (HermiteSobolev.completedMeasure P.1) A = 1)
    (a b : ℝ) (hab : a ≠ b) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω a .minus ≠ B ω b .minus := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : MeasurableSpace SignedCocycle := signedCocycleSigma
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure P.1 := P.property.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  -- Apply zero-one to the measurable invariant equality event.
  have hm := measurableSet_slopeEqualityEvent a b
  have hmap : μ.map B (slopeEqualityEvent a b) = μ (B ⁻¹' slopeEqualityEvent a b) :=
    Measure.map_apply hB.1 hm
  have hzero' := hzero (slopeEqualityEvent a b) hm
    (fun r z => signedCocycleShift_preimage_slopeEqualityEvent a b r z)
  rcases hzero' with hnull | hone
  · rw [hmap] at hnull
    apply ae_iff.mpr
    simpa only [not_ne_iff, Set.preimage, slopeEqualityEvent, Set.mem_ofPred_eq] using hnull
  · have hall : ∀ᵐ ω ∂μ, B ω a .minus = B ω b .minus := by
      exact (mem_ae_iff_prob_eq_one (hB.1 hm)).2 (hmap.symm.trans hone)
    exact (busemann_slopes_not_ae_equal ι P W hW hrecall Z hZ B hB a b hab) hall |>.elim

/-- Under the invariant-event zero-one premise, `busemann_slopes_not_ae_equal`
gives simultaneous distinction at all rational slopes; see `signedCocycleShift` and
run `KM-PROVE-SLOPE-EQUALITY-EVENT`. -/
theorem busemann_rational_slopes_ae_ne_of_zero_one
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (hzero : ∀ A : Set SignedCocycle, MeasurableSet[signedCocycleSigma] A →
      (∀ r z : ℝ, signedCocycleShift r z ⁻¹' A = A) →
      @Measure.map _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma B (HermiteSobolev.completedMeasure P.1) A = 0 ∨
      @Measure.map _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma B (HermiteSobolev.completedMeasure P.1) A = 1) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ∀ a b : ℚ, a ≠ b →
      B ω (a : ℝ) .minus ≠ B ω (b : ℝ) .minus := by
  -- Intersect the countably many rational-pair events.
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  by_cases hab : a = b
  · exact Eventually.of_forall (fun _ h => (h hab).elim)
  · have hab' : (a : ℝ) ≠ (b : ℝ) := by exact_mod_cast hab
    filter_upwards [busemann_slopes_ae_ne_of_zero_one ι P W hW hrecall Z hZ B hB hzero
      (a : ℝ) (b : ℝ) hab'] with ω hω
    exact fun _ => hω

end KPZErgodicity
end
