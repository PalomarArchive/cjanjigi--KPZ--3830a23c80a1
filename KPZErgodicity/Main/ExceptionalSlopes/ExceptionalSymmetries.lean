module

public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShift
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleShear
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleReflection
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShiftCovariance
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShearCovariance
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannReflectionCovariance
public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalSlopeEvent

@[expose] public section

namespace KPZErgodicity

/-- The definition `extendedExceptionalSlopes` is invariant under `signedCocycleShift`. -/
theorem exceptionalSlopes_signedCocycleShift (b : SignedCocycle) (r z : ℝ) :
    exceptionalSlopes (signedCocycleShift r z b) = exceptionalSlopes b := by
  ext lam
  change (∃ s x t y : ℝ, signedCocycleShift r z b lam .minus ((s,x),(t,y)) ≠
    signedCocycleShift r z b lam .plus ((s,x),(t,y))) ↔
    ∃ s x t y : ℝ, b lam .minus ((s,x),(t,y)) ≠ b lam .plus ((s,x),(t,y))
  -- Transport witnesses by the coordinate map and its inverse.
  constructor
  · rintro ⟨s,x,t,y,h⟩
    exact ⟨s+r,x+z,t+r,y+z,h⟩
  · rintro ⟨s,x,t,y,h⟩
    refine ⟨s-r,x-z,t-r,y-z,?_⟩
    simpa only [signedCocycleShift, ContinuousMap.coe_mk, sub_add_cancel] using h

/-- The shear in `signedCocycleShear` translates the exceptional slopes. -/
theorem exceptionalSlopes_signedCocycleShear (b : SignedCocycle) (r c : ℝ) :
    exceptionalSlopes (signedCocycleShear r c b) = (fun lam : ℝ => lam - c) '' exceptionalSlopes b := by
  ext lam
  change (∃ s x t y : ℝ, signedCocycleShear r c b lam .minus ((s,x),(t,y)) ≠
    signedCocycleShear r c b lam .plus ((s,x),(t,y))) ↔ _
  -- Transport witnesses by the coordinate map and its inverse.
  constructor
  · rintro ⟨s,x,t,y,h⟩
    refine ⟨lam+c, ⟨s,x-c*(s-r),t,y-c*(t-r),?_⟩, by ring⟩
    -- The additive shear correction is independent of the sign.
    exact fun he => h (by simp only [signedCocycleShear, ContinuousMap.coe_mk, he])
  · rintro ⟨a, ⟨s,x,t,y,h⟩, ha⟩
    have ha' : lam+c = a := by linarith
    refine ⟨s,x+c*(s-r),t,y+c*(t-r),?_⟩
    simp only [signedCocycleShear, ContinuousMap.coe_mk, ha', add_sub_cancel_right]
    exact fun he => h (sub_left_injective he)

/-- The sign swap in `signedCocycleReflection` negates the exceptional slopes. -/
theorem exceptionalSlopes_signedCocycleReflection (b : SignedCocycle) :
    exceptionalSlopes (signedCocycleReflection b) = (fun lam : ℝ => -lam) '' exceptionalSlopes b := by
  ext lam
  change (∃ s x t y : ℝ, signedCocycleReflection b lam .minus ((s,x),(t,y)) ≠
    signedCocycleReflection b lam .plus ((s,x),(t,y))) ↔ _
  -- Transport witnesses by the coordinate map and its inverse.
  constructor
  · rintro ⟨s,x,t,y,h⟩
    refine ⟨-lam, ⟨s,-x,t,-y,?_⟩, neg_neg lam⟩
    -- Reflection swaps the two signs.
    exact Ne.symm h
  · rintro ⟨a, ⟨s,x,t,y,h⟩, ha⟩
    have ha' : -lam = a := by linarith
    refine ⟨s,-x,t,-y,?_⟩
    simpa only [signedCocycleReflection, busemannSignSwap, ContinuousMap.coe_mk, neg_neg, ha'] using h.symm


open MeasureTheory Filter

/-- Symmetries and fixed-slope nullity follow from `busemann_shift_covariance_provider`,
`busemann_shear_covariance_provider`, `busemann_reflection_covariance_provider`, and
`original_noise_busemann_fixed_slope_sign_eq_at_endpoints`. -/
theorem exceptional_slopes_symmetries_and_fixed_null
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    (∀ t x c : ℝ, ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        exceptionalSlopes (B ω) =
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R (.shift t x) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => lam - c) ''
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R (.shear t c) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => -lam) ''
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R .spaceReflection ω))) ∧
    (∀ lam : ℝ,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) (exceptionalSlopeEvent B lam) ∧
      HermiteSobolev.completedMeasure P.1 (exceptionalSlopeEvent B lam) = 0) := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  constructor
  · intro t x c
    -- Intersect the three covariance events for these fixed parameters.
    obtain ⟨E₁, hm₁, hp₁, h₁⟩ := busemann_shift_covariance_provider ι U R P W hW hrecall Z hZ B hB (-t) (-x)
    obtain ⟨E₂, hm₂, hp₂, h₂⟩ := busemann_shear_covariance_provider ι U R P W hW hrecall Z hZ B hB t c
    obtain ⟨E₃, hm₃, hp₃, h₃⟩ := busemann_reflection_covariance_provider ι U R P W hW hrecall Z hZ B hB
    have ha₁ : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E₁ :=
      (ae_mem_iff_measure_eq hm₁.nullMeasurableSet).2 (by simpa using hp₁)
    have ha₂ : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E₂ :=
      (ae_mem_iff_measure_eq hm₂.nullMeasurableSet).2 (by simpa using hp₂)
    have ha₃ : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E₃ :=
      (ae_mem_iff_measure_eq hm₃.nullMeasurableSet).2 (by simpa using hp₃)
    refine ⟨E₁ ∩ E₂ ∩ E₃, (hm₁.inter hm₂).inter hm₃, ?_, ?_⟩
    · have ha : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E₁ ∩ E₂ ∩ E₃ := by
        filter_upwards [ha₁, ha₂, ha₃] with ω h₁' h₂' h₃'
        exact ⟨⟨h₁', h₂'⟩, h₃'⟩
      simpa using (ae_mem_iff_measure_eq ((hm₁.inter hm₂).inter hm₃).nullMeasurableSet).1 ha
    · intro ω hω
      -- Pointwise covariance is equality of the full signed cocycles.
      have hs : signedCocycleShift (-t) (-x) (B (HermiteSobolev.dualSymmetry R (.shift t x) ω)) = B ω := by
        funext lam sig
        ext ⟨⟨s,a⟩,⟨u,b⟩⟩
        simpa only [neg_neg] using h₁ s a u b lam sig ω hω.1.1
      have hh : signedCocycleShear t c (B (HermiteSobolev.dualSymmetry R (.shear t c) ω)) = B ω := by
        funext lam sig
        ext ⟨⟨s,a⟩,⟨u,b⟩⟩
        exact h₂ s a u b lam sig ω hω.1.2
      have hr : signedCocycleReflection (B (HermiteSobolev.dualSymmetry R .spaceReflection ω)) = B ω := by
        funext lam sig
        ext ⟨⟨s,a⟩,⟨u,b⟩⟩
        exact h₃ s a u b lam sig ω hω.2
      exact ⟨by rw [← hs, exceptionalSlopes_signedCocycleShift],
        by rw [← hh, exceptionalSlopes_signedCocycleShear],
        by rw [← hr, exceptionalSlopes_signedCocycleReflection]⟩
  · intro lam
    -- The complement of endpoint equality is null for this fixed slope.
    have hae := original_noise_busemann_fixed_slope_sign_eq_at_endpoints ι P W hW hrecall Z hZ B hB lam
    have hn : HermiteSobolev.completedMeasure P.1 (exceptionalSlopeEvent B lam) = 0 := by
      apply measure_mono_null ?_ (ae_iff.mp hae)
      intro ω hω heq
      obtain ⟨s,x,t,y,hne⟩ := hω
      exact hne (heq s x t y)
    let : (HermiteSobolev.completedMeasure P.1).IsComplete := by
      change P.1.completion.IsComplete
      infer_instance
    exact ⟨measurableSet_of_null hn, hn⟩

end KPZErgodicity
end
