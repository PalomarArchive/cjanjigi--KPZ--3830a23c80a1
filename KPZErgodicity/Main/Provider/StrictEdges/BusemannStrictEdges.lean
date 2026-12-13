module

public import KPZErgodicity.Main.GreenReconstruction.BusemannPathEvent
public import KPZErgodicity.Main.GreenReconstruction.SlopeEqualityEvent
public import KPZErgodicity.Main.StrictEdges.StrictCocycles
public import KPZErgodicity.Main.Provider.BusemannErgodicity.BusemannTotallyErgodic
public import GreensCDRP.KMG.Provider.StrictTotalPositivity
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The strict edges in `L-char` follow from `original_busemann_path_event`,
`busemann_rational_slopes_ae_ne_of_zero_one`, `busemann_totally_ergodic_provider`,
`GreensCDRP.Provider.greenFunction_strict_total_positivity_ae`, and
`strict_ordered_cocycles`. -/
theorem busemann_strict_edges_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      (∀ lam ∈ exceptionalSlopes (B ω), ∀ t x y : ℝ, x ≠ y →
        B ω lam .minus ((t,x),(t,y)) ≠ B ω lam .plus ((t,x),(t,y))) ∧
      ∀ t x y kappa mu : ℝ, x < y → kappa < mu →
        B ω kappa .plus ((t,x),(t,y)) < B ω mu .minus ((t,x),(t,y)) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Total ergodicity at the nonzero spatial shift supplies the general zero-one premise.
  have hzero (A : Set SignedCocycle) (hA : MeasurableSet[signedCocycleSigma] A)
      (hi : ∀ r z : ℝ, signedCocycleShift r z ⁻¹' A = A) :
      @Measure.map _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma B
        (HermiteSobolev.completedMeasure P.1) A = 0 ∨
      @Measure.map _ _ (HermiteSobolev.completedSigma P.1) signedCocycleSigma B
        (HermiteSobolev.completedMeasure P.1) A = 1 := by
    simpa only [busemannLaw, signed_shift_invariant] using
      (busemann_totally_ergodic_provider ι P W hW hrecall Z hZ B hB 0 1
        (by simp) A hA (hi 0 1))
  obtain ⟨S, hSm, hS, hpath⟩ := original_busemann_path_event P.1 W hW Z hZ B hB
  have hp : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) :=
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _ P.1 W hW Z hZ
  have hr := busemann_rational_slopes_ae_ne_of_zero_one ι P W hW hrecall Z hZ B hB hzero
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hs : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ S :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hSm).mpr hS)
  -- Strict positivity transfers to the completion; intersect all three full events.
  have hall := hs.and (hp.and hr)
  obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
  intro ω hω
  have hw := not_not.mp (fun hn => hω (hN hn))
  obtain ⟨_, hmono, hadd, _, hrec⟩ := hpath ω hw.1
  have hz := hw.2.1
  have hrat := hw.2.2
  have ha (lam : ℝ) (sig : BusemannSign) : ∀ p q v,
      B ω lam sig (p,q) + B ω lam sig (q,v) = B ω lam sig (p,v) := by
    rintro ⟨r,x⟩ ⟨s,y⟩ ⟨t,z⟩
    exact hadd lam sig r x s y t z
  have hr' (lam : ℝ) (sig : BusemannSign) : ∀ s x r t y (hrt : r < t),
      Integrable (signedRecoveryIntegrand (Z ω) (B ω lam sig) s x r t y hrt) ∧
      Real.exp (B ω lam sig ((s,x),(t,y))) =
        ∫ w, signedRecoveryIntegrand (Z ω) (B ω lam sig) s x r t y hrt w := by
    intro s x r t y hrt
    exact ⟨(hrec r t s x y lam sig hrt).1, (hrec r t s x y lam sig hrt).2.2⟩
  constructor
  · -- Exceptionality gives unequal whole cocycles; reverse orientation reverses the order.
    intro lam hlam t x y hxy
    have hne : B ω lam .minus ≠ B ω lam .plus := by
      obtain ⟨s, a, u, b, h⟩ := hlam
      intro he
      exact h (congrArg (fun f : ContinuousCocycle => f ((s,a),(u,b))) he)
    have ho : ∀ t x y : ℝ, x < y →
        B ω lam .minus ((t,x),(t,y)) ≤ B ω lam .plus ((t,x),(t,y)) := by
      intro t x y hxy
      exact (hmono t x y lam (lam + 1) hxy (by linarith)).1
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ne_of_lt (strict_ordered_cocycles (Z ω) hz _ _ (ha lam .minus) (ha lam .plus)
        (hr' lam .minus) (hr' lam .plus) ho hne t x y h)
    · exact ne_of_gt (strict_ordered_cocycles_reverse (Z ω) hz _ _ (ha lam .minus)
        (ha lam .plus) (hr' lam .minus) (hr' lam .plus) ho hne t x y h)
  · -- Two distinct rational slopes give a strict middle edge in the sandwich.
    intro t x y kappa mu hxy hkm
    obtain ⟨q, hkq, hqm⟩ := exists_rat_btwn hkm
    obtain ⟨p, hkp, hpq⟩ := exists_rat_btwn hkq
    have hpq' : p ≠ q := by
      intro he
      subst q
      exact (lt_irrefl (p : ℝ)) hpq
    have ho : ∀ t x y : ℝ, x < y →
        B ω (p : ℝ) .minus ((t,x),(t,y)) ≤ B ω (q : ℝ) .minus ((t,x),(t,y)) := by
      intro t x y hxy
      exact le_trans (hmono t x y p q hxy hpq).1 (hmono t x y p q hxy hpq).2.1
    have hstrict := strict_ordered_cocycles (Z ω) hz _ _ (ha p .minus) (ha q .minus)
      (hr' p .minus) (hr' q .minus) ho (hrat p q hpq') t x y hxy
    have hleft := (hmono t x y kappa p hxy hkp).2.1
    have hright := le_trans (hmono t x y q mu hxy hqm).1
      (hmono t x y q mu hxy hqm).2.1
    exact lt_of_le_of_lt hleft (lt_of_lt_of_le hstrict hright)

end KPZErgodicity
end
