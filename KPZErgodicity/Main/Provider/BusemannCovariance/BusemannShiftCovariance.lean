module

public import KPZErgodicity.Main.Busemann.ShiftAssembly

@[expose] public section

namespace KPZErgodicity

/-- CDRP Busemann shift covariance, supplied by `busemann_shift_covariance_assembly`. -/
theorem busemann_shift_covariance_provider
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r z : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ (s x t y lam : ℝ) (sig : BusemannSign) (ω : HermiteSobolev.HDual), ω ∈ E →
        signedCocycleShift r z (B (HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
  -- Apply the accepted assembly on its shared full event.
  exact busemann_shift_covariance_assembly ι U R P W hW hrecall Z hZ B hB r z

end KPZErgodicity

end
