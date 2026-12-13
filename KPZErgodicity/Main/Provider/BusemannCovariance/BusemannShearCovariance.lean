module

public import KPZErgodicity.Main.Busemann.ShearAssembly

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- CDRP Busemann shear covariance, from `busemann_shear_covariance_assembly` (`thm:bcov`, `bus-shear`). -/
theorem busemann_shear_covariance_provider
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r c : ℝ) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ (s x t y lam : ℝ) (sig : BusemannSign) (ω : HermiteSobolev.HDual), ω ∈ E →
        signedCocycleShear r c (B (HermiteSobolev.dualSymmetry R (.shear r c) ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) :=
  busemann_shear_covariance_assembly ι U R P W hW hrecall Z hZ B hB r c

end KPZErgodicity

end
