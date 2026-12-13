module

public import HermiteSobolev.Frozen.ProbabilitySpace.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.CanonicalNoise.Identification

/-!
Reserved provider for `GreensCDRP.hermiteSobolev_noiseSigma_eq` in
`GreensCDRP/Frozen/CanonicalNoise/HermiteSobolevNoiseSigmaEq.lean` (sec:setting, S7, sec:prob-space).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

/-- The unrestricted noise field is the full CDRP slab (`sec:setting`, S7, `sec:prob-space`). -/
theorem hermiteSobolev_noiseSigma_eq_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : L2 → Ω → ℝ) :
    HermiteSobolev.noiseSigma P W = noiseSigma P W ⊥ ⊤ bot_lt_top :=
  hermiteSobolev_noiseSigma_eq_aux P W

end GreensCDRP

end
