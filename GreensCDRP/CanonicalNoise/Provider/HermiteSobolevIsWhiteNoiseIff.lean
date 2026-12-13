module

public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.CanonicalNoise.Identification

/-!
Reserved provider for `GreensCDRP.hermiteSobolev_isWhiteNoise_iff` in
`GreensCDRP/Frozen/CanonicalNoise/HermiteSobolevIsWhiteNoiseIff.lean` (sec:setting, S7, sec:WNsetting).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

/-- The white-noise predicates agree, including integrability (`sec:setting`, S7, `sec:WNsetting`). -/
theorem hermiteSobolev_isWhiteNoise_iff_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : L2 → Ω → ℝ) :
    HermiteSobolev.IsWhiteNoise P W ↔ IsWhiteNoise P W :=
  hermiteSobolev_isWhiteNoise_iff_aux P W

end GreensCDRP

end
