module

public import HermiteSobolev.Frozen.ProbabilitySpace.NullSigma
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import GreensCDRP.CanonicalNoise.Identification

/-!
Reserved provider for `GreensCDRP.hermiteSobolev_nullSigma_eq` in
`GreensCDRP/Frozen/CanonicalNoise/HermiteSobolevNullSigmaEq.lean` (sec:setting, S7, sec:prob-space).
-/

@[expose] public section

open MeasureTheory HermiteSobolev

namespace GreensCDRP

/-- The null augmentations agree (`sec:setting`, S7, `sec:prob-space`). -/
theorem hermiteSobolev_nullSigma_eq_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) : HermiteSobolev.nullSigma P = nullSigmaAlgebra P :=
  hermiteSobolev_nullSigma_eq_aux P

end GreensCDRP

end
