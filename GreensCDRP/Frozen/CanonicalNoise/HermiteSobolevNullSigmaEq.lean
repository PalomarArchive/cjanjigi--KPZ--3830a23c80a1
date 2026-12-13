-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.ProbabilitySpace.NullSigma
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
import GreensCDRP.CanonicalNoise.Provider.HermiteSobolevNullSigmaEq

@[expose] public section

open MeasureTheory HermiteSobolev

namespace GreensCDRP

theorem hermiteSobolev_nullSigma_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) : HermiteSobolev.nullSigma P = nullSigmaAlgebra P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact GreensCDRP.hermiteSobolev_nullSigma_eq_provider P
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
