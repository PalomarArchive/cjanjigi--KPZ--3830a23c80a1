-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem residual_path_weight_reconstruction {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (g : {g : PolymerGaussianSpace // g ≠ 0})
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    let V := polymerGaussianProcess S ζ
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g (fun _ : Ω => ())
    let c := fun X => polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖
    (fun ω => shiftedPathWeight (fun X => residualPathWeight b φ ε s T X (ρ ω))
      c (V (GaussianAnalysis.unitDirection g) ω) X) =ᵐ[P]
        fun ω => pathWeight S bW φ ε s T X ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.residual_path_weight_reconstruction_provider P S bW b ζ hζ hζiso hindep φ ε s T g X
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
