-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Brownian.BridgeDisintegration

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem map_prefixPath_brownianBridgeLaw_eq_withDensity
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (v T a : ℝ≥0) (hv : 0 < v)
    (hT : (0 : ℝ) < (T : ℝ)) (ha : a < T) (x y : ℝ) :
    (brownianBridgeLaw hT x y
      (scaledPathLaw v W) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
        (prefixPath ha.le) =
    ((scaledPathLaw v W : Measure C(ℝ≥0, ℝ)).map
      (brownianSegment a x)).withDensity
        (fun X => ENNReal.ofReal
          (gaussianPDFReal
              (X ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩)
              (v * (T - a)) y /
            gaussianPDFReal x (v * T) y)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.map_prefixPath_brownianBridgeLaw_eq_withDensity_provider W hW v T a hv hT ha x y
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws

end
-- FROZEN_ANCHOR_SUFFIX_END
