module

public import GreensCDRP.Frozen.KMG.HasFinitePositiveForwardBoundaryValues
public import GreensCDRP.Frozen.KMG.HasFinitePositiveBackwardBoundaryValues
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.InitialConditions.Provider.Finite
import GreensCDRP.Setting.Provider.ICMMDirac

/-! Boundary values in the transition kernels of `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

/-- On one event, the boundary values in both transition kernels of `prop:KMG`
are positive and finite for every interior time and every ICM boundary. -/
theorem kmg_domains_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s r t : ℝ) (hsr : s < r) (hrt : r < t) (μ ζ : ↥icm),
      HasFinitePositiveForwardBoundaryValues (Z ω) β s r t hsr hrt ζ ∧
      HasFinitePositiveBackwardBoundaryValues (Z ω) β s r t hsr hrt μ := by
  -- Reuse the common-event partition bound proved from positivity and quartic growth.
  filter_upwards [Provider.measureToMeasurePartitionFunction_pos_lt_top Ω P W hW Z hZ] with ω hpart
  have hterminal (β a b y : ℝ) (hab : a < b) (ζ : ↥icm) :
      0 < terminalSuperposition (Z ω) β a b y hab ζ.1 ∧
        terminalSuperposition (Z ω) β a b y hab ζ.1 < ∞ := by
    -- A Dirac initial boundary evaluates the inner integral.
    have hζ := (Provider.dirac_endpoints_mem_icmm y y ζ.1 ζ.1 ζ.2 ζ.2 4).2
    simpa only [measureToMeasurePartitionFunction, superposition, lintegral_dirac,
      terminalSuperposition] using hpart (Measure.dirac y) ζ.1 hζ a b β hab
  have hinitial (β a b x : ℝ) (hab : a < b) (μ : ↥icm) :
      0 < superposition (Z ω) β a b x hab μ.1 ∧
        superposition (Z ω) β a b x hab μ.1 < ∞ := by
    -- A Dirac terminal boundary evaluates the outer integral.
    have hμ := (Provider.dirac_endpoints_mem_icmm x x μ.1 μ.1 μ.2 μ.2 4).1
    simpa only [measureToMeasurePartitionFunction, lintegral_dirac] using
      hpart μ.1 (Measure.dirac x) hμ a b β hab
  -- Apply each orientation at the intermediate time and on the full interval.
  intro β s r t hsr hrt μ ζ
  exact ⟨⟨fun w => hterminal β r t w hrt ζ,
      fun y => hterminal β s t y (hsr.trans hrt) ζ⟩,
    ⟨fun w => hinitial β s r w hsr μ,
      fun x => hinitial β s t x (hsr.trans hrt) μ⟩⟩

end GreensCDRP

end
