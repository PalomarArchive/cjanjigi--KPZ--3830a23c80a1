module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.BandIndep

/-!
# The past-noise family is compatible

Interface of helper item W4a (Run 035 plan revision 2.1, §2.2 and §4.2; shape probed in
`runs/035/probe-r2.1/shapes.lean.txt`): for a white noise and every `s`, the family
`G_t = 𝓕^{W,0}_{-∞,t}`, `t ≥ s`, is compatible with `W` from `s`. It needs only W1 and W2, not the
strict-future approximation W3.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

/-- W4a: the past-noise family `t ↦ 𝓕^{W,0}_{-∞,t}` is compatible with a white noise from every
`s`. -/
theorem isNoiseCompatible_noiseSigma_bot {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) :
    IsNoiseCompatible P W s (fun t _ => noiseSigma P W ⊥ (t : EReal) (EReal.bot_lt_coe t)) :=
  ⟨fun _ _ => noiseSigma_le P W hW.1 _ _ _,
    fun _ _ _ htt' => noiseSigma_mono P W _ _ le_rfl (EReal.coe_le_coe_iff.2 htt'),
    fun _ _ => noiseSigma_mono P W _ _ bot_le le_rfl,
    fun t _ => indep_noiseSigma_noiseSigma_top P W hW ⊥ t (EReal.bot_lt_coe t)⟩

end GreensCDRP

end
