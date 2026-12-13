module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.BandIndep
import GreensCDRP.Noise.FutureApprox

/-!
# Natural noise filtration compatibility

The right-continuous natural filtration is compatible with white noise (`app:mild`).
-/

public section

namespace GreensCDRP

open MeasureTheory

universe u

/-- The right-continuous natural filtration is compatible with white noise (`app:mild`). -/
theorem isNoiseCompatible_noiseFiltration_of_isWhiteNoise :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ s : ℝ, IsNoiseCompatible P W s (noiseFiltration P W s) := by
  intro Ω _ P _ W hW s
  refine ⟨fun t ht => noiseFiltration_le P W hW.1 s t ht,
    fun t t' ht htt' => noiseFiltration_mono P W s t t' ht htt',
    fun t hst => noiseSigma_le_noiseFiltration P W s t hst, fun t ht => ?_⟩
  have hb : ∀ n : ℕ, t < t + 1 / ((n : ℝ) + 1) := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hind : ∀ n : ℕ, ProbabilityTheory.Indep
      (noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
        (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))))
      (noiseFiltration P W s t ht) P := fun n =>
    (ProbabilityTheory.indep_of_indep_of_le_left
      (indep_noiseSigma_noiseSigma_top P W hW ⊥ (t + 1 / ((n : ℝ) + 1)) (EReal.bot_lt_coe _))
      (noiseFiltration_le_noiseSigma P W s t ht ⊥ _ (EReal.bot_lt_coe s)
        (EReal.coe_lt_coe_iff.2 (hb n)))).symm
  have hmono : Monotone fun n : ℕ =>
      noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
        (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))) := by
    intro n n' hnn'
    refine noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.2 ?_) le_rfl
    have hcast : (n : ℝ) ≤ n' := Nat.cast_le.2 hnn'
    have h1 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hsup := ProbabilityTheory.indep_iSup_of_directed_le hind
    (fun n => noiseSigma_le P W hW.1 _ _ _) (noiseFiltration_le P W hW.1 s t ht)
    hmono.directed_le
  exact (ProbabilityTheory.indep_of_indep_of_le_left hsup
    (noiseSigma_le_iSup_noiseSigma P W hW t)).symm

end GreensCDRP

end
