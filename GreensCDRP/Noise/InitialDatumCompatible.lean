module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic

import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.BandIndep
import GreensCDRP.Noise.IndepSup

/-!
# Bertini–Giacomin's filtration is compatible

Interface of the optional helper item F8 (Run 035 plan revision 2.1, §4.5 and §5.4(a)). Let `X` be
a random element independent of the noise after `s`, `𝓕^{W,0}_{s,∞}`. The family
`G_t = σ(X) ∨ 𝓕^{W,0}_{s,t}` for `t > s`, with `G_s = σ(X) ∨ 𝔑`, is compatible with the white
noise from `s`. This is Bertini–Giacomin's filtration `σ(θ₀) ∨ σ(W_u : u ≤ t)`, augmented by the
null sets. No hypothesis on the past noise is needed, unlike `𝓕^{W,X}` (E6).
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

/-- F8: if `X` is measurable and independent of `𝓕^{W,0}_{s,∞}`, the family
`G_t = σ(X) ∨ 𝓕^{W,0}_{s,t}` (`t > s`), `G_s = σ(X) ∨ 𝔑`, is compatible with the white noise
from `s`. -/
theorem isNoiseCompatible_comap_sup_noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) {E : Type*} [MeasurableSpace E] (X : Ω → E) (hX : Measurable X)
    (s : ℝ)
    (hind : Indep (MeasurableSpace.comap X inferInstance)
      (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) P) :
    IsNoiseCompatible P W s (fun t _ =>
      if hst : s < t then
        MeasurableSpace.comap X inferInstance ⊔
          noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst)
      else MeasurableSpace.comap X inferInstance ⊔ nullSigmaAlgebra P) := by
  have hN : ∀ a b : EReal, ∀ hab : a < b, nullSigmaAlgebra P ≤ noiseSigma P W a b hab :=
    fun a b hab => nullSigmaAlgebra_le_noiseSigma P W a b hab
  refine ⟨fun t _ => ?_, fun t t' _ htt' => ?_, fun t hst => ?_, fun t ht => ?_⟩
  · -- (i) sub-σ-algebras of `𝓕`.
    by_cases hst : s < t
    · simp only [hst, ↓reduceDIte]
      exact sup_le hX.comap_le (noiseSigma_le P W hW.1 _ _ _)
    · simp only [hst, ↓reduceDIte]
      exact sup_le hX.comap_le ((hN ⊥ ⊤ bot_lt_top).trans (noiseSigma_le P W hW.1 _ _ _))
  · -- (ii) monotone.
    by_cases hst : s < t
    · have hst' : s < t' := hst.trans_le htt'
      simp only [hst, hst', ↓reduceDIte]
      exact sup_le_sup_left
        (noiseSigma_mono P W _ _ le_rfl (EReal.coe_le_coe_iff.2 htt')) _
    · by_cases hst' : s < t'
      · simp only [hst, hst', ↓reduceDIte]
        exact sup_le_sup_left (hN _ _ _) _
      · simp only [hst, hst', ↓reduceDIte, le_refl]
  · -- (iii) the noise in `[s, t]`.
    simp only [hst, ↓reduceDIte]
    exact le_sup_right
  · -- (iv) independence of the noise after `t`.
    by_cases hst : s < t
    · simp only [hst, ↓reduceDIte]
      refine indep_sup_of_indep_sup_of_indep P hX.comap_le (noiseSigma_le P W hW.1 _ _ _)
        (noiseSigma_le P W hW.1 _ _ _) ?_
        (indep_noiseSigma_noiseSigma_top P W hW (s : EReal) t (EReal.coe_lt_coe_iff.2 hst))
      exact indep_of_indep_of_le_right hind
        (sup_le (noiseSigma_mono P W _ _ le_rfl le_top)
          (noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.2 hst.le) le_rfl))
    · obtain rfl : s = t := le_antisymm ht (not_lt.1 hst)
      simp only [hst, ↓reduceDIte]
      exact indep_sup_nullSigmaAlgebra P hind


end GreensCDRP

end
