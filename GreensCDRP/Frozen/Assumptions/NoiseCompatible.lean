module

public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

def IsNoiseCompatible {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) : Prop :=
  (∀ (t : ℝ) (ht : s ≤ t), G t ht ≤ mΩ) ∧
  (∀ (t t' : ℝ) (ht : s ≤ t) (htt' : t ≤ t'), G t ht ≤ G t' (ht.trans htt')) ∧
  (∀ (t : ℝ) (hst : s < t),
    noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst) ≤ G t hst.le) ∧
  (∀ (t : ℝ) (ht : s ≤ t), Indep (G t ht) (noiseSigma P W (t : EReal) ⊤ (EReal.coe_lt_top t)) P)

end GreensCDRP

end
