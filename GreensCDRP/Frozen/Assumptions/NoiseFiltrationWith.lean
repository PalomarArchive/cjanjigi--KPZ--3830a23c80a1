module

public import GreensCDRP.Frozen.Assumptions.NoiseSigma

@[expose] public section

namespace GreensCDRP

open MeasureTheory

@[instance_reducible]
def noiseFiltrationWith {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) {E : Type*} [MeasurableSpace E]
    (X : Ω → E) (s t : ℝ) (hst : s ≤ t) : MeasurableSpace Ω :=
  ⨅ (a : EReal) (b : EReal) (has : a < (s : EReal)) (htb : (t : EReal) < b),
    noiseSigma P W a b (has.trans ((EReal.coe_le_coe_iff.2 hst).trans_lt htb)) ⊔
      MeasurableSpace.comap X inferInstance

end GreensCDRP

end
