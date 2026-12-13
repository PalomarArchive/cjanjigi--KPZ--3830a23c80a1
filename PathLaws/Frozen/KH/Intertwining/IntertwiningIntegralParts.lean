-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import PathLaws.Frozen.KH.Queues.QueueInput
public import PathLaws.Frozen.KH.Queues.QueueWeightIntegral
public import PathLaws.Frozen.KH.QueueScaling.UnitTemperature
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleIntegrable
public import PathLaws.Frozen.KH.Intertwining.LowerTriangleInput
public import PathLaws.Frozen.KH.Intertwining.IntertwiningU
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIntegrals
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIntegralInput
public import PathLaws.Frozen.KH.Intertwining.IntertwiningIPrime
public import PathLaws.Frozen.KH.Intertwining.UpperTriangleIntegral
public import PathLaws.Queues.IntertwiningAux

@[expose] public section

open Filter Topology

namespace PathLaws.Queues

theorem intertwining_integral_parts (p₁ p₂ : QueueInput unitTemperature)
    (hY₁ : p₁.1.2 = p₂.1.1) :
    ∃ hU : lower_triangle_integrable p₁ p₂,
      let p : LowerTriangleInput := ⟨(p₁, p₂), hY₁, hU⟩
      (∀ x : ℝ, 0 ≤ intertwiningU p x / queueWeightIntegral unitTemperature p₁ x ∧
        intertwiningU p x / queueWeightIntegral unitTemperature p₁ x ≤
          queueWeightIntegral unitTemperature p₂ x) ∧
      Tendsto (fun x : ℝ => intertwiningU p x /
        queueWeightIntegral unitTemperature p₁ x) atBot (𝓝 0) ∧
      ∃ hI : intertwining_integrals p,
        let p' : IntertwiningIntegralInput := ⟨p, hI⟩
        ∀ y : ℝ,
          intertwiningIPrime p' y = queueWeightIntegral unitTemperature p₂ y -
            intertwiningU p y / queueWeightIntegral unitTemperature p₁ y ∧
          queueWeightIntegral unitTemperature p₁ y * intertwiningIPrime p' y =
            upperTriangleIntegral p' y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact PathLaws.Queues.intertwining_integral_parts_provider p₁ p₂ hY₁
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN

end PathLaws.Queues

end

-- FROZEN_ANCHOR_SUFFIX_END
