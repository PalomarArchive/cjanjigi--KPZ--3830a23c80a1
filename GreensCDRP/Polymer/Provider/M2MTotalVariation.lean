module

public import GreensCDRP.Polymer.MixtureEventVariation
public import PathLaws.Measure.ProbabilityVariation
import GreensCDRP.Chaos.Positivity.Positive

/-! Total variation assembly for the measure-to-measure CDRP law. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:m2mbasic(v)`. Half the full variation mass satisfies the four-term bound, with an infinite crossed partition handled explicitly. -/
theorem m2mPolymer_totalVariation_div_two_le_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t : ℝ) (h : s < t) (μ₁ ζ₁ μ₂ ζ₂ : Measure ℝ)
      (h₁ : (μ₁, ζ₁) ∈ icmm 4) (h₂ : (μ₂, ζ₂) ∈ icmm 4) (M₁ M₂ : PathLaw s t),
      (∃ Q, IsM2MPolymer (Z ω) β s t h μ₁ ζ₁ Q M₁) → (∃ Q, IsM2MPolymer (Z ω) β s t h μ₂ ζ₂ Q M₂) →
      letI : IsFiniteMeasureOnCompacts μ₁ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.1)
      letI : IsFiniteMeasureOnCompacts ζ₁ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₁.2.1)
      letI : IsFiniteMeasureOnCompacts μ₂ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.1)
      letI : IsFiniteMeasureOnCompacts ζ₂ :=
        isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl h₂.2.1)
      let a₁₁ := measureToMeasurePartitionFunction (Z ω) β s t h μ₁ ζ₁
      let a₁₂ := measureToMeasurePartitionFunction (Z ω) β s t h μ₁ ζ₂
      let a₂₂ := measureToMeasurePartitionFunction (Z ω) β s t h μ₂ ζ₂
      0 < a₁₂ ∧ (M₁.toMeasure.toSignedMeasure - M₂.toMeasure.toSignedMeasure).totalVariation univ / 2 ≤
        (if a₁₂ = ∞ then ∞ else
          measureToMeasurePartitionFunction (Z ω) β s t h μ₁ (formalTV ζ₂ ζ₁) / a₁₁ +
          a₁₂ * ((a₁₁⁻¹ - a₁₂⁻¹) + (a₁₂⁻¹ - a₁₁⁻¹)) +
          measureToMeasurePartitionFunction (Z ω) β s t h (formalTV μ₂ μ₁) ζ₂ / a₁₂ +
          a₂₂ * ((a₁₂⁻¹ - a₂₂⁻¹) + (a₂₂⁻¹ - a₁₂⁻¹))) := by
  -- Work on the simultaneous positivity event of the supplied field.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ] with ω hpos
  intro β s t h μ₁ ζ₁ μ₂ ζ₂ h₁ h₂ M₁ M₂ hM₁ hM₂
  obtain ⟨Q₁, hQ₁⟩ := hM₁
  obtain ⟨Q₂, hQ₂⟩ := hM₂
  have hevent := m2mPolymer_apply_sub_le (Z ω) β s t h μ₁ ζ₁ μ₂ ζ₂
    (fun s y t x h => hpos s y t x β h.le) M₁ M₂ Q₁ Q₂ hQ₁ hQ₂
  dsimp only at hevent ⊢
  refine ⟨hevent.1, ?_⟩
  -- An infinite crossed partition makes the extended bound immediate.
  split_ifs with hinf
  · exact le_top
  -- For finite crossed mass, apply the event-to-variation adapter.
  · exact totalVariation_sub_div_two_le_of_apply_bound M₁ M₂ _
      (hevent.2 (lt_top_iff_ne_top.mpr hinf))

end GreensCDRP
