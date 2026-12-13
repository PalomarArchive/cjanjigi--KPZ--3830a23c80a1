module

public import PathLaws.Independence.Join

/-!
# A π-system lemma for joins of σ-algebras

Interface of helper item F7a (Run 035 plan revision 2.1, §4.5): if `m₁` is independent of
`m₂ ⊔ m₃` and `m₂` is independent of `m₃`, then `m₁ ⊔ m₂` is independent of `m₃`. For sets
`A ∈ m₁`, `B ∈ m₂`, `C ∈ m₃`: `P(A ∩ B ∩ C) = P(A) P(B ∩ C) = P(A) P(B) P(C) = P(A ∩ B) P(C)`, and
the sets `A ∩ B` form a π-system generating `m₁ ⊔ m₂`.
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

/-- F7a: `m₁ ⊥ (m₂ ⊔ m₃)` and `m₂ ⊥ m₃` give `(m₁ ⊔ m₂) ⊥ m₃`, for sub-σ-algebras of `𝓕`. -/
theorem indep_sup_of_indep_sup_of_indep {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) (h₃ : m₃ ≤ mΩ) (h₁₂₃ : Indep m₁ (m₂ ⊔ m₃) P) (h₂₃ : Indep m₂ m₃ P) :
    Indep (m₁ ⊔ m₂) m₃ P := by
  exact PathLaws.indep_sup_of_indep_sup_of_indep P h₁ h₂ h₃ h₁₂₃ h₂₃


end GreensCDRP

end
