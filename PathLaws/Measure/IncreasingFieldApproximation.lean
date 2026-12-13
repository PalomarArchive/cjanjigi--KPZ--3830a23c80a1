module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory Set
open scoped symmDiff ENNReal

namespace PathLaws

/-- Events in the join of increasing sigma-algebras can be approximated in probability
by events in a single field, as used in `pr:bfP3(b)` and `dz-erg100`. -/
theorem approximate_increasing_fields
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    (hle : ∀ n, F n ≤ mΩ)
    (A : Set Ω) (hA : MeasurableSet[⨆ n, F n] A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n B, MeasurableSet[F n] B ∧ μ (A ∆ B) < ε := by
  let C : Set (Set Ω) := {B | ∃ n, MeasurableSet[F n] B}
  -- Two events lie in their common larger field, so the union is a ring.
  have hC : IsSetRing C := by
    refine ⟨⟨0, @MeasurableSet.empty Ω (F 0)⟩, ?_, ?_⟩
    · rintro B D ⟨n, hn⟩ ⟨k, hk⟩
      exact ⟨max n k, (hF (le_max_left n k) B hn).union (hF (le_max_right n k) D hk)⟩
    · rintro B D ⟨n, hn⟩ ⟨k, hk⟩
      exact ⟨max n k, (hF (le_max_left n k) B hn).diff (hF (le_max_right n k) D hk)⟩
  -- These events generate exactly the joined sigma-algebra.
  have hgen : (⨆ n, F n) = MeasurableSpace.generateFrom C := by
    exact MeasurableSpace.measurableSpace_iSup_eq F
  -- Apply the generating-ring approximation to the restricted finite measure.
  let hjoin : (⨆ n, F n) ≤ mΩ := iSup_le hle
  have hcover : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧
      μ.trim hjoin (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, ?_, ?_⟩
    · intro B hB
      have : B = univ := mem_singleton_iff.mp hB
      subst B
      exact ⟨0, @MeasurableSet.univ Ω (F 0)⟩
    · simp
  obtain ⟨B, ⟨n, hn⟩, hB⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα := ⨆ n, F n) (μ := μ.trim hjoin) hC hcover hgen hA hε
  refine ⟨n, B, hn, ?_⟩
  rw [trim_measurableSet_eq hjoin ((le_iSup F n B hn).symmDiff hA)] at hB
  simpa only [symmDiff_comm] using hB

end PathLaws
