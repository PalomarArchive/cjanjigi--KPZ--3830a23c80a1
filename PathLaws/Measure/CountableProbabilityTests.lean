module

public import PathLaws.Measure.ProbabilityWeakBorel
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section

open MeasureTheory TopologicalSpace Filter Set Topology BoundedContinuousFunction
open scoped NNReal

namespace PathLaws

/-- Countably many bounded continuous tests determine probabilities, as used in `1to1`.
The tests approximate a countable open pi-system by distance cutoffs. -/
theorem exists_countable_probability_tests
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SeparableSpace X] :
    ∃ h : ℕ → X →ᵇ ℝ,
      (∀ j x, 0 ≤ h j x ∧ h j x ≤ 1) ∧
      (∀ j (P : ProbabilityMeasure X), Integrable (h j) (P : Measure X)) ∧
      ∀ P Q : ProbabilityMeasure X,
        (∀ j, ∫ x, h j x ∂(P : Measure X) =
          ∫ x, h j x ∂(Q : Measure X)) → P = Q := by
  classical
  -- Use the common countable open pi-system and its Borel generation.
  let S := countablePiBasis X
  let : Countable S := (countable_countablePiBasis X).to_subtype
  let : Nonempty S := ⟨⟨univ, univ_mem_countablePiBasis X⟩⟩
  have hU : ∀ s : S, IsOpen (s : Set X) :=
    fun s => (isTopologicalBasis_countablePiBasis X).isOpen s.property
  have hpi : IsPiSystem S := isPiSystem_countablePiBasis X
  have hgen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom S := by
    rw [@BorelSpace.measurable_eq X _ _ _, borel_eq_generateFrom_countablePiBasis X]
  -- Complement the closed-set distance cutoffs to approximate each open set.
  let c (s : S) (n : ℕ) : X →ᵇ ℝ :=
    ((hU s).isClosed_compl.apprSeq n).comp ((↑) : ℝ≥0 → ℝ)
      NNReal.isometry_coe.lipschitzWith
  have hc : ∀ s n x, 0 ≤ c s n x ∧ c s n x ≤ 1 := by
    intro s n x
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast
      HasOuterApproxClosed.apprSeq_apply_le_one (hU s).isClosed_compl n x⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (S × ℕ)
  let h (j : ℕ) : X →ᵇ ℝ := 1 - c (e j).1 (e j).2
  refine ⟨h, ?_, ?_, ?_⟩
  · intro j x
    change 0 ≤ 1 - c (e j).1 (e j).2 x ∧ 1 - c (e j).1 (e j).2 x ≤ 1
    obtain ⟨ha, hb⟩ := hc (e j).1 (e j).2 x
    constructor <;> linarith
  · intro j P
    exact (h j).integrable _
  intro P Q hpq
  -- Equality of the tests gives equality of all closed-complement cutoff integrals.
  have hcint : ∀ s n, ∫ x, c s n x ∂(P : Measure X) =
      ∫ x, c s n x ∂(Q : Measure X) := by
    intro s n
    obtain ⟨j, hj⟩ := he (s, n)
    have hjint := hpq j
    change (∫ x, 1 - c (e j).1 (e j).2 x ∂(P : Measure X)) =
      ∫ x, 1 - c (e j).1 (e j).2 x ∂(Q : Measure X) at hjint
    rw [hj] at hjint
    simp only [integral_sub (integrable_const _) ((c s n).integrable _),
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hjint
    linarith
  -- Bounded convergence of the distance cutoffs identifies the pi-system masses.
  have hmass : ∀ s : S, (P : Measure X) (s : Set X)ᶜ = (Q : Measure X) (s : Set X)ᶜ := by
    intro s
    have heq : (fun n => ∫⁻ x, (hU s).isClosed_compl.apprSeq n x ∂(P : Measure X)) =
        (fun n => ∫⁻ x, (hU s).isClosed_compl.apprSeq n x ∂(Q : Measure X)) := by
      funext n
      rw [lintegral_coe_eq_integral _ ((c s n).integrable _),
        lintegral_coe_eq_integral _ ((c s n).integrable _)]
      exact congrArg ENNReal.ofReal (hcint s n)
    exact tendsto_nhds_unique
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq (hU s).isClosed_compl (P : Measure X))
      (heq ▸ HasOuterApproxClosed.tendsto_lintegral_apprSeq (hU s).isClosed_compl (Q : Measure X))
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_generate_finite S hgen hpi
  · intro s hs
    let u : S := ⟨s, hs⟩
    rw [← compl_compl s,
      measure_compl (hU u).isClosed_compl.measurableSet (measure_ne_top _ _),
      measure_compl (hU u).isClosed_compl.measurableSet (measure_ne_top _ _),
      measure_univ, measure_univ, hmass u]
  · simp only [measure_univ]

end PathLaws
