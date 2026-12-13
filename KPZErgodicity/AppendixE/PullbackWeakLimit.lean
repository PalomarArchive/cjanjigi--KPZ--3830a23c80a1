module

public import KPZErgodicity.AppendixE.PullbackMartingales
public import PathLaws.Topology.TimeSequenceMerge
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBasePastField
public import PathLaws.Measure.ProbabilityMartingaleLimit

/-! One past-measurable pullback limit along every prescribed divergent sequence (`def-mu`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
variable [BorelSpace X] [PolishSpace X] [Nonempty X]
variable {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
variable {B : WhiteNoiseBase 𝔓}

private theorem pullback_sequence_limit (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (σ : ℕ → ℝ≥0) (hσ : StrictMono σ) :
    ∃ ν : Ω → ProbabilityMeasure X,
      Measurable[B.pastField, borel (ProbabilityMeasure X)] ν ∧
      ∀ᵐ ω ∂𝔓, Tendsto
        (fun n => D.pushforward (σ n) (B.theta (-(σ n : ℝ)) ω) P)
        atTop (𝓝 (ν ω)) := by
  let F := pullbackFiltration B σ hσ.monotone
  let η := fun n ω => D.pullbackLaw P (σ n) ω
  have hM (A : Set X) (hA : MeasurableSet A) :
      Martingale (fun n ω => (η n ω : Measure X).real A) F 𝔓 :=
    (pullback_evaluation_martingale D P hP σ hσ A hA).1
  have hη (n : ℕ) : Measurable[F n] (η n) :=
    measurable_pullbackLaw D P (σ n)
  -- The probability-valued martingale theorem supplies tightness and the weak limit.
  obtain ⟨ν, hν, hlim⟩ :=
    PathLaws.probability_martingale_limit 𝔓 F η hη hM
  refine ⟨ν, ?_, hlim⟩
  -- Each finite past slab is contained in the full past field.
  rw [← PathLaws.probabilityMeasure_borel_eq]
  apply hν.mono _ le_rfl
  apply iSup_le
  intro n
  exact B.slab_mono _ _ _ _ bot_le le_rfl

/-- One past-measurable probability kernel is the weak pullback limit along every
prescribed divergent sequence, as in `def-mu` and `1to1`. -/
theorem pullback_weak_limit
    (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P) :
    ∃ ν : Ω → ProbabilityMeasure X,
      Measurable[B.pastField, borel (ProbabilityMeasure X)] ν ∧
      ∀ τ : ℕ → ℝ≥0, Tendsto τ atTop atTop →
        ∀ᵐ ω ∂𝔓, Tendsto
          (fun n => D.pushforward (τ n) (B.theta (-(τ n : ℝ)) ω) P)
          atTop (𝓝 (ν ω)) := by
  classical
  -- Construct the version using integer times.
  have hint : StrictMono (fun n : ℕ => (n : ℝ≥0)) := Nat.strictMono_cast
  obtain ⟨ν, hν, hlim⟩ := pullback_sequence_limit D P hP _ hint
  refine ⟨ν, hν, ?_⟩
  intro τ hτ
  -- Merge the prescribed times with the integers, removing repetitions.
  obtain ⟨σ, hσ, hrange⟩ := PathLaws.exists_increasing_time_merge τ hτ
  obtain ⟨ξ, _, hξ⟩ := pullback_sequence_limit D P hP σ hσ
  have hτmem (n : ℕ) : τ n ∈ range σ := by
    rw [hrange]
    exact Or.inl (mem_range_self n)
  have hNmem (n : ℕ) : (n : ℝ≥0) ∈ range σ := by
    rw [hrange]
    exact Or.inr (mem_range_self n)
  choose k hk using hτmem
  choose j hj using hNmem
  have hkTop := PathLaws.tendsto_time_indices hσ hτ k hk
  have hjTop := PathLaws.tendsto_time_indices hσ tendsto_natCast_atTop_atTop j hj
  filter_upwards [hlim, hξ] with ω hω hωξ
  -- The integer subsequence identifies the merged limit with the chosen version.
  have hξint : Tendsto
      (fun n : ℕ => D.pushforward n (B.theta (-(n : ℝ)) ω) P)
      atTop (𝓝 (ξ ω)) := by
    simpa only [Function.comp_def, hj, NNReal.coe_natCast] using hωξ.comp hjTop
  have heq : ξ ω = ν ω := tendsto_nhds_unique hξint hω
  -- Reindex the merged convergence back to the original, possibly repeated times.
  simpa only [Function.comp_def, hk, heq] using hωξ.comp hkTop

end KPZErgodicity.AppendixE
