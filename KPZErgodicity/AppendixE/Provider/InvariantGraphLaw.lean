module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariantGraph
public import KPZErgodicity.Frozen.AppendixE.GraphLaw
public import KPZErgodicity.Frozen.AppendixE.CocycleHasTrivialNoiseInvariantEvents
public import ErgodicTheory.AEFactor
public import ErgodicTheory.AddAction
public import PathLaws.Ergodic.IndependentSlabs

/-! Invariance and ergodicity transferred along the invariant graph (`lm:attr2.i`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- An invariant graph carries an invariant law; noise-measurable graphs have
trivial noise invariant events, and ambient ergodicity transfers (`lm:attr2.i`). -/
theorem invariant_graph_law_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (f : Ω → X) (hf : D.is_invariant_graph f) :
    D.is_invariant (graphLaw 𝔓 f hf.1) ∧
    (Measurable[B.noiseField] f → ∀ t : ℝ≥0, 0 < t →
      D.has_trivial_noise_invariant_events t (graphLaw 𝔓 f hf.1)) ∧
    (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) 𝔓 →
      Ergodic (D.skewProduct t) (graphLaw 𝔓 f hf.1)) := by
  let j : Ω → Ω × X := fun ω => (ω, f ω)
  have hj : Measurable j := measurable_id.prodMk hf.1
  have hS (t : ℝ≥0) : Measurable (D.skewProduct t) := by
    have hp := (D.phi_measurable t).mono
      (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
    exact ((B.measure_preserving _).measurable.comp measurable_fst).prodMk hp
  -- The graph identity intertwines the base shift and the skew product.
  have hcomm (t : ℝ≥0) (ht : 0 < t) :
      (fun ω => j (B.theta (t : ℝ) ω)) =ᵐ[𝔓]
        (fun ω => D.skewProduct t (j ω)) := by
    filter_upwards [hf.2 t ht] with ω hω
    exact Prod.ext rfl hω.symm
  have hpres (t : ℝ≥0) (ht : 0 < t) :=
    ErgodicTheory.measurePreserving_ae_factor 𝔓 _ _ j
      (B.measure_preserving _) (hS t) hj (hcomm t ht)
  refine ⟨?_, ?_, ?_⟩
  · -- Pushforward preserves probability and the first marginal is the base law.
    refine ⟨?_, ?_, ?_⟩
    · change IsProbabilityMeasure (𝔓.map j)
      exact Measure.isProbabilityMeasure_map_iff hj.aemeasurable |>.2 inferInstance
    · rw [graphLaw, Measure.map_map measurable_fst hj]
      exact Measure.map_id
    · intro t ht
      exact (hpres t ht).map_eq
  · intro hfn t ht A hA hinv
    have hAm : MeasurableSet A :=
      (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le ⊥ ⊤)) le_rfl) A hA
    have hjn : Measurable[B.noiseField, B.noiseField.prod inferInstance] j :=
      measurable_id.prodMk hfn
    have hpre : B.theta (t : ℝ) ⁻¹' (j ⁻¹' A) =ᵐ[𝔓] j ⁻¹' A := by
      have hi := ae_of_ae_map hj.aemeasurable hinv
      filter_upwards [hcomm t ht, hi] with ω hc hi
      change (j (B.theta (t : ℝ) ω) ∈ A) = (j ω ∈ A)
      rw [hc]
      exact hi
    let F := fun n : ℕ => B.slab (-(n : EReal)) n
    have hF : Monotone F := by
      intro n k hnk
      apply B.slab_mono
      · simp only [← EReal.coe_natCast, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        exact neg_le_neg (by exact_mod_cast hnk)
      · exact_mod_cast hnk
    have hiter (k : ℕ) : (B.theta (t : ℝ))^[k] = B.theta ((k : ℝ) * t) := by
      funext ω
      simpa only [nsmul_eq_mul] using
        ErgodicTheory.iterate_add_action B.theta B.theta_zero B.theta_add (t : ℝ) k ω
    -- Bounded slabs and sufficiently distant iterates lie in independent half-lines.
    have hsep : ∀ n, ∃ N, ∀ k ≥ N,
        Indep (F n) (MeasurableSpace.comap ((B.theta (t : ℝ))^[k]) (F n)) 𝔓 := by
      intro n
      obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (n : ℝ)) / (t : ℝ))
      refine ⟨N, fun k hk => ?_⟩
      have ht' : 0 < (t : ℝ) := ht
      have hdist : 2 * (n : ℝ) ≤ (k : ℝ) * t := by
        have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
        have := (div_lt_iff₀ ht').mp hN
        nlinarith
      rw [hiter, B.slab_shift]
      apply indep_of_indep_of_le (B.independent (n : ℝ))
      · exact B.slab_mono _ _ _ _ bot_le le_rfl
      · apply B.slab_mono _ _ _ _ _ le_top
        simp only [← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_add]
        exact_mod_cast (show (n : ℝ) ≤ -(n : ℝ) + (k : ℝ) * t by linarith)
    have hAj : MeasurableSet[⨆ n, F n] (j ⁻¹' A) := by
      rw [show (⨆ n, F n) = B.noiseField from B.noise_exhaustion]
      exact hjn hA
    have hz := PathLaws.invariant_event_zero_one_of_separated_fields 𝔓
      (B.theta (t : ℝ)) (B.measure_preserving _) F hF
      (fun n => B.slab_le _ _) hsep (j ⁻¹' A) hAj hpre
    change (𝔓.map j) A = 0 ∨ (𝔓.map j) A = 1
    rw [Measure.map_apply hj hAm]
    exact hz
  · -- Ambient ergodicity transfers through the same almost sure factor.
    intro t ht he
    exact ErgodicTheory.ergodic_ae_factor 𝔓 _ _ j he (hS t) hj (hcomm t ht)

end KPZErgodicity.AppendixE

end
