module

public import KPZErgodicity.Main.Green.StationaryExtensionMixing

/-! Totally ergodic stationary quotient paths from transition decay. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter AppendixCExtension
open scoped NNReal

/-- `stationary_state_readout_ergodic` and `stationary_state_quotient_path_of_readout`:
mean-zero transition decay gives a stationary quotient path ergodic under every nonzero shift. -/
theorem exists_stationary_state_quotient_path_totally_ergodic
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (K : ℝ≥0 → Kernel State State)
    (hread : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (hdecay : ∀ (v : Lp ℝ 2 P), (∫ x, v x ∂P) = 0 →
      Tendsto (fun t : ℝ≥0 => ‖hK.operator t v‖) atTop (nhds 0)) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
    ∃ R : Measure (ℝ → State), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = P ∧
      Measure.map (fun p : ℝ → State => fun t : Set.Ici (0 : ℝ) => p t) R =
        forwardStateLaw M P ∧
      Measure.map (fun p : ℝ → State => fun t : ℝ≥0 => continuousStateClass (p t)) R =
        quotientPathLaw M.probability (P.map continuousStateClass) S ∧
      (∀ u : ℝ, MeasurePreserving (stateShift u) R R) ∧
      (∀ u : ℝ, u ≠ 0 → Ergodic (stateShift u) R) := by
  -- Center each test in the same L² representative consumed by the readout theorem.
  have hmix : ∀ (f : State → ℝ) (hf : MemLp f 2 P),
      Tendsto (fun t : ℝ≥0 => ‖hK.operator t
        ((hf.sub (memLp_const (∫ x, f x ∂P))).toLp
          (fun x => f x - ∫ y, f y ∂P))‖) atTop (nhds 0) := by
    intro f hf
    have hc : MemLp (fun x => f x - ∫ y, f y ∂P) 2 P :=
      hf.sub (memLp_const (∫ x, f x ∂P))
    apply hdecay (hc.toLp (fun x => f x - ∫ y, f y ∂P))
    rw [integral_congr_ae hc.coeFn_toLp,
      integral_sub (hf.integrable (by norm_num)) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul, sub_self]
  -- Uniqueness supplies an invariant extension, and mixing supplies its readout.
  obtain ⟨Q, hQ, _⟩ := (exists_unique_extension_provider M P hP).2.1
  have hQshift := (exists_unique_extension_provider M P hP).2.2 Q hQ
  obtain ⟨F, hF, hshift, herg, G, hG, hfactor, hjoint⟩ :=
    stationary_state_readout_ergodic M P hP Q hQ K hread hK hmix
  -- All path laws and all ergodicity clauses use this same image measure.
  obtain ⟨S, hg, hm, hp, hi, hf, hq, hs⟩ :=
    stationary_state_quotient_path_of_readout M P Q hQ hQshift F hF hshift G hG hfactor hjoint
  exact ⟨S, hg, hm, Q.map F, hp, hi, hf, hq, hs, herg⟩

end KPZErgodicity

end
