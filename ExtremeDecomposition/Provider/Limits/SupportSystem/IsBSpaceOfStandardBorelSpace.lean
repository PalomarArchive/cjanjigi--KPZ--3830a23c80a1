module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import ExtremeDecomposition.Proofs.CountableSupportSystem
public import ExtremeDecomposition.Provider.Limits.SupportSystem.UnitIntervalIsBSpace
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §4.2: pulling back a support system along a measurable equivalence
preserves both realization of moment limits and bounded-convergence closure. -/
theorem IsSupportSystem.precomp_measurableEquiv {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] (e : Ω ≃ᵐ Ξ)
    {W : Set (Ξ → ℝ)} (hW : IsSupportSystem W) :
    IsSupportSystem ((fun f : Ξ → ℝ => f ∘ e) '' W) := by
  rcases hW with ⟨hcount, hbounded, hlimit, hclosure⟩
  refine ⟨hcount.image _, ?_, ?_, ?_⟩
  · -- The pulled-back tests remain bounded and measurable.
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hmeas, C, hC⟩ := hbounded f hf
    exact ⟨hmeas.comp e.measurable, C, fun ω => hC (e ω)⟩
  · -- For 4.2.A, push the sequence forward and pull its realizing law back.
    intro μ l hl
    have hmapped : ∀ f ∈ W,
        (∀ n : ℕ, Integrable f ((μ n).map e : Measure Ξ)) ∧
          Tendsto (fun n => ∫ x, f x ∂((μ n).map e : Measure Ξ)) atTop
            (𝓝 (l (f ∘ e))) := by
      intro f hf
      have htest := hl (f ∘ e) ⟨f, hf, rfl⟩
      refine ⟨fun n => (integrable_map_equiv e f).mpr (htest.1 n), ?_⟩
      simpa only [ProbabilityMeasure.toMeasure_map, integral_map_equiv,
        Function.comp_apply] using htest.2
    obtain ⟨ν, hν⟩ := hlimit (fun n => (μ n).map e) (fun f => l (f ∘ e)) hmapped
    refine ⟨ν.map e.symm, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hcomp : (f ∘ e) ∘ e.symm = f := by
      funext x
      simp only [Function.comp_apply, e.apply_symm_apply]
    constructor
    · change Integrable (f ∘ e) ((ν : Measure Ξ).map e.symm)
      rw [integrable_map_equiv, hcomp]
      exact (hν f hf).1
    · change l (f ∘ e) = ∫ x, (f ∘ e) x ∂((ν : Measure Ξ).map e.symm)
      rw [integral_map_equiv]
      simpa only [Function.comp_apply, e.apply_symm_apply] using (hν f hf).2
  · -- For 4.2.B, transport the class closed under the three operations.
    intro H hWH hadd hsmul hlim f hf
    let K : Set (Ξ → ℝ) := {g | g ∘ e ∈ H}
    have hWK : W ⊆ K := fun g hg => hWH ⟨g, hg, rfl⟩
    have hKadd : ∀ g ∈ K, ∀ h ∈ K, (fun x => g x + h x) ∈ K := by
      intro g hg h hh
      exact hadd (g ∘ e) hg (h ∘ e) hh
    have hKsmul : ∀ (c : ℝ) (g : Ξ → ℝ), g ∈ K → (fun x => c * g x) ∈ K := by
      intro c g hg
      exact hsmul c (g ∘ e) hg
    have hKlim : ∀ (g : ℕ → Ξ → ℝ) (h : Ξ → ℝ),
        (∀ n : ℕ, g n ∈ K) → TendstoBoundedly g h → h ∈ K := by
      intro g h hg hgh
      have hpull : TendstoBoundedly (fun n => g n ∘ e) (h ∘ e) :=
        ⟨fun ω => hgh.1 (e ω), by
          obtain ⟨C, hC⟩ := hgh.2
          exact ⟨C, fun n ω => hC n (e ω)⟩⟩
      exact hlim (fun n => g n ∘ e) (h ∘ e) hg hpull
    have hback : IsBoundedMeasurable (inferInstance : MeasurableSpace Ξ) (f ∘ e.symm) := by
      obtain ⟨hmeas, C, hC⟩ := hf
      exact ⟨hmeas.comp e.symm.measurable, C, fun x => hC (e.symm x)⟩
    have hmem := hclosure K hWK hKadd hKsmul hKlim (f ∘ e.symm) hback
    change (f ∘ e.symm) ∘ e ∈ H at hmem
    simpa only [Function.comp_assoc, e.symm_comp_self, Function.comp_id] using hmem

/-- Dynkin §4.2: a measurable space is a B-space whenever it is measurably
isomorphic to a B-space. -/
theorem IsBSpace.of_measurableEquiv {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (e : Ω ≃ᵐ Ξ) (hΞ : IsBSpace Ξ) : IsBSpace Ω := by
  obtain ⟨W, hW⟩ := hΞ
  exact ⟨(fun f : Ξ → ℝ => f ∘ e) '' W, hW.precomp_measurableEquiv e⟩

/-- Dynkin §4.2: every standard Borel space has a support system, by the
countable construction or the Borel isomorphism with the unit interval. -/
theorem isBSpace_of_standardBorelSpace_provider {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] : IsBSpace Ω := by
  classical
  by_cases hΩ : Countable Ω
  · -- The countable branch uses the constant and singleton support tests.
    have : Countable Ω := hΩ
    exact isBSpace_of_countable_measurableSingletons
  · -- In the uncountable branch, use the Borel classification invoked in §4.2.
    have hI : ¬Countable unitInterval := by
      intro h
      have hcount : (Set.Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.mp h
      exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1))
        (Cardinal.Real.Icc_countable_iff.mp hcount)
    let e : Ω ≃ᵐ unitInterval := PolishSpace.measurableEquivOfNotCountable hΩ hI
    exact IsBSpace.of_measurableEquiv e unitInterval_isBSpace_provider

end ExtremeDecomposition

end
