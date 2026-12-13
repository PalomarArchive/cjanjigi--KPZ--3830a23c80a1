module

public import KPZErgodicity.AppendixC.TransitionKernels
public import KPZErgodicity.AppendixC.FieldCarriers
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsBoundedBorelTest
import Mathlib.MeasureTheory.Integral.Prod

/-! Certified fresh-noise means of bounded observations in `pr:bfP3(b)`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `pr:bfP3(b)`: an observation depends only on coordinates ending in [S,T].
Boundedness and Borel measurability are separate conditions. -/
def DependsOnWindow (S T : ℝ) (b : GammaS S → ℝ) : Prop :=
  ∀ p q : GammaS S,
    (∀ r : US S, r.1.2.2.1 ≤ T → p.1 r = q.1 r) →
    (∀ r : RS S, r.1.1 ≤ T → r.1.2.2.1 ≤ T → p.2 r = q.2 r) → b p = b q

/-- `pr:bfP3(b)`: averaging a bounded joint-path test over fresh noise gives a
bounded Borel function of the initial state, with integrable noise sections. -/
theorem window_average_bounded (M : SHEModel Ω) (S : ℝ)
    (b : GammaS S → ℝ) (hb : IsBoundedBorelTest b) :
    (∀ g, Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    IsBoundedBorelTest (fun g : State =>
      ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M) := by
  let := (sample_probability_provider M).2.1
  obtain ⟨C, hC⟩ := hb.2
  have hm := hb.1.comp (measurable_jointS M S)
  -- Every section is measurable and uniformly bounded.
  have hi (g : State) : Integrable (fun ω => b (jointS M S (ω, g)))
      (sampleProbability M) :=
    ⟨(hm.comp measurable_prodMk_right).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall (fun ω => hC _))⟩
  refine ⟨hi, hm.stronglyMeasurable.integral_prod_left'.measurable, C, ?_⟩
  intro g
  simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
    mul_one] using norm_integral_le_of_norm_le_const
      (μ := sampleProbability M) (f := fun ω => b (jointS M S (ω, g)))
      (C := C) (Eventually.of_forall (fun ω => hC (jointS M S (ω, g))))

/-- `aux78`: the fresh-noise mean of a bounded Borel observation, certified
by section integrability and its defining integral. -/
noncomputable def windowMean (M : SHEModel Ω) (S : ℝ) (b : GammaS S → ℝ)
    (hb : IsBoundedBorelTest b) (g : State) :
    {r : ℝ // Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M) ∧
      r = ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M} :=
  ⟨∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M,
    (window_average_bounded M S b hb).1 g, rfl⟩

/-- `aux78`: the fresh-noise mean has integrable sections and the original integral value. -/
theorem windowMean_spec (M : SHEModel Ω) (S : ℝ) (b : GammaS S → ℝ)
    (hb : IsBoundedBorelTest b) (g : State) :
    Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M) ∧
      (windowMean M S b hb g).1 = ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M :=
  (windowMean M S b hb g).2

/-- `aux78`: a bounded fresh-window response belongs to L² under the initial law. -/
theorem fresh_window_memLp (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (S : ℝ) (b : GammaS S → ℝ)
    (hb : IsBoundedBorelTest b) :
    (∀ g, Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    MemLp (fun g : State => ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M) 2 P := by
  -- Fresh-noise integration preserves measurability and the uniform bound.
  obtain ⟨hs, hm, C, hC⟩ := window_average_bounded M S b hb
  exact ⟨hs, MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)⟩

/-- `aux78`: the mean of the fresh-window response is the extension's test mean;
all noise, initial-state and extension integrals are integrable. -/
theorem fresh_window_mean (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (S : ℝ) (b : GammaS S → ℝ) (hb : IsBoundedBorelTest b) :
    (∀ g, Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    Integrable (fun g : State => ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M) P ∧
    Integrable (fun p => b (restrictS S p)) Q ∧
    (∫ g, (∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M) ∂P) =
      ∫ p, b (restrictS S p) ∂Q := by
  let := (sample_probability_provider M).2.1
  let := hQ.1
  obtain ⟨hsections, hmean⟩ := window_average_bounded M S b hb
  obtain ⟨C, hC⟩ := hb.2
  have hJ := (measurable_jointS M S)
  have hR := (continuous_restrictS S).measurable
  -- Bounded tests and their fresh responses have finite integrals.
  have hprod : Integrable (fun z : Sample M × State => b (jointS M S z))
      ((sampleProbability M).prod P) :=
    ⟨(hb.1.comp hJ).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall (fun z => hC _))⟩
  have hglobal : Integrable (fun p => b (restrictS S p)) Q :=
    ⟨(hb.1.comp hR).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall (fun p => hC _))⟩
  obtain ⟨D, hD⟩ := hmean.2
  have hi : Integrable (fun g : State => ∫ ω, b (jointS M S (ω, g))
      ∂sampleProbability M) P :=
    ⟨hmean.1.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall hD)⟩
  refine ⟨hsections, hi, hglobal, ?_⟩
  -- Fubini and the prescribed restriction law identify the two means.
  rw [← integral_prod_symm _ hprod]
  rw [← integral_map hJ.aemeasurable hb.1.aestronglyMeasurable]
  change (∫ p, b p ∂pS M P S) = _
  rw [← hQ.2 S, integral_map hR.aemeasurable hb.1.aestronglyMeasurable]

end KPZErgodicity.AppendixCExtension
