module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Bounded-test conditional laws, composite products and disintegration. -/

@[expose] public section

namespace RandomDynamicalSystems

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The conditional probabilities `ρ_ω` given the base, characterized by `skew`.
No particular version is selected. Every displayed real integral includes integrability. -/
def is_conditional_law
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : MeasureTheory.Measure Ω}
    (ρ : Measure (Ω × X)) (μ : Ω → ProbabilityMeasure X) : Prop :=
  Measurable μ ∧ ∀ Ψ : Ω × X → ℝ, Measurable Ψ →
    (∃ C : ℝ, ∀ z, |Ψ z| ≤ C) →
    Integrable Ψ ρ ∧
    (∀ ω, Integrable (fun x => Ψ (ω, x)) (μ ω : Measure X)) ∧
    Integrable (fun ω => ∫ x, Ψ (ω, x) ∂(μ ω : Measure X)) 𝔓 ∧
    (∫ z, Ψ z ∂ρ) = ∫ ω, (∫ x, Ψ (ω, x) ∂(μ ω : Measure X)) ∂𝔓


/-- `skew`: the measurable family of probabilities viewed as a Markov kernel. -/
def conditionalKernel {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) : Kernel Ω X :=
  ⟨fun ω => (μ ω : Measure X), measurable_subtype_coe.comp hμ⟩

instance {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) :
    IsMarkovKernel (conditionalKernel μ hμ) := ⟨fun ω => (μ ω).prop⟩

/-- `skew`: the composite product satisfies the bounded Borel integral characterization. -/
theorem is_conditional_law_compProd
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (𝔓 : Measure Ω) [IsProbabilityMeasure 𝔓]
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable μ) :
    is_conditional_law (𝔓 := 𝔓) (𝔓 ⊗ₘ conditionalKernel μ hμ) μ := by
  refine ⟨hμ, ?_⟩
  intro Ψ hΨ hbounded
  obtain ⟨C, hC⟩ := hbounded
  -- Bounded tests are integrable on the joint law and every fiber.
  have hnorm : ∀ z, ‖Ψ z‖ ≤ C := fun z => (Real.norm_eq_abs _) ▸ hC z
  have hi : Integrable Ψ (𝔓 ⊗ₘ conditionalKernel μ hμ) :=
    Integrable.of_bound hΨ.aestronglyMeasurable C (ae_of_all _ hnorm)
  have hfiber : ∀ ω, Integrable (fun x => Ψ (ω, x)) (μ ω : Measure X) := by
    intro ω
    exact Integrable.of_bound (hΨ.comp measurable_prodMk_left).aestronglyMeasurable C
      (ae_of_all _ fun x => hnorm (ω, x))
  -- Kernel integration is measurable and retains the same uniform bound.
  have hm : StronglyMeasurable (fun ω => ∫ x, Ψ (ω, x) ∂(μ ω : Measure X)) :=
    hΨ.stronglyMeasurable.integral_kernel_prod_right' (κ := conditionalKernel μ hμ)
  have hinner : Integrable (fun ω => ∫ x, Ψ (ω, x) ∂(μ ω : Measure X)) 𝔓 := by
    apply Integrable.of_bound hm.aestronglyMeasurable C
    apply ae_of_all
    intro ω
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (μ ω : Measure X))
        (ae_of_all _ fun x => hnorm (ω, x)))
  -- Fubini for the composite product gives the characterization.
  exact ⟨hi, hfiber, hinner, Measure.integral_compProd hi⟩

/-- `skew`: bounded Borel tests determine a finite joint law. -/
theorem eq_compProd_of_is_conditional_law
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {ρ : Measure (Ω × X)} [IsFiniteMeasure ρ]
    {μ : Ω → ProbabilityMeasure X} (h : is_conditional_law (𝔓 := 𝔓) ρ μ) :
    ρ = 𝔓 ⊗ₘ conditionalKernel μ h.1 := by
  have hc := is_conditional_law_compProd 𝔓 μ h.1
  -- Indicator tests identify all measurable set masses.
  ext s hs
  have hm : Measurable (s.indicator (fun _ : Ω × X => (1 : ℝ))) :=
    measurable_const.indicator hs
  have hb : ∃ C : ℝ, ∀ z, |s.indicator (fun _ : Ω × X => (1 : ℝ)) z| ≤ C := by
    refine ⟨1, ?_⟩
    intro z
    by_cases hz : z ∈ s <;> simp [hz]
  have heq := (h.2 _ hm hb).2.2.2.trans (hc.2 _ hm hb).2.2.2.symm
  rw [integral_indicator_const (1 : ℝ) hs, integral_indicator_const (1 : ℝ) hs] at heq
  simp only [smul_eq_mul, mul_one] at heq
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp heq


/-- `app:RDS`: disintegration over the base exists and is unique as a whole measure almost surely. -/
theorem conditional_law_exists_ae_unique
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    (ρ : Measure (Ω × X))
    (hρ : IsProbabilityMeasure ρ) (hbase : ρ.map Prod.fst = 𝔓) :
    ∃ μ : Ω → ProbabilityMeasure X, is_conditional_law (𝔓 := 𝔓) ρ μ ∧
      ∀ ν : Ω → ProbabilityMeasure X, is_conditional_law (𝔓 := 𝔓) ρ ν →
        μ =ᵐ[𝔓] ν := by
  let := hρ
  -- Disintegrate the joint law over its first coordinate.
  let μ : Ω → ProbabilityMeasure X := fun ω => ⟨ρ.condKernel ω, inferInstance⟩
  have hm : Measurable μ := ρ.condKernel.measurable.subtype_mk
  have hfst : ρ.fst = 𝔓 := hbase
  have hprod : ρ = 𝔓 ⊗ₘ conditionalKernel μ hm := by
    rw [← hfst]
    exact (ρ.disintegrate ρ.condKernel).symm
  have hμ : is_conditional_law (𝔓 := 𝔓) ρ μ :=
    hprod.symm ▸ is_conditional_law_compProd 𝔓 μ hm
  refine ⟨μ, hμ, ?_⟩
  -- Uniqueness of disintegration gives one event for equality of whole measures.
  intro ν hν
  have hνprod : ρ = ρ.fst ⊗ₘ conditionalKernel ν hν.1 := by
    rw [hfst]
    exact eq_compProd_of_is_conditional_law hν
  have heq := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd
    (conditionalKernel ν hν.1) hνprod
  rw [hfst] at heq
  filter_upwards [heq] with ω hω
  exact ProbabilityMeasure.toMeasure_injective hω.symm


/-- `E1.iv`: averaging the conditional kernel recovers the prescribed state marginal. -/
theorem conditional_kernel_mean
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {ρ : Measure (Ω × X)} [IsFiniteMeasure ρ]
    (μ : Ω → ProbabilityMeasure X) (hμ : is_conditional_law (𝔓 := 𝔓) ρ μ)
    (P : ProbabilityMeasure X) (hP : ρ.map Prod.snd = (P : Measure X)) :
    ∀ A, MeasurableSet A → ∫⁻ ω, (μ ω : Measure X) A ∂𝔓 = (P : Measure X) A := by
  intro A hA
  rw [← hP, Measure.map_apply measurable_snd hA,
    eq_compProd_of_is_conditional_law hμ,
    Measure.compProd_apply (measurable_snd hA)]
  rfl

end RandomDynamicalSystems

end
