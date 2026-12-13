module

public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian
public import KPZErgodicity.AppendixE.Provider.InvariantIffConditionalCovariance
public import PathLaws.Measure.IndependentKernel
public import PathLaws.Measure.ProbabilityWeakBorel

/-! The state marginal of a Markovian invariant lift is stationary (`1to1`). -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- `1to1`, converse: averaging a past-measurable invariant conditional law gives
an invariant law for the Markov evolution. -/
theorem stationary_of_markovian_invariant_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (ρ : Measure (Ω × X))
    (hρ : D.is_invariant ρ) (hM : is_markovian B ρ)
    (P : ProbabilityMeasure X) (hP : ρ.map Prod.snd = (P : Measure X)) :
    D.is_stationary P := by
  let := hρ.1
  obtain ⟨μ, hμpast, hμ⟩ := hM
  rw [← PathLaws.probabilityMeasure_borel_eq] at hμpast
  let K := conditionalKernel μ hμ.1
  -- The mean conditional law is the prescribed state marginal.
  have hmean := conditional_kernel_mean μ hμ P hP
  have hK (s : Set X) (hs : MeasurableSet s) :
      Measurable[B.pastField] (fun ω => K ω s) :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hμpast)
  have hcov := (invariant_iff_conditional_covariance_provider D ρ hρ.1 hρ.2.1 μ hμ).mp hρ
  intro t ht
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  let f : X → ℝ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hb : ∀ x, |f x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [f, hx]
  have hphi : Measurable (fun z : Ω × X => D.phi t z.1 z.2) :=
    (D.phi_measurable t).mono
      (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
  -- Past–future independence replaces the random input kernel by its mean P.
  have hind := PathLaws.integral_independent_kernel 𝔓 B.pastField (B.slab 0 (t : ℝ))
    (B.slab_le _ _) (B.slab_le _ _)
    (indep_of_indep_of_le_right (B.independent 0)
      (B.slab_mono 0 ⊤ 0 (t : ℝ) le_rfl le_top))
    K hK P hmean (fun z => f (D.phi t z.1 z.2))
    (hf.comp (D.phi_measurable t)) ⟨1, fun z => hb _⟩
  have htest := hμ.2 (fun z : Ω × X => f z.2)
    (hf.comp measurable_snd) ⟨1, fun z => hb _⟩
  -- Average conditional covariance, then use preservation of the base law.
  have havg : (∫ ω, ∫ x, f (D.phi t ω x) ∂(μ ω : Measure X) ∂𝔓) =
      ∫ ω, ∫ x, f x ∂(μ ω : Measure X) ∂𝔓 := by
    calc
      _ = ∫ ω, ∫ x, f x ∂(μ (B.theta (t : ℝ) ω) : Measure X) ∂𝔓 := by
        apply integral_congr_ae
        filter_upwards [hcov t ht] with ω hω
        rw [← hω]
        exact (integral_map (hphi.comp measurable_prodMk_left).aemeasurable
          hf.aestronglyMeasurable).symm
      _ = _ := by
        have hm := (B.measure_preserving (t : ℝ))
        have hi : AEStronglyMeasurable (fun ω => ∫ x, f x ∂(μ ω : Measure X))
            (𝔓.map (B.theta (t : ℝ))) := hm.map_eq.symm ▸ htest.2.2.1.aestronglyMeasurable
        have he := integral_map hm.measurable.aemeasurable hi
        rw [hm.map_eq] at he
        exact he.symm
  have heq : (∫ x, f x ∂(D.evolveLaw t P : Measure X)) = ∫ x, f x ∂(P : Measure X) := by
    calc
      _ = ∫ ω, ∫ x, f (D.phi t ω x) ∂(P : Measure X) ∂𝔓 := by
        change (∫ x, f x ∂((𝔓.prod (P : Measure X)).map
          (fun z : Ω × X => D.phi t z.1 z.2))) = _
        rw [integral_map hphi.aemeasurable hf.aestronglyMeasurable]
        apply integral_prod
        exact Integrable.of_bound (hf.comp hphi).aestronglyMeasurable 1
          (ae_of_all _ fun z => hb _)
      _ = ∫ ω, ∫ x, f (D.phi t ω x) ∂(μ ω : Measure X) ∂𝔓 := hind.2.2.2.symm
      _ = ∫ ω, ∫ x, f x ∂(μ ω : Measure X) ∂𝔓 := havg
      _ = ∫ z, f z.2 ∂ρ := htest.2.2.2.symm
      _ = ∫ x, f x ∂(P : Measure X) := by
        rw [← hP, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  -- Indicator tests identify the probability measures.
  simp only [f, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] at heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

end KPZErgodicity.AppendixE

end
