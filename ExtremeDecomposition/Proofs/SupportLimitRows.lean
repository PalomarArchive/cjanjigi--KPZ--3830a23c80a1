module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsSupportSystem
public import ExtremeDecomposition.Frozen.Core.Sufficiency.KernelRow
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

private theorem integrable_of_isBoundedMeasurable {Ω : Type*} [m : MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : IsBoundedMeasurable m f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound hf.1.stronglyMeasurable.aestronglyMeasurable C
    (ae_of_all μ fun x => (Real.norm_eq_abs (f x)).symm ▸ hC x)

private theorem measurable_integrals_of_support {Ω : Type*} [m : MeasurableSpace Ω]
    {W : Set (Ω → ℝ)} (hW : IsSupportSystem W) (R : Ω → ProbabilityMeasure Ω)
    (hR : ∀ f ∈ W, Measurable (fun ω => ∫ x, f x ∂(R ω : Measure Ω))) :
    ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      Measurable (fun ω => ∫ x, f x ∂(R ω : Measure Ω)) := by
  -- The class of bounded tests with measurable row moments satisfies 4.2.B.
  let H : Set (Ω → ℝ) := {f | IsBoundedMeasurable m f ∧
    Measurable (fun ω => ∫ x, f x ∂(R ω : Measure Ω))}
  have hWH : W ⊆ H := fun f hf => ⟨hW.2.1 f hf, hR f hf⟩
  have hHadd : ∀ f ∈ H, ∀ g ∈ H, (fun x => f x + g x) ∈ H := by
    intro f hf g hg
    obtain ⟨Cf, hCf⟩ := hf.1.2
    obtain ⟨Cg, hCg⟩ := hg.1.2
    refine ⟨⟨hf.1.1.add hg.1.1, ⟨Cf + Cg, fun x => ?_⟩⟩, ?_⟩
    · exact (abs_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))
    · have heq : (fun ω => ∫ x, (f x + g x) ∂(R ω : Measure Ω)) =
          (fun ω => (∫ x, f x ∂(R ω : Measure Ω)) +
            ∫ x, g x ∂(R ω : Measure Ω)) := by
        funext ω
        exact integral_add (integrable_of_isBoundedMeasurable hf.1 _)
          (integrable_of_isBoundedMeasurable hg.1 _)
      rw [heq]
      exact hf.2.add hg.2
  have hHmul : ∀ (c : ℝ) (f : Ω → ℝ), f ∈ H → (fun x => c * f x) ∈ H := by
    intro c f hf
    obtain ⟨C, hC⟩ := hf.1.2
    refine ⟨⟨measurable_const.mul hf.1.1, ⟨|c| * C, fun x => ?_⟩⟩, ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
    · simp_rw [integral_const_mul]
      exact measurable_const.mul hf.2
  have hHlim : ∀ (f : ℕ → Ω → ℝ) (g : Ω → ℝ),
      (∀ n, f n ∈ H) → TendstoBoundedly f g → g ∈ H := by
    intro f g hf hlim
    obtain ⟨C, hC⟩ := hlim.2
    have hgmeas : Measurable g :=
      measurable_of_tendsto_metrizable (fun n => (hf n).1.1) (tendsto_pi_nhds.2 hlim.1)
    have hgBound : ∀ x, |g x| ≤ C := by
      intro x
      exact le_of_tendsto ((hlim.1 x).abs) (Eventually.of_forall fun n => hC n x)
    refine ⟨⟨hgmeas, ⟨C, hgBound⟩⟩, ?_⟩
    -- Dominated convergence makes this class closed under bounded limits.
    apply measurable_of_tendsto_metrizable (fun n => (hf n).2)
    apply tendsto_pi_nhds.2
    intro ω
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hf n).1.1.stronglyMeasurable.aestronglyMeasurable)
      (integrable_const C)
      (fun n => ae_of_all _ fun x => (Real.norm_eq_abs (f n x)).symm ▸ hC n x)
      (ae_of_all _ hlim.1)
  intro f hf
  exact (hW.2.2.2 H hWH hHadd hHmul hHlim f hf).2

/-- Dynkin's Lemma 4.1: simultaneous convergence of support moments reconstructs a
measurable Markov kernel, with the prescribed row moments on the convergence event. -/
theorem exists_kernel_of_support_limits {Ω : Type*} [MeasurableSpace Ω]
    (W : Set (Ω → ℝ)) (hW : IsSupportSystem W)
    (Qn : ℕ → MarkovKernel Ω) :
    ∃ (D : Set Ω) (Q : MarkovKernel Ω),
      MeasurableSet D ∧
      (∀ ω : Ω, ω ∈ D ↔ ∀ f ∈ W,
        (∀ n : ℕ, Integrable f ((Qn n).val ω)) ∧
        ∃ l : ℝ, Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop (𝓝 l)) ∧
      ∀ ω ∈ D, ∀ f ∈ W,
        (∀ n : ℕ, Integrable f ((Qn n).val ω)) ∧
        Integrable f (Q.val ω) ∧
        Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop
          (𝓝 (∫ x, f x ∂(Q.val ω))) := by
  classical
  have hint : ∀ f ∈ W, ∀ n ω, Integrable f ((Qn n).val ω) := by
    intro f hf n ω
    let := (Qn n).property
    exact integrable_of_isBoundedMeasurable (hW.2.1 f hf) _
  have hmoment : ∀ f ∈ W, ∀ n,
      Measurable (fun ω => ∫ x, f x ∂((Qn n).val ω)) := by
    intro f hf n
    exact (hW.2.1 f hf).1.stronglyMeasurable.integral_kernel.measurable
  -- Countability of W makes its simultaneous convergence event measurable.
  let D : Set Ω := {ω | ∀ f ∈ W,
    (∀ n : ℕ, Integrable f ((Qn n).val ω)) ∧
    ∃ l : ℝ, Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop (𝓝 l)}
  have hD : MeasurableSet D := by
    have heq : D = ⋂ f ∈ W, {ω | ∃ l : ℝ,
        Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop (𝓝 l)} := by
      ext ω
      simp only [D, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h f hf => (h f hf).2, fun h f hf => ⟨fun n => hint f hf n ω, h f hf⟩⟩
    rw [heq]
    exact MeasurableSet.biInter hW.1 fun f hf =>
      measurableSet_exists_tendsto (hmoment f hf)
  -- Apply 4.2.A separately at every point of D (DY-E04 corrects the printed label).
  have hrows : ∀ ω ∈ D, ∃ ν : ProbabilityMeasure Ω, ∀ f ∈ W,
      Integrable f (ν : Measure Ω) ∧
      Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop
        (𝓝 (∫ x, f x ∂(ν : Measure Ω))) := by
    intro ω hω
    let l : (Ω → ℝ) → ℝ := fun f =>
      if hf : f ∈ W then Classical.choose ((hω f hf).2) else 0
    have hl : ∀ f ∈ W, (∀ n, Integrable f (kernelRow (Qn n) ω : Measure Ω)) ∧
        Tendsto (fun n => ∫ x, f x ∂(kernelRow (Qn n) ω : Measure Ω)) atTop (𝓝 (l f)) := by
      intro f hf
      refine ⟨fun n => hint f hf n ω, ?_⟩
      change Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop (𝓝 (l f))
      dsimp only [l]
      rw [dite_eq_left hf]
      exact Classical.choose_spec ((hω f hf).2)
    obtain ⟨ν, hν⟩ := hW.2.2.1 (fun n => kernelRow (Qn n) ω) l hl
    refine ⟨ν, fun f hf => ⟨(hν f hf).1, ?_⟩⟩
    rw [← (hν f hf).2]
    exact (hl f hf).2
  let R : Ω → ProbabilityMeasure Ω := fun ω =>
    if hω : ω ∈ D then Classical.choose (hrows ω hω) else kernelRow (Qn 0) ω
  have hRlim : ∀ ω ∈ D, ∀ f ∈ W,
      Integrable f (R ω : Measure Ω) ∧
      Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop
        (𝓝 (∫ x, f x ∂(R ω : Measure Ω))) := by
    intro ω hω f hf
    simpa only [R, dite_eq_left hω] using Classical.choose_spec (hrows ω hω) f hf
  -- Patch by Q₀ off D; support moments are limits of measurable patched moments.
  have hRmoment : ∀ f ∈ W, Measurable (fun ω => ∫ x, f x ∂(R ω : Measure Ω)) := by
    intro f hf
    apply measurable_of_tendsto_metrizable
      (f := fun n => D.piecewise (fun ω => ∫ x, f x ∂((Qn n).val ω))
        (fun ω => ∫ x, f x ∂((Qn 0).val ω)))
      (fun n => (hmoment f hf n).piecewise hD (hmoment f hf 0))
    apply tendsto_pi_nhds.2
    intro ω
    by_cases hω : ω ∈ D
    · simpa only [piecewise_eq_of_mem D _ _ hω] using (hRlim ω hω f hf).2
    · have hRoff : R ω = kernelRow (Qn 0) ω := dite_eq_right hω
      rw [hRoff]
      simp only [piecewise_eq_of_notMem D _ _ hω]
      exact tendsto_const_nhds
  -- By 4.2.B all bounded moments, hence all event evaluations, are measurable.
  have hRall := measurable_integrals_of_support hW R hRmoment
  have hRmeas : Measurable (fun ω => (R ω : Measure Ω)) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have htest : IsBoundedMeasurable (inferInstance : MeasurableSpace Ω)
        (A.indicator (fun _ => (1 : ℝ))) := by
      refine ⟨measurable_const.indicator hA, ⟨1, fun x => ?_⟩⟩
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, abs_one]
      · rw [indicator_of_notMem hx, abs_zero]
        exact zero_le_one
    have heval : (fun ω => (R ω : Measure Ω) A) =
        (fun ω => ENNReal.ofReal (∫ x, A.indicator (fun _ => (1 : ℝ)) x
          ∂(R ω : Measure Ω))) := by
      funext ω
      rw [integral_indicator hA, integral_const, smul_eq_mul, mul_one,
        Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
        Measure.restrict_apply_univ]
    rw [heval]
    exact (hRall _ htest).ennreal_ofReal
  let K : ProbabilityTheory.Kernel Ω Ω := ⟨fun ω => (R ω : Measure Ω), hRmeas⟩
  have hK : IsMarkovKernel K := ⟨fun ω => (R ω).property⟩
  refine ⟨D, ⟨K, hK⟩, hD, fun _ => Iff.rfl, ?_⟩
  intro ω hω f hf
  exact ⟨fun n => hint f hf n ω, hRlim ω hω f hf⟩

end ExtremeDecomposition

end
