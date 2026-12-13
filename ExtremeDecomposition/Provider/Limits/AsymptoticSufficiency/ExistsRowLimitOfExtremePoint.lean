module

public import ExtremeDecomposition.Provider.Limits.AsymptoticSufficiency.KernelIntegralsTendstoMeanAEOfExtremePoint
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoOnFamily

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §4.4, final remark: every extreme law is the limit of a sequence
of rows at one point, when convergence is tested on a countable bounded family. -/
theorem exists_row_limit_of_extremePoint_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω)
    (hQn : IsAsymptoticallyHSufficient M Qn) (W : Set (Ω → ℝ))
    (hW : W.Countable) (hWmeas : ∀ f ∈ W, IsBoundedMeasurable m f)
    (P : ProbabilityMeasure Ω) (hP : P ∈ extremePoints M) :
    ∃ ω : Ω, TendstoOnFamily W (fun n => kernelRow (Qn n) ω) P := by
  -- Formula (4.4) gives a full convergence event for each test.
  have htest : ∀ f ∈ W, ∀ᵐ ω ∂(P : Measure Ω),
      (∀ n : ℕ, Integrable f ((Qn n).val ω)) ∧
      Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop
        (𝓝 (∫ x, f x ∂(P : Measure Ω))) := by
    intro f hf
    exact (kernelIntegralsTendstoMeanAE_of_extremePoint_provider M Qn hQn P hP
      f (hWmeas f hf)).2.2
  -- Countability makes the simultaneous convergence event full.
  have hall := (ae_ball_iff hW).2 htest
  -- A full event under a probability law contains a point.
  obtain ⟨ω, hω⟩ := hall.exists
  refine ⟨ω, fun f hf => ?_⟩
  exact ⟨(hω f hf).1,
    (kernelIntegralsTendstoMeanAE_of_extremePoint_provider M Qn hQn P hP
      f (hWmeas f hf)).2.1, (hω f hf).2⟩

end ExtremeDecomposition

end
