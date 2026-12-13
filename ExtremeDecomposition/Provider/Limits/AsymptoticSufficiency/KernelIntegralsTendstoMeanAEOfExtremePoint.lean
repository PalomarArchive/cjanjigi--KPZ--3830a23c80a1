module

public import ExtremeDecomposition.Frozen.Core.Barycentre.ExtremePoints
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.IsAsymptoticallyHSufficient
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.KernelIntegralsTendstoMeanAE
public import ExtremeDecomposition.Proofs.TraceKernelLaw
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- Dynkin §4.4, (4.4): an asymptotically H-sufficient sequence converges
almost surely to the mean of each bounded test under an extreme law. -/
theorem kernelIntegralsTendstoMeanAE_of_extremePoint_provider {Ω : Type*}
    [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (Qn : ℕ → MarkovKernel Ω)
    (hQn : IsAsymptoticallyHSufficient M Qn)
    (P : ProbabilityMeasure Ω) (hP : P ∈ extremePoints M)
    (f : Ω → ℝ) (hf : IsBoundedMeasurable m f) :
    KernelIntegralsTendstoMeanAE Qn P f := by
  obtain ⟨hPM, hextreme⟩ := hP
  obtain ⟨Q, ⟨⟨m₀, hstat⟩, hrows⟩, hlim⟩ := hQn
  let : MeasurableSpace Ω := m
  let : IsMarkovKernel Q.val := Q.property
  have hcond := (sufficientStatisticFor_iff_commonConditionalKernel_provider M m₀ Q).1 hstat
  -- The trace row law has the mixture as its barycentre, by (3.3) and (3.12).
  obtain ⟨μ, R, hlaw, hbar, hbind⟩ := exists_kernelLaw_bind M Q P (hrows P hPM)
  -- Integrating the conditional probabilities identifies that mixture with P.
  have hRP : R = P := by
    apply Subtype.ext
    apply Measure.ext
    intro A hA
    have hreal : ((R : Measure Ω) A).toReal = ((P : Measure Ω) A).toReal := by
      calc
        ((R : Measure Ω) A).toReal =
            ∫ ω, (Q.val ω A).toReal ∂(P : Measure Ω) := by
          rw [hbind, Measure.bind_apply hA Q.val.aemeasurable,
            integral_toReal (Q.val.measurable_coe hA).aemeasurable
              (ae_of_all _ (fun ω => measure_lt_top (Q.val ω) A))]
        _ = ∫ ω, (P : Measure Ω)[A.indicator (fun _ : Ω => (1 : ℝ)) | m₀] ω
            ∂(P : Measure Ω) := integral_congr_ae (hcond.2 P hPM A hA).2.symm
        _ = ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω ∂(P : Measure Ω) :=
          integral_condExp hcond.1
        _ = ((P : Measure Ω) A).toReal := by
          rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
          rfl
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (R : Measure Ω) A)
      (measure_ne_top (P : Measure Ω) A)).1 hreal
  -- Step 6° of Theorem 3.1 makes the trace law Dirac.
  have hdirac : (μ : Measure M) = Measure.dirac (⟨P, hPM⟩ : M) :=
    hextreme μ (hRP ▸ hbar)
  -- Use just this test's measurable evaluation event; no separator is needed.
  let K : Kernel M Ω := ⟨fun S => (S.val : Measure Ω),
    measurable_subtype_coe.comp measurable_subtype_coe⟩
  let Γ : Set M := {S | ∫ x, f x ∂(S.val : Measure Ω) = ∫ x, f x ∂(P : Measure Ω)}
  have hΓ : MeasurableSet Γ :=
    measurableSet_eq_fun (hf.1.stronglyMeasurable.integral_kernel (κ := K)).measurable
      measurable_const
  have hfull : ∀ᵐ ω ∂(P : Measure Ω),
      ∃ S : M, S ∈ Γ ∧ kernelRow Q ω = S.val := by
    apply (mem_ae_iff_prob_eq_one₀ (hlaw Γ hΓ).1).2
    rw [← (hlaw Γ hΓ).2, hdirac, Measure.dirac_apply' _ hΓ,
      Set.indicator_of_mem (show (⟨P, hPM⟩ : M) ∈ Γ from rfl)]
    rfl
  have hmean : ∀ᵐ ω ∂(P : Measure Ω),
      ∫ x, f x ∂(Q.val ω) = ∫ x, f x ∂(P : Measure Ω) := by
    filter_upwards [hfull] with ω hω
    obtain ⟨S, hS, hrow⟩ := hω
    change ∫ x, f x ∂(kernelRow Q ω : Measure Ω) = _
    rw [hrow]
    exact hS
  -- Apply (4.1) to the same limiting kernel and identify its test value.
  obtain ⟨Qnf, Qf, hQnf, hQf, htendsto⟩ := hlim P hPM f hf
  obtain ⟨_, _, hconditional⟩ := hstat.2 f hf
  refine ⟨hf.1, (hconditional P hPM).1, ?_⟩
  filter_upwards [htendsto, hmean] with ω hω hmeanω
  refine ⟨fun n => (hQnf n ω).1, ?_⟩
  have hvalue : Qf ω = ∫ x, f x ∂(P : Measure Ω) := (hQf ω).2.trans hmeanω
  rw [← hvalue]
  exact hω.congr (fun n => (hQnf n ω).2)

end ExtremeDecomposition

end
