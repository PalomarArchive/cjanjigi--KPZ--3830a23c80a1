module

public import ExtremeDecomposition.Provider.Core.Decomposition.DecompositionWithCommonKernel
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel
public import ExtremeDecomposition.Provider.Core.KernelInvariance.IsSufficientStatisticOfEquivalentOperator
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsHSufficientStatistic
public import ExtremeDecomposition.Frozen.Core.Held.HasCommonFullSetOfRowsInClass
public import ExtremeDecomposition.Proofs.AveragingInvariantFieldAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.3, step 1°: on a common measurable full set, patch an
H-sufficient statistic to extreme rows so that the averaging identity (3.21)
holds everywhere. The common full set and nonemptiness are the Q6 repair. -/
theorem exists_patched_averaging_statistic {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (ProbabilityMeasure Ω)) (hsep : IsSeparableClass M) (hne : M.Nonempty)
    (Q : MarkovKernel Ω) (hQ : IsHSufficientStatistic M Q)
    (hfull : HasCommonFullSetOfRowsInClass M Q) :
    ∃ R : MarkovKernel Ω, IsHSufficientStatistic M R ∧ HasAveragingProperty R ∧
      ∀ ω, kernelRow R ω ∈ M := by
  classical
  let : IsMarkovKernel Q.val := Q.property
  obtain ⟨m₀, hstat⟩ := hQ.1
  let : MeasurableSpace Ω := m
  have hcond := (sufficientStatisticFor_iff_commonConditionalKernel_provider M m₀ Q).mp hstat
  have hdec := decomposition_with_common_kernel_provider M m₀ Q hsep hcond hQ.2
  -- Lift the measurable extreme trace to the ambient space of probability laws.
  obtain ⟨B, hB, htrace⟩ := MeasurableSpace.measurableSet_comap.mp hdec.1
  have hBext (P : ProbabilityMeasure Ω) (hP : P ∈ M) :
      P ∈ B ↔ P ∈ extremePoints M := by
    change (⟨P, hP⟩ : M) ∈ Subtype.val ⁻¹' B ↔ _
    rw [htrace]
    rfl
  have hrow : Measurable (kernelRow Q) := Q.val.measurable.subtype_mk
  obtain ⟨E, hE, hnull, hEM⟩ := hfull
  let D := E ∩ kernelRow Q ⁻¹' B
  have hD : MeasurableSet D := hE.inter (hrow hB)
  have hDext : ∀ ω ∈ D, kernelRow Q ω ∈ extremePoints M :=
    fun ω hω => (hBext _ (hEM ω hω.1)).mp hω.2
  -- The representation (3.3) concentrated on extreme laws makes D common full.
  have hDfull : ∀ P ∈ M, ∀ᵐ ω ∂(P : Measure Ω), ω ∈ D := by
    intro P hP
    obtain ⟨μ, _, hμext, hμlaw, _⟩ := hdec.2.2.1 ⟨P, hP⟩
    have hlaw := hμlaw _ hdec.1
    have hfulltrace := (mem_ae_iff_prob_eq_one₀ hlaw.1).mpr
      (hlaw.2.symm.trans ((mem_ae_iff_prob_eq_one hdec.1).mp hμext))
    have hEfull : ∀ᵐ ω ∂(P : Measure Ω), ω ∈ E :=
      (ae_iff).mpr (hnull.2 P hP)
    filter_upwards [hEfull, hfulltrace] with ω hω hωext
    obtain ⟨S, hS, hQS⟩ := hωext
    exact ⟨hω, (hBext _ (hEM ω hω)).mpr (hQS ▸ hS)⟩
  -- A probability in the nonempty class supplies the fixed good point.
  obtain ⟨P, hP⟩ := hne
  obtain ⟨ω₀, hω₀⟩ := (hDfull P hP).exists
  let R : MarkovKernel Ω :=
    ⟨Kernel.piecewise hD Q.val (Kernel.const Ω (Q.val ω₀)), inferInstance⟩
  have hRon (ω : Ω) (hω : ω ∈ D) : R.val ω = Q.val ω := by
    exact ite_eq_left hω
  have hRoff (ω : Ω) (hω : ω ∉ D) : R.val ω = Q.val ω₀ := by
    exact ite_eq_right hω
  have hRext : ∀ ω, kernelRow R ω ∈ extremePoints M := by
    intro ω
    by_cases hω : ω ∈ D
    · have heq : kernelRow R ω = kernelRow Q ω := Subtype.ext (hRon ω hω)
      exact heq ▸ hDext ω hω
    · have heq : kernelRow R ω = kernelRow Q ω₀ := Subtype.ext (hRoff ω hω)
      exact heq ▸ hDext ω₀ hω₀
  have hRM : ∀ ω, kernelRow R ω ∈ M := fun ω => (hRext ω).1
  have hReq : ∀ P ∈ M, ∀ᵐ ω ∂(P : Measure Ω), R.val ω = Q.val ω := by
    intro P hP
    exact (hDfull P hP).mono (fun ω hω => hRon ω hω)
  -- The patch is M-equivalent to Q, preserving the sufficient statistic.
  have hequiv : AreMEquivalentOperators M Q R := by
    intro f hf
    refine ⟨(fun ω => ∫ x, f x ∂Q.val ω), (fun ω => ∫ x, f x ∂R.val ω),
      (fun ω => ⟨hf.integrable _, rfl⟩), ?_, ?_⟩
    · let : IsMarkovKernel R.val := R.property
      exact fun ω => ⟨hf.integrable _, rfl⟩
    · intro P hP
      exact (hReq P hP).mono (fun ω hω => by dsimp only; rw [hω])
  have hRstat : IsHSufficientStatistic M R :=
    ⟨IsSufficientStatistic.of_equivalentOperator_provider M Q R hQ.1 hequiv,
      fun P _ => ae_of_all _ hRM⟩
  refine ⟨R, hRstat, ?_, hRM⟩
  let : IsMarkovKernel R.val := R.property
  -- Apply (3.4) under each extreme patched row, including the fallback row.
  have hconstant (ω : Ω) : ∀ᵐ x ∂(R.val ω), R.val x = R.val ω := by
    have hext := (hdec.2.2.2 (kernelRow R ω) (hRM ω)).mp (hRext ω)
    filter_upwards [hext, hReq (kernelRow R ω) (hRM ω)] with x hx hRx
    exact hRx.trans (congrArg Subtype.val hx)
  intro f g hf hg
  let Rf := fun ω => ∫ x, f x ∂R.val ω
  let Rg := fun ω => ∫ x, g x ∂R.val ω
  have hRg : IsBoundedMeasurable (inferInstance : MeasurableSpace Ω) Rg :=
    (isBoundedMeasurable_kernel_integral R hg).2
  refine ⟨Rf, Rg, (fun ω => ∫ x, f x * Rg x ∂R.val ω),
    (fun ω => ⟨hf.integrable _, rfl⟩), (fun ω => ⟨hg.integrable _, rfl⟩),
    (fun ω => ⟨(hf.mul hRg).integrable _, rfl⟩), ?_⟩
  -- Constancy of Rg under its own row gives Dynkin's integral calculation (3.21).
  intro ω
  calc
    (∫ x, f x * Rg x ∂R.val ω) = ∫ x, f x * Rg ω ∂R.val ω := by
      apply integral_congr_ae
      exact (hconstant ω).mono (fun x hx => by dsimp [Rg]; rw [hx])
    _ = Rf ω * Rg ω := integral_mul_const _ _

end ExtremeDecomposition

end
