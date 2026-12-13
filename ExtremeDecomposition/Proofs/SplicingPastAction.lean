module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsSplicingKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.PastLE
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import ExtremeDecomposition.Proofs.AveragingInvariantFieldAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

variable {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ t, MeasurableSpace (E t)]

private theorem past_coordinate_measurable (s t : S) (ht : t ≤ s) :
    @Measurable (ProcessPath E) (E t) (pastLE E s) inferInstance (fun ω => ω t) := by
  exact (comap_measurable (processCoordinate t)).mono
    (le_iSup (fun u : Iic s => MeasurableSpace.comap (processCoordinate u.val) inferInstance)
      ⟨t, ht⟩) le_rfl

private theorem past_le (s : S) : pastLE E s ≤ (inferInstance : MeasurableSpace (ProcessPath E)) := by
  refine iSup_le fun t => ?_
  exact (measurable_pi_apply t.val).comap_le

private theorem splice_measurable (s : S) (ω : ProcessPath E) :
    Measurable (spliceFuture s ω) := by
  apply Measurable.of_eval
  intro t
  by_cases h : s < t
  · simpa only [spliceFuture, dite_eq_left h] using (measurable_pi_apply (⟨t, h⟩ : Ioi s))
  · simpa only [spliceFuture, dite_eq_right h] using
      (measurable_const : Measurable (fun _ : FuturePath E s => ω t))

private theorem past_test_splice (s : S) {f : ProcessPath E → ℝ}
    (hf : @Measurable _ _ (pastLE E s) inferInstance f)
    (ω : ProcessPath E) (y : FuturePath E s) : f (spliceFuture s ω y) = f ω := by
  -- The past field is the pullback along restriction to the past coordinates.
  let r : ProcessPath E → ((t : Iic s) → E t.val) := fun z t => z t.val
  have hm : pastLE E s ≤ MeasurableSpace.comap r inferInstance := by
    refine iSup_le fun t => ?_
    exact ((measurable_pi_apply t).comp (comap_measurable r)).comap_le
  have hfactor := (hf.mono hm le_rfl).factorsThrough
  apply hfactor
  funext t
  exact dite_eq_right (not_lt_of_ge t.property)

/-- Dynkin (9.3) sends bounded tests to past-measurable tests (5.1.C), and fixes
bounded tests already measurable for the past (5.1.D). -/
theorem splicing_action_on_past
    (p : TransitionKernels E) (s : S) (pi : MarkovKernel (ProcessPath E))
    (hpi : IsSplicingKernel p s pi) (Q : Kernel (E s) (FuturePath E s))
    (hQ : ∀ x : E s, ∃ μ : ProbabilityMeasure (FuturePath E s),
      IsFutureLaw p s x μ ∧ Q x = (μ : Measure (FuturePath E s)))
    (huniq : ∀ x : E s, ∃! μ : ProbabilityMeasure (FuturePath E s), IsFutureLaw p s x μ) :
    (∀ f : ProcessPath E → ℝ,
      IsBoundedMeasurable (inferInstance : MeasurableSpace (ProcessPath E)) f →
      ∃ Pf, KernelActsOnFunction pi f Pf ∧ IsBoundedMeasurable (pastLE E s) Pf) ∧
    (∀ f : ProcessPath E → ℝ, IsBoundedMeasurable (pastLE E s) f →
      KernelActsOnFunction pi f f) := by
  let : IsMarkovKernel pi.val := pi.property
  -- Uniqueness identifies the supplied measurable future kernel with every splicing row.
  have hrow (ω : ProcessPath E) :
      pi.val ω = (Q (ω s)).map (spliceFuture s ω) := by
    obtain ⟨μ, hμ, hrow⟩ := hpi ω
    obtain ⟨ν, hν, hQν⟩ := hQ (ω s)
    have heq : μ = ν := (huniq (ω s)).unique hμ hν
    simpa only [hQν, heq] using hrow
  have hprob (x : E s) : IsProbabilityMeasure (Q x) := by
    obtain ⟨μ, _, hμ⟩ := hQ x
    rw [hμ]
    infer_instance
  constructor
  · intro f hf
    -- Formula (9.3) is a parameter integral with the past field on its input.
    let K : @Kernel (ProcessPath E) (FuturePath E s) (pastLE E s) inferInstance :=
      Q.comap (fun ω => ω s) (past_coordinate_measurable s s le_rfl)
    let Pf : ProcessPath E → ℝ := fun ω => ∫ y, f (spliceFuture s ω y) ∂K ω
    have hKprob : @IsMarkovKernel _ _ (pastLE E s) inferInstance K :=
      ⟨fun ω => hprob (ω s)⟩
    have hsplice : @Measurable ((ProcessPath E) × FuturePath E s) (ProcessPath E)
        (@MeasurableSpace.prod _ _ (pastLE E s) inferInstance) MeasurableSpace.pi
        (fun z => spliceFuture s z.1 z.2) := by
      apply @Measurable.of_eval _ _ E ((pastLE E s).prod inferInstance) _
      intro t
      by_cases h : s < t
      · simp only [spliceFuture, dite_eq_left h]
        exact (measurable_pi_apply (⟨t, h⟩ : Ioi s)).comp
          (@measurable_snd (ProcessPath E) (FuturePath E s) (pastLE E s) _)
      · simp only [spliceFuture, dite_eq_right h]
        exact (past_coordinate_measurable s t (le_of_not_gt h)).comp
          (@measurable_fst (ProcessPath E) (FuturePath E s) (pastLE E s) _)
    have hPf : @Measurable _ ℝ (pastLE E s) inferInstance Pf := by
      let : MeasurableSpace (ProcessPath E) := (pastLE E s)
      let : IsMarkovKernel K := hKprob
      exact ((hf.1.comp hsplice).stronglyMeasurable.integral_kernel_prod_right'
        (κ := K)).measurable
    have haction : KernelActsOnFunction pi f Pf := by
      intro ω
      refine ⟨hf.integrable (pi.val ω), ?_⟩
      rw [hrow ω, integral_map (splice_measurable s ω).aemeasurable
        hf.1.aestronglyMeasurable]
      rfl
    -- Probability integration preserves the uniform bound of the test.
    refine ⟨Pf, haction, hPf, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    refine ⟨C, fun ω => ?_⟩
    rw [(haction ω).2]
    have hb := norm_integral_le_of_norm_le_const (μ := pi.val ω)
      (Eventually.of_forall fun z => (Real.norm_eq_abs (f z)).symm ▸ hC z)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hb
  · intro f hf
    have hfFull : IsBoundedMeasurable inferInstance f :=
      ⟨hf.1.mono (past_le s) le_rfl, hf.2⟩
    intro ω
    -- Splicing fixes all past coordinates, hence every past-measurable test.
    have hfixed (y : FuturePath E s) : f (spliceFuture s ω y) = f ω :=
      past_test_splice s hf.1 ω y
    let := hprob (ω s)
    refine ⟨hfFull.integrable (pi.val ω), ?_⟩
    rw [hrow ω, integral_map (splice_measurable s ω).aemeasurable
      hfFull.1.aestronglyMeasurable]
    simp only [hfixed, integral_const, probReal_univ, one_smul]

end ExtremeDecomposition

end
