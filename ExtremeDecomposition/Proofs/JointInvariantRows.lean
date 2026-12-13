module

public import ExtremeDecomposition.Proofs.ConditionalInvariantRows
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.4: joint measurability of the action gives one conull set
of conditional rows that are invariant for almost every parameter. -/
theorem ae_ae_invariant_rows_of_joint_action {Ω T : Type*} [m : MeasurableSpace Ω]
    [mT : MeasurableSpace T] [MeasurableSpace.CountablyGenerated Ω]
    («λ» : Measure T) [SigmaFinite «λ»] (M : Set (ProbabilityMeasure Ω))
    (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m) (V : T → @MarkovKernel Ω m)
    (hQ : @IsSufficientStatisticFor Ω m M m₀ Q) (P : @ProbabilityMeasure Ω m) (hP : P ∈ M)
    (hV : ∀ t : T, @PreservesConditionalExpectations Ω m m₀ P (V t))
    (hjoint : ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      ∃ Vf : T → Ω → ℝ, (∀ t, @KernelActsOnFunction Ω m (V t) f (Vf t)) ∧
        @Measurable (T × Ω) ℝ (@Prod.instMeasurableSpace T Ω mT m) _
          (fun p : T × Ω => Vf p.1 p.2)) :
    ∀ᵐ ω ∂(P : @Measure Ω m), ∀ᵐ t ∂«λ»,
      @IsInvariantMeasure Ω m (V t) (@kernelRow Ω m Q ω) := by
  let : MeasurableSpace Ω := m
  classical
  let : IsMarkovKernel Q.val := Q.property
  obtain ⟨C, hcount, hmeas, hsep⟩ :=
    all_probabilities_isSeparableClass_provider (Ω := Ω)
  -- Joint action on indicators gives jointly measurable event evaluations.
  have heval : ∀ A ∈ C,
      Measurable (fun p : T × Ω => (V p.1).val p.2 A) := by
    intro A hA
    have hAm := hmeas A hA
    let f : Ω → ℝ := A.indicator (fun _ => 1)
    have hf : IsBoundedMeasurable m f := by
      refine ⟨measurable_const.indicator hAm, 1, ?_⟩
      intro x
      by_cases hx : x ∈ A <;> simp [f, hx]
    obtain ⟨Vf, hVf, hVfm⟩ := hjoint f hf
    have heq (t : T) (x : Ω) : ENNReal.ofReal (Vf t x) = (V t).val x A := by
      let : IsMarkovKernel (V t).val := (V t).property
      rw [(hVf t x).2]
      change ENNReal.ofReal (∫ y, A.indicator 1 y ∂(V t).val x) = _
      rw [integral_indicator_one hAm, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hfun : (fun p : T × Ω => ENNReal.ofReal (Vf p.1 p.2)) =
        (fun p : T × Ω => (V p.1).val p.2 A) :=
      funext (fun p => heq p.1 p.2)
    rw [← hfun]
    exact hVfm.ennreal_ofReal
  -- Parameterized integration makes the countable row-equality event measurable.
  have hint : ∀ A ∈ C,
      Measurable (fun p : T × Ω => ∫⁻ y, (V p.1).val y A ∂Q.val p.2) := by
    intro A hA
    have h : Measurable (fun z : (T × Ω) × Ω => (V z.1.1).val z.2 A) :=
      (heval A hA).comp (measurable_fst.fst.prodMk measurable_snd)
    exact h.lintegral_kernel_prod_right' (κ := Q.val.comap Prod.snd measurable_snd)
  let D : T → Ω → Prop := fun t ω =>
    ∀ A ∈ C, Q.val ω A = ∫⁻ y, (V t).val y A ∂Q.val ω
  have hD : MeasurableSet {p : T × Ω | D p.1 p.2} := by
    simp only [D, ofPred_forall]
    exact MeasurableSet.biInter hcount (fun A hA =>
      measurableSet_eq_fun ((Q.val.measurable_coe (hmeas A hA)).comp measurable_snd)
        (hint A hA))
  -- Equation (3.23) gives full sections; Fubini exchanges the a.e. quantifiers.
  have hsections : ∀ᵐ t ∂«λ», ∀ᵐ ω ∂(P : Measure Ω), D t ω := by
    apply ae_of_all
    intro t
    filter_upwards [ae_invariant_rows_of_preservesConditionalExpectations
      M m₀ Q (V t) hQ P hP (hV t)] with ω hω
    exact fun A hA => (hω A (hmeas A hA)).2
  have hswap : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ t ∂«λ», D t ω :=
    (Measure.ae_ae_comm hD).mp hsections
  -- Agreement on the determining events identifies each row with its image.
  filter_upwards [hswap] with ω hω
  filter_upwards [hω] with t ht
  let : IsMarkovKernel (V t).val := (V t).property
  let : IsProbabilityMeasure ((Q.val ω).bind (V t).val) :=
    isProbabilityMeasure_bind (V t).val.aemeasurable
      (ae_of_all _ (fun y => (V t).property.isProbabilityMeasure y))
  let R : ProbabilityMeasure Ω := ⟨(Q.val ω).bind (V t).val, inferInstance⟩
  have hrow : kernelRow Q ω = R := by
    apply hsep (kernelRow Q ω) (mem_univ _) R (mem_univ _)
    intro A hA
    exact (ht A hA).trans (Measure.bind_apply (hmeas A hA) (V t).val.aemeasurable).symm
  intro A hA
  refine ⟨(V t).val.measurable_coe hA, ?_⟩
  exact (congrArg (fun R : ProbabilityMeasure Ω => (R : Measure Ω) A) hrow).trans
    (Measure.bind_apply hA (V t).val.aemeasurable)

end ExtremeDecomposition

end
