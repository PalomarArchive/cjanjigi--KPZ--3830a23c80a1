module

public import ExtremeDecomposition.Frozen.Core.Barycentre.IsConvexMeasurableIsomorphism
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnMeasureFrom
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import ExtremeDecomposition.Proofs.AveragingInvariantField
public import ExtremeDecomposition.Proofs.BarycentreBind
public import ExtremeDecomposition.Provider.Core.KernelInvariance.InvariantFieldPreservesConditionalExpectations
public import ExtremeDecomposition.Provider.Core.KernelInvariance.SufficientStatisticForIffCommonConditionalKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ExtremeDecomposition

variable {Ω : Type*} [m : MeasurableSpace Ω]

private theorem bounded_indicator (A : Set Ω) (hA : MeasurableSet A) :
    IsBoundedMeasurable m (A.indicator (fun _ => (1 : ℝ))) := by
  classical
  refine ⟨measurable_const.indicator hA, 1, fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp only [indicator_apply, hx, ↓reduceIte,
    abs_one, abs_zero, zero_le_one, le_refl]

private theorem averaging_row_bind (Q : MarkovKernel Ω) (havg : HasAveragingProperty Q)
    (x : Ω) : (Q.val x).bind Q.val = Q.val x := by
  let : IsMarkovKernel Q.val := Q.property
  have hprob : IsProbabilityMeasure ((Q.val x).bind Q.val) :=
    isProbabilityMeasure_bind Q.val.measurable.aemeasurable
      (Eventually.of_forall fun _ => inferInstance)
  let := hprob
  apply Measure.ext
  intro A hA
  -- Dynkin 4°: put f = 1 in (3.21), then test Q² = Q on the event A.
  obtain ⟨Qone, QA, QQA, hone, hQA, hQQA, heq⟩ :=
    havg (fun _ => 1) (A.indicator (fun _ => 1))
      (isBoundedMeasurable_const 1) (bounded_indicator A hA)
  have honeEq : Qone = fun _ => 1 := hone.unique (kernelActsOnFunction_const Q 1)
  have hAEq : QA = fun y => (Q.val y A).toReal := by
    funext y
    exact (hQA y).2.trans (integral_indicator_one hA)
  have hfixed : (Q.val x A).toReal = ∫ y, (Q.val y A).toReal ∂Q.val x := by
    have h := (hQQA x).2.symm.trans (heq x)
    simpa only [one_mul, honeEq, hAEq] using h.symm
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.bind_apply hA Q.val.measurable.aemeasurable,
    ← integral_toReal (Q.val.measurable_coe hA).aemeasurable
      (Eventually.of_forall fun y => measure_lt_top (Q.val y) A)]
  exact hfixed.symm

private theorem barycentre_lintegral {Ξ : Type*} [MeasurableSpace Ξ]
    (M : Set (ProbabilityMeasure Ξ)) (μ : ProbabilityMeasure M)
    (P : ProbabilityMeasure Ξ) (hP : IsBarycentre M μ P)
    (f : Ξ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(P : Measure Ξ) =
      ∫⁻ R : M, ∫⁻ x, f x ∂(R.val : Measure Ξ) ∂(μ : Measure M) := by
  rw [(isBarycentre_iff_eq_bind_provider M μ P).mp hP]
  exact Measure.lintegral_bind
    (measurable_subtype_coe.comp measurable_subtype_coe).aemeasurable hf.aemeasurable

/-- Dynkin Theorem 3.3, converse, 3°–4°: an averaging operator conditions on
its invariant field, and restriction to that field is an affine measurable
isomorphism on invariant probabilities, with inverse P⁰Q. -/
theorem averaging_invariant_class_isomorphism_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (havg : @HasAveragingProperty Ω m Q) :
    (∃! m₀ : MeasurableSpace Ω, @IsInvariantField Ω m Q m₀) ∧
    ∃ m₀ : MeasurableSpace Ω, @IsInvariantField Ω m Q m₀ ∧
      @IsCommonConditionalKernel Ω m (@invariantMeasures Ω m Q) m₀ Q ∧
      @HasRowsInClass Ω m (@invariantMeasures Ω m Q) Q ∧
      ∃ T : (@invariantMeasures Ω m Q) ≃
          (Set.univ : Set (@ProbabilityMeasure Ω m₀)),
        @IsConvexMeasurableIsomorphism Ω Ω m m₀
          (@invariantMeasures Ω m Q) Set.univ T ∧
        (∀ P : @invariantMeasures Ω m Q, ∀ A : Set Ω, MeasurableSet[m₀] A →
          (T P).val.val A = (P.val : @Measure Ω m) A) ∧
        ∀ P₀ : (Set.univ : Set (@ProbabilityMeasure Ω m₀)),
          @KernelActsOnMeasureFrom Ω m m₀ Q P₀.val (T.symm P₀).val := by
  classical
  let : IsMarkovKernel Q.val := Q.property
  -- Step 3° supplies the invariant field and measurable bounded outputs.
  obtain ⟨m₀, hm₀, hfield, houtputs⟩ :=
    exists_invariantField_with_measurable_action Q havg
  let _ : MeasurableSpace Ω := m
  have hinv : ∀ A : Set Ω, MeasurableSet[m₀] A → IsQInvariant Q A :=
    fun A hA => (hfield A).mp hA
  have hunique : ∃! m₀ : MeasurableSpace Ω, @IsInvariantField Ω m Q m₀ := by
    refine ⟨m₀, hfield, fun m₁ h₁ => ?_⟩
    apply MeasurableSpace.ext
    intro A
    exact (h₁ A).trans (hfield A).symm
  -- Step 4°: Lemma 3.1 and field measurability identify conditional expectations.
  have hstat : IsSufficientStatisticFor (invariantMeasures Q) m₀ Q := by
    refine ⟨hm₀, fun f hf => ?_⟩
    obtain ⟨Qf, hQf, hQfm⟩ := houtputs f hf
    refine ⟨Qf, hQf, fun P hP => ?_⟩
    obtain ⟨Rf, hRf, hfint, hRfint, hce⟩ :=
      (invariantField_preservesConditionalExpectations_provider Q m₀ hm₀ hinv P hP).2 f hf
    have hsame : Rf = Qf := hRf.unique hQf
    subst Rf
    rw [condExp_of_stronglyMeasurable hm₀ hQfm.1.stronglyMeasurable hRfint] at hce
    exact ⟨hfint, hce⟩
  have hcond : IsCommonConditionalKernel (invariantMeasures Q) m₀ Q :=
    (sufficientStatisticFor_iff_commonConditionalKernel_provider _ m₀ Q).mp hstat
  have hidem : ∀ x, (Q.val x).bind Q.val = Q.val x := averaging_row_bind Q havg
  have hrows : HasRowsInClass (invariantMeasures Q) Q := by
    intro P _
    apply Eventually.of_forall
    intro x A hA
    refine ⟨Q.val.measurable_coe hA, ?_⟩
    change Q.val x A = ∫⁻ y, Q.val y A ∂Q.val x
    rw [← Measure.bind_apply hA Q.val.measurable.aemeasurable, hidem x]
  -- The same output measurability makes Q a kernel from the smaller field.
  have heval (A : Set Ω) (hA : MeasurableSet[m] A) :
      @Measurable Ω ℝ≥0∞ m₀ inferInstance (fun x => Q.val x A) := by
    obtain ⟨QA, hQA, hQAm⟩ := houtputs _ (bounded_indicator A hA)
    have hreal : @Measurable Ω ℝ m₀ inferInstance (fun x => (Q.val x A).toReal) := by
      have hsame : QA = fun x => (Q.val x A).toReal := by
        funext x
        exact (hQA x).2.trans (integral_indicator_one hA)
      exact hsame ▸ hQAm.1
    have hsame : (fun x => ENNReal.ofReal ((Q.val x A).toReal)) =
        fun x => Q.val x A := funext fun _ => ENNReal.ofReal_toReal (measure_ne_top _ _)
    rw [← hsame]
    exact ENNReal.measurable_ofReal.comp hreal
  have hQ₀ : @Measurable Ω (@Measure Ω m) m₀ inferInstance Q.val :=
    Measure.measurable_of_measurable_coe _ heval
  let M := invariantMeasures Q
  let N := (Set.univ : Set (@ProbabilityMeasure Ω m₀))
  -- Restriction is pushforward by the identity into the invariant field.
  have hid : @Measurable Ω Ω m m₀ id := measurable_id'' hm₀
  let restriction : M → N := fun P =>
    ⟨@ProbabilityMeasure.map Ω Ω m m₀ P.val id, mem_univ _⟩
  have hrestriction (P : M) (A : Set Ω) (hA : MeasurableSet[m₀] A) :
      ((restriction P).val : @Measure Ω m₀) A = (P.val : Measure Ω) A :=
    Measure.map_apply hid hA
  have hrestrictionMeas : Measurable restriction := by
    apply Measurable.subtype_mk
    apply Measurable.subtype_mk
    exact (Measure.measurable_map id hid).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  -- Extension P⁰Q is a probability, and idempotence makes it invariant.
  have hextProb (P₀ : N) : IsProbabilityMeasure ((P₀.val : @Measure Ω m₀).bind Q.val) :=
    @isProbabilityMeasure_bind Ω Ω m₀ m (P₀.val : @Measure Ω m₀) P₀.val.property Q.val
      hQ₀.aemeasurable (Eventually.of_forall fun _ => inferInstance)
  let extension : N → M := fun P₀ =>
    ⟨⟨(P₀.val : @Measure Ω m₀).bind Q.val, hextProb P₀⟩, by
      intro A hA
      refine ⟨Q.val.measurable_coe hA, ?_⟩
      have hbind : ((P₀.val : @Measure Ω m₀).bind Q.val).bind Q.val =
          (P₀.val : @Measure Ω m₀).bind Q.val := by
        rw [Measure.bind_bind hQ₀.aemeasurable Q.val.measurable.aemeasurable]
        exact congrArg ((P₀.val : @Measure Ω m₀).bind) (funext hidem)
      exact (congrArg (fun μ : Measure Ω => μ A) hbind).symm.trans
        (Measure.bind_apply hA Q.val.measurable.aemeasurable)⟩
  have hextension (P₀ : N) (A : Set Ω) (hA : MeasurableSet[m] A) :
      ((extension P₀).val : Measure Ω) A =
        ∫⁻ x, Q.val x A ∂(P₀.val : @Measure Ω m₀) :=
    Measure.bind_apply hA hQ₀.aemeasurable
  have hextensionMeas : Measurable extension := by
    apply Measurable.subtype_mk
    apply Measurable.subtype_mk
    exact (Measure.measurable_bind' hQ₀).comp
      (measurable_subtype_coe.comp measurable_subtype_coe)
  -- Invariance gives P⁰Q = P, since each row evaluation is field-measurable.
  have hleft (P : M) : extension (restriction P) = P := by
    apply Subtype.ext
    apply @ProbabilityMeasure.toMeasure_injective Ω m
    apply Measure.ext
    intro A hA
    rw [hextension _ A hA]
    change (∫⁻ x, Q.val x A ∂(@Measure.map Ω Ω m m₀ id (P.val : Measure Ω))) = _
    rw [@lintegral_map Ω Ω m m₀ (P.val : Measure Ω) _ id (heval A hA) hid]
    exact (P.property A hA).2.symm
  -- Every invariant event is fixed pointwise, so restricting P⁰Q recovers P⁰.
  have hright (P₀ : N) : restriction (extension P₀) = P₀ := by
    apply Subtype.ext
    apply @ProbabilityMeasure.toMeasure_injective Ω m₀
    apply @Measure.ext Ω m₀
    intro A hA
    rw [hrestriction _ A hA, hextension _ A (hm₀ A hA)]
    have hind : (fun x => Q.val x A) = A.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x
      have hreal : A.indicator (fun _ => (1 : ℝ)) x = (Q.val x A).toReal :=
        ((hinv A hA).2 x).2.trans (integral_indicator_one (hm₀ A hA))
      have h := congrArg ENNReal.ofReal hreal
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
      by_cases hx : x ∈ A
      · simpa only [indicator_of_mem hx, ENNReal.ofReal_one] using h.symm
      · simpa only [indicator_of_notMem hx, ENNReal.ofReal_zero] using h.symm
    rw [hind, lintegral_indicator hA]
    simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
  let T : M ≃ N :=
    { toFun := restriction
      invFun := extension
      left_inv := hleft
      right_inv := hright }
  -- Evaluation identities commute with arbitrary barycentres in both directions.
  have hforward : @PreservesConvexStructure Ω Ω m m₀ M N T := by
    refine ⟨hrestrictionMeas, fun μ P hP A hA => ?_⟩
    have hmeas : Measurable (fun R : N => (R.val : @Measure Ω m₀) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    refine ⟨hmeas, ?_⟩
    change ((restriction P).val : @Measure Ω m₀) A =
      ∫⁻ R : N, (R.val : @Measure Ω m₀) A ∂(μ.map restriction : Measure N)
    rw [hrestriction P A hA, ProbabilityMeasure.toMeasure_map,
      lintegral_map hmeas hrestrictionMeas]
    simp_rw [hrestriction _ A hA]
    exact (hP A (hm₀ A hA)).2
  have hbackward : @PreservesConvexStructure Ω Ω m₀ m N M T.symm := by
    refine ⟨hextensionMeas, fun μ P₀ hP₀ A hA => ?_⟩
    have hmeas : Measurable (fun R : M => (R.val : Measure Ω) A) :=
      (Measure.measurable_coe hA).comp
        (measurable_subtype_coe.comp measurable_subtype_coe)
    refine ⟨hmeas, ?_⟩
    change ((extension P₀).val : Measure Ω) A =
      ∫⁻ R : M, (R.val : Measure Ω) A ∂(μ.map extension : Measure M)
    rw [hextension P₀ A hA, ProbabilityMeasure.toMeasure_map,
      lintegral_map hmeas hextensionMeas]
    simp_rw [hextension _ A hA]
    exact @barycentre_lintegral Ω m₀ N μ P₀.val hP₀ _ (heval A hA)
  refine ⟨hunique, m₀, hfield, hcond, hrows, T, ⟨hforward, hbackward⟩,
    hrestriction, ?_⟩
  intro P₀ A hA
  exact ⟨heval A hA, hextension P₀ A hA⟩

end ExtremeDecomposition

end
