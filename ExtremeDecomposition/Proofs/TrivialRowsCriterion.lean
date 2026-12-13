module

public import ExtremeDecomposition.Provider.Core.Decomposition.TrivialFieldIffConstantConditionalProbabilities
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsSeparableClass
public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsCommonConditionalKernel
public import ExtremeDecomposition.Frozen.Core.Sufficiency.HasRowsInClass
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter

namespace ExtremeDecomposition

/-- Dynkin Theorem 3.1, step 2°, (3.5)–(3.7): a law in the class is trivial
exactly when almost every conditional row equals that law. -/
theorem trivialOn_iff_ae_kernelRow_eq {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) (P : @ProbabilityMeasure Ω m) (hP : P ∈ M) :
    @IsTrivialOn Ω m P m₀ ↔ ∀ᵐ ω ∂(P : @Measure Ω m), @kernelRow Ω m Q ω = P := by
  classical
  let : MeasurableSpace Ω := m
  have hcriterion := (trivialField_iff_constant_conditionalProbabilities_provider
    P m₀ hcond.1).2
  constructor
  · intro htriv
    obtain ⟨𝒜, hcount, hmeas, hsep⟩ := hsep
    -- Conditional probabilities agree on each separating event, by step 1°.
    have heval : ∀ A ∈ 𝒜, ∀ᵐ ω ∂(P : Measure Ω),
        (kernelRow Q ω : Measure Ω) A = (P : Measure Ω) A := by
      intro A hA
      have hc := (hcond.2 P hP A (hmeas A hA)).2.symm.trans
        ((hcriterion.mp htriv A (hmeas A hA)).2)
      filter_upwards [hc] with ω hω
      exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hω
    -- Intersect the countably many full events and use separation inside M.
    have hall := (ae_ball_iff hcount).mpr heval
    filter_upwards [hall, hrows P hP] with ω hω hmem
    exact hsep _ hmem P hP hω
  · intro heq
    -- Equality of rows gives every conditional probability in step 1°.
    apply hcriterion.mpr
    intro A hA
    refine ⟨(hcond.2 P hP A hA).1, ?_⟩
    apply (hcond.2 P hP A hA).2.trans
    filter_upwards [heq] with ω hω
    change ((kernelRow Q ω : Measure Ω) A).toReal = (P : Measure Ω).real A
    rw [hω]
    rfl

/-- Dynkin Theorem 3.1, step 2°, (3.5)–(3.9): the trivial laws form a measurable
trace class, and triviality is equivalent to almost sure equality of rows. -/
theorem trivial_rows_criterion {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hsep : @IsSeparableClass Ω m M) (hcond : @IsCommonConditionalKernel Ω m M m₀ Q)
    (hrows : @HasRowsInClass Ω m M Q) :
    MeasurableSet {R : M | @IsTrivialOn Ω m R.val m₀} ∧
      ∀ P ∈ M, @IsTrivialOn Ω m P m₀ ↔
        (∀ᵐ ω ∂(P : @Measure Ω m), @kernelRow Ω m Q ω = P) := by
  classical
  let : MeasurableSpace Ω := m
  have hiff := trivialOn_iff_ae_kernelRow_eq M m₀ Q hsep hcond hrows
  refine ⟨?_, hiff⟩
  obtain ⟨𝒜, hcount, hmeas, hseparate⟩ := hsep
  -- Use the squared discrepancy globally, as stipulated by DY-E24.
  let κ : Kernel M Ω := ⟨fun R => (R.val : Measure Ω),
    measurable_subtype_coe.comp measurable_subtype_coe⟩
  have : IsMarkovKernel κ := ⟨fun R => R.val.property⟩
  have htest : ∀ A ∈ 𝒜, Measurable (fun R : M =>
      ∫⁻ ω, ENNReal.ofReal (((Q.val ω A).toReal - (R.val : Measure Ω).real A)^2)
        ∂(R.val : Measure Ω)) := by
    intro A hA
    have hleft : Measurable (fun p : M × Ω => (Q.val p.2 A).toReal) :=
      ((Q.val.measurable_coe (hmeas A hA)).comp measurable_snd).ennreal_toReal
    have hright : Measurable (fun p : M × Ω => (p.1.val : Measure Ω).real A) :=
      (((Measure.measurable_coe (hmeas A hA)).comp
        (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst)))).ennreal_toReal
    exact ((hleft.sub hright).pow_const 2).ennreal_ofReal.lintegral_kernel_prod_right' (κ := κ)
  -- Zero discrepancy is precisely a.e. agreement on a separating event.
  have hzero : ∀ (R : M) A (hA : MeasurableSet A),
      (∫⁻ ω, ENNReal.ofReal (((Q.val ω A).toReal - (R.val : Measure Ω).real A)^2)
        ∂(R.val : Measure Ω)) = 0 ↔
      ∀ᵐ ω ∂(R.val : Measure Ω), (kernelRow Q ω : Measure Ω) A = (R.val : Measure Ω) A := by
    intro R A hA
    have hf : Measurable (fun ω => ENNReal.ofReal
        (((Q.val ω A).toReal - (R.val : Measure Ω).real A)^2)) :=
      (((Q.val.measurable_coe hA).ennreal_toReal.sub measurable_const).pow_const 2).ennreal_ofReal
    rw [lintegral_eq_zero_iff hf]
    constructor
    · intro hz
      filter_upwards [hz] with ω hω
      have hs : ((Q.val ω A).toReal - (R.val : Measure Ω).real A)^2 = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (sq_nonneg _)
      have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq
    · intro heq
      filter_upwards [heq] with ω hω
      have hr : (Q.val ω A).toReal = (R.val : Measure Ω).real A :=
        congrArg ENNReal.toReal hω
      simp only [hr, sub_self, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero,
        Pi.zero_apply]
  -- Countably many zero tests define the measurable trace M₀.
  have hset : {R : M | IsTrivialOn R.val m₀} =
      ⋂ A ∈ 𝒜, {R : M | (∫⁻ ω, ENNReal.ofReal
        (((Q.val ω A).toReal - (R.val : Measure Ω).real A)^2)
          ∂(R.val : Measure Ω)) = 0} := by
    ext R
    simp only [mem_ofPred_eq, mem_iInter]
    rw [hiff R.val R.property]
    constructor
    · intro heq A hA
      apply (hzero R A (hmeas A hA)).mpr
      filter_upwards [heq] with ω hω
      rw [hω]
    · intro hz
      have hall := (ae_ball_iff hcount).mpr (fun A hA =>
        (hzero R A (hmeas A hA)).mp (hz A hA))
      filter_upwards [hall, hrows R.val R.property] with ω hω hmem
      exact hseparate _ hmem R.val R.property hω
  rw [hset]
  exact MeasurableSet.biInter hcount (fun A hA => measurableSet_eq_fun (htest A hA) measurable_const)

end ExtremeDecomposition

end
