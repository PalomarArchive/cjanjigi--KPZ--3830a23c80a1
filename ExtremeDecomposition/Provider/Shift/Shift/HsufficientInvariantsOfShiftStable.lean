module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsHSufficient
public import ExtremeDecomposition.Provider.Shift.Shift.ExistsShiftCesaroHsufficientLimit
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsBSpaceIsSeparableClass
public import ExtremeDecomposition.Proofs.ShiftStableProjections
public import ExtremeDecomposition.Proofs.CompositionRowMembership
public import ExtremeDecomposition.Proofs.InvariantBarycentres
public import ExtremeDecomposition.Proofs.AveragingInvariantFieldAux
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

private theorem bounded_indicator {Ω : Type*} [m : MeasurableSpace Ω]
    (A : Set Ω) (hA : MeasurableSet A) :
    IsBoundedMeasurable m (A.indicator (fun _ : Ω => (1 : ℝ))) := by
  refine ⟨measurable_const.indicator hA, 1, fun ω => ?_⟩
  by_cases hω : ω ∈ A <;> simp [hω]

private theorem double_condExp_eq_comp_integral {Ω : Type*} [m : MeasurableSpace Ω]
    (N : Set (@ProbabilityMeasure Ω m)) (m₁ m₂ : MeasurableSpace Ω)
    (Q R : @MarkovKernel Ω m) (hQ : @IsSufficientStatisticFor Ω m N m₁ Q)
    (hR : @IsSufficientStatisticFor Ω m N m₂ R) (P : @ProbabilityMeasure Ω m) (hP : P ∈ N)
    (f : Ω → ℝ) (hf : IsBoundedMeasurable m f) :
    (∀ ω, Integrable f ((R.val ∘ₖ Q.val) ω)) ∧
      (condExp m₁ (P : @Measure Ω m) (condExp m₂ (P : @Measure Ω m) f)
        =ᵐ[(P : @Measure Ω m)] fun ω => ∫ x, f x ∂((R.val ∘ₖ Q.val) ω)) := by
  let : MeasurableSpace Ω := m
  let : IsMarkovKernel Q.val := Q.property
  let : IsMarkovKernel R.val := R.property
  refine ⟨fun ω => hf.integrable ((R.val ∘ₖ Q.val) ω), ?_⟩
  let Rf : Ω → ℝ := fun ω => ∫ x, f x ∂(R.val ω)
  -- A bounded test has a bounded measurable image under each Markov kernel.
  have hRf : IsBoundedMeasurable m Rf := (isBoundedMeasurable_kernel_integral R hf).2
  obtain ⟨g, hg, hgce⟩ := hR.2 f hf
  have hgRf : g = Rf := funext fun ω => (hg ω).2
  obtain ⟨u, hu, huce⟩ := hQ.2 Rf hRf
  -- Apply the first conditional kernel to the second one's conditional version.
  have hfirst : condExp m₁ (P : Measure Ω) (condExp m₂ (P : Measure Ω) f)
      =ᵐ[(P : Measure Ω)] u :=
    (condExp_congr_ae ((hgce P hP).2.trans (Filter.EventuallyEq.of_eq hgRf))).trans
      (huce P hP).2
  -- Fubini for the kernel composition identifies its action on the test.
  filter_upwards [hfirst] with ω hω
  exact hω.trans ((hu ω).2.trans
    (Kernel.integral_comp (hf.integrable ((R.val ∘ₖ Q.val) ω))).symm)

private theorem isInvariantMeasure_of_commonConditionalKernel {Ω : Type*} [m : MeasurableSpace Ω]
    (N : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω) (Q : @MarkovKernel Ω m)
    (hQ : @IsCommonConditionalKernel Ω m N m₀ Q) (P : @ProbabilityMeasure Ω m) (hP : P ∈ N) :
    @IsInvariantMeasure Ω m Q P := by
  let : MeasurableSpace Ω := m
  let : IsMarkovKernel Q.val := Q.property
  -- Integrating the conditional probabilities preserves the original probability.
  intro A hA
  refine ⟨Q.val.measurable_coe hA, ?_⟩
  have hfinite : (∫⁻ ω, Q.val ω A ∂(P : Measure Ω)) ≠ ∞ := by
    exact ne_of_lt (lt_of_le_of_lt
      (lintegral_mono fun ω => prob_le_one) (by simp))
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hfinite).mp
  calc
    ((P : Measure Ω) A).toReal = ∫ ω, A.indicator (fun _ : Ω => (1 : ℝ)) ω
        ∂(P : Measure Ω) := (integral_indicator_one hA).symm
    _ = ∫ ω, condExp m₀ (P : Measure Ω) (A.indicator (fun _ : Ω => (1 : ℝ))) ω
        ∂(P : Measure Ω) := (integral_condExp hQ.1).symm
    _ = ∫ ω, (Q.val ω A).toReal ∂(P : Measure Ω) :=
      integral_congr_ae (hQ.2 P hP A hA).2
    _ = (∫⁻ ω, Q.val ω A ∂(P : Measure Ω)).toReal :=
      integral_toReal (Q.val.measurable_coe hA).aemeasurable
        (ae_of_all _ fun ω => measure_lt_top (Q.val ω) A)

/-- Dynkin's Corollary to Lemma 6.1, with DY-E27: the invariant events of a
shift-stable sufficient field are H-sufficient for the invariant members of a
barycentrically convex class. -/
theorem hsufficient_invariants_of_shift_stable_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) (T : Ω → Ω) (hT : Measurable T)
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (hm₀ : m₀ ≤ m) (hM : @IsConvexClass Ω m M)
    (hTM : ∀ P ∈ M, @ProbabilityMeasure.map Ω Ω m m P T ∈ M)
    (hTm₀ : @Measurable Ω Ω m₀ m₀ T) (hsuff : @IsHSufficient Ω m M m₀) :
    @IsHSufficient Ω m (M ∩ @invariantMeasures Ω m (@shiftKernel Ω m T hT))
      (@MeasurableSpace.invariants Ω m₀ T) := by
  let : MeasurableSpace Ω := m
  let S := shiftKernel T hT
  let N := M ∩ invariantMeasures S
  let i := @MeasurableSpace.invariants Ω m T
  let i₀ := @MeasurableSpace.invariants Ω m₀ T
  let : MeasurableSpace Ω := m
  have hi₀ : i₀ ≤ m := (@MeasurableSpace.invariants_le Ω m₀ T).trans hm₀
  -- Lemma 6.1 supplies the Cesàro limit; H-sufficiency supplies the M-kernel.
  obtain ⟨Q, hQstat, hQcond, hQrows, _⟩ :=
    exists_shift_cesaro_hsufficient_limit_provider hΩ T hT
  obtain ⟨R, hRcond, hRrows⟩ := hsuff
  let : IsMarkovKernel Q.val := Q.property
  let : IsMarkovKernel R.val := R.property
  let K : MarkovKernel Ω := ⟨R.val ∘ₖ Q.val, inferInstance⟩
  let L : MarkovKernel Ω := ⟨Q.val ∘ₖ R.val, inferInstance⟩
  have hQN : IsSufficientStatisticFor N i Q :=
    ⟨hQstat.1, fun f hf => by
      obtain ⟨Qf, hQf, hce⟩ := hQstat.2 f hf
      exact ⟨Qf, hQf, fun P hP => hce P hP.2⟩⟩
  have hRstat := (sufficientStatisticFor_iff_commonConditionalKernel_provider M m₀ R).2 hRcond
  have hRN : IsSufficientStatisticFor N m₀ R :=
    ⟨hm₀, fun f hf => by
      obtain ⟨Rf, hRf, hce⟩ := hRstat.2 f hf
      refine ⟨Rf, hRf, fun P hP => ?_⟩
      -- Shift stability retains the conditional formula for the unchanged invariant law.
      have hPT : P.map T = P := by
        apply Subtype.ext
        exact (isInvariantMeasure_shiftKernel_iff_measurePreserving_provider T hT P).1
          hP.2 |>.map_eq
      exact hPT ▸ hce (P.map T) (hTM P hP.1)⟩
  -- Both orders condition on the literal invariant subfield, by the projection helper.
  have hKcond : IsCommonConditionalKernel N i₀ K := by
    refine ⟨hi₀, fun P hP A hA => ?_⟩
    have hf := bounded_indicator A hA
    have hcomp := double_condExp_eq_comp_integral N i m₀ Q R hQN hRN P hP _ hf
    have hproj := (condExp_invariants_commute_of_shift_stable T P
      ((isInvariantMeasure_shiftKernel_iff_measurePreserving_provider T hT P).1 hP.2)
      m₀ hm₀ hTm₀ _ hf).1
    refine ⟨hf.integrable (P : Measure Ω), ?_⟩
    filter_upwards [hproj, hcomp.2] with ω hprojω hcompω
    exact (hprojω.symm.trans hcompω).trans (integral_indicator_one hA)
  have hLcond : IsCommonConditionalKernel N i₀ L := by
    refine ⟨hi₀, fun P hP A hA => ?_⟩
    have hf := bounded_indicator A hA
    have hcomp := double_condExp_eq_comp_integral N m₀ i R Q hRN hQN P hP _ hf
    have hproj := (condExp_invariants_commute_of_shift_stable T P
      ((isInvariantMeasure_shiftKernel_iff_measurePreserving_provider T hT P).1 hP.2)
      m₀ hm₀ hTm₀ _ hf).2
    refine ⟨hf.integrable (P : Measure Ω), ?_⟩
    filter_upwards [hproj, hcomp.2] with ω hprojω hcompω
    exact (hprojω.symm.trans hcompω).trans (integral_indicator_one hA)
  -- DY-E27 gives M-valued rows in the first order and invariant rows in the other.
  have hinvConvex : IsConvexClass (invariantMeasures S) := by
    have hfamily : familyInvariantMeasures (fun _ : Unit => S) = invariantMeasures S := by
      ext P
      exact ⟨fun h => h (), fun h _ => h⟩
    rw [← hfamily]
    exact familyInvariantMeasures_isConvexClass _
  refine ⟨K, hKcond, fun P hP => ?_⟩
  have hKrows := ae_comp_rows_mem_of_convexClass M Q R K rfl P
    (isInvariantMeasure_of_commonConditionalKernel _ _ Q hQcond P hP.2) (hRrows P hP.1) hM
  have hLrows := ae_comp_rows_mem_of_convexClass (invariantMeasures S) R Q L rfl P
    (isInvariantMeasure_of_commonConditionalKernel M m₀ R hRcond P hP.1)
    (hQrows P hP.2) hinvConvex
  -- Countably many evaluations identify the two conditional compositions a.e.
  obtain ⟨𝒜, hcount, hmeas, hsep⟩ := hΩ.isSeparableClass_provider
  have heval : ∀ A ∈ 𝒜, ∀ᵐ ω ∂(P : Measure Ω), K.val ω A = L.val ω A := by
    intro A hA
    filter_upwards [(hKcond.2 P hP A (hmeas A hA)).2,
      (hLcond.2 P hP A (hmeas A hA)).2] with ω hKω hLω
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (hKω.symm.trans hLω)
  have hsame : ∀ᵐ ω ∂(P : Measure Ω), kernelRow K ω = kernelRow L ω := by
    filter_upwards [(ae_ball_iff hcount).2 heval] with ω hω
    exact hsep _ (mem_univ _) _ (mem_univ _) hω
  -- Transfer invariant row membership to the common M-valued composition.
  filter_upwards [hKrows, hLrows, hsame] with ω hMω hIω hsameω
  exact ⟨hMω, hsameω.symm ▸ hIω⟩

end ExtremeDecomposition

end
