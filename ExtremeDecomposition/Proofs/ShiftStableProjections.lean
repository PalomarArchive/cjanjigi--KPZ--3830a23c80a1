module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ErgodicTheory.Endomorphism.Pointwise
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

private theorem exists_subfield_invariant_version {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m)
    (hTm₀ : @Measurable Ω Ω m₀ m₀ T) (g : Ω → ℝ)
    (hgm : StronglyMeasurable[m₀] g) (hgi : Integrable g μ) :
    ∃ v : Ω → ℝ, StronglyMeasurable[@MeasurableSpace.invariants Ω m₀ T] v ∧
      v =ᵐ[μ] condExp (@MeasurableSpace.invariants Ω m T) μ g := by
  let : MeasurableSpace Ω := m
  -- Restrict the invariant probability to the shift-stable subfield.
  let μ₀ : @Measure Ω m₀ := μ.trim hm₀
  have : @IsProbabilityMeasure Ω m₀ μ₀ := ⟨by
    exact (trim_measurableSet_eq hm₀ MeasurableSet.univ).trans (measure_univ)⟩
  have hT₀ : @MeasurePreserving Ω Ω m₀ m₀ T μ₀ μ₀ := by
    let : MeasurableSpace Ω := m₀
    refine ⟨hTm₀, ?_⟩
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hTm₀ hA]
    have hpre : μ (T ⁻¹' A) = μ A :=
      @MeasurePreserving.measure_preimage Ω Ω m m μ μ T hT A
        (@MeasurableSet.nullMeasurableSet Ω m μ A (hm₀ A hA))
    exact (trim_measurableSet_eq hm₀ (hTm₀ hA)).trans
      (hpre.trans
        (trim_measurableSet_eq hm₀ hA).symm)
  -- The cited Birkhoff theorem on this subfield supplies a literal invariant version.
  -- Its integrable form makes clipping unnecessary, including on exceptional points.
  let v : Ω → ℝ := condExp (@MeasurableSpace.invariants Ω m₀ T) μ₀ g
  have hv : StronglyMeasurable[@MeasurableSpace.invariants Ω m₀ T] v :=
    stronglyMeasurable_condExp
  have hlim₀ := @ErgodicTheory.tendsto_cesaro_of_measurePreserving Ω m₀
    μ₀ inferInstance T hT₀ g (hgi.trim hm₀ hgm)
  have hlim := @ErgodicTheory.tendsto_cesaro_of_measurePreserving Ω m μ
    inferInstance T hT g hgi
  refine ⟨v, hv, ?_⟩
  -- The same forward averages have the same limit under the ambient probability.
  filter_upwards [ae_of_ae_trim hm₀ hlim₀, hlim] with ω hω₀ hω
  exact tendsto_nhds_unique hω₀ hω

private theorem integral_mul_condExp_of_subfield {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m)
    {u f : Ω → ℝ} (hum : StronglyMeasurable[m₀] u) (hfi : Integrable f μ)
    {C : ℝ} (hu : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) :
    (∫ ω, u ω * condExp m₀ μ f ω ∂μ) = ∫ ω, u ω * f ω ∂μ := by
  let : MeasurableSpace Ω := m
  -- Integrating the pullout identity is conditional-expectation duality.
  exact (integral_congr_ae
    (condExp_stronglyMeasurable_mul_of_bound hm₀ hum hfi C hu)).symm.trans
      (integral_condExp hm₀)

private theorem integral_condExp_mul_eq {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m)
    {f u : Ω → ℝ} (hfi : Integrable f μ) (hui : Integrable u μ)
    {C : ℝ} (hu : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C) :
    (∫ ω, condExp m₀ μ f ω * u ω ∂μ) =
      ∫ ω, f ω * condExp m₀ μ u ω ∂μ := by
  let : MeasurableSpace Ω := m
  -- Pull out each measurable conditional expectation in turn.
  have hcu : ∀ᵐ ω ∂μ, ‖condExp m₀ μ u ω‖ ≤ C :=
    ae_bdd_norm_condExp_of_ae_bdd_norm hu
  have hprod : Integrable (fun ω => condExp m₀ μ f ω * u ω) μ :=
    integrable_condExp.mul_bdd hui.aestronglyMeasurable hu
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (μ := μ) (m := m₀) (f := condExp m₀ μ f) stronglyMeasurable_condExp hprod hui
  calc
    _ = ∫ ω, condExp m₀ μ f ω * condExp m₀ μ u ω ∂μ :=
      (integral_condExp hm₀).symm.trans (integral_congr_ae hpull)
    _ = ∫ ω, condExp m₀ μ u ω * condExp m₀ μ f ω ∂μ := by
      simp only [mul_comm]
    _ = ∫ ω, condExp m₀ μ u ω * f ω ∂μ :=
      integral_mul_condExp_of_subfield (m := m) μ m₀ hm₀
        stronglyMeasurable_condExp hfi hcu
    _ = _ := by simp only [mul_comm]

private theorem condExp_invariants_of_subfield {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m)
    (hTm₀ : @Measurable Ω Ω m₀ m₀ T) (g : Ω → ℝ)
    (hgm : StronglyMeasurable[m₀] g) (hgi : Integrable g μ) :
    condExp (@MeasurableSpace.invariants Ω m T) μ g =ᵐ[μ]
      condExp (@MeasurableSpace.invariants Ω m₀ T) μ g := by
  let : MeasurableSpace Ω := m
  let i₀ := @MeasurableSpace.invariants Ω m₀ T
  have hi₀ : i₀ ≤ m₀ := @MeasurableSpace.invariants_le Ω m₀ T
  have hi : i₀ ≤ @MeasurableSpace.invariants Ω m T :=
    fun A hA => ⟨hm₀ A hA.1, hA.2⟩
  have hInv : @MeasurableSpace.invariants Ω m T ≤ m :=
    @MeasurableSpace.invariants_le Ω m T
  -- Forward averages provide the version in the literal invariant subfield.
  obtain ⟨v, hvm, hveq⟩ :=
    exists_subfield_invariant_version (m := m) T μ hT m₀ hm₀ hTm₀ g hgm hgi
  have hvi : Integrable v μ := integrable_condExp.congr hveq.symm
  -- Its integrals on invariant subfield events characterize their projection.
  have hvcond : v =ᵐ[μ] condExp i₀ μ g := by
    apply ae_eq_condExp_of_forall_setIntegral_eq (hi₀.trans hm₀) hgi
      (fun _ _ _ => hvi.integrableOn) _ hvm.aestronglyMeasurable
    intro A hA _
    exact (setIntegral_congr_ae ((hi₀.trans hm₀) A hA)
      (hveq.mono fun _ h _ => h)).trans (setIntegral_condExp hInv hgi (hi A hA))
  exact hveq.symm.trans hvcond

/-- Dynkin's Corollary to Lemma 6.1 and §3.5: conditioning on a shift-stable
subfield commutes with the invariant projection, and both orders condition on
the literal invariant events of that subfield. -/
theorem condExp_invariants_commute_of_shift_stable {Ω : Type*} [m : MeasurableSpace Ω]
    (T : Ω → Ω) (P : ProbabilityMeasure Ω)
    (hP : MeasurePreserving T (P : Measure Ω) (P : Measure Ω))
    (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m) (hTm₀ : @Measurable Ω Ω m₀ m₀ T)
    (f : Ω → ℝ) (hf : IsBoundedMeasurable m f) :
    (condExp (@MeasurableSpace.invariants Ω m T) (P : @Measure Ω m)
      (condExp m₀ (P : @Measure Ω m) f) =ᵐ[(P : @Measure Ω m)]
        condExp (@MeasurableSpace.invariants Ω m₀ T) (P : @Measure Ω m) f) ∧
    (condExp m₀ (P : @Measure Ω m)
      (condExp (@MeasurableSpace.invariants Ω m T) (P : @Measure Ω m) f)
        =ᵐ[(P : @Measure Ω m)]
        condExp (@MeasurableSpace.invariants Ω m₀ T) (P : @Measure Ω m) f) := by
  let : MeasurableSpace Ω := m
  let μ : Measure Ω := P
  let i := @MeasurableSpace.invariants Ω m T
  let i₀ := @MeasurableSpace.invariants Ω m₀ T
  have hi : i ≤ m := @MeasurableSpace.invariants_le Ω m T
  have hi₀ : i₀ ≤ m₀ := @MeasurableSpace.invariants_le Ω m₀ T
  have hfi : Integrable f μ := by
    obtain ⟨C, hC⟩ := hf.2
    exact Integrable.of_bound hf.1.stronglyMeasurable.aestronglyMeasurable C
      (ae_of_all μ fun ω => (Real.norm_eq_abs (f ω)).symm ▸ hC ω)
  -- First order: invariant projection of a subfield version, then the tower law.
  have hfirst : condExp i μ (condExp m₀ μ f) =ᵐ[μ] condExp i₀ μ f :=
    (condExp_invariants_of_subfield (m := m) T μ hP m₀ hm₀ hTm₀
      (condExp m₀ μ f) stronglyMeasurable_condExp integrable_condExp).trans
        (condExp_condExp_of_le hi₀ hm₀)
  -- Second order: use self-adjointness against indicators in the subfield.
  have hsecond : condExp i₀ μ f =ᵐ[μ] condExp m₀ μ (condExp i μ f) := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm₀ integrable_condExp
      (fun _ _ _ => integrable_condExp.integrableOn) _
      ((stronglyMeasurable_condExp.mono hi₀).aestronglyMeasurable)
    intro A hA _
    let u : Ω → ℝ := A.indicator (fun _ => 1)
    have hum : StronglyMeasurable[m₀] u := stronglyMeasurable_const.indicator hA
    have hu : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ (1 : ℝ) := by
      exact ae_of_all μ fun ω =>
        (norm_indicator_le_norm_self (s := A) (fun _ => (1 : ℝ)) ω).trans_eq (norm_one)
    have hui : Integrable u μ :=
      Integrable.of_bound (hum.mono hm₀).aestronglyMeasurable 1 hu
    have htest : condExp i μ u =ᵐ[μ] condExp i₀ μ u :=
      condExp_invariants_of_subfield (m := m) T μ hP m₀ hm₀ hTm₀ u hum hui
    have hpair : (∫ ω, condExp i₀ μ f ω * u ω ∂μ) =
        ∫ ω, condExp i μ f ω * u ω ∂μ := by
      calc
        _ = ∫ ω, f ω * condExp i₀ μ u ω ∂μ :=
          integral_condExp_mul_eq (m := m) μ i₀ (hi₀.trans hm₀) hfi hui hu
        _ = ∫ ω, f ω * condExp i μ u ω ∂μ := by
          apply integral_congr_ae
          filter_upwards [htest] with ω hω using congrArg (f ω * ·) hω.symm
        _ = _ := (integral_condExp_mul_eq (m := m) μ i hi hfi hui hu).symm
    have hleft : (∫ ω, condExp i₀ μ f ω * u ω ∂μ) =
        ∫ ω in A, condExp i₀ μ f ω ∂μ := by
      simp only [u, ← indicator_mul_right, mul_one, integral_indicator (hm₀ A hA)]
    have hright : (∫ ω, condExp i μ f ω * u ω ∂μ) =
        ∫ ω in A, condExp i μ f ω ∂μ := by
      simp only [u, ← indicator_mul_right, mul_one, integral_indicator (hm₀ A hA)]
    exact hleft.symm.trans (hpair.trans hright)
  exact ⟨hfirst, hsecond.symm⟩

end ExtremeDecomposition

end
