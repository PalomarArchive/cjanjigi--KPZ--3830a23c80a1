module

public import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientTransitionLaw
public import KPZErgodicity.Frozen.AppendixC.Extension.IsBoundedBorelTest
public import KPZErgodicity.Main.Shape.GreenShortGap
public import PathLaws.Measure.ReadoutLaws
public import Mathlib.Probability.Kernel.Basic

/-! Homogeneous transition kernels on the full Radon quotient in `SHE-kernel`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem measurable_projected_radonEvolution
    (st : ForwardTimes) (f : AppendixD.Radon) :
    Measurable (fun z : GreensCDRP.NormalizedGreenFunction =>
      AppendixD.quotientProjection (radonEvolution z st f)) := by
  have hprojection : Continuous AppendixD.quotientProjection := continuous_coinduced_rng
  apply hprojection.measurable.comp
  cases f with
  | inl μ =>
    -- The noncemetery branch uses the actual locally finite initial measure.
    exact measurable_radonState.comp
      (measurable_sheEvolution_of_measurable_measure measurable_id measurable_const
        (fun _ => μ.1.2) st.1.1 st.1.2 st.2)
  | inr _ => exact measurable_const

private theorem radonEvolution_timeShift
    (z : GreensCDRP.NormalizedGreenFunction) (s t : ℝ) (hst : s ≤ t)
    (f : AppendixD.Radon) :
    radonEvolution (z.comp (greenTimeShift s))
        ⟨(0, t - s), sub_nonneg.mpr hst⟩ f =
      radonEvolution z ⟨(s, t), hst⟩ f := by
  classical
  cases f with
  | inr _ => rfl
  | inl μ =>
    apply congrArg radonState
    unfold sheEvolution GreensCDRP.initialMeasureEvolution
    dsimp only
    by_cases hstrict : s < t
    · -- Positive duration gives the same heat factor and literal superposition integrand.
      have hd : 0 < t - s := sub_pos.mpr hstrict
      simp only [hstrict, hd, dite_true]
      apply congrArg (volume.withDensity)
      funext x
      simp only [GreensCDRP.superposition, sub_zero, ContinuousMap.comp_apply,
        greenTimeShift, ContinuousMap.coe_mk, zero_add, sub_add_cancel]
    · -- At equal times both initial-measure evolutions return the initial measure.
      have hd : ¬ 0 < t - s := fun h => hstrict (sub_pos.mp h)
      simp only [hstrict, hd, dite_false]

/-- `Sst`, `SHE-kernel`, `lm:SHE-MC`: the measurable quotient action has probability
transition kernels depending only on elapsed time, with the bounded-test formula
and the identity kernel at zero. The same action retains its common-event cocycle. -/
theorem exists_homogeneous_quotient_transition_kernels
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      (∀ ω s q, S ω ⟨(s, s), le_rfl⟩ q = q) ∧
      (∀ ω st, S ω st cemeteryClass = cemeteryClass) ∧
      (∀ᵐ ω ∂M.probability, ∀ (r s t : ℝ) (hrs : r ≤ s) (hst : s ≤ t)
        (q : AppendixD.RadonQuotient),
        S ω ⟨(s, t), hst⟩ (S ω ⟨(r, s), hrs⟩ q) =
          S ω ⟨(r, t), hrs.trans hst⟩ q) ∧
      ∃ π : ℝ≥0 → Kernel AppendixD.RadonQuotient AppendixD.RadonQuotient,
        (∀ t, IsMarkovKernel (π t)) ∧
        (∀ st q, quotientTransitionLaw M.probability S st q =
          π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) ∧
        (∀ st q Φ, AppendixCExtension.IsBoundedBorelTest Φ →
          Integrable Φ (π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) ∧
          Integrable (fun ω => Φ (S ω st q)) M.probability ∧
          (∫ q', Φ q' ∂π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) =
            ∫ ω, Φ (S ω st q) ∂M.probability) ∧
        π 0 = Kernel.id := by
  classical
  let := M.isProbability
  -- Keep the single action supplied by the sealed measurable-evolution provider.
  obtain ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle⟩ :=
    exists_measurable_quotient_evolution_provider M
  have hsection (st : ForwardTimes) (q : AppendixD.RadonQuotient) :
      Measurable (fun ω => S ω st q) :=
    (hmeasurable st).comp (measurable_id.prodMk measurable_const)
  -- The jointly measurable readout, with the state first, packages the laws as kernels.
  have hlaw (t : ℝ≥0) : Measurable (fun q : AppendixD.RadonQuotient =>
      quotientTransitionLaw M.probability S ⟨(0, (t : ℝ)), t.2⟩ q) :=
    PathLaws.measurable_readout_law M.probability _
      ((hmeasurable ⟨(0, (t : ℝ)), t.2⟩).comp measurable_swap)
  let π : ℝ≥0 → Kernel AppendixD.RadonQuotient AppendixD.RadonQuotient :=
    fun t => ⟨fun q => quotientTransitionLaw M.probability S ⟨(0, (t : ℝ)), t.2⟩ q,
      hlaw t⟩
  have hprobability (st : ForwardTimes) (q : AppendixD.RadonQuotient) :
      IsProbabilityMeasure (quotientTransitionLaw M.probability S st q) := by
    exact (Measure.isProbabilityMeasure_map_iff (hsection st q).aemeasurable).mpr
      M.isProbability
  have hmarkov (t : ℝ≥0) : IsMarkovKernel (π t) :=
    ⟨fun q => hprobability ⟨(0, (t : ℝ)), t.2⟩ q⟩
  -- Every representative computes the same action, on every sample.
  have hrepresentative (ω : Ω) (st : ForwardTimes) (f : AppendixD.Radon) :
      S ω st (AppendixD.quotientProjection f) =
        AppendixD.quotientProjection (radonEvolution (M.green ω) st f) :=
    (hgraph ω st _ _).mp ⟨f, rfl, rfl⟩
  have hhomogeneous (st : ForwardTimes) (q : AppendixD.RadonQuotient) :
      quotientTransitionLaw M.probability S st q =
        π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q := by
    rcases st with ⟨⟨s, t⟩, hst⟩
    -- Fix one representative; no jointly measurable choice is needed here.
    refine Quotient.inductionOn q (fun f => ?_)
    let F : GreensCDRP.NormalizedGreenFunction → AppendixD.RadonQuotient :=
      fun z => AppendixD.quotientProjection
        (radonEvolution z ⟨(0, t - s), sub_nonneg.mpr hst⟩ f)
    have hF : Measurable F := measurable_projected_radonEvolution _ f
    -- Field time-translation invariance passes through this deterministic Borel action.
    have hequal := ((normalizedGreenField_timeShift_identDistrib M.probability
      M.noise M.whiteNoise M.green M.rnField s).comp hF).map_eq
    have hshifted (ω : Ω) : F ((M.green ω).comp (greenTimeShift s)) =
        AppendixD.quotientProjection (radonEvolution (M.green ω) ⟨(s, t), hst⟩ f) :=
      congrArg AppendixD.quotientProjection (radonEvolution_timeShift (M.green ω) s t hst f)
    change Measure.map (fun ω => S ω ⟨(s, t), hst⟩ (AppendixD.quotientProjection f))
        M.probability =
      Measure.map (fun ω => S ω ⟨(0, t - s), sub_nonneg.mpr hst⟩
        (AppendixD.quotientProjection f)) M.probability
    simpa only [Function.comp_def, hshifted, hrepresentative] using hequal
  have hzero : π 0 = Kernel.id := by
    apply Kernel.ext
    intro q
    change Measure.map (fun ω => S ω ⟨(0, 0), le_rfl⟩ q) M.probability = Kernel.id q
    simp only [hinitial, Measure.map_const, measure_univ, one_smul, Kernel.id_apply]
  refine ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle,
    π, hmarkov, hhomogeneous, ?_, hzero⟩
  intro st q Φ hΦ
  obtain ⟨hΦmeasurable, C, hbound⟩ := hΦ
  let := hmarkov ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩
  -- The uniform real bound gives both integrability guards under probability measures.
  have hkernel : Integrable Φ (π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) :=
    ⟨hΦmeasurable.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (ae_of_all _ fun q' => (Real.norm_eq_abs (Φ q')).symm ▸ hbound q')⟩
  have hnoise : Integrable (fun ω => Φ (S ω st q)) M.probability :=
    ⟨(hΦmeasurable.comp (hsection st q)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded
        (ae_of_all _ fun ω => (Real.norm_eq_abs (Φ (S ω st q))).symm ▸ hbound _)⟩
  refine ⟨hkernel, hnoise, ?_⟩
  -- Rewrite the elapsed-time kernel as the image law and integrate the readout.
  rw [← hhomogeneous]
  exact integral_map (hsection st q).aemeasurable hΦmeasurable.aestronglyMeasurable

end KPZErgodicity

end
