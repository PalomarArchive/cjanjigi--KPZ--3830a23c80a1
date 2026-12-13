module

public import KPZErgodicity.Main.Markov.QuotientTransitionKernels
public import Mathlib.Probability.Kernel.Composition.Comp
import KPZErgodicity.Main.Markov.QuotientSlabObservation
import GreensCDRP.Noise.SigmaBasic

/-! Chapman–Kolmogorov on the full Radon quotient in `lm:SHE-MC`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- `Sst`, `SHE-kernel`, `lm:SHE-MC`: the same measurable quotient action and its
homogeneous probability kernels satisfy Chapman–Kolmogorov, including the cemetery
class and zero durations. The future kernel is applied after the past kernel. -/
theorem exists_quotient_transition_semigroup
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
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
        π 0 = Kernel.id ∧
        (∀ a b : ℝ≥0, π (a + b) = (π b).comp (π a)) := by
  classical
  let := M.isProbability
  -- Retain the single action, its common cocycle event, and all its kernel laws.
  obtain ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle,
    π, hmarkov, hlaw, htest, hzero⟩ := exists_homogeneous_quotient_transition_kernels M
  refine ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle,
    π, hmarkov, hlaw, htest, hzero, ?_⟩
  intro a b
  -- A zero duration uses the already established identity kernel on either side.
  by_cases ha : a = 0
  · simp only [ha, zero_add, hzero, Kernel.comp_id]
  by_cases hb : b = 0
  · simp only [hb, add_zero, hzero, Kernel.id_comp]
  let := hmarkov a
  let := hmarkov b
  let := hmarkov (a + b)
  have haPos : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
  have habPos : (a : ℝ) < (a : ℝ) + (b : ℝ) :=
    lt_add_of_pos_right _ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb))
  let early : ForwardTimes := ⟨(0, (a : ℝ)), haPos.le⟩
  let future : ForwardTimes := ⟨((a : ℝ), (a : ℝ) + (b : ℝ)), habPos.le⟩
  let direct : ForwardTimes := ⟨(0, (a : ℝ) + (b : ℝ)), haPos.le.trans habPos.le⟩
  have hearly : (⟨early.1.2 - early.1.1, sub_nonneg.mpr early.2⟩ : ℝ≥0) = a :=
    Subtype.ext (sub_zero _)
  have hfuture : (⟨future.1.2 - future.1.1, sub_nonneg.mpr future.2⟩ : ℝ≥0) = b :=
    Subtype.ext (add_sub_cancel_left _ _)
  have hdirect : (⟨direct.1.2 - direct.1.1, sub_nonneg.mpr direct.2⟩ : ℝ≥0) = a + b :=
    Subtype.ext (sub_zero _)
  -- Use exactly the two original adjacent noise sigma fields, below the ambient field.
  let A := GreensCDRP.noiseSigma M.probability M.noise (0 : EReal) (a : EReal)
    (EReal.coe_lt_coe_iff.mpr haPos)
  let : MeasurableSpace Ω := mΩ
  let B := GreensCDRP.noiseSigma M.probability M.noise (a : EReal)
    (((a : ℝ) + (b : ℝ)) : EReal) (EReal.coe_lt_coe_iff.mpr habPos)
  let : MeasurableSpace Ω := mΩ
  have hA : A ≤ (inferInstance : MeasurableSpace Ω) :=
    GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _
  have hB : B ≤ (inferInstance : MeasurableSpace Ω) :=
    GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _
  have hfutureMeasurable : Measurable[B.prod inferInstance]
      (fun p : Ω × AppendixD.RadonQuotient => S p.1 future p.2) :=
    measurable_quotient_evolution_noiseSigma M S hgraph _ _ habPos
  apply Kernel.ext
  intro q
  let Z : Ω → AppendixD.RadonQuotient := fun ω => S ω early q
  have hZ : Measurable[A] Z :=
    (measurable_quotient_evolution_noiseSigma M S hgraph _ _ haPos).comp
      (measurable_id.prodMk measurable_const)
  have hZlaw : Measure.map Z M.probability = π a q := by
    change quotientTransitionLaw M.probability S early q = _
    simpa only [hearly] using hlaw early q
  have hind : Indep A B M.probability :=
    (indep_quotient_evolution_future_slab M S hgraph 0 (a : ℝ)
      ((a : ℝ) + (b : ℝ)) haPos habPos q).1
  -- Average every bounded Borel future test against the law of the early state.
  have hbounded (Φ : AppendixD.RadonQuotient → ℝ)
      (hΦ : AppendixCExtension.IsBoundedBorelTest Φ) :
      Integrable Φ (π (a + b) q) ∧
      (∀ q', Integrable Φ (π b q')) ∧
      Integrable (fun q' => ∫ q'', Φ q'' ∂π b q') (π a q) ∧
      (∫ q', Φ q' ∂π (a + b) q) =
        ∫ q', ∫ q'', Φ q'' ∂π b q' ∂π a q := by
    let H : Ω × AppendixD.RadonQuotient → ℝ := fun p => Φ (S p.1 future p.2)
    have hH : Measurable[B.prod inferInstance] H := hΦ.1.comp hfutureMeasurable
    have hbound : ∃ C : ℝ, ∀ p, |H p| ≤ C := by
      obtain ⟨C, hC⟩ := hΦ.2
      exact ⟨C, fun p => hC (S p.1 future p.2)⟩
    obtain ⟨_, _, houter, heq⟩ :=
      PathLaws.integral_independent_readout M.probability A B hA hB hind Z hZ H hH hbound
    -- The elapsed-time bounded-test formula holds for every intermediate class.
    have hinner (q' : AppendixD.RadonQuotient) :
        Integrable Φ (π b q') ∧
        (∫ ω, H (ω, q') ∂M.probability) = ∫ q'', Φ q'' ∂π b q' := by
      have h := htest future q' Φ hΦ
      rw [hfuture] at h
      exact ⟨h.1, h.2.2.symm⟩
    have htestDirect := htest direct q Φ hΦ
    rw [hdirect] at htestDirect
    -- Specialize the same all-times cocycle event at 0, a, and a+b.
    have hleft : (∫ ω, H (ω, Z ω) ∂M.probability) =
        ∫ q', Φ q' ∂π (a + b) q := by
      rw [htestDirect.2.2]
      apply integral_congr_ae
      filter_upwards [hcocycle] with ω hω
      exact congrArg Φ (hω 0 (a : ℝ) ((a : ℝ) + (b : ℝ)) haPos.le habPos.le q)
    rw [hZlaw] at houter heq
    simp only [fun q' => (hinner q').2] at houter heq
    exact ⟨htestDirect.1, fun q' => (hinner q').1, houter, hleft.symm.trans heq⟩
  -- Indicators identify the probability measures, hence the composed kernels.
  apply Measure.ext
  intro C hC
  have hindicator : AppendixCExtension.IsBoundedBorelTest
      (C.indicator (fun _ => (1 : ℝ))) := by
    refine ⟨measurable_const.indicator hC, 1, fun q' => ?_⟩
    by_cases hq' : q' ∈ C
    · simp only [indicator_of_mem hq', abs_one, le_refl]
    · simp only [indicator_of_notMem hq', abs_zero, zero_le_one]
  have heq := (hbounded _ hindicator).2.2.2
  have hi : Integrable (C.indicator (fun _ => (1 : ℝ))) (((π b).comp (π a)) q) :=
    (integrable_const _).indicator hC
  have hcomp := Kernel.integral_comp hi
  simp only [integral_indicator_const (1 : ℝ) hC, smul_eq_mul, mul_one] at heq hcomp
  exact (measureReal_eq_measureReal_iff).mp (heq.trans hcomp.symm)

end KPZErgodicity

end
