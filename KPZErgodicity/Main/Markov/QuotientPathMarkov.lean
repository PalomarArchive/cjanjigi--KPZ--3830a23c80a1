module

public import KPZErgodicity.Main.Markov.ContinuousSliceKernel
public import KPZErgodicity.Main.Markov.QuotientSlabObservation
public import KPZErgodicity.Frozen.Main.MarkovLaws.IsQuotientMarkovLaw
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientPathLaw
import PathLaws.Measure.ReadoutLaws
import GreensCDRP.Noise.SigmaBasic

/-! The original product experiment satisfies the path Markov law of `lm:SHE-MC.ii`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

private theorem integrable_of_bounded_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨hf.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩

private theorem quotient_restricted_past_integral
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (S : QuotientEvolution Ω)
    (hgraph : ∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q')
    (hinitial : ∀ ω r q, S ω ⟨(r, r), le_rfl⟩ q = q)
    (hcocycle : ∀ᵐ ω ∂M.probability, ∀ (r s t : ℝ) (hrs : r ≤ s) (hst : s ≤ t)
      (q : AppendixD.RadonQuotient),
      S ω ⟨(s, t), hst⟩ (S ω ⟨(r, s), hrs⟩ q) =
        S ω ⟨(r, t), hrs.trans hst⟩ q)
    (s t : ℝ≥0) (hst : s < t) (q₀ : AppendixD.RadonQuotient)
    (Φ ψ : AppendixD.RadonQuotient → ℝ)
    (hΦ : AppendixCExtension.IsBoundedBorelTest Φ) (hψ : Measurable ψ)
    (hsection : ∀ q,
      Integrable (fun ω => Φ (S ω ⟨((s : ℝ), (t : ℝ)), hst.le⟩ q)) M.probability ∧
      (∫ ω, Φ (S ω ⟨((s : ℝ), (t : ℝ)), hst.le⟩ q) ∂M.probability) = ψ q)
    (D : Set (Set.Iic s → AppendixD.RadonQuotient)) (hD : MeasurableSet D) :
    Integrable (fun ω => D.indicator (fun _ => Φ (S ω ⟨(0, (t : ℝ)), t.2⟩ q₀))
      (fun u : Set.Iic s => S ω ⟨(0, (u.1 : ℝ)), u.1.2⟩ q₀)) M.probability ∧
    Integrable (fun ω => D.indicator (fun z => ψ (z ⟨s, le_rfl⟩))
      (fun u : Set.Iic s => S ω ⟨(0, (u.1 : ℝ)), u.1.2⟩ q₀)) M.probability ∧
    (∫ ω, D.indicator (fun _ => Φ (S ω ⟨(0, (t : ℝ)), t.2⟩ q₀))
      (fun u : Set.Iic s => S ω ⟨(0, (u.1 : ℝ)), u.1.2⟩ q₀) ∂M.probability) =
    ∫ ω, D.indicator (fun z => ψ (z ⟨s, le_rfl⟩))
      (fun u : Set.Iic s => S ω ⟨(0, (u.1 : ℝ)), u.1.2⟩ q₀) ∂M.probability := by
  classical
  let := M.isProbability
  let Z : Ω → (Set.Iic s → AppendixD.RadonQuotient) :=
    fun ω u => S ω ⟨(0, (u.1 : ℝ)), u.1.2⟩ q₀
  let B := GreensCDRP.noiseSigma M.probability M.noise (s : EReal) (t : EReal)
    (EReal.coe_lt_coe_iff.mpr hst)
  let : MeasurableSpace Ω := mΩ
  have hB : B ≤ mΩ :=
    GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _
  -- The entire restricted past is observed on the early slab; at zero it is constant.
  obtain ⟨A, hA, hZ, hind⟩ : ∃ A : MeasurableSpace Ω,
      A ≤ mΩ ∧ (Measurable[A] Z) ∧
        Indep A B (@AppendixCExtension.SHEModel.probability Ω mΩ M) := by
    by_cases hs : s = 0
    · refine ⟨⊥, bot_le, ?_, indep_bot_left B⟩
      have hconstant : Z = fun _ _ => q₀ := by
        funext ω u
        have hu : u.1 = 0 := le_antisymm (hs ▸ u.2) zero_le
        change S ω ⟨(0, (u.1 : ℝ)), u.1.2⟩ q₀ = q₀
        simp only [hu, NNReal.coe_zero]
        exact hinitial ω 0 q₀
      rw [hconstant]
      exact measurable_const
    · have hspos : 0 < (s : ℝ) :=
        NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
      let A := GreensCDRP.noiseSigma M.probability M.noise (0 : EReal) (s : EReal)
        (EReal.coe_lt_coe_iff.mpr hspos)
      let : MeasurableSpace Ω := mΩ
      refine ⟨A, GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _, ?_,
        (indep_quotient_evolution_future_slab M S hgraph 0 s t hspos hst q₀).1⟩
      refine @Measurable.of_eval Ω (Set.Iic s) (fun _ => AppendixD.RadonQuotient)
        A (fun _ => inferInstance) Z (fun u => ?_)
      by_cases hu : u.1 = 0
      · have heq : (fun ω => Z ω u) = fun _ => q₀ := by
          funext ω
          change S ω ⟨(0, (u.1 : ℝ)), u.1.2⟩ q₀ = q₀
          simp only [hu, NNReal.coe_zero]
          exact hinitial ω 0 q₀
        rw [heq]
        exact measurable_const
      · have hupos : 0 < (u.1 : ℝ) :=
          NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
        exact ((measurable_quotient_evolution_noiseSigma M S hgraph 0 u.1 hupos).comp
          (measurable_id.prodMk measurable_const)).mono
          (GreensCDRP.noiseSigma_mono M.probability M.noise
            (EReal.coe_lt_coe_iff.mpr hupos) (EReal.coe_lt_coe_iff.mpr hspos)
            le_rfl (EReal.coe_le_coe_iff.mpr u.2)) le_rfl
  let : MeasurableSpace Ω := mΩ
  have hZm : Measurable[mΩ] Z := hZ.mono hA le_rfl
  -- Retain the past event in the bounded future readout.
  let H : Ω × (Set.Iic s → AppendixD.RadonQuotient) → ℝ :=
    fun p => D.indicator
      (fun z => Φ (S p.1 ⟨((s : ℝ), (t : ℝ)), hst.le⟩ (z ⟨s, le_rfl⟩))) p.2
  have hfuture : Measurable[B.prod inferInstance]
      (fun p : Ω × (Set.Iic s → AppendixD.RadonQuotient) =>
        S p.1 ⟨((s : ℝ), (t : ℝ)), hst.le⟩ (p.2 ⟨s, le_rfl⟩)) :=
    (measurable_quotient_evolution_noiseSigma M S hgraph s t hst).comp
      (measurable_fst.prodMk
        ((measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s)).comp measurable_snd))
  have hH : Measurable[B.prod inferInstance] H := by
    change Measurable[B.prod inferInstance]
      ((Prod.snd ⁻¹' D).indicator (fun p =>
        Φ (S p.1 ⟨((s : ℝ), (t : ℝ)), hst.le⟩ (p.2 ⟨s, le_rfl⟩))))
    exact (hΦ.1.comp hfuture).indicator (measurable_snd hD)
  obtain ⟨C, hC⟩ := hΦ.2
  have hCnonneg : 0 ≤ C := (abs_nonneg (Φ q₀)).trans (hC q₀)
  have hbound : ∃ C : ℝ, ∀ p, |H p| ≤ C := by
    refine ⟨C, fun p => ?_⟩
    by_cases hp : p.2 ∈ D
    · simpa only [H, indicator_of_mem hp] using
        hC (S p.1 ⟨((s : ℝ), (t : ℝ)), hst.le⟩ (p.2 ⟨s, le_rfl⟩))
    · simpa only [H, indicator_of_notMem hp, abs_zero] using hCnonneg
  obtain ⟨hdiagonal, _, houterIntegral, heq⟩ :=
    PathLaws.integral_independent_readout M.probability A B hA hB hind Z hZ H hH hbound
  -- The common cocycle event identifies the direct future coordinate for every input.
  have hleft : (fun ω => H (ω, Z ω)) =ᵐ[M.probability]
      fun ω => D.indicator (fun _ => Φ (S ω ⟨(0, (t : ℝ)), t.2⟩ q₀)) (Z ω) := by
    filter_upwards [hcocycle] with ω hω
    by_cases hωD : Z ω ∈ D
    · simp only [H, indicator_of_mem hωD]
      exact congrArg Φ (hω 0 s t s.2 hst.le q₀)
    · simp only [H, indicator_of_notMem hωD]
  -- Integrate the future section using the very same transition kernel.
  have hinner (z : Set.Iic s → AppendixD.RadonQuotient) :
      (∫ ω, H (ω, z) ∂M.probability) =
        D.indicator (fun z' => ψ (z' ⟨s, le_rfl⟩)) z := by
    by_cases hz : z ∈ D
    · simpa only [H, indicator_of_mem hz] using (hsection (z ⟨s, le_rfl⟩)).2
    · simp only [H, indicator_of_notMem hz, integral_zero]
  simp_rw [hinner] at houterIntegral heq
  have houterMeasurable : Measurable
      (D.indicator (fun z => ψ (z (⟨s, le_rfl⟩ : Set.Iic s)))) :=
    (hψ.comp (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s))).indicator hD
  have houter := integral_map (μ := M.probability) hZm.aemeasurable
    houterMeasurable.aestronglyMeasurable
  exact ⟨hdiagonal.congr hleft, houterIntegral.comp_measurable hZm,
    (integral_congr_ae hleft).symm.trans (heq.trans houter)⟩

/-- `Sst`, `SHE-kernel`, `lm:SHE-MC.ii`: the quotient action and its continuous-slice
transition semigroup give the Markov conditional expectation for the full coordinate
path sampled under the original product of noise and initial distribution. -/
theorem exists_quotient_transition_semigroup_with_path_markov_law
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
        (∀ (s : ℝ) (t : Set.Ici s) (f : AppendixCExtension.State),
          π ⟨t.1 - s, sub_nonneg.mpr t.2⟩ (continuousStateClass f) =
            Measure.map continuousStateClass (AppendixCExtension.sheKernel M s t f)) ∧
        (∀ st q Φ, AppendixCExtension.IsBoundedBorelTest Φ →
          Integrable Φ (π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) ∧
          Integrable (fun ω => Φ (S ω st q)) M.probability ∧
          (∫ q', Φ q' ∂π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) =
            ∫ ω, Φ (S ω st q) ∂M.probability) ∧
        π 0 = Kernel.id ∧
        (∀ a b : ℝ≥0, π (a + b) = (π b).comp (π a)) ∧
        (∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
          is_quotient_markov_law ν π (quotientPathLaw M.probability ν S)) := by
  classical
  let := M.isProbability
  -- Keep all the witnesses and clauses of the accepted continuous-slice theorem.
  obtain ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle,
    π, hmarkov, hlaw, hslice, htest, hzero, hsemigroup⟩ :=
    exists_quotient_transition_semigroup_with_continuous_slice M
  refine ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle,
    π, hmarkov, hlaw, hslice, htest, hzero, hsemigroup, ?_⟩
  intro ν hν
  let := hν
  let X : Ω × AppendixD.RadonQuotient → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun p u => S p.1 ⟨(0, (u : ℝ)), u.2⟩ p.2
  have hX : Measurable X := Measurable.of_eval fun u => hmeasurable _
  let Q := quotientPathLaw M.probability ν S
  have hQ : Q = Measure.map X (M.probability.prod ν) := rfl
  have hQprob : IsProbabilityMeasure Q := by
    rw [hQ]
    infer_instance
  let := hQprob
  refine ⟨hQprob, ?_, ?_⟩
  · -- At time zero the diagonal action leaves the sampled initial class unchanged.
    change Measure.map (fun p => p 0) Q = ν
    rw [hQ, Measure.map_map (measurable_pi_apply 0) hX]
    have heval : (fun p => (X p) 0) = Prod.snd := by
      funext p
      exact hinitial p.1 0 p.2
    change Measure.map (fun p => (X p) 0) (M.probability.prod ν) = ν
    rw [heval, Measure.map_snd_prod, measure_univ, one_smul]
  intro s t hst Φ hΦ
  let := hmarkov (t - s)
  let ψ : AppendixD.RadonQuotient → ℝ := fun q => ∫ x, Φ x ∂π (t - s) q
  have hψ : Measurable ψ := hΦ.1.stronglyMeasurable.integral_kernel.measurable
  obtain ⟨C, hC⟩ := hΦ.2
  have hψbound (q : AppendixD.RadonQuotient) : |ψ q| ≤ C := by
    have h := norm_integral_le_of_norm_le_const (f := Φ) (C := C)
      (μ := π (t - s) q) (Filter.Eventually.of_forall
        (fun x => (show ‖Φ x‖ ≤ C by simpa only [Real.norm_eq_abs] using hC x)))
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
      mul_one] using h
  have htestInt (q : AppendixD.RadonQuotient) : Integrable Φ (π (t - s) q) :=
    integrable_of_bounded_measurable _ hΦ.1 ⟨C, hC⟩
  have hf : Integrable (fun p : ℝ≥0 → AppendixD.RadonQuotient => Φ (p t)) Q :=
    integrable_of_bounded_measurable Q (hΦ.1.comp (measurable_pi_apply t))
      ⟨C, fun p => hC (p t)⟩
  have hg : Integrable (fun p : ℝ≥0 → AppendixD.RadonQuotient => ψ (p s)) Q :=
    integrable_of_bounded_measurable Q (hψ.comp (measurable_pi_apply s))
      ⟨C, fun p => hψbound (p s)⟩
  -- The past restriction is measurable, and evaluation at its last time is a coordinate.
  let R : (ℝ≥0 → AppendixD.RadonQuotient) → (Set.Iic s → AppendixD.RadonQuotient) :=
    fun p u => p u.1
  have hR : Measurable R := Measurable.of_eval fun u => measurable_pi_apply u.1
  have hpast : quotientPathPast s ≤
      (inferInstance : MeasurableSpace (ℝ≥0 → AppendixD.RadonQuotient)) := hR.comap_le
  have hRp : Measurable[quotientPathPast s] R := comap_measurable R
  have hevalPast : Measurable[quotientPathPast s]
      (fun p : ℝ≥0 → AppendixD.RadonQuotient => p s) :=
    (measurable_pi_apply (⟨s, le_rfl⟩ : Set.Iic s)).comp hRp
  have hgpast : Measurable[quotientPathPast s]
      (fun p : ℝ≥0 → AppendixD.RadonQuotient => ψ (p s)) := hψ.comp hevalPast
  refine ⟨htestInt, hf, hg, ?_⟩
  -- Equal times reduce to the identity kernel and a past-measurable test.
  rcases eq_or_lt_of_le hst with rfl | hstrict
  · have hψzero : ψ = Φ := by
      funext q
      simp only [ψ, tsub_self, hzero, Kernel.id_apply]
      exact integral_dirac' _ _ hΦ.1.stronglyMeasurable
    change Q[fun p => Φ (p s) | quotientPathPast s] =ᵐ[Q] fun p => ψ (p s)
    rw [hψzero]
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable hpast (hΦ.1.comp hevalPast).stronglyMeasurable hf)
  -- Conditional-expectation uniqueness reduces strict times to all past events.
  apply (ae_eq_condExp_of_forall_setIntegral_eq hpast hf
    (fun _ _ _ => hg.integrableOn) ?_ hgpast.stronglyMeasurable.aestronglyMeasurable).symm
  intro E hE _
  obtain ⟨D, hD, rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hE
  have hED : MeasurableSet (R ⁻¹' D) := hR hD
  -- Pull back the indicated tests along the literal full path map.
  rw [← integral_indicator hED, ← integral_indicator hED, hQ]
  have hgm : Measurable ((R ⁻¹' D).indicator (fun z => ψ (z s))) :=
    (hψ.comp (measurable_pi_apply s)).indicator hED
  have hfm : Measurable ((R ⁻¹' D).indicator (fun z => Φ (z t))) :=
    (hΦ.1.comp (measurable_pi_apply t)).indicator hED
  rw [integral_map hX.aemeasurable hgm.aestronglyMeasurable,
    integral_map hX.aemeasurable hfm.aestronglyMeasurable]
  have hgi : Integrable
      (fun p : Ω × AppendixD.RadonQuotient =>
        (R ⁻¹' D).indicator (fun z => ψ (z s)) (X p)) (M.probability.prod ν) :=
    ((hg.indicator hED).comp_measurable hX)
  have hfi : Integrable
      (fun p : Ω × AppendixD.RadonQuotient =>
        (R ⁻¹' D).indicator (fun z => Φ (z t)) (X p)) (M.probability.prod ν) :=
    ((hf.indicator hED).comp_measurable hX)
  -- Fubini leaves the original noise integral for each fixed initial class.
  rw [integral_prod_symm _ hgi, integral_prod_symm _ hfi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q₀
  have helapsed : (⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hstrict.le⟩ : ℝ≥0) = t - s :=
    Subtype.ext (NNReal.coe_sub hst).symm
  have hsection (q : AppendixD.RadonQuotient) :
      Integrable (fun ω => Φ (S ω ⟨((s : ℝ), (t : ℝ)), hstrict.le⟩ q)) M.probability ∧
      (∫ ω, Φ (S ω ⟨((s : ℝ), (t : ℝ)), hstrict.le⟩ q) ∂M.probability) = ψ q := by
    have h := (htest ⟨((s : ℝ), (t : ℝ)), hstrict.le⟩ q Φ hΦ).2
    rw [helapsed] at h
    exact ⟨h.1, h.2.symm⟩
  have heq := (quotient_restricted_past_integral M S hgraph hinitial hcocycle
    s t hstrict q₀ Φ ψ hΦ hψ hsection D hD).2.2
  -- The two indicators are the same preimage event in full and restricted paths.
  change (∫ ω, (R ⁻¹' D).indicator (fun z => ψ (z s)) (X (ω, q₀))
      ∂M.probability) =
    ∫ ω, (R ⁻¹' D).indicator (fun z => Φ (z t)) (X (ω, q₀)) ∂M.probability
  convert heq.symm using 1 <;>
    apply integral_congr_ae <;> apply Filter.Eventually.of_forall <;> intro ω <;>
    by_cases hω : R (X (ω, q₀)) ∈ D <;>
    simp only [indicator_apply, mem_preimage, hω, ite_true, ite_false, R, X]

end KPZErgodicity

end
