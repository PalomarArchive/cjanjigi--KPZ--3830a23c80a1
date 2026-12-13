module

public import KPZErgodicity.AppendixC.WindowMean
public import KPZErgodicity.Frozen.AppendixC.Extension.ThetaS
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.BandIndep
import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance

/-! Pullback, Fubini and touching-window correlation identities for `pr:bfP3(b)`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `b419` and `pr:bfP3(b)`: fixed-shift preservation and bounded Fubini put
fresh noise outside or inside the transition-state integral interchangeably. -/
theorem window_average_swap (M : SHEModel Ω) (S τ : ℝ)
    (b : GammaS S → ℝ) (hb : IsBoundedBorelTest b)
    (ν : Measure State) [IsProbabilityMeasure ν] :
    (∀ g, Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    (∀ ω' : ShiftedSample M τ, Integrable
      (fun g => b (jointS M S (shiftSample M τ ω', g))) ν) ∧
    Integrable (fun ω' : ShiftedSample M τ =>
      ∫ g, b (jointS M S (shiftSample M τ ω', g)) ∂ν) (shiftedProbability M τ) ∧
    Integrable (fun g => ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M) ν ∧
    (∫ ω', ∫ g, b (jointS M S (shiftSample M τ ω', g)) ∂ν
      ∂shiftedProbability M τ) =
      ∫ g, (∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M) ∂ν := by
  let := (sample_probability_provider M).2.1
  let := ((sample_probability_provider M).2.2.2 τ).2.1
  have hm := hb.1.comp (measurable_jointS M S)
  have hshift := shiftSample_measurePreserving M τ
  have hfresh : Measurable (fun z : ShiftedSample M τ × State =>
      b (jointS M S (shiftSample M τ z.1, z.2))) :=
    hm.comp ((hshift.measurable.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨C, hC⟩ := hb.2
  have hi : Integrable (fun z : ShiftedSample M τ × State =>
      b (jointS M S (shiftSample M τ z.1, z.2)))
      ((shiftedProbability M τ).prod ν) :=
    ⟨hfresh.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall (fun z => hC _))⟩
  have hsections (ω' : ShiftedSample M τ) : Integrable
      (fun g => b (jointS M S (shiftSample M τ ω', g))) ν :=
    ⟨(hfresh.comp measurable_prodMk_left).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall (fun g => hC _))⟩
  have hav := window_average_bounded M S b hb
  have havint : Integrable (fun g => ∫ ω, b (jointS M S (ω, g))
      ∂sampleProbability M) ν :=
    ⟨hav.2.1.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall hav.2.2.choose_spec)⟩
  refine ⟨hav.1, hsections, hi.integral_prod_left, havint, ?_⟩
  -- Swap the bounded product integral, then transport each noise section.
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with g
  rw [← hshift.map_eq]
  exact (integral_map hshift.measurable.aemeasurable
    (hm.comp measurable_prodMk_right).aestronglyMeasurable).symm

/-- `pr:bfP3(b)`: a nonnegative shift commutes with restriction of the whole pair. -/
theorem restrictS_theta (S τ : ℝ) (hτ : 0 ≤ τ) (p : Gamma) :
    restrictS S (theta τ p) = thetaS S τ hτ (restrictS S p) := by
  apply Prod.ext <;> ext q <;> rfl

/-- `pr:bfP3(b)`: the prescribed restriction law transports bounded correlation
tests to the independently initialized future path, with both integrability guards. -/
theorem window_correlation_pullback (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (S τ : ℝ) (hτ : 0 ≤ τ) (a b : GammaS S → ℝ)
    (ha : IsBoundedBorelTest a) (hb : IsBoundedBorelTest b) :
    Integrable (fun p => a (restrictS S p) * b (restrictS S (theta τ p))) Q ∧
    Integrable (fun z => a (jointS M S z) *
      b (thetaS S τ hτ (jointS M S z))) ((sampleProbability M).prod P) ∧
    (∫ p, a (restrictS S p) * b (restrictS S (theta τ p)) ∂Q) =
      ∫ z, a (jointS M S z) * b (thetaS S τ hτ (jointS M S z))
        ∂(sampleProbability M).prod P := by
  let := hQ.1
  let := (sample_probability_provider M).2.1
  have hr := continuous_restrictS S
  have ht : Continuous (thetaS S τ hτ) := by
    exact ((ContinuousMap.continuous_precomp _).comp continuous_fst).prodMk
      ((ContinuousMap.continuous_precomp _).comp continuous_snd)
  let F := fun p : GammaS S => a p * b (thetaS S τ hτ p)
  have hF : Measurable F := ha.1.mul (hb.1.comp ht.measurable)
  obtain ⟨A, hA⟩ := ha.2
  obtain ⟨B, hB⟩ := hb.2
  have hbound (p : GammaS S) : |F p| ≤ |A| * |B| := by
    exact (abs_mul _ _).le.trans (mul_le_mul
      ((hA p).trans (le_abs_self A))
      ((hB _).trans (le_abs_self B)) (abs_nonneg _) (abs_nonneg _))
  have hpS : IsProbabilityMeasure (pS M P S) := by
    unfold pS
    infer_instance
  let := hpS
  have hi : Integrable F (pS M P S) :=
    ⟨hF.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall hbound)⟩
  have hpull : Integrable (fun p => F (restrictS S p)) Q := by
    rw [← hQ.2 S] at hi
    exact (integrable_map_measure hF.aestronglyMeasurable hr.measurable.aemeasurable).mp hi
  have hjoint := (measurable_jointS M S)
  have hprod : Integrable (fun z => F (jointS M S z)) ((sampleProbability M).prod P) :=
    (integrable_map_measure hF.aestronglyMeasurable hjoint.aemeasurable).mp hi
  have heq : (∫ p, F (restrictS S p) ∂Q) =
      ∫ z, F (jointS M S z) ∂(sampleProbability M).prod P := by
    rw [← integral_map hr.measurable.aemeasurable hF.aestronglyMeasurable,
      hQ.2 S, pS, integral_map hjoint.aemeasurable hF.aestronglyMeasurable]
  simpa only [F, restrictS_theta S τ hτ] using And.intro hpull (And.intro hprod heq)

/-- `pr:bfP3(b)`: bounded noise averages are integrable against every
transition law, and their product with a bounded earlier test is integrable. -/
theorem window_response_integrable (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (S T U : ℝ) (hST : S ≤ T) (hTU : T ≤ U)
    (a b : GammaS S → ℝ) (ha : IsBoundedBorelTest a) (hb : IsBoundedBorelTest b) :
    let ψ := fun g : State => ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M
    (∀ g, Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    (∀ f, Integrable ψ (sheKernel M T ⟨U, hTU⟩ f)) ∧
    Integrable (fun z : Sample M × State => a (jointS M S z) *
      ∫ g, ψ g ∂sheKernel M T ⟨U, hTU⟩ (sols M S ⟨T, hST⟩ z.1 z.2))
      ((sampleProbability M).prod P) := by
  let := (sample_probability_provider M).2.1
  dsimp only
  obtain ⟨hsections, hm, C, hC⟩ := window_average_bounded M S b hb
  let ψ := fun g : State => (windowMean M S b hb g).1
  have hi (f : State) : Integrable ψ (sheKernel M T ⟨U, hTU⟩ f) := by
    let := sheKernel_probability M T ⟨U, hTU⟩ f
    exact ⟨hm.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Eventually.of_forall hC)⟩
  obtain ⟨K, _, _, _, hhom, _⟩ := exists_she_markov_semigroup M
  let d : ℝ≥0 := ⟨U - T, sub_nonneg.mpr hTU⟩
  have hk (f : State) : sheKernel M T ⟨U, hTU⟩ f = K d f := by
    have ht : T + (d : ℝ) = U := add_sub_cancel _ _
    simpa only [ht] using hhom T d f
  have hmean : Measurable (fun f => ∫ g, ψ g ∂sheKernel M T ⟨U, hTU⟩ f) := by
    simp_rw [hk]
    exact hm.stronglyMeasurable.integral_kernel.measurable
  have hmeanbound (f : State) : |∫ g, ψ g ∂sheKernel M T ⟨U, hTU⟩ f| ≤ C := by
    let := sheKernel_probability M T ⟨U, hTU⟩ f
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
      mul_one] using norm_integral_le_of_norm_le_const
        (μ := sheKernel M T ⟨U, hTU⟩ f) (f := ψ) (C := C)
        (Eventually.of_forall hC)
  have hstate := ((readouts_measurable_provider M).1 S).2 ⟨T, hST⟩
  have hresponse := (ha.1.comp (measurable_jointS M S)).mul
    (hmean.comp hstate)
  obtain ⟨A, hA⟩ := ha.2
  refine ⟨hsections, hi, hresponse.aestronglyMeasurable, ?_⟩
  apply HasFiniteIntegral.of_bounded (C := |A| * |C|)
  filter_upwards [] with z
  change |a (jointS M S z) * _| ≤ _
  rw [abs_mul]
  exact mul_le_mul ((hA _).trans (le_abs_self A))
    ((hmeanbound _).trans (le_abs_self C)) (abs_nonneg _) (abs_nonneg _)

private theorem conull_subtype_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : X → Prop) (hp : MeasurableSet {x | p x})
    (hfull : ∀ᵐ x ∂μ, p x) :
    MeasurePreserving (Subtype.val : {x // p x} → X)
      (μ.comap Subtype.val) μ := by
  refine ⟨measurable_subtype_coe, ?_⟩
  exact ((MeasurableEmbedding.subtype_coe hp).map_comap μ).trans
    (Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hfull] with x hx
      exact ⟨⟨x, hx⟩, rfl⟩))

private theorem conull_subtype_inclusion_preserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p q : X → Prop)
    (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x})
    (hfullp : ∀ᵐ x ∂μ, p x) (hfullq : ∀ᵐ x ∂μ, q x)
    (hpq : ∀ x, p x → q x) :
    MeasurePreserving (fun x : {x // p x} => (⟨x.1, hpq x.1 x.2⟩ : {x // q x}))
      (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  have hm : Measurable (fun x : {x // p x} => (⟨x.1, hpq x.1 x.2⟩ : {x // q x})) :=
    measurable_subtype_coe.subtype_mk
  refine ⟨hm, ?_⟩
  apply (MeasurableEmbedding.subtype_coe hq).map_injective
  have hcomp := Measure.map_map
    (μ := μ.comap (Subtype.val : {x // p x} → X))
    (measurable_subtype_coe : Measurable (Subtype.val : {x // q x} → X)) hm
  exact hcomp.trans ((conull_subtype_preserving μ p hp hfullp).map_eq.trans
    (conull_subtype_preserving μ q hq hfullq).map_eq.symm)

/-- `pr:bfP3(b)`: the past, including independent initialization, is independent
of the future half-line even when the two slabs share their boundary time. -/
theorem window_early_future_indep (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (T : ℝ) :
    Indep (earlyField M T) (futureField M T) (M.probability.prod P) := early_future_indep M P T

/-- `pr:bfP3(b)`: at the touching endpoint, the future slab is independent
of the earlier history conditional on the endpoint state. Both correlation
integrals and every fresh-noise section are integrable. -/
theorem window_endpoint_identity (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (S τ : ℝ) (hτ : 0 ≤ τ) (a b : GammaS S → ℝ)
    (ha : IsBoundedBorelTest a) (hb : IsBoundedBorelTest b)
    (haHist : Measurable[history M S (S + τ)] (fun z => a (jointS M S z))) :
    (∀ g, Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    Integrable (fun p => a (restrictS S p) * b (restrictS S (theta τ p))) Q ∧
    Integrable (fun z : Sample M × State => a (jointS M S z) *
      (∫ ω, b (jointS M S (ω, sols M S
        ⟨S + τ, le_add_of_nonneg_right hτ⟩ z.1 z.2)) ∂sampleProbability M))
      ((sampleProbability M).prod P) ∧
    (∫ p, a (restrictS S p) * b (restrictS S (theta τ p)) ∂Q) =
      ∫ z : Sample M × State, a (jointS M S z) *
        (∫ ω, b (jointS M S (ω, sols M S
          ⟨S + τ, le_add_of_nonneg_right hτ⟩ z.1 z.2)) ∂sampleProbability M)
        ∂(sampleProbability M).prod P := by
  classical
  let := M.isProbability
  let := (sample_probability_provider M).2.1
  let T := S + τ
  have hST : S ≤ T := le_add_of_nonneg_right hτ
  let μ := (sampleProbability M).prod P
  let ψ := fun g : State => (windowMean M S b hb g).1
  obtain ⟨hsections, hmean, Cb, hCb⟩ := window_average_bounded M S b hb
  obtain ⟨Ca, hCa⟩ := ha.2
  have hstate := ((readouts_measurable_provider M).1 S).2 ⟨T, hST⟩
  let Corr := fun z : Sample M × State => a (jointS M S z) *
    b (thetaS S τ hτ (jointS M S z))
  let Resp := fun z : Sample M × State => a (jointS M S z) *
    ψ (sols M S ⟨T, hST⟩ z.1 z.2)
  obtain ⟨hQint, hCorr, hpull⟩ := window_correlation_pullback M P Q hQ S τ hτ a b ha hb
  have hResp : Integrable Resp μ := by
    refine ⟨((ha.1.comp (measurable_jointS M S)).mul
      (hmean.comp hstate)).aestronglyMeasurable, ?_⟩
    apply HasFiniteIntegral.of_bounded (C := |Ca| * |Cb|)
    filter_upwards [] with z
    exact (abs_mul _ _).le.trans (mul_le_mul ((hCa _).trans (le_abs_self Ca))
      ((hCb _).trans (le_abs_self Cb)) (abs_nonneg _) (abs_nonneg _))
  -- Work on the common conull subtype so both physical readouts are literal.
  let good := fun ω => IsRegularSample M ω ∧ IsRegularSample M (M.noiseShift τ ω)
  have hp := (sample_probability_provider M).1
  have hq := ((sample_probability_provider M).2.2.2 τ).1
  have hfullp := physical_solution_regular_ae_provider M
  have hfullq := (M.shiftPreserving τ).quasiMeasurePreserving.ae hfullp
  have hgoodset : MeasurableSet {ω | good ω} := hp.inter hq
  have hgood : ∀ᵐ ω ∂M.probability, good ω := hfullp.and hfullq
  let G := {ω // good ω}
  let ν : Measure G := M.probability.comap Subtype.val
  let gs : G → Sample M := fun ω => ⟨ω.1, ω.2.1⟩
  let gt : G → ShiftedSample M τ := fun ω => ⟨ω.1, ω.2.2⟩
  have hν : IsProbabilityMeasure ν :=
    (MeasurableEmbedding.subtype_coe hgoodset).isProbabilityMeasure_comap (by
      filter_upwards [hgood] with ω hω
      exact ⟨⟨ω, hω⟩, rfl⟩)
  let := hν
  have hgs : MeasurePreserving gs ν (sampleProbability M) :=
    conull_subtype_inclusion_preserving M.probability good (IsRegularSample M)
      hgoodset hp hgood hfullp (fun _ h => h.1)
  have hgt : MeasurePreserving gt ν (shiftedProbability M τ) :=
    conull_subtype_inclusion_preserving M.probability good
      (fun ω => IsRegularSample M (M.noiseShift τ ω)) hgoodset hq hgood hfullq
      (fun _ h => h.2)
  have hraw := conull_subtype_preserving M.probability good hgoodset hgood
  let X := G × State
  let μX : Measure X := ν.prod P
  let F : X → Sample M × State := fun z => (gs z.1, z.2)
  let R : X → Ω × State := fun z => (z.1.1, z.2)
  have hF : MeasurePreserving F μX μ := hgs.prod (MeasurePreserving.id P)
  have hR : MeasurePreserving R μX (M.probability.prod P) :=
    hraw.prod (MeasurePreserving.id P)
  let mX : MeasurableSpace X := inferInstance
  let A := MeasurableSpace.comap R (earlyField M T)
  let : MeasurableSpace X := mX
  let B := MeasurableSpace.comap R (futureField M T)
  let : MeasurableSpace X := mX
  have hE : earlyField M T ≤ (inferInstance : MeasurableSpace (Ω × State)) :=
    sup_le ((MeasurableSpace.comap_mono (GreensCDRP.noiseSigma_le
      M.probability M.noise M.whiteNoise.1 _ _ _)).trans measurable_fst.comap_le)
      measurable_snd.comap_le
  have hL : futureField M T ≤ (inferInstance : MeasurableSpace (Ω × State)) :=
    (MeasurableSpace.comap_mono (GreensCDRP.noiseSigma_le
      M.probability M.noise M.whiteNoise.1 _ _ _)).trans measurable_fst.comap_le
  have hA : A ≤ mX := (MeasurableSpace.comap_mono hE).trans hR.measurable.comap_le
  have hB : B ≤ mX := (MeasurableSpace.comap_mono hL).trans hR.measurable.comap_le
  have hind : Indep A B μX :=
    PathLaws.indep_comap_measurePreserving hE hL hR (window_early_future_indep M P T)
  have hFpast : Measurable[A, sampleProductField M (earlyField M T)] F := by
    apply Measurable.of_comap_le
    simp only [sampleProductField, MeasurableSpace.comap_comp]
    exact le_rfl
  have haA : Measurable[A] (fun z : X => a (jointS M S (F z))) :=
    (haHist.mono (history_le_sample_earlyField M S T) le_rfl).comp hFpast
  have hZpast : Measurable[sampleProductField M (earlyField M T)]
      (fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2) := by
    apply Measurable.of_comap_le
    exact (le_iSup_of_le (⟨⟨T, hST⟩, le_rfl⟩ : {t : Set.Ici S // (t : ℝ) ≤ T})
      le_rfl).trans (le_sup_right.trans (history_le_sample_earlyField M S T))
  let Y := {r : ℝ // |r| ≤ |Ca|} × State
  let W : X → Y := fun z =>
    (⟨a (jointS M S (F z)), (hCa _).trans (le_abs_self Ca)⟩,
      sols M S ⟨T, hST⟩ (gs z.1) z.2)
  have hW : Measurable[A] W := by
    apply Measurable.prodMk
    · exact haA.subtype_mk
    · exact Measurable.comp
        (g := fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2)
        (f := F) hZpast hFpast
  let H : X × Y → ℝ := fun q => q.2.1.1 *
    b (jointS M S (shiftSample M τ (gt q.1.1), q.2.2))
  have hfresh : Measurable[B.prod inferInstance]
      (fun q : X × Y => jointS M S (shiftSample M τ (gt q.1.1), q.2.2)) := by
    refine Measurable.comp
      (g := fun z : ShiftedSample M τ × State => jointS M S (shiftSample M τ z.1, z.2))
      (f := fun q : X × Y => (gt q.1.1, q.2.2))
      (fresh_joint_slab_measurable M S τ) ?_
    have hs : Measurable[B.prod inferInstance] (fun q : X × Y => q.2.2) :=
      measurable_snd.snd
    apply Measurable.of_comap_le
    simp only [B, futureField, MeasurableSpace.comap_comp, MeasurableSpace.prod,
      MeasurableSpace.comap_sup]
    apply sup_le le_sup_left
    simpa only [B, futureField, MeasurableSpace.prod, MeasurableSpace.comap_comp,
      Function.comp_def, gt, R, T, EReal.coe_add]
      using hs.comap_le
  have hH : Measurable[B.prod inferInstance] H :=
    (measurable_subtype_coe.comp measurable_snd.fst).mul (hb.1.comp hfresh)
  have hHbound : ∃ D : ℝ, ∀ q, |H q| ≤ D := by
    obtain ⟨D, hD⟩ := hb.2
    refine ⟨|Ca| * |D|, fun q => ?_⟩
    exact (abs_mul _ _).le.trans (mul_le_mul q.2.1.2
      ((hD _).trans (le_abs_self D)) (abs_nonneg _) (abs_nonneg _))
  -- Independence averages the fresh slab while keeping the early test and state.
  obtain ⟨_, _, _, heq⟩ := PathLaws.integral_independent_readout μX A B hA hB hind W hW H hH hHbound
  have hHm : Measurable H :=
    hH.mono (sup_le_sup (MeasurableSpace.comap_mono hB) le_rfl) le_rfl
  have hinner : StronglyMeasurable (fun y => ∫ x, H (x, y) ∂μX) :=
    hHm.stronglyMeasurable.integral_prod_left'
  rw [integral_map (hW.mono hA le_rfl).aemeasurable hinner.aestronglyMeasurable] at heq
  have hnoise : MeasurePreserving (fun z : X => shiftSample M τ (gt z.1))
      μX (sampleProbability M) :=
    (shiftSample_measurePreserving M τ).comp
      (hgt.comp (measurePreserving_fst (μ := ν) (ν := P)))
  have haverage (y : Y) : (∫ x, H (x, y) ∂μX) = y.1.1 * ψ y.2 := by
    change (∫ x, y.1.1 * b (jointS M S (shiftSample M τ (gt x.1), y.2)) ∂μX) = _
    rw [integral_const_mul]
    congr 1
    change _ = ∫ ω, b (jointS M S (ω, y.2)) ∂sampleProbability M
    rw [← hnoise.map_eq]
    exact (integral_map hnoise.measurable.aemeasurable
      ((hb.1.comp (measurable_jointS M S)).comp
        measurable_prodMk_right).aestronglyMeasurable).symm
  simp_rw [haverage] at heq
  have hrestart : ∀ᵐ z ∂μX, thetaS S τ hτ (jointS M S (F z)) =
      jointS M S (shiftSample M τ (gt z.1),
        sols M S ⟨T, hST⟩ (gs z.1) z.2) := by
    have hg := hraw.quasiMeasurePreserving.ae (joint_shift_restart_ae M S τ hτ)
    filter_upwards [(measurePreserving_fst (μ := ν) (ν := P)).quasiMeasurePreserving.ae hg]
      with z hz
    exact hz z.1.2.1 z.1.2.2 z.2
  have hleft : (∫ x, H (x, W x) ∂μX) = ∫ x, Corr (F x) ∂μX := by
    apply integral_congr_ae
    filter_upwards [hrestart] with x hx
    exact congrArg (fun p : GammaS S => a (jointS M S (F x)) * b p) hx.symm
  have hcmap : AEStronglyMeasurable Corr (Measure.map F μX) := by
    rw [hF.map_eq]
    exact hCorr.aestronglyMeasurable
  have hrmap : AEStronglyMeasurable Resp (Measure.map F μX) := by
    rw [hF.map_eq]
    exact hResp.aestronglyMeasurable
  have hcalc : (∫ z, Corr z ∂μ) = ∫ z, Resp z ∂μ := by
    calc
      _ = ∫ x, Corr (F x) ∂μX := by
        rw [← hF.map_eq]
        exact integral_map hF.measurable.aemeasurable hcmap
      _ = ∫ x, Resp (F x) ∂μX := hleft.symm.trans heq
      _ = _ := by
        rw [← hF.map_eq]
        exact (integral_map hF.measurable.aemeasurable hrmap).symm
  exact ⟨hsections, hQint, hResp, hpull.trans hcalc⟩

end KPZErgodicity.AppendixCExtension
