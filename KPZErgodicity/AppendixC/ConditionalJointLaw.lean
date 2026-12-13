module

public import KPZErgodicity.AppendixC.TransitionKernels
public import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
public import KPZErgodicity.Frozen.AppendixC.Extension.IsBoundedBorelTest
public import KPZErgodicity.Frozen.AppendixC.Extension.ThetaS
import PathLaws.Measure.ThreeBlockConditioning
import Mathlib.Probability.Kernel.MeasurableIntegral
import GreensCDRP.Noise.SigmaBasic
public import KPZErgodicity.AppendixC.SampleRetraction

/-! The joint three-block conditional-law calculation in `b419` and `pr:bfP3(b)`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `b419`, `pr:bfP3(b)`: bounded joint tests have all the integrability
properties required for the conditional-law calculation. -/
theorem conditional_joint_law_integrable
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (S T τ : ℝ) (hST : S ≤ T) (hTτ : T < S + τ)
    (Φ : GammaS S → ℝ) (hΦ : IsBoundedBorelTest Φ) :
    let hτ : 0 ≤ τ := by linarith
    let μ := (sampleProbability M).prod P
    let test := fun z => Φ (thetaS S τ hτ (jointS M S z))
    let fresh := fun g : State => fun ω' =>
      Φ (jointS M S (shiftSample M τ ω', g))
    let response := fun z : Sample M × State =>
      ∫ ω', ∫ g, fresh g ω'
        ∂sheKernel M T ⟨S + τ, hTτ.le⟩
          (sols M S ⟨T, hST⟩ z.1 z.2)
        ∂shiftedProbability M τ
    Integrable test μ ∧
    (∀ z : Sample M × State,
      (∀ ω' : ShiftedSample M τ,
        Integrable (fun g => fresh g ω')
          (sheKernel M T ⟨S + τ, hTτ.le⟩
            (sols M S ⟨T, hST⟩ z.1 z.2))) ∧
      Integrable
        (fun ω' => ∫ g, fresh g ω'
          ∂sheKernel M T ⟨S + τ, hTτ.le⟩
            (sols M S ⟨T, hST⟩ z.1 z.2))
        (shiftedProbability M τ)) ∧
    Integrable response μ := by
  dsimp only
  let := (sample_probability_provider M).2.1
  let := ((sample_probability_provider M).2.2.2 τ).2.1
  obtain ⟨C, hC⟩ := hΦ.2
  let fresh : ShiftedSample M τ × State → ℝ := fun q =>
    Φ (jointS M S (shiftSample M τ q.1, q.2))
  have hfresh : Measurable fresh :=
    hΦ.1.comp (((readouts_measurable_provider M).1 S).1.comp
      (((readouts_measurable_provider M).2 τ |>.comp measurable_fst).prodMk measurable_snd))
  -- Fixed translations are continuous precomposition on both path coordinates.
  have htheta : Measurable (thetaS S τ (show 0 ≤ τ by linarith)) := by
    apply Measurable.prodMk
    · apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      exact (ContinuousMap.measurable_eval
        (⟨(q.1.1 + τ, q.1.2.1, q.1.2.2.1 + τ, q.1.2.2.2),
          by linarith only [q.2.1, hST, hTτ], by dsimp; linarith only [q.2.2]⟩ : US S)).comp measurable_fst
    · apply ContinuousMap.measurable_iff_eval.mpr
      intro q
      exact (ContinuousMap.measurable_eval
        (⟨(q.1.1 + τ, q.1.2.1, q.1.2.2.1 + τ, q.1.2.2.2),
          by linarith only [q.2.1, hST, hTτ],
          by linarith only [q.2.2, hST, hTτ]⟩ : RS S)).comp measurable_snd
  have htest : Integrable
      (fun z => Φ (thetaS S τ (show 0 ≤ τ by linarith) (jointS M S z)))
      ((sampleProbability M).prod P) :=
    ⟨(hΦ.1.comp (htheta.comp
      ((readouts_measurable_provider M).1 S).1)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun _ => hC _)⟩
  -- Express the transition law as a measurable kernel in its starting state.
  obtain ⟨K, hmark, _, _, hhom, _⟩ := exists_she_markov_semigroup M
  let d : ℝ≥0 := ⟨S + τ - T, sub_nonneg.mpr hTτ.le⟩
  have hlaw (g : State) : sheKernel M T ⟨S + τ, hTτ.le⟩ g = K d g := by
    have h := hhom T d g
    have ht : (⟨S + τ, hTτ.le⟩ : Set.Ici T) =
        ⟨T + (d : ℝ), le_add_of_nonneg_right d.2⟩ :=
      Subtype.ext (by change S + τ = T + (S + τ - T); ring)
    rw [ht]
    exact h
  let := hmark d
  let L : Kernel (State × ShiftedSample M τ) State :=
    (K d).comap Prod.fst measurable_fst
  have hm : Measurable (fun q : State × ShiftedSample M τ =>
      ∫ g, fresh (q.2, g) ∂K d q.1) :=
    (show StronglyMeasurable (fun q : (State × ShiftedSample M τ) × State =>
      fresh (q.1.2, q.2)) from
        (hfresh.comp (measurable_fst.snd.prodMk measurable_snd)).stronglyMeasurable
      ).integral_kernel_prod_right' (κ := L) |>.measurable
  have hsec (g : State) (ω' : ShiftedSample M τ) :
      Integrable (fun f => fresh (ω', f)) (K d g) :=
    ⟨(hfresh.comp measurable_prodMk_left).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun _ => hC _)⟩
  have hb (g : State) (ω' : ShiftedSample M τ) :
      ‖∫ f, fresh (ω', f) ∂K d g‖ ≤ C :=
    by
      simpa using norm_integral_le_of_norm_le_const
        (μ := K d g) (f := fun f => fresh (ω', f)) (ae_of_all _ fun _ => hC _)
  have hout (g : State) : Integrable
      (fun ω' => ∫ f, fresh (ω', f) ∂K d g) (shiftedProbability M τ) :=
    ⟨(hm.comp measurable_prodMk_left).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun ω' => hb g ω')⟩
  have hresponse : Measurable (fun g : State =>
      ∫ ω', ∫ f, fresh (ω', f) ∂K d g ∂shiftedProbability M τ) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨htest, ?_, ?_⟩
  · intro z
    simp_rw [hlaw]
    exact ⟨hsec _, hout _⟩
  · simp_rw [hlaw]
    refine ⟨(hresponse.comp (((readouts_measurable_provider M).1 S).2 _)).aestronglyMeasurable, ?_⟩
    apply HasFiniteIntegral.of_bounded (C := C)
    exact ae_of_all _ fun z => by
      simpa using norm_integral_le_of_norm_le_const
        (μ := shiftedProbability M τ)
        (f := fun ω' => ∫ f, fresh (ω', f) ∂K d (sols M S ⟨T, hST⟩ z.1 z.2))
        (ae_of_all _ fun ω' => hb _ ω')

/-- `b419`, `pr:bfP3(b)`: conditional on the early history, the translated
joint pair is obtained by integrating its middle transition and independent future. -/
theorem conditional_joint_law
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (S T τ : ℝ) (hST : S ≤ T) (hTτ : T < S + τ)
    (Φ : GammaS S → ℝ) (hΦ : IsBoundedBorelTest Φ) :
    let hτ : 0 ≤ τ := by linarith
    let μ := (sampleProbability M).prod P
    let test := fun z => Φ (thetaS S τ hτ (jointS M S z))
    let fresh := fun g : State => fun ω' =>
      Φ (jointS M S (shiftSample M τ ω', g))
    let response := fun z : Sample M × State =>
      ∫ ω', ∫ g, fresh g ω'
        ∂sheKernel M T ⟨S + τ, hTτ.le⟩
          (sols M S ⟨T, hST⟩ z.1 z.2)
        ∂shiftedProbability M τ
    Integrable test μ ∧
    (∀ᵐ z ∂μ,
      (∀ᵐ ω' ∂shiftedProbability M τ,
        Integrable (fun g => fresh g ω')
          (sheKernel M T ⟨S + τ, hTτ.le⟩
            (sols M S ⟨T, hST⟩ z.1 z.2))) ∧
      Integrable
        (fun ω' => ∫ g, fresh g ω'
          ∂sheKernel M T ⟨S + τ, hTτ.le⟩
            (sols M S ⟨T, hST⟩ z.1 z.2))
        (shiftedProbability M τ)) ∧
    Integrable response μ ∧
    μ[test | history M S T] =ᵐ[μ] response := by
  classical
  dsimp only
  let := (sample_probability_provider M).2.1
  let := ((sample_probability_provider M).2.2.2 τ).2.1
  obtain ⟨hti, hsections, hri⟩ := conditional_joint_law_integrable M P S T τ hST hTτ Φ hΦ
  refine ⟨hti, ae_of_all _ (fun z => ⟨ae_of_all _ (hsections z).1, (hsections z).2⟩), hri, ?_⟩
  let μ := (sampleProbability M).prod P
  let B := GreensCDRP.noiseSigma M.probability M.noise T ((S + τ : ℝ) : EReal)
    (EReal.coe_lt_coe_iff.mpr hTτ)
  let : MeasurableSpace Ω := mΩ
  let C := GreensCDRP.noiseSigma M.probability M.noise ((S + τ : ℝ) : EReal) ⊤
    (EReal.coe_lt_top (S + τ))
  let : MeasurableSpace Ω := mΩ
  let bm := sampleProductField M (middleField M T (S + τ) hTτ)
  let : MeasurableSpace (Sample M × State) :=
    (inferInstance : MeasurableSpace (Sample M)).prod (borel State)
  let cf := sampleProductField M (futureField M (S + τ))
  let : MeasurableSpace (Sample M × State) :=
    (inferInstance : MeasurableSpace (Sample M)).prod (borel State)
  have hB : B ≤ (inferInstance : MeasurableSpace Ω) :=
    GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _
  have hC : C ≤ (inferInstance : MeasurableSpace Ω) :=
    GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _
  have hbm : bm ≤ (inferInstance : MeasurableSpace (Sample M × State)) :=
    sampleProductField_le M _ ((MeasurableSpace.comap_mono hB).trans measurable_fst.comap_le)
  have hcf : cf ≤ (inferInstance : MeasurableSpace (Sample M × State)) :=
    sampleProductField_le M _ ((MeasurableSpace.comap_mono hC).trans measurable_fst.comap_le)
  obtain ⟨r, hr, hrlaw, hreq, hrC⟩ := shifted_sample_retraction M S τ
  -- Regard the two slabs as independent readouts with their own measurable spaces.
  let Mid := ULift.{0} (Sample M)
  let Fut := ULift.{0} (ShiftedSample M τ)
  let : MeasurableSpace Mid := B.comap (fun m : Mid => m.down.1)
  let : MeasurableSpace Fut := C.comap (fun f : Fut => f.down.1)
  let upM : Sample M → Mid := ULift.up
  let upF : ShiftedSample M τ → Fut := ULift.up
  have hupM : Measurable upM := by
    apply Measurable.of_comap_le
    change (B.comap (fun m : Mid => m.down.1)).comap upM ≤ _
    rw [MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hB).trans measurable_subtype_coe.comap_le
  have hupF : Measurable upF := by
    apply Measurable.of_comap_le
    change (C.comap (fun f : Fut => f.down.1)).comap upF ≤ _
    rw [MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hC).trans measurable_subtype_coe.comap_le
  let U : Sample M × State → Mid := fun z => upM z.1
  let V : Sample M × State → Fut := fun z => upF (r z.1.1)
  have hU : Measurable[bm] U := by
    apply Measurable.of_comap_le
    change (B.comap (fun m : Mid => m.down.1)).comap U ≤ bm
    simpa only [bm, B, U, upM, sampleProductField, middleField, MeasurableSpace.comap_comp,
      Function.comp_def, ULift.down_up] using
      (le_refl (B.comap (fun z : Sample M × State => z.1.1)))
  have hV : Measurable[cf] V := by
    apply Measurable.of_comap_le
    change (C.comap (fun f : Fut => f.down.1)).comap V ≤ cf
    have h := MeasurableSpace.comap_mono
      (g := fun z : Sample M × State => z.1.1) hrC.comap_le
    simpa only [cf, C, V, upF, sampleProductField, futureField, MeasurableSpace.comap_comp,
      Function.comp_def, ULift.down_up] using h
  have hUm : Measurable U := hU.mono hbm le_rfl
  have hVm : Measurable V := hV.mono hcf le_rfl
  let νM := Measure.map upM (sampleProbability M)
  let νF := Measure.map upF (shiftedProbability M τ)
  have hHist : history M S T ≤ (inferInstance : MeasurableSpace (Sample M × State)) := by
    apply (history_le_sample_earlyField M S T).trans
    apply sampleProductField_le
    exact sup_le ((MeasurableSpace.comap_mono
      (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
      measurable_fst.comap_le) measurable_snd.comap_le
  let Z : Sample M × State → State := fun z => sols M S ⟨T, hST⟩ z.1 z.2
  have hZ : Measurable[history M S T] Z := joint_state_history_measurable M S T hST
  let G : State × Mid → State := fun q => sols M T ⟨S + τ, hTτ.le⟩ q.2.down q.1
  have hG : Measurable G := by
    have hmap : Measurable[
        (borel State).prod (B.comap (fun m : Mid => m.down.1)),
        sampleProductField M (B.prod (borel State))]
        (fun q : State × Mid => (q.2.down, q.1)) := by
      apply Measurable.of_comap_le
      simp only [sampleProductField, MeasurableSpace.prod, MeasurableSpace.comap_sup,
        MeasurableSpace.comap_comp]
      exact sup_le le_sup_right le_sup_left
    exact Measurable.comp
      (g := fun z : Sample M × State => sols M T ⟨S + τ, hTτ.le⟩ z.1 z.2)
      (f := fun q : State × Mid => (q.2.down, q.1))
      (middle_slab_sols_measurable M T (S + τ) hTτ) hmap
  let F : Fut × State → ℝ := fun q => Φ (jointS M S (shiftSample M τ q.1.down, q.2))
  have hF : Measurable F := by
    have hmap : Measurable[
        (C.comap (fun f : Fut => f.down.1)).prod (borel State),
        MeasurableSpace.comap
          (fun z : ShiftedSample M τ × State => (z.1.1, z.2))
          (C.prod (borel State))]
        (fun q : Fut × State => (q.1.down, q.2)) := by
      apply Measurable.of_comap_le
      simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup,
        MeasurableSpace.comap_comp]
      exact le_rfl
    exact hΦ.1.comp (Measurable.comp
      (g := fun z : ShiftedSample M τ × State =>
        jointS M S (shiftSample M τ z.1, z.2))
      (f := fun q : Fut × State => (q.1.down, q.2))
      (fresh_joint_slab_measurable M S τ) hmap)
  -- Shifted restart first identifies the translated joint field.
  have hp : MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability :=
    ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩
  have hshifted := hp.quasiMeasurePreserving.ae
    (jointS_shifted_restart M S τ (by linarith))
  -- Middle restart then factors evolution through the observed state at T.
  have hrestart : ∀ᵐ ω ∂sampleProbability M, ∀ f : State,
      sols M S ⟨S + τ, le_add_of_nonneg_right (show 0 ≤ τ by linarith)⟩ ω f =
        sols M T ⟨S + τ, hTτ.le⟩ ω (sols M S ⟨T, hST⟩ ω f) := by
    filter_upwards [hp.quasiMeasurePreserving.ae
      (sols_restart_le M S T (S + τ) hST hTτ.le)] with ω hω
    exact hω ω.2
  have hpair : ∀ᵐ ω ∂sampleProbability M, ∀ f : State,
      Φ (thetaS S τ (show 0 ≤ τ by linarith) (jointS M S (ω, f))) =
        F (upF (r ω.1), sols M T ⟨S + τ, hTτ.le⟩ ω (sols M S ⟨T, hST⟩ ω f)) := by
    filter_upwards [hp.quasiMeasurePreserving.ae hreq, hrestart,
      hshifted]
      with ω heq hr hj
    intro f
    have hg : IsRegularSample M (M.noiseShift τ ω.1) := by
      rw [← heq]
      exact (r ω.1).2
    rw [hj ω.2 hg f, hr f]
    apply congrArg Φ
    apply Prod.ext
    · change coSheS M S (M.noiseShift τ ω.1) =
        coSheS M S (M.noiseShift τ (r ω.1).1)
      rw [heq]
    · have hs : (⟨M.noiseShift τ ω.1, hg⟩ : Sample M) = shiftSample M τ (r ω.1) :=
        Subtype.ext (congrArg (M.noiseShift τ) heq.symm)
      change bS M S ⟨M.noiseShift τ ω.1, hg⟩ _ = bS M S (shiftSample M τ (r ω.1)) _
      rw [hs]
  have heqtest :
      (fun z => Φ (thetaS S τ (show 0 ≤ τ by linarith) (jointS M S z))) =ᵐ[μ]
        (fun z => F (V z, G (Z z, U z))) := by
    filter_upwards [(measurePreserving_fst (μ := sampleProbability M) (ν := P)).quasiMeasurePreserving.ae hpair]
      with z hz
    exact hz z.2
  have hlawM : Measure.map U μ = νM := by
    change Measure.map (upM ∘ Prod.fst) μ = _
    rw [← Measure.map_map hupM measurable_fst, Measure.map_fst_prod]
    simp only [measure_univ, one_smul, νM]
  have hlawF : Measure.map V μ = νF := by
    have hp : MeasurePreserving (fun z : Sample M × State => z.1.1) μ M.probability :=
      (show MeasurePreserving (Subtype.val : Sample M → Ω)
        (sampleProbability M) M.probability from
        ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩).comp
          (measurePreserving_fst (μ := sampleProbability M) (ν := P))
    change Measure.map ((upF ∘ r) ∘ (fun z : Sample M × State => z.1.1)) μ = _
    rw [← Measure.map_map (hupF.comp hr) hp.measurable, hp.map_eq,
      ← Measure.map_map hupF hr, hrlaw]
  have huv : IndepFun U V μ :=
    indep_of_indep_of_le
      ((sample_three_slab_indep M P T (S + τ) hTτ).indep
        (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) hU.comap_le hV.comap_le
  have hlaw : Measure.map (fun z => (U z, V z)) μ = νM.prod νF := by
    rw [huv.map_prod_eq_prod_map_map hUm.aemeasurable hVm.aemeasurable, hlawM, hlawF]
  have hind : Indep (history M S T)
      (MeasurableSpace.comap (fun z => (U z, V z)) inferInstance) μ :=
    indep_of_indep_of_le (joint_early_indep_later M P T (S + τ) hTτ)
      (history_le_sample_earlyField M S T)
      ((hU.mono le_sup_left le_rfl).prodMk (hV.mono le_sup_right le_rfl)).comap_le
  -- Independence integrates the middle slab and then the fresh future.
  have hcalc := PathLaws.conditional_three_blocks μ (history M S T) hHist U V Z
    (hUm.prodMk hVm) hZ νM νF hlaw hind G hG F hF
    ⟨hΦ.2.choose, fun q => hΦ.2.choose_spec _⟩
  -- Identify the middle and future integrations with their physical laws.
  have hfresh : Measurable (fun q : ShiftedSample M τ × State =>
      Φ (jointS M S (shiftSample M τ q.1, q.2))) :=
    hΦ.1.comp (((readouts_measurable_provider M).1 S).1.comp
      (((readouts_measurable_provider M).2 τ |>.comp measurable_fst).prodMk measurable_snd))
  have hmean (x : State) :
      (∫ m, ∫ f, F (f, G (x, m)) ∂νF ∂νM) =
      ∫ ω', ∫ g, Φ (jointS M S (shiftSample M τ ω', g))
        ∂sheKernel M T ⟨S + τ, hTτ.le⟩ x ∂shiftedProbability M τ := by
    have hfm : Measurable (fun q : Mid × Fut => F (q.2, G (x, q.1))) :=
      hF.comp (measurable_snd.prodMk (hG.comp (measurable_const.prodMk measurable_fst)))
    rw [integral_map hupM.aemeasurable hfm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
    have hinner (m : Mid) : (∫ f, F (f, G (x, m)) ∂νF) =
        ∫ ω', Φ (jointS M S (shiftSample M τ ω', G (x, m))) ∂shiftedProbability M τ :=
      integral_map hupF.aemeasurable
        ((hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    simp_rw [hinner]
    have hsol : Measurable (fun ω : Sample M => sols M T ⟨S + τ, hTτ.le⟩ ω x) :=
      (((readouts_measurable_provider M).1 T).2 _).of_uncurry_right
    have hmeas : Measurable (fun q : Sample M × ShiftedSample M τ =>
        Φ (jointS M S (shiftSample M τ q.2, sols M T ⟨S + τ, hTτ.le⟩ q.1 x))) :=
      hfresh.comp (measurable_snd.prodMk (hsol.comp measurable_fst))
    have hi : Integrable (fun q : Sample M × ShiftedSample M τ =>
        Φ (jointS M S (shiftSample M τ q.2, sols M T ⟨S + τ, hTτ.le⟩ q.1 x)))
        ((sampleProbability M).prod (shiftedProbability M τ)) :=
      ⟨hmeas.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (ae_of_all _ fun q => hΦ.2.choose_spec _)⟩
    change (∫ ω, ∫ ω', Φ (jointS M S
      (shiftSample M τ ω', sols M T ⟨S + τ, hTτ.le⟩ ω x))
      ∂shiftedProbability M τ ∂sampleProbability M) = _
    -- Bounded Fubini exchanges the middle transition and future average.
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    exact ae_of_all _ fun ω' => (integral_map hsol.aemeasurable
      ((hfresh.comp measurable_prodMk_left).aestronglyMeasurable)).symm
  have heqcond := condExp_congr_ae (m := history M S T) heqtest
  exact heqcond.trans (hcalc.2.2.2.2.trans (ae_of_all _ fun z => hmean (Z z)))

end KPZErgodicity.AppendixCExtension
