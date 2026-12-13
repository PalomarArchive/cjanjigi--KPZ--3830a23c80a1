module

public import KPZErgodicity.Frozen.AppendixC.Extension.History
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.AppendixC.MeasurableEvolution
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
public import KPZErgodicity.AppendixC.Provider.Extension.GreenShiftCovariance
import GreensCDRP.WalshChaos.RnFieldMeasurable
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Analysis.HeatMeasurable
import GreensCDRP.Topology.CICM.Coordinates
import KPZErgodicity.State.ProfileBorelCoordinates
public import PathLaws.Independence.MeasurePreserving
public import PathLaws.Independence.ThreeBlocks
public import PathLaws.Independence.Join
import GreensCDRP.Noise.BandIndep

/-! History measurability and independent noise slabs for the conditional calculation in `b419`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `b419`: the past noise together with the independent initial state. -/
@[instance_reducible] noncomputable def earlyField (M : SHEModel Ω) (T : ℝ) : MeasurableSpace (Ω × State) :=
  MeasurableSpace.comap Prod.fst
    (GreensCDRP.noiseSigma M.probability M.noise ⊥ T (EReal.bot_lt_coe T)) ⊔
  MeasurableSpace.comap Prod.snd inferInstance

/-- `b419`: the middle noise interval. -/
@[instance_reducible] def middleField (M : SHEModel Ω) (T U : ℝ) (h : T < U) :
    MeasurableSpace (Ω × State) :=
  MeasurableSpace.comap Prod.fst
    (GreensCDRP.noiseSigma M.probability M.noise T U (EReal.coe_lt_coe_iff.mpr h))

/-- `b419`: the future noise half-line. -/
@[instance_reducible] noncomputable def futureField (M : SHEModel Ω) (U : ℝ) : MeasurableSpace (Ω × State) :=
  MeasurableSpace.comap Prod.fst
    (GreensCDRP.noiseSigma M.probability M.noise U ⊤ (EReal.coe_lt_top U))

/-- `b419`: pull a raw product field back to the regular sample domain. -/
@[instance_reducible] def sampleProductField (M : SHEModel Ω) (A : MeasurableSpace (Ω × State)) :
    MeasurableSpace (Sample M × State) :=
  MeasurableSpace.comap (fun z : Sample M × State => (z.1.1, z.2)) A

private theorem physical_middle_measurable
    (M : SHEModel Ω) (T U x : ℝ) (hTU : T < U) :
    Measurable[
      (GreensCDRP.noiseSigma M.probability M.noise T U
        (EReal.coe_lt_coe_iff.mpr hTU)).prod inferInstance]
      (fun z : Ω × State => physicalSolution M T ⟨U, hTU.le⟩ z.1 z.2.1 x) := by
  let Z := M.green
  have hZ := GreensCDRP.measurable_noiseSigma_rnField M.probability M.noise M.green
    M.rnField T U hTU
  let phys := fun z : Ω × State => physicalSolution M T ⟨U, hTU.le⟩ z.1 z.2.1 x
  let A := GreensCDRP.noiseSigma M.probability M.noise T U
    (EReal.coe_lt_coe_iff.mpr hTU)
  let : MeasurableSpace (Ω × State) := A.prod inferInstance
  -- The interval Green coordinates are jointly measurable in their spatial endpoints.
  have hgreen : Measurable (fun r : (Ω × State) × ℝ =>
      Z r.1.1 (⟨(T, r.2, U, x), hTU.le⟩, (1 : ℝ))) :=
    hZ.comp (show Measurable[_, A.prod (borel (ℝ × ℝ × ℝ))]
      (fun r : (Ω × State) × ℝ => (r.1.1, (1, x, r.2))) from
        measurable_fst.fst.prodMk
          ((measurable_const.prodMk (measurable_const.prodMk measurable_snd)).mono
            le_rfl BorelSpace.measurable_eq.ge))
  have hrepr : Measurable (fun f : State => (⟨f.1.1, f.1.2.1⟩ : C(ℝ, ℝ))) :=
    ((continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).comp
      continuous_subtype_val).measurable
  have hdensity : Measurable (fun r : (Ω × State) × ℝ =>
      ENNReal.ofReal (r.1.2.1.1 r.2)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_eval.measurable.comp
        ((hrepr.comp measurable_fst.snd).prodMk measurable_snd))
  have hkernel : Measurable (fun r : (Ω × State) × ℝ =>
      ENNReal.ofReal (GreensCDRP.heat (U - T) (x - r.2) *
        Z r.1.1 (⟨(T, r.2, U, x), hTU.le⟩, (1 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((GreensCDRP.measurable_heat.comp
        (measurable_const.prodMk (measurable_const.sub measurable_snd))).mul hgreen)
  -- Convert superposition with its density to a Lebesgue integral.
  have heq : phys =
      fun z => ∫⁻ y, ENNReal.ofReal (z.2.1.1 y) *
        ENNReal.ofReal (GreensCDRP.heat (U - T) (x - y) *
          Z z.1 (⟨(T, y, U, x), hTU.le⟩, (1 : ℝ))) := by
    funext z
    simp only [phys, physicalSolution, dite_eq_left hTU, GreensCDRP.superposition, density]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (ENNReal.measurable_ofReal.comp z.2.1.2.1.measurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
  change Measurable phys
  rw [heq]
  exact (hdensity.mul hkernel).lintegral_prod_right'

/-- `b419`: the restarted state uses only the middle slab and the new initial state. -/
theorem middle_slab_sols_measurable
    (M : SHEModel Ω) (T U : ℝ) (hTU : T < U) :
    Measurable[
      sampleProductField M
        ((GreensCDRP.noiseSigma M.probability M.noise T U
          (EReal.coe_lt_coe_iff.mpr hTU)).prod inferInstance)]
      (fun z : Sample M × State => sols M T ⟨U, hTU.le⟩ z.1 z.2) := by
  -- Pull the jointly measurable physical coordinates to the sample subtype.
  have hphysical (x : ℝ) : Measurable[
      sampleProductField M
        ((GreensCDRP.noiseSigma M.probability M.noise T U
          (EReal.coe_lt_coe_iff.mpr hTU)).prod inferInstance)]
      (fun z : Sample M × State =>
        (physicalSolution M T ⟨U, hTU.le⟩ z.1.1 z.2.1 x).toReal) :=
    ((physical_middle_measurable M T U x hTU).comp
      (show Measurable[
        sampleProductField M
          ((GreensCDRP.noiseSigma M.probability M.noise T U
            (EReal.coe_lt_coe_iff.mpr hTU)).prod inferInstance),
        (GreensCDRP.noiseSigma M.probability M.noise T U
            (EReal.coe_lt_coe_iff.mpr hTU)).prod inferInstance]
        (fun z : Sample M × State => (z.1.1, z.2)) from
          Measurable.of_comap_le le_rfl)).ennreal_toReal
  -- Rational evaluations generate the normalized-state Borel field.
  apply (measurable_state_iff (mX := sampleProductField M
    ((GreensCDRP.noiseSigma M.probability M.noise T U
      (EReal.coe_lt_coe_iff.mpr hTU)).prod inferInstance)) _).mpr
  intro q
  exact ((hphysical (q : ℝ)).div (hphysical 0))

private theorem physical_early_measurable
    (M : SHEModel Ω) (S T : ℝ) (t : Set.Ici S) (ht : t.1 ≤ T) (x : ℝ) :
    Measurable[earlyField M T]
      (fun z : Ω × State => physicalSolution M S t z.1 z.2.1 x) := by
  by_cases hst : S < t.1
  · -- Each physical coordinate uses a subinterval of the past half-line.
    exact (physical_middle_measurable M S t.1 x hst).mono
      (sup_le
        ((MeasurableSpace.comap_mono
          (GreensCDRP.noiseSigma_mono M.probability M.noise _ _ bot_le
            (EReal.coe_le_coe_iff.mpr ht))).trans le_sup_left) le_sup_right) le_rfl
  · -- At initial time the coordinate depends only on the initial state.
    have hrepr : Measurable (fun f : State => (⟨f.1.1, f.1.2.1⟩ : C(ℝ, ℝ))) :=
      ((continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).comp
        continuous_subtype_val).measurable
    have heval := ENNReal.measurable_ofReal.comp
      ((ContinuousMap.measurable_eval x).comp hrepr)
    simp only [physicalSolution, dite_eq_right hst]
    exact
      heval.comp (show Measurable[earlyField M T] (Prod.snd : Ω × State → State) from
        Measurable.of_comap_le le_sup_right)

/-- `b419`: the observed history is measurable in the past slab and initial state. -/
theorem history_le_sample_earlyField
    (M : SHEModel Ω) (S T : ℝ) :
    history M S T ≤ sampleProductField M (earlyField M T) := by
  have hpull : Measurable[sampleProductField M (earlyField M T), earlyField M T]
      (fun z : Sample M × State => (z.1.1, z.2)) :=
    Measurable.of_comap_le le_rfl
  -- Normalize the physical coordinates to obtain past-measurable states.
  have hsol (t : Set.Ici S) (ht : t.1 ≤ T) :
      Measurable[sampleProductField M (earlyField M T)]
        (fun z : Sample M × State => sols M S t z.1 z.2) := by
    have hphysical (x : ℝ) := ((physical_early_measurable M S T t ht x).comp hpull).ennreal_toReal
    apply (measurable_state_iff (mX := sampleProductField M (earlyField M T)) _).mpr
    intro q
    exact ((hphysical (q : ℝ)).div (hphysical 0))
  -- Both types of history generators have endpoints before T.
  apply sup_le
  · apply iSup_le
    intro q
    have hgreen := GreensCDRP.measurable_noiseSigma_rnField_apply
      M.probability M.noise M.green M.rnField
      q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 1 q.1.2.2
    have hraw : Measurable[earlyField M T]
        (fun z : Ω × State => M.green z.1 (⟨q.1.1, q.1.2.2.le⟩, (1 : ℝ))) :=
      (hgreen.mono (GreensCDRP.noiseSigma_mono M.probability M.noise _ _ bot_le
        (EReal.coe_le_coe_iff.mpr q.2)) le_rfl).comp
        (Measurable.of_comap_le le_sup_left)
    exact ((hraw.comp hpull).const_mul _).comap_le
  · apply iSup_le
    intro t
    exact (hsol t.1 t.2).comap_le

/-- `pr:bfP3(b)`: the past, including independent initialization, is independent
of the future half-line even when the two slabs share their boundary time. -/
theorem early_future_indep (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (T : ℝ) :
    Indep (earlyField M T) (futureField M T) (M.probability.prod P) := by
  let := M.isProbability
  let A := GreensCDRP.noiseSigma M.probability M.noise ⊥ T (EReal.bot_lt_coe T)
  let : MeasurableSpace Ω := mΩ
  let B := GreensCDRP.noiseSigma M.probability M.noise T ⊤ (EReal.coe_lt_top T)
  let : MeasurableSpace Ω := mΩ
  have hA := GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1
    ⊥ T (EReal.bot_lt_coe T)
  have hB := GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1
    T ⊤ (EReal.coe_lt_top T)
  have hnoise : Indep (A.comap Prod.fst) (futureField M T) (M.probability.prod P) :=
    PathLaws.indep_comap_measurePreserving hA hB
      (measurePreserving_fst (μ := M.probability) (ν := P))
      (GreensCDRP.indep_noiseSigma_noiseSigma_top M.probability M.noise M.whiteNoise
        ⊥ T (EReal.bot_lt_coe T))
  have hinit : Indep (MeasurableSpace.comap (Prod.snd : Ω × State → State) inferInstance)
      (A.comap Prod.fst ⊔ futureField M T) (M.probability.prod P) :=
    indep_of_indep_of_le_right (indepFun_prod measurable_id measurable_id).symm
      (sup_le (MeasurableSpace.comap_mono hA) (MeasurableSpace.comap_mono hB))
  have hfst : MeasurableSpace.comap (Prod.fst : Ω × State → Ω) inferInstance ≤
      (inferInstance : MeasurableSpace (Ω × State)) := measurable_fst.comap_le
  have hind := PathLaws.indep_sup_of_indep_sup_of_indep (M.probability.prod P)
    measurable_snd.comap_le ((MeasurableSpace.comap_mono hA).trans hfst)
    ((MeasurableSpace.comap_mono hB).trans hfst) hinit hnoise
  simpa only [earlyField, futureField, sup_comm] using hind

/-- `b419`: the three noise blocks remain jointly independent after initialization and restriction. -/
theorem sample_three_slab_indep (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (T U : ℝ) (hTU : T < U) :
    iIndep ![sampleProductField M (earlyField M T),
      sampleProductField M (middleField M T U hTU),
      sampleProductField M (futureField M U)] ((sampleProbability M).prod P) := by
  let := M.isProbability
  let := (sample_probability_provider M).2.1
  let A := GreensCDRP.noiseSigma M.probability M.noise ⊥ T (EReal.bot_lt_coe T)
  let : MeasurableSpace Ω := mΩ
  let B := GreensCDRP.noiseSigma M.probability M.noise T U (EReal.coe_lt_coe_iff.mpr hTU)
  let : MeasurableSpace Ω := mΩ
  let C := GreensCDRP.noiseSigma M.probability M.noise U ⊤ (EReal.coe_lt_top U)
  let : MeasurableSpace Ω := mΩ
  let D := GreensCDRP.noiseSigma M.probability M.noise T ⊤ (EReal.coe_lt_top T)
  let : MeasurableSpace Ω := mΩ
  have hle (a b : EReal) (hab : a < b) :=
    GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 a b hab
  have hA := hle ⊥ T (EReal.bot_lt_coe T)
  have hB := hle T U (EReal.coe_lt_coe_iff.mpr hTU)
  have hC := hle U ⊤ (EReal.coe_lt_top U)
  have hBD : B ≤ D := GreensCDRP.noiseSigma_mono M.probability M.noise _ _ le_rfl le_top
  have hCD : C ≤ D := GreensCDRP.noiseSigma_mono M.probability M.noise _ _
    (EReal.coe_le_coe_iff.mpr hTU.le) le_rfl
  -- The two later adjacent Gaussian bands are independent.
  have hBC := PathLaws.indep_comap_measurePreserving hB hC
    (measurePreserving_fst (μ := M.probability) (ν := P))
    (GreensCDRP.indep_noiseSigma_noiseSigma_top M.probability M.noise M.whiteNoise
      T U (EReal.coe_lt_coe_iff.mpr hTU))
  have hfst : MeasurableSpace.comap (Prod.fst : Ω × State → Ω) inferInstance ≤
      (inferInstance : MeasurableSpace (Ω × State)) := measurable_fst.comap_le
  have hsnd : MeasurableSpace.comap (Prod.snd : Ω × State → State) inferInstance ≤
      (inferInstance : MeasurableSpace (Ω × State)) := measurable_snd.comap_le
  have hAp := (MeasurableSpace.comap_mono hA).trans hfst
  have hBp := (MeasurableSpace.comap_mono hB).trans hfst
  have hCp := (MeasurableSpace.comap_mono hC).trans hfst
  -- The shared early/future argument also separates the joined later slabs.
  have hearly : Indep (earlyField M T) (middleField M T U hTU ⊔ futureField M U)
      (M.probability.prod P) :=
    indep_of_indep_of_le_right (early_future_indep M P T)
      (sup_le (MeasurableSpace.comap_mono hBD) (MeasurableSpace.comap_mono hCD))
  -- The sample inclusion preserves the product law.
  have hp : MeasurePreserving (fun z : Sample M × State => (z.1.1, z.2))
      ((sampleProbability M).prod P) (M.probability.prod P) :=
    (show MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability from
        ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩).prod
          (MeasurePreserving.id P)
  apply PathLaws.three_indep
  · simpa only [sampleProductField, earlyField, middleField, futureField,
      MeasurableSpace.comap_sup] using
      PathLaws.indep_comap_measurePreserving (sup_le hAp hsnd) (sup_le hBp hCp) hp hearly
  · exact PathLaws.indep_comap_measurePreserving hBp hCp hp hBC

private theorem shifted_coShe_measurable (M : SHEModel Ω) (S τ : ℝ) :
    Measurable[GreensCDRP.noiseSigma M.probability M.noise
      (S + τ) ⊤ (EReal.coe_lt_top (S + τ))]
      (fun ω => coSheS M S (M.noiseShift τ ω)) := by
  -- Each shifted coordinate agrees almost everywhere with a future-slab coordinate.
  rw [measurable_iff_comap_le, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup]
  apply iSup_le
  intro q
  rw [MeasurableSpace.comap_comp]
  have hst : q.1.1 + τ < q.1.2.2.1 + τ := by linarith only [q.2.2]
  have hu := (GreensCDRP.measurable_noiseSigma_rnField_apply M.probability M.noise
    M.green M.rnField (q.1.1 + τ) q.1.2.1 (q.1.2.2.1 + τ) q.1.2.2.2 1 hst).const_mul
      (GreensCDRP.heat ((q.1.2.2.1 + τ) - (q.1.1 + τ)) (q.1.2.2.2 - q.1.2.1))
  have hu' : Measurable[GreensCDRP.noiseSigma M.probability M.noise
      (S + τ) ⊤ (EReal.coe_lt_top (S + τ))]
      (fun ω => GreensCDRP.greenFunction (M.green ω) 1
        (q.1.1 + τ) q.1.2.1 (q.1.2.2.1 + τ) q.1.2.2.2 hst) := hu.mono
    (GreensCDRP.noiseSigma_mono M.probability M.noise _ _
      (EReal.coe_le_coe_iff.mpr (show S + τ ≤ q.1.1 + τ by linarith only [q.2.1])) le_top) le_rfl
  have hv : Measurable (fun ω => coSheS M S (M.noiseShift τ ω) q) :=
    (((ContinuousMap.measurable_eval (⟨q.1, q.2.2.le⟩, (1 : ℝ))).comp
      (M.rnField.1.comp (M.noiseShift τ).measurable)).const_mul _)
  -- The augmented slab contains the fixed-shift covariance exceptional event.
  exact (GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le M.probability
    (GreensCDRP.nullSigmaAlgebra_le_noiseSigma M.probability M.noise _ _ _)
    hu' hv (by
      filter_upwards [green_shift_covariance_provider M τ] with ω hω
      exact hω q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.2)).comap_le

private theorem shifted_physical_measurable
    (M : SHEModel Ω) (S τ : ℝ) (t : Set.Ici S) (x : ℝ) :
    Measurable[
      (GreensCDRP.noiseSigma M.probability M.noise
        (S + τ) ⊤ (EReal.coe_lt_top (S + τ))).prod inferInstance]
      (fun z : Ω × State => physicalSolution M S t (M.noiseShift τ z.1) z.2.1 x) := by
  let Z := fun ω => coSheS M S (M.noiseShift τ ω)
  have hZ := shifted_coShe_measurable M S τ
  let phys := fun z : Ω × State => physicalSolution M S t (M.noiseShift τ z.1) z.2.1 x
  let A := GreensCDRP.noiseSigma M.probability M.noise
    (S + τ) ⊤ (EReal.coe_lt_top (S + τ))
  let : MeasurableSpace (Ω × State) := A.prod inferInstance
  have hrepr : Measurable (fun f : State => (⟨f.1.1, f.1.2.1⟩ : C(ℝ, ℝ))) :=
    ((continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).comp
      continuous_subtype_val).measurable
  have hdensity : Measurable (fun r : (Ω × State) × ℝ =>
      ENNReal.ofReal (r.1.2.1.1 r.2)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_eval.measurable.comp
        ((hrepr.comp measurable_fst.snd).prodMk measurable_snd))
  by_cases hst : S < t.1
  · -- Evaluate the measurable shifted future field at the integration endpoint.
    let q : ℝ → US S := fun y => ⟨(S, y, t.1, x), le_rfl, hst⟩
    have hq : Continuous q := by fun_prop
    have hkernel : Measurable (fun r : (Ω × State) × ℝ =>
        ENNReal.ofReal (Z r.1.1 (q r.2))) :=
      ENNReal.measurable_ofReal.comp
        (continuous_eval.measurable.comp
          ((hZ.comp measurable_fst.fst).prodMk (hq.measurable.comp measurable_snd)))
    -- Integrating the density against the field gives the literal physical solution.
    have heq : phys = fun z => ∫⁻ y,
        ENNReal.ofReal (z.2.1.1 y) * ENNReal.ofReal (Z z.1 (q y)) := by
      funext z
      simp only [phys, physicalSolution, dite_eq_left hst, GreensCDRP.superposition, density]
      exact lintegral_withDensity_eq_lintegral_mul_non_measurable _
        (ENNReal.measurable_ofReal.comp z.2.1.2.1.measurable)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _
    change Measurable phys
    rw [heq]
    exact (hdensity.mul hkernel).lintegral_prod_right'
  · -- The zero-duration branch is initial-profile evaluation.
    have heval := ENNReal.measurable_ofReal.comp
      ((ContinuousMap.measurable_eval x).comp hrepr)
    change Measurable phys
    simp only [phys, physicalSolution, dite_eq_right hst]
    exact heval.comp (show Measurable[A.prod inferInstance]
      (Prod.snd : Ω × State → State) from measurable_snd)

/-- `b419`: a shifted future pair is measurable in the translated future slab and initial state. -/
theorem fresh_joint_slab_measurable (M : SHEModel Ω) (S τ : ℝ) :
    Measurable[
      MeasurableSpace.comap
        (fun z : ShiftedSample M τ × State => (z.1.1, z.2))
        ((GreensCDRP.noiseSigma M.probability M.noise
          (S + τ) ⊤ (EReal.coe_lt_top (S + τ))).prod inferInstance)]
      (fun z : ShiftedSample M τ × State =>
        jointS M S (shiftSample M τ z.1, z.2)) := by
  let A := GreensCDRP.noiseSigma M.probability M.noise
    (S + τ) ⊤ (EReal.coe_lt_top (S + τ))
  let : MeasurableSpace Ω := mΩ
  let E := MeasurableSpace.comap
    (fun z : ShiftedSample M τ × State => (z.1.1, z.2)) (A.prod inferInstance)
  have hpull : Measurable[E, A.prod inferInstance]
      (fun z : ShiftedSample M τ × State => (z.1.1, z.2)) :=
    Measurable.of_comap_le le_rfl
  have hphysical (t : Set.Ici S) (x : ℝ) :=
    ((shifted_physical_measurable M S τ t x).comp hpull).ennreal_toReal
  -- Countable evaluations recover the Green path and logarithmic cocycle path.
  have hco : Measurable[E]
      (fun z : ShiftedSample M τ × State => coSheS M S (M.noiseShift τ z.1.1)) :=
    (shifted_coShe_measurable M S τ).comp
      ((show Measurable[A.prod inferInstance, A] (Prod.fst : Ω × State → Ω) from
        measurable_fst).comp hpull)
  have hb : Measurable[E]
      (fun z : ShiftedSample M τ × State => bS M S (shiftSample M τ z.1) z.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact (hphysical ⟨q.1.2.2.1, q.2.2⟩ q.1.2.2.2).log.sub
      (hphysical ⟨q.1.1, q.2.1⟩ q.1.2.1).log
  exact hco.prodMk hb

/-- `b419`: each slab field pulled to regular samples is an ambient subfield. -/
theorem sampleProductField_le (M : SHEModel Ω)
    (A : MeasurableSpace (Ω × State)) (hA : A ≤ mΩ.prod (borel State)) :
    sampleProductField M A ≤ (inferInstance : MeasurableSpace (Sample M × State)) := by
  let : MeasurableSpace (Ω × State) := mΩ.prod (borel State)
  exact (MeasurableSpace.comap_mono hA).trans
    (show Measurable (fun z : Sample M × State => (z.1.1, z.2)) from
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).comap_le

/-- `b419`, `pr:bfP3`: the early and future fields stay independent on regular samples. -/
theorem sample_early_future_indep (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (T : ℝ) :
    Indep (sampleProductField M (earlyField M T))
      (sampleProductField M (futureField M T)) ((sampleProbability M).prod P) := by
  let := (sample_probability_provider M).2.1
  have hp : MeasurePreserving (fun z : Sample M × State => (z.1.1, z.2))
      ((sampleProbability M).prod P) (M.probability.prod P) :=
    (show MeasurePreserving (Subtype.val : Sample M → Ω)
      (sampleProbability M) M.probability from
        ⟨measurable_subtype_coe, (sample_probability_provider M).2.2.1⟩).prod
          (MeasurePreserving.id P)
  -- Transport the raw product-field independence through the conull inclusion.
  exact PathLaws.indep_comap_measurePreserving
    (sup_le ((MeasurableSpace.comap_mono
      (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
        measurable_fst.comap_le) measurable_snd.comap_le)
    ((MeasurableSpace.comap_mono
      (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
        measurable_fst.comap_le) hp (early_future_indep M P T)

/-- `b419`: early history is independent of the joined middle and future slabs. -/
theorem joint_early_indep_later (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (T U : ℝ) (hTU : T < U) :
    Indep (sampleProductField M (earlyField M T))
      (sampleProductField M (middleField M T U hTU) ⊔
        sampleProductField M (futureField M U)) ((sampleProbability M).prod P) := by
  classical
  let := (sample_probability_provider M).2.1
  let a := ![sampleProductField M (earlyField M T),
    sampleProductField M (middleField M T U hTU),
    sampleProductField M (futureField M U)]
  have hle : ∀ i : Fin 3, a i ≤ (inferInstance : MeasurableSpace (Sample M × State)) := by
    intro i
    fin_cases i
    · apply sampleProductField_le
      exact sup_le ((MeasurableSpace.comap_mono
        (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
        measurable_fst.comap_le) measurable_snd.comap_le
    · apply sampleProductField_le
      exact (MeasurableSpace.comap_mono
        (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
        measurable_fst.comap_le
    · apply sampleProductField_le
      exact (MeasurableSpace.comap_mono
        (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
        measurable_fst.comap_le
  have hi : iIndep a ((sampleProbability M).prod P) := sample_three_slab_indep M P T U hTU
  have h := indep_iSup_of_disjoint hle hi
    (S := ({0} : Set (Fin 3))) (T := ({1, 2} : Set (Fin 3))) (by simp)
  simpa [a, iSup_sup_eq] using h

/-- `b419`: the restart state is one of the observed history coordinates. -/
theorem joint_state_history_measurable (M : SHEModel Ω) (S T : ℝ) (hST : S ≤ T) :
    Measurable[history M S T]
      (fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2) := by
  apply Measurable.of_comap_le
  apply le_trans ?_ le_sup_right
  apply le_iSup_of_le (⟨⟨T, hST⟩, le_rfl⟩ : {t : Set.Ici S // (t : ℝ) ≤ T})
  exact le_rfl

end KPZErgodicity.AppendixCExtension
