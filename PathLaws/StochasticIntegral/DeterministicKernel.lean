module

public import PathLaws.StochasticIntegral.Stopped
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelTriangle
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelInput
public import PathLaws.Frozen.KH.StochasticDeterministicKernel.DeterministicKernelL2
public import GaussianAnalysis.Exponential.CylindricalSobolevIntegral
public import GaussianAnalysis.Isonormal.JointRepresentativeAux
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Deterministic kernels in the bounded-window stochastic Fubini step of
H, Lemma Yrep and OCYchaos, with the local L² domain specified in KH-E37. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.StochasticIntegral

namespace DeterministicKernel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}

private theorem measurable_time_predictable :
    @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst := by
  apply measurable_of_Ioi
  intro s
  convert measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := s) MeasurableSet.univ using 1
  ext z
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_prod, Set.mem_univ, and_true]

private theorem measurable_triangle (a b : ℝ≥0) :
    MeasurableSet (deterministicKernelTriangle a b) :=
  (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))

/-- A measurable deterministic kernel preserves predictability on each
bounded time section; H, Lemma Yrep, KH-E37. -/
theorem predictable_section (a b t : Iic T) (ht : t ∈ Icc a b)
    (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun z : deterministicKernelTriangle a.1 b.1 =>
      K z.1.1 z.1.2)) (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b)) :
    IsStronglyPredictable ℱ (deterministicKernelInput K H a t) := by
  classical
  -- Extend the deterministic coefficient from its measurable triangle.
  obtain ⟨k, hk, hkeq⟩ :=
    (MeasurableEmbedding.subtype_coe (measurable_triangle a.1 b.1)).exists_measurable_extend
      hK (fun _ => ⟨0⟩)
  have htime : Measurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω => k ((t.1 : ℝ), (z.1 : ℝ))) :=
    hk.comp (measurable_const.prodMk measurable_time_predictable.coe_nnreal_real)
  have hmask : MeasurableSet[ℱ.predictable] (Ioc a.1 t.1 ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod _ _ MeasurableSet.univ
  have heq : Function.uncurry (deterministicKernelInput K H a t) =
      (Ioc a.1 t.1 ×ˢ (univ : Set Ω)).indicator
        (fun z => k ((t.1 : ℝ), (z.1 : ℝ)) *
          deterministicKernelInput (fun _ _ => 1) H a b z.1 z.2) := by
    funext z
    by_cases hz : a.1 < z.1 ∧ z.1 ≤ t.1
    · have hzb : a.1 < z.1 ∧ z.1 ≤ b.1 := ⟨hz.1, hz.2.trans ht.2⟩
      have htri : ((t.1 : ℝ), (z.1 : ℝ)) ∈ deterministicKernelTriangle a.1 b.1 :=
        ⟨hz.1.le, hz.2, ht.2⟩
      have hkz := congrFun hkeq ⟨_, htri⟩
      simp only [Function.comp_apply] at hkz
      simp only [Function.uncurry, deterministicKernelInput, hz, hzb, and_self, ite_true,
        Set.indicator_of_mem (show z ∈ Ioc a.1 t.1 ×ˢ (univ : Set Ω) from ⟨hz, trivial⟩),
        hkz, one_mul]
    · simp only [Function.uncurry, deterministicKernelInput, hz, ite_false,
        Set.indicator_of_notMem (show z ∉ Ioc a.1 t.1 ×ˢ (univ : Set Ω) from
          fun h => hz h.1)]
  change StronglyMeasurable[ℱ.predictable] _
  rw [heq]
  exact (htime.stronglyMeasurable.mul hH).indicator hmask

/-- Product square integrability gives almost everywhere square-integrable
sections; the L² extension step in H, Lemma Yrep, KH-E37. -/
theorem memLp_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (f : X → Y → ℝ)
    (hf : MemLp (fun z : X × Y => f z.1 z.2) 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (f x) 2 ν := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, hf.integrable_sq.prod_right_ae]
    with x hm hi
  exact (memLp_two_iff_integrable_sq hm).mpr hi

/-- Measurable sections of a product L² function form an L²-valued L²
family; the norm identity used for stochastic Fubini in H, Lemma Yrep. -/
theorem memLp_section_family {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SigmaFinite ν]
    (f : X → Y → ℝ) (hf : MemLp (fun z : X × Y => f z.1 z.2) 2 (μ.prod ν))
    (u : X → Lp ℝ 2 ν) (hu : AEStronglyMeasurable u μ)
    (he : ∀ᵐ x ∂μ, (u x : Y → ℝ) =ᵐ[ν] f x) : MemLp u 2 μ := by
  let r := hf.aestronglyMeasurable.mk (fun z : X × Y => f z.1 z.2)
  have hr : StronglyMeasurable r := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hsections : ∀ᵐ x ∂μ, (fun y => r (x, y)) =ᵐ[ν] (u x : Y → ℝ) := by
    filter_upwards [he, Measure.ae_ae_of_ae_prod hf.aestronglyMeasurable.ae_eq_mk]
      with x hx hrx
    have hrx' : f x =ᵐ[ν] fun y => r (x, y) := hrx
    exact hrx'.symm.trans hx.symm
  have hn := GaussianAnalysis.eLpNorm_joint_l2_representative μ ν u hu r hr hsections
  change eLpNorm u 2 μ < ∞
  rw [← hn, ← eLpNorm_congr_ae hf.aestronglyMeasurable.ae_eq_mk]
  exact hf.eLpNorm_lt_top

/-- A jointly L² kernel gives an integrable family in the closed predictable
domain; H, Lemma Yrep and OCYchaos, KH-E37. -/
theorem exists_domain_sections [IsProbabilityMeasure P]
    (a b : Iic T) (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun z : deterministicKernelTriangle a.1 b.1 =>
      K z.1.1 z.1.2)) (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : deterministic_kernel_l2 K H P a b) :
    ∃ F : Iic T → elementaryIntegralDomain ℱ T P,
      Integrable F ((occupationTimeMeasure T).restrict (Ioc a b)) ∧
      (∀ᵐ t ∂(occupationTimeMeasure T).restrict (Ioc a b),
        (F t).1 =ᵐ[timeProbabilityMeasure T P]
          fun z => deterministicKernelInput K H a t z.1 z.2) := by
  classical
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  let μ := (occupationTimeMeasure T).restrict (Ioc a b)
  let ν := timeProbabilityMeasure T P
  let f (t : Iic T) (z : ℝ≥0 × Ω) := deterministicKernelInput K H a t z.1 z.2
  obtain ⟨u, hum, hue⟩ := GaussianAnalysis.GaussianSobolev.exists_measurable_L2_sections
    ν μ f hL2.aestronglyMeasurable (memLp_sections μ ν f hL2)
  have hu : MemLp u 2 μ := memLp_section_family μ ν f hL2 u hum hue
  have hdom : ∀ᵐ t ∂μ, u t ∈ elementaryIntegralDomain ℱ T P := by
    filter_upwards [hue, memLp_sections μ ν f hL2,
      ae_restrict_mem measurableSet_Ioc] with t ht hft htab
    have hfp := predictable_section a b t ⟨htab.1.le, htab.2⟩ K hK H hH
    have heq : u t = hft.toLp (f t) := Lp.ext (ht.trans hft.coeFn_toLp.symm)
    rw [heq]
    exact mem_elementaryIntegralDomain_of_predictable_provider _ hfp hft
  let F (t : Iic T) : elementaryIntegralDomain ℱ T P :=
    if ht : u t ∈ elementaryIntegralDomain ℱ T P then ⟨u t, ht⟩ else 0
  have hFu : (fun t => (F t).1) =ᵐ[μ] u := by
    filter_upwards [hdom] with t ht
    simp only [F, dite_eq_left ht]
  have hFm : AEStronglyMeasurable F μ :=
    (Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal).mp (hum.congr hFu.symm)
  have hFi : Integrable F μ := by
    apply (hu.integrable (by norm_num)).norm.mono' hFm
    filter_upwards [hFu] with t ht
    exact le_of_eq (congrArg norm ht)
  refine ⟨F, hFi, ?_⟩
  filter_upwards [hue, hFu] with t ht hFt
  exact hFt ▸ ht

/-- A bounded linear image of an L² family has a joint L² representative
agreeing at every fixed parameter; H, Ytildeeq, KH-E37. -/
theorem exists_all_parameterized_image
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (P : Measure Ω) [SigmaFinite P]
    (L : E →L[ℝ] Lp ℝ 2 P) (u : X → E) (hu : MemLp u 2 μ) :
    ∃ R : X → Ω → ℝ,
      MemLp (fun z : X × Ω => R z.1 z.2) 2 (μ.prod P) ∧
      ∀ x, R x =ᵐ[P] (L (u x) : Ω → ℝ) := by
  classical
  have hv : MemLp (L ∘ u) 2 μ := L.comp_memLp' hu
  let v := hv.aestronglyMeasurable.mk (L ∘ u)
  obtain ⟨r, hr, hsections⟩ := GaussianAnalysis.exists_joint_l2_representative P v
    hv.aestronglyMeasurable.stronglyMeasurable_mk
  have hgood : ∀ᵐ x ∂μ, v x = L (u x) := hv.aestronglyMeasurable.ae_eq_mk.symm
  have hsec : ∀ᵐ x ∂μ, (fun ω => r (x, ω)) =ᵐ[P] (L (u x) : Ω → ℝ) := by
    filter_upwards [hgood] with x hx
    exact hx ▸ hsections x
  have hn := GaussianAnalysis.eLpNorm_joint_l2_representative μ P (L ∘ u)
    hv.aestronglyMeasurable r hr hsec
  have hmem : MemLp r 2 (μ.prod P) := by
    change eLpNorm r 2 (μ.prod P) < ∞
    rw [hn]
    exact hv
  -- Change only exceptional parameters to their canonical L² representatives.
  let R (x : X) : Ω → ℝ := if hx : v x = L (u x) then fun ω => r (x, ω)
    else (L (u x) : Ω → ℝ)
  have heq : r =ᵐ[μ.prod P] fun z => R z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood] with z hz
    simp only [R, dite_eq_left hz]
  refine ⟨R, hmem.ae_eq heq, fun x => ?_⟩
  by_cases hx : v x = L (u x)
  · simpa only [R, dite_eq_left hx, hx] using hsections x
  · simp only [R, dite_eq_right hx]
    exact EventuallyEq.rfl

/-- A prefix representative integrates to the original Brownian integral
at that endpoint; H, the bounded-window stochastic calculus of Lemma Yrep. -/
theorem integral_prefix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    {hB : IsBrownianVectorOn ℱ A T B P} {i : ι}
    {f : elementaryIntegralDomain ℱ T P} {J : Iic T → Ω → ℝ}
    (hJ : IsContinuousBrownianIntegral hB i f J) (t : Iic T)
    (g : elementaryIntegralDomain ℱ T P)
    (hg : ∀ᵐ z ∂timeProbabilityMeasure T P,
      g.1 z = if z.1 ≤ t.1 then f.1 z else 0) :
    (brownianIntegralL2 hB i ⟨T, le_rfl⟩ g : Ω → ℝ) =ᵐ[P] J t :=
  integral_at_stop_of_input hJ (fun _ => t) (isStoppingTime_const ℱ t.1) g hg

/-- A Brownian integral with no input after a deterministic endpoint is
already constant after that endpoint; H, Lemma Yrep, KH-E37. -/
theorem integral_supported
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ A T B P) (i : ι) (t : Iic T)
    (f : elementaryIntegralDomain ℱ T P)
    (hf : ∀ᵐ z ∂timeProbabilityMeasure T P, t.1 < z.1 → f.1 z = 0) :
    brownianIntegralL2 hB i ⟨T, le_rfl⟩ f = brownianIntegralL2 hB i t f := by
  obtain ⟨J, hJ⟩ := exists_continuousBrownianIntegral_provider hB i f
  apply Lp.ext
  apply (integral_prefix hJ t f ?_).trans (hJ.2.2 t)
  filter_upwards [hf] with z hz
  by_cases ht : z.1 ≤ t.1
  · exact (ite_eq_left ht).symm
  · rw [ite_eq_right ht]
    exact hz (lt_of_not_ge ht)

/-- Scalar representatives of an integrable family in the predictable
domain integrate to the representative of its Bochner integral;
H, Lemma Yrep and OCYchaos, KH-E37. -/
theorem domain_integral_representation [IsProbabilityMeasure P]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (F : X → elementaryIntegralDomain ℱ T P) (hF : Integrable F μ)
    (f : X → (ℝ≥0 × Ω) → ℝ)
    (hf : Integrable (fun z : X × (ℝ≥0 × Ω) => f z.1 z.2)
      (μ.prod (timeProbabilityMeasure T P)))
    (hrep : ∀ᵐ x ∂μ, (F x).1 =ᵐ[timeProbabilityMeasure T P] f x) :
    ∀ᵐ z ∂timeProbabilityMeasure T P,
      Integrable (fun x => f x z) μ ∧
      (∫ x, F x ∂μ).1 z = ∫ x, f x z ∂μ := by
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  let : IsClosed (elementaryIntegralDomain ℱ T P :
      Set (Lp ℝ 2 (timeProbabilityMeasure T P))) := isClosed_elementaryIntegralDomain_provider
  obtain ⟨hi, he⟩ := GaussianAnalysis.GaussianSobolev.coeFn_integral_L2_sections
    (timeProbabilityMeasure T P) μ f hf (fun x => (F x).1)
    ((elementaryIntegralDomain ℱ T P).subtypeL.integrable_comp hF) hrep
  have hcoe := (elementaryIntegralDomain ℱ T P).subtypeL.integral_comp_comm hF
  change (∫ x, (F x).1 ∂μ) = (∫ x, F x ∂μ).1 at hcoe
  rw [hcoe] at he
  exact hi.and he

end DeterministicKernel

/-- The bounded Brownian integral commutes with deterministic kernel
integration in the predictable L² domain; H, Lemma Yrep and OCYchaos, KH-E37. -/
theorem deterministic_kernel_stochastic_fubini_core
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {A : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ A T B P) (i : ι)
    (a b : Iic T) (_hab : a ≤ b) (K : ℝ → ℝ → ℝ)
    (hK : Measurable (fun z : deterministicKernelTriangle a.1 b.1 => K z.1.1 z.1.2))
    (H : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ (deterministicKernelInput (fun _ _ => 1) H a b))
    (hL2 : deterministic_kernel_l2 K H P a b) :
    ∃ (F : Iic T → elementaryIntegralDomain ℱ T P)
      (g : elementaryIntegralDomain ℱ T P),
      (∀ᵐ t ∂(occupationTimeMeasure T).restrict (Ioc a b),
        ∀ᵐ z ∂timeProbabilityMeasure T P,
          (F t).1 z = deterministicKernelInput K H a t z.1 z.2) ∧
      Integrable F ((occupationTimeMeasure T).restrict (Ioc a b)) ∧
      g = (∫ t in Ioc a b, F t ∂occupationTimeMeasure T) ∧
      (∀ᵐ z ∂timeProbabilityMeasure T P,
        Integrable (fun t => deterministicKernelInput K H a t z.1 z.2)
          ((occupationTimeMeasure T).restrict (Ioc a b)) ∧
        g.1 z = ∫ t in Ioc a b,
          deterministicKernelInput K H a t z.1 z.2 ∂occupationTimeMeasure T) ∧
      Integrable (fun t => brownianIntegralL2 hB i b (F t))
        ((occupationTimeMeasure T).restrict (Ioc a b)) ∧
      brownianIntegralL2 hB i b g =
        ∫ t in Ioc a b, brownianIntegralL2 hB i b (F t) ∂occupationTimeMeasure T := by
  have : IsProbabilityMeasure P := hB.probability
  have : IsFiniteMeasure (timeProbabilityMeasure T P) := by
    unfold timeProbabilityMeasure
    infer_instance
  let : IsClosed (elementaryIntegralDomain ℱ T P :
      Set (Lp ℝ 2 (timeProbabilityMeasure T P))) := isClosed_elementaryIntegralDomain_provider
  -- The product L² bound gives Bochner-integrable predictable sections.
  obtain ⟨F, hFi, hF⟩ := DeterministicKernel.exists_domain_sections a b K hK H hH hL2
  let g := ∫ t in Ioc a b, F t ∂occupationTimeMeasure T
  -- Scalar Fubini identifies the representative of the domain-valued integral.
  have hgrepr := DeterministicKernel.domain_integral_representation
    ((occupationTimeMeasure T).restrict (Ioc a b)) F hFi
    (fun t z => deterministicKernelInput K H a t z.1 z.2) (hL2.integrable (by norm_num)) hF
  -- The completed Brownian integral is bounded linear, so it commutes with the average.
  exact ⟨F, g, hF, hFi, rfl, hgrepr,
    (brownianIntegralL2 hB i b).integrable_comp hFi,
    ((brownianIntegralL2 hB i b).integral_comp_comm hFi).symm⟩

end PathLaws.StochasticIntegral

end
