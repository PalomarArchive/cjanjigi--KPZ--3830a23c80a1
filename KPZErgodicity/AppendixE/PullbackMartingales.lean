module

public import KPZErgodicity.AppendixE.PullbackMeasurability
public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import PathLaws.Measure.IndependentKernel
public import Mathlib.Probability.Martingale.Basic

/-! Evaluation martingales and their stationary means for the pullback laws in `def-mu`. -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable [MetricSpace X] [MeasurableSpace X]
variable {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
variable {B : WhiteNoiseBase 𝔓}

/-- The increasing past slabs used in the pullback argument for `1to1`. -/
noncomputable def pullbackFiltration (B : WhiteNoiseBase 𝔓) (τ : ℕ → ℝ≥0)
    (hτ : Monotone τ) : Filtration ℕ mΩ where
  seq n := B.slab (-(τ n : ℝ)) 0
  mono' := by
    intro i j hij
    apply B.slab_mono
    · exact_mod_cast neg_le_neg (show (τ i : ℝ) ≤ τ j from hτ hij)
    · exact le_rfl
  le' n := B.slab_le _ _

private theorem pullback_eval_integrable (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (t : ℝ≥0) (A : Set X) (hA : MeasurableSet A) :
    Integrable
      (fun ω => (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X).real A) 𝔓 := by
  refine ⟨((pullback_eval_measurable D P t A hA).mono
    (B.slab_le _ _) le_rfl).ennreal_toReal.aestronglyMeasurable, ?_⟩
  apply HasFiniteIntegral.of_bounded (C := 1)
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

private theorem pullback_eval_mean_lintegral (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (t : ℝ≥0) (A : Set X) (hA : MeasurableSet A) :
    (∫⁻ ω, (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X) A ∂𝔓) =
      (D.evolveLaw t P : Measure X) A := by
  have hf : Measurable (fun z : Ω × X => D.phi t z.1 z.2) :=
    (D.phi_measurable t).mono
      (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
  have hsec (ω : Ω) : Measurable (D.phi t ω) := hf.comp measurable_prodMk_left
  have hm : Measurable (fun ω => (D.pushforward t ω P : Measure X) A) := by
    have hI := ((measurable_one.indicator hA).comp hf).lintegral_prod_right'
      (ν := (P : Measure X))
    have heq (ω : Ω) : (D.pushforward t ω P : Measure X) A =
        ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) (D.phi t ω x) ∂(P : Measure X) := by
      rw [Cocycle.pushforward, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (hsec ω) hA]
      simpa only [← indicator_comp_right, Function.comp_def, Pi.one_def] using
        (lintegral_indicator_one (μ := (P : Measure X)) (hsec ω hA)).symm
    change Measurable (fun ω => (D.pushforward t ω P : Measure X) A)
    simp_rw [heq]
    exact hI
  -- Shift invariance removes the pullback shift from the averaged law.
  rw [(B.measure_preserving (-(t : ℝ))).lintegral_comp hm]
  -- Tonelli identifies independent initial data with the transition law.
  change (∫⁻ ω, (D.pushforward t ω P : Measure X) A ∂𝔓) =
    ((𝔓.prod (P : Measure X)).map (fun z : Ω × X => D.phi t z.1 z.2)) A
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA)]
  apply lintegral_congr
  intro ω
  exact Measure.map_apply (hsec ω) hA

/-- Pullback evaluations are integrable and retain the stationary mean in `1to1`. -/
theorem pullback_evaluation_mean
    (D : Cocycle (X := X) B) (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (t : ℝ≥0) (A : Set X) (hA : MeasurableSet A) :
    Integrable
      (fun ω => (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X).real A) 𝔓 ∧
    (∫ ω, (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X).real A ∂𝔓) =
      (P : Measure X).real A := by
  refine ⟨pullback_eval_integrable D P t A hA, ?_⟩
  have hmean : D.evolveLaw t P = P := by
    by_cases ht : t = 0
    · subst t
      apply Subtype.ext
      change (𝔓.prod (P : Measure X)).map (fun z => D.phi 0 z.1 z.2) = _
      simp only [D.phi_zero]
      simp only [Measure.map_snd_prod, measure_univ, one_smul]
      rfl
    · exact hP t (pos_iff_ne_zero.mpr ht)
  change (∫ ω, ((D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X) A).toReal ∂𝔓) = _
  rw [integral_toReal ((pullback_eval_measurable D P t A hA).mono
    (B.slab_le _ _) le_rfl).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _),
    pullback_eval_mean_lintegral D P t A hA, hmean]
  rfl

omit [IsProbabilityMeasure 𝔓] in
private theorem phi_section_measurable (D : Cocycle (X := X) B) (t : ℝ≥0) (ω : Ω) :
    Measurable (D.phi t ω) :=
  (D.phi_measurable t).comp measurable_prodMk_left

omit [MetricSpace X] in
private theorem eval_eq_integral (P : ProbabilityMeasure X) (f : X → X)
    (hf : Measurable f) (A : Set X) (hA : MeasurableSet A) :
    Integrable (fun x => A.indicator (fun _ => (1 : ℝ)) (f x)) (P : Measure X) ∧
    (P.map f : Measure X).real A = ∫ x, A.indicator (fun _ => (1 : ℝ)) (f x) ∂(P : Measure X) := by
  refine ⟨Integrable.of_bound ((measurable_const.indicator hA).comp hf).aestronglyMeasurable
    1 (ae_of_all _ fun x => by by_cases hx : f x ∈ A <;> simp [hx]), ?_⟩
  change ((P : Measure X).map f).real A = _
  rw [← integral_indicator_one hA, integral_map hf.aemeasurable
    (measurable_one.indicator hA).aestronglyMeasurable]
  simp only [Pi.one_def]

private theorem pullback_setIntegral (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (s v : ℝ≥0) (hv : 0 < v) (A : Set X) (hA : MeasurableSet A)
    (E : Set Ω) (hE : MeasurableSet[B.slab (-(s : ℝ)) 0] E) :
    IntegrableOn (fun ω => (D.pullbackLaw P s ω : Measure X).real A) E 𝔓 ∧
    IntegrableOn (fun ω => (D.pullbackLaw P (s + v) ω : Measure X).real A) E 𝔓 ∧
    (∫ ω in E, (D.pushforward s (B.theta (-(s : ℝ)) ω) P : Measure X).real A ∂𝔓) =
      ∫ ω in E, (D.pushforward (s + v) (B.theta (-((s + v : ℝ≥0) : ℝ)) ω) P : Measure X).real A ∂𝔓 := by
  refine ⟨(pullback_eval_integrable D P s A hA).integrableOn,
    (pullback_eval_integrable D P (s + v) A hA).integrableOn, ?_⟩
  let K : Kernel Ω X :=
    ⟨fun ω => (D.pushforward v (B.theta (-(v : ℝ)) ω) P : Measure X),
      Measure.measurable_of_measurable_coe _ (fun C hC =>
        (pullback_eval_measurable D P v C hC).mono (B.slab_le _ _) le_rfl)⟩
  have : IsMarkovKernel K := ⟨fun ω => inferInstanceAs
    (IsProbabilityMeasure (D.pushforward v (B.theta (-(v : ℝ)) ω) P : Measure X))⟩
  have hK (C : Set X) (hC : MeasurableSet C) :
      Measurable[B.slab (-(v : ℝ)) 0] (fun ω => K ω C) :=
    pullback_eval_measurable D P v C hC
  have hKP (C : Set X) (hC : MeasurableSet C) :
      ∫⁻ ω, K ω C ∂𝔓 = (P : Measure X) C := by
    change (∫⁻ ω, (D.pushforward v (B.theta (-(v : ℝ)) ω) P : Measure X) C ∂𝔓) = _
    rw [pullback_eval_mean_lintegral D P v C hC, hP v hv]
  have hEs : MeasurableSet[B.slab 0 (s : ℝ)] (B.theta (s : ℝ) ⁻¹' E) := by
    have hm : Measurable[B.slab 0 (s : ℝ), B.slab (-(s : ℝ)) 0]
        (B.theta (s : ℝ)) := by
      apply measurable_iff_comap_le.mpr
      rw [B.slab_shift]
      simp only [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
      exact le_rfl
    exact hm hE
  let H : Ω × X → ℝ := fun z =>
    (B.theta (s : ℝ) ⁻¹' E).indicator (fun _ => (1 : ℝ)) z.1 *
      A.indicator (fun _ => (1 : ℝ)) (D.phi s z.1 z.2)
  have hproj : Measurable[(B.slab 0 (s : ℝ)).prod inferInstance, B.slab 0 (s : ℝ)]
      (fun z : Ω × X => z.1) := measurable_fst
  have hEi : Measurable[B.slab 0 (s : ℝ)]
      ((B.theta (s : ℝ) ⁻¹' E).indicator (fun _ => (1 : ℝ))) :=
    @Measurable.indicator Ω ℝ _ _ (B.slab 0 (s : ℝ)) _ _
      (@measurable_const ℝ Ω _ (B.slab 0 (s : ℝ)) 1) hEs
  have hH : Measurable[(B.slab 0 (s : ℝ)).prod inferInstance] H :=
    (hEi.comp hproj).mul
      ((measurable_one.indicator hA).comp (D.phi_measurable s))
  have hbound : ∃ C : ℝ, ∀ z, |H z| ≤ C := by
    refine ⟨1, fun z => ?_⟩
    dsimp [H]
    by_cases he : B.theta (s : ℝ) z.1 ∈ E <;>
      by_cases ha : D.phi s z.1 z.2 ∈ A <;> simp [he, ha]
  have hind : Indep (B.slab (-(v : ℝ)) 0) (B.slab 0 (s : ℝ)) 𝔓 := by
    apply (Indep_iff _ _ _).mpr
    intro C F hC hF
    apply (Indep_iff _ _ _).mp (B.independent 0)
    · exact B.slab_mono ⊥ 0 (-(v : ℝ)) 0 bot_le le_rfl _ hC
    · exact B.slab_mono 0 ⊤ 0 (s : ℝ) le_rfl le_top _ hF
  -- Independence replaces the earlier random input law by its stationary mean.
  have hIK := PathLaws.integral_independent_kernel 𝔓
    (B.slab (-(v : ℝ)) 0) (B.slab 0 (s : ℝ))
    (B.slab_le _ _) (B.slab_le _ _) hind K hK P hKP H hH hbound
  let F (t : ℝ≥0) (ω : Ω) : ℝ :=
    (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X).real A
  have hFm (t : ℝ≥0) : Measurable (F t) :=
    ((pullback_eval_measurable D P t A hA).mono
      (B.slab_le _ _) le_rfl).ennreal_toReal
  have hcancel (a : ℝ) (ω : Ω) : B.theta (-a) (B.theta a ω) = ω := by
    rw [← B.theta_add, neg_add_cancel, B.theta_zero]
  have hsmall (ω : Ω) : (∫ x, H (ω, x) ∂(P : Measure X)) =
      E.indicator (F s) (B.theta (s : ℝ) ω) := by
    rw [show (fun x => H (ω, x)) =
      (fun x => (B.theta (s : ℝ) ⁻¹' E).indicator (fun _ => (1 : ℝ)) ω *
        A.indicator (fun _ => (1 : ℝ)) (D.phi s ω x)) from rfl,
      integral_const_mul, ← (eval_eq_integral P _ (phi_section_measurable D s ω) A hA).2]
    dsimp [F, Cocycle.pushforward]
    by_cases he : B.theta (s : ℝ) ω ∈ E <;> simp [he, hcancel]
  -- The cocycle identity factors the longer pullback through the earlier slab.
  have hlarge : (fun ω => ∫ x, H (ω, x) ∂K ω) =ᵐ[𝔓]
      (fun ω => E.indicator (F (s + v)) (B.theta (s : ℝ) ω)) := by
    have hco := (B.measure_preserving (-(v : ℝ))).quasiMeasurePreserving.ae
      (D.cocycle v s)
    filter_upwards [hco] with ω hω
    change (∫ x, H (ω, x) ∂(P.map (D.phi v (B.theta (-(v : ℝ)) ω)) : Measure X)) = _
    have htest : Measurable (fun x => H (ω, x)) :=
      (hH.mono (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl)
        le_rfl).comp measurable_prodMk_left
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (phi_section_measurable D v (B.theta (-(v : ℝ)) ω)).aemeasurable
        htest.aestronglyMeasurable]
    have hbase : B.theta (v : ℝ) (B.theta (-(v : ℝ)) ω) = ω := by
      rw [← B.theta_add, add_neg_cancel, B.theta_zero]
    have htotal : B.theta (-((s : ℝ) + (v : ℝ))) (B.theta (s : ℝ) ω) =
        B.theta (-(v : ℝ)) ω := by
      rw [← B.theta_add]
      congr 1
      ring
    have heq (x : X) : D.phi s ω (D.phi v (B.theta (-(v : ℝ)) ω) x) =
        D.phi (s + v) (B.theta (-(v : ℝ)) ω) x := by
      simpa only [hbase, add_comm v s] using (hω x).symm
    change (∫ x, (B.theta (s : ℝ) ⁻¹' E).indicator (fun _ => (1 : ℝ)) ω *
      A.indicator (fun _ => (1 : ℝ))
        (D.phi s ω (D.phi v (B.theta (-(v : ℝ)) ω) x)) ∂(P : Measure X)) = _
    simp_rw [heq]
    rw [integral_const_mul, ← (eval_eq_integral P _ (phi_section_measurable D (s + v) _) A hA).2]
    dsimp [F, Cocycle.pushforward]
    by_cases he : B.theta (s : ℝ) ω ∈ E
    · rw [Set.indicator_of_mem (show ω ∈ B.theta (s : ℝ) ⁻¹' E from he)]
      simp only [Set.indicator_of_mem he, one_mul]
      rw [htotal]
    · rw [Set.indicator_of_notMem (show ω ∉ B.theta (s : ℝ) ⁻¹' E from he)]
      simp only [Set.indicator_of_notMem he, zero_mul]
  have hshift (t : ℝ≥0) :
      (∫ ω, E.indicator (F t) (B.theta (s : ℝ) ω) ∂𝔓) = ∫ ω in E, F t ω ∂𝔓 := by
    have hi := integral_map (μ := 𝔓) (B.measure_preserving (s : ℝ)).measurable.aemeasurable
      ((hFm t).indicator (B.slab_le _ _ _ hE)).aestronglyMeasurable
    rw [(B.measure_preserving (s : ℝ)).map_eq] at hi
    rw [← hi, integral_indicator (B.slab_le _ _ _ hE)]
  rw [← hshift s, ← hshift (s + v)]
  rw [← integral_congr_ae hlarge]
  simp_rw [← hsmall]
  exact hIK.2.2.2.symm

/-- Pullback evaluations form a martingale with stationary mean, as used in `1to1`
and the construction in `def-mu`. -/
theorem pullback_evaluation_martingale
    (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (τ : ℕ → ℝ≥0) (hτ : StrictMono τ)
    (A : Set X) (hA : MeasurableSet A) :
    Martingale
      (fun n ω =>
        (D.pushforward (τ n) (B.theta (-(τ n : ℝ)) ω) P : Measure X).real A)
      (pullbackFiltration B τ hτ.monotone) 𝔓 ∧
    ∀ n,
      Integrable
        (fun ω =>
          (D.pushforward (τ n) (B.theta (-(τ n : ℝ)) ω) P : Measure X).real A)
        𝔓 ∧
      (∫ ω,
        (D.pushforward (τ n) (B.theta (-(τ n : ℝ)) ω) P : Measure X).real A
        ∂𝔓) = (P : Measure X).real A := by
  refine ⟨?_, fun n => pullback_evaluation_mean D P hP (τ n) A hA⟩
  -- Slab measurability and probability bounds give adaptation and integrability.
  apply martingale_of_setIntegral_eq_succ
  · intro n
    exact ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp
      (measurable_pullbackLaw D P (τ n)))).ennreal_toReal.stronglyMeasurable
  · intro n
    exact pullback_eval_integrable D P (τ n) A hA
  · intro n E hE
    have hlt : τ n < τ (n + 1) := hτ (Nat.lt_succ_self n)
    have hv : 0 < τ (n + 1) - τ n := tsub_pos_iff_lt.mpr hlt
    have heq : τ n + (τ (n + 1) - τ n) = τ (n + 1) :=
      add_tsub_cancel_of_le hlt.le
    -- Test the conditional-expectation identity on each event of the current slab.
    simpa only [heq] using
      (pullback_setIntegral D P hP (τ n) (τ (n + 1) - τ n) hv A hA E hE).2.2

end KPZErgodicity.AppendixE
