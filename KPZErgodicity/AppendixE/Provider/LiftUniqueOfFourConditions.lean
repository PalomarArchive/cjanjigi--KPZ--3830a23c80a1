module

public import KPZErgodicity.AppendixE.ConditionalLaws
public import KPZErgodicity.AppendixE.PullbackWeakLimit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.HasPastMeasurableTests
public import KPZErgodicity.Frozen.AppendixE.CocycleIsInvariant
public import KPZErgodicity.Frozen.AppendixE.CocycleHasPullbackWeakLimit
public import KPZErgodicity.Frozen.AppendixE.CocycleIsStationary
public import KPZErgodicity.Frozen.AppendixE.IsMarkovian
public import KPZErgodicity.Frozen.AppendixE.CocycleHasConditionalCovariance
public import PathLaws.Measure.IndependentKernel
public import PathLaws.Measure.CountableProbabilityTests
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Finite-future tests, weak limits and the ambient-test extension for lift uniqueness (`1to1`). -/

@[expose] public section

universe u v

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

/-- `E1.iii`: bounded Borel readouts make the conditional kernel past-measurable. -/
theorem measurable_past_of_tests
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : Measure Ω} (B : WhiteNoiseBase 𝔓)
    (μ : Ω → ProbabilityMeasure X) (h : has_past_measurable_tests B μ) :
    Measurable[B.pastField] μ := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have ht := (h (A.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hA) ⟨1, fun x => by
      by_cases hx : x ∈ A <;> simp [hx]⟩).2
  have heq : (fun ω => ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂(μ ω : Measure X)) =
      fun ω => ((μ ω : Measure X) A).toReal := by
    funext ω
    simp only [integral_indicator_const _ hA, smul_eq_mul, mul_one, measureReal_def]
  rw [heq] at ht
  convert ht.ennreal_ofReal using 1
  funext ω
  exact (ENNReal.ofReal_toReal ((measure_lt_top (μ ω : Measure X) A).ne)).symm

/-- `E1.iii`: a past-measurable conditional probability has past-measurable bounded readouts. -/
theorem past_tests_of_measurable
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {𝔓 : Measure Ω} (B : WhiteNoiseBase 𝔓)
    (μ : Ω → ProbabilityMeasure X) (hμ : Measurable[B.pastField] μ) :
    has_past_measurable_tests B μ := by
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  refine ⟨fun ω => Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => hC x), ?_⟩
  exact (hf.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ := @conditionalKernel Ω X B.pastField _ μ hμ) |>.measurable

/-- The finite-future calculation in `E1.i`–`E1.iv`, with the positive skew shift
and inverse base shift. Past–future independence replaces the random kernel by its mean. -/
theorem finite_future_lift_test
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {B : WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (ρ : Measure (Ω × X)) (hρ : D.is_invariant ρ)
    (μ : Ω → ProbabilityMeasure X) (hμ : is_conditional_law (𝔓 := 𝔓) ρ μ)
    (hpast : Measurable[B.pastField] μ)
    (P : ProbabilityMeasure X) (hP : ρ.map Prod.snd = (P : Measure X))
    (t : ℝ≥0) (ht : 0 < t)
    (F : Ω → ℝ) (hF : Measurable[B.slab (-(t : ℝ)) ⊤] F)
    (hFb : ∃ C : ℝ, ∀ ω, |F ω| ≤ C)
    (f : X →ᵇ ℝ) :
    (∀ ω, Integrable f (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X)) ∧
    Integrable (fun z : Ω × X => F z.1 * f z.2) ρ ∧
    Integrable (fun ω => F ω *
      ∫ x, f x ∂(D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X)) 𝔓 ∧
    (∫ z, F z.1 * f z.2 ∂ρ) =
      ∫ ω, F ω * ∫ x, f x ∂(D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X) ∂𝔓 := by
  let := hρ.1
  obtain ⟨C, hC⟩ := hFb
  have hFa : Measurable F := hF.mono (B.slab_le _ _) le_rfl
  have hphi : Measurable (fun z : Ω × X => D.phi t z.1 z.2) :=
    (D.phi_measurable t).mono
      (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
  have hskew : Measurable (D.skewProduct t) :=
    ((B.measure_preserving _).measurable.comp measurable_fst).prodMk hphi
  have hFs : Measurable[B.slab 0 ⊤] (fun ω => F (B.theta (t : ℝ) ω)) := by
    apply hF.comp
    apply Measurable.of_comap_le
    rw [B.slab_shift]
    have hz : -((t : ℝ) : EReal) + ((t : ℝ) : EReal) = 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    rw [hz, EReal.top_add_coe]
  let H := fun z : Ω × X => F (B.theta (t : ℝ) z.1) * f (D.phi t z.1 z.2)
  have hH : Measurable[(B.slab 0 ⊤).prod inferInstance] H :=
    (hFs.comp measurable_fst).mul
      (f.continuous.measurable.comp ((D.phi_measurable t).mono
        (sup_le_sup (MeasurableSpace.comap_mono (B.slab_mono 0 ⊤ 0 (t : ℝ)
          le_rfl le_top)) le_rfl) le_rfl))
  have hHb : ∃ C' : ℝ, ∀ z, |H z| ≤ C' := by
    refine ⟨C * ‖f‖, fun z => ?_⟩
    exact (abs_mul _ _).trans_le (mul_le_mul (hC _) (f.norm_coe_le_norm _)
      (abs_nonneg _) (le_trans (abs_nonneg (F (B.theta (t : ℝ) z.1)))
        (hC (B.theta (t : ℝ) z.1))))
  have hHa : Measurable H := hH.mono
    (sup_le_sup (MeasurableSpace.comap_mono (B.slab_le _ _)) le_rfl) le_rfl
  have hreplace := PathLaws.integral_independent_kernel 𝔓 B.pastField (B.slab 0 ⊤)
    (B.slab_le _ _) (B.slab_le _ _) (B.independent 0)
    (conditionalKernel μ hμ.1)
    (fun A hA => (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp hpast))
    P (conditional_kernel_mean μ hμ P hP) H hH hHb
  have htest : Measurable (fun z : Ω × X => F z.1 * f z.2) :=
    (hFa.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  have hformula (ω : Ω) : (∫ x, H (B.theta (-(t : ℝ)) ω, x) ∂(P : Measure X)) =
      F ω * ∫ x, f x ∂(D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X) := by
    have hcancel : B.theta (t : ℝ) (B.theta (-(t : ℝ)) ω) = ω := by
      rw [← B.theta_add, add_neg_cancel, B.theta_zero]
    dsimp only [H]
    rw [hcancel, integral_const_mul]
    congr 1
    rw [Cocycle.pushforward, ProbabilityMeasure.toMeasure_map]
    have hsec : Measurable (D.phi t (B.theta (-(t : ℝ)) ω)) :=
      hphi.comp measurable_prodMk_left
    exact (integral_map hsec.aemeasurable f.continuous.measurable.aestronglyMeasurable).symm
  have hrighti : Integrable (fun ω => F ω *
      ∫ x, f x ∂(D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X)) 𝔓 := by
    have hi := (B.measure_preserving (-(t : ℝ))).integrable_comp_of_integrable hreplace.2.2.1
    simpa only [hformula, Function.comp_def] using hi
  have hlefti : Integrable (fun z : Ω × X => F z.1 * f z.2) ρ := by
    apply Integrable.of_bound htest.aestronglyMeasurable (C * ‖f‖)
    apply ae_of_all
    intro z
    rw [norm_mul]
    exact mul_le_mul (hC z.1) (f.norm_coe_le_norm z.2) (norm_nonneg _)
      ((abs_nonneg (F z.1)).trans (hC z.1))
  refine ⟨fun ω => f.integrable _, hlefti, hrighti, ?_⟩
  -- Invariance moves the test forward; disintegration and independence average the past.
  calc
    _ = ∫ z, H z ∂ρ := by
      have heq := integral_map (μ := ρ) hskew.aemeasurable htest.aestronglyMeasurable
      rw [hρ.2.2 t ht] at heq
      exact heq
    _ = ∫ ω, ∫ x, H (ω, x) ∂(μ ω : Measure X) ∂𝔓 :=
      (hμ.2 H hHa hHb).2.2.2
    _ = ∫ ω, ∫ x, H (ω, x) ∂(P : Measure X) ∂𝔓 := hreplace.2.2.2
    _ = _ := by
      -- Change variables by the inverse shift to obtain the pullback test.
      have heq := integral_map (μ := 𝔓) (B.measure_preserving (-(t : ℝ))).measurable.aemeasurable
        (hHa.stronglyMeasurable.integral_prod_right' (ν := (P : Measure X))).aestronglyMeasurable
      rw [(B.measure_preserving (-(t : ℝ))).map_eq] at heq
      rw [heq]
      exact integral_congr_ae (ae_of_all _ hformula)

/-- The monotone-class step in `E1.i`–`E1.iv`: finite-future tests determine
noise-measurable integrable readouts, including on an enlarged ambient space. -/
theorem ae_eq_of_finite_future_integrals
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓] (B : WhiteNoiseBase 𝔓)
    (g h : Ω → ℝ)
    (hg : Measurable[B.slab ⊥ ⊤] g) (hh : Measurable[B.slab ⊥ ⊤] h)
    (hgi : Integrable g 𝔓) (hhi : Integrable h 𝔓)
    (heq : ∀ n : ℕ, ∀ A : Set Ω, MeasurableSet[B.slab (-(n : EReal)) ⊤] A →
      (∫ ω in A, g ω ∂𝔓) = ∫ ω in A, h ω ∂𝔓) : g =ᵐ[𝔓] h := by
  let F : ℕ → MeasurableSpace Ω := fun n => B.slab (-(n : EReal)) ⊤
  have hmono : Monotone F := by
    intro i j hij
    exact B.slab_mono _ _ _ _ (EReal.neg_le_neg_iff.mpr (show (i : EReal) ≤ (j : EReal) by exact_mod_cast hij)) le_rfl
  have hjoin : (⨆ n, F n) = B.slab ⊥ ⊤ := by
    apply le_antisymm
    · exact iSup_le fun n => B.slab_mono _ _ _ _ bot_le le_rfl
    · rw [← B.noise_exhaustion]
      exact iSup_le fun n => (B.slab_mono _ _ _ _ le_rfl le_top).trans (le_iSup F n)
  let C : Set (Set Ω) := {A | ∃ n, MeasurableSet[F n] A}
  have hgen : B.slab ⊥ ⊤ = MeasurableSpace.generateFrom C := by
    rw [← hjoin]
    exact MeasurableSpace.measurableSpace_iSup_eq F
  have hpi : IsPiSystem C := by
    rintro A ⟨i, hi⟩ D ⟨j, hj⟩ _
    exact ⟨max i j, (hmono (le_max_left _ _) A hi).inter
      (hmono (le_max_right _ _) D hj)⟩
  let hm := B.slab_le ⊥ ⊤
  have hgt : Integrable g (𝔓.trim hm) := hgi.trim hm hg.stronglyMeasurable
  have hht : Integrable h (𝔓.trim hm) := hhi.trim hm hh.stronglyMeasurable
  have hsets (A : Set Ω) (hA : MeasurableSet[B.slab ⊥ ⊤] A)
      (hAg : ∫ ω in A, g ω ∂𝔓 = ∫ ω in A, h ω ∂𝔓) :
      (𝔓.trim hm).withDensityᵥ g A = (𝔓.trim hm).withDensityᵥ h A := by
    rw [withDensityᵥ_apply hgt hA, withDensityᵥ_apply hht hA,
      restrict_trim hm _ hA, ← integral_trim hm hg.stronglyMeasurable,
      ← integral_trim hm hh.stronglyMeasurable]
    exact hAg
  -- Vector-measure uniqueness is the signed-test monotone-class argument.
  have hdensity : (𝔓.trim hm).withDensityᵥ g = (𝔓.trim hm).withDensityᵥ h := by
    refine VectorMeasure.ext_of_generateFrom C ?_ hgen hpi ?_
    · rintro A ⟨n, hn⟩
      exact hsets A ((B.slab_mono _ _ _ _ bot_le le_rfl) A hn) (heq n A hn)
    · exact hsets univ MeasurableSet.univ (heq 0 univ MeasurableSet.univ)
  -- Equality on the noise field gives ambient a.e. equality of its readouts.
  exact ae_eq_of_ae_eq_trim (hgt.ae_eq_of_withDensityᵥ_eq hht hdensity)

/-- `E1.i`–`E1.iv`: the conditional kernel of a past-measurable invariant lift
is the pullback weak limit. Weak convergence is used only on continuous tests. -/
theorem lift_kernel_eq_pullback_limit
    {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓]
    {B : WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (ρ : Measure (Ω × X)) (hρ : D.is_invariant ρ)
    (μ : Ω → ProbabilityMeasure X) (hμ : is_conditional_law (𝔓 := 𝔓) ρ μ)
    (hpast : Measurable[B.pastField] μ)
    (P : ProbabilityMeasure X) (hP : ρ.map Prod.snd = (P : Measure X))
    (ν : Ω → ProbabilityMeasure X) (hν : Measurable[B.pastField] ν)
    (hlim : D.has_pullback_weak_limit P ν) : μ =ᵐ[𝔓] ν := by
  let := hρ.1
  have hread (κ : Ω → ProbabilityMeasure X) (hκ : Measurable[B.pastField] κ)
      (f : X →ᵇ ℝ) : Measurable[B.pastField] (fun ω => ∫ x, f x ∂(κ ω : Measure X)) :=
    (past_tests_of_measurable B κ hκ f f.continuous.measurable
      ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩).2
  have heq (f : X →ᵇ ℝ) :
      (fun ω => ∫ x, f x ∂(μ ω : Measure X)) =ᵐ[𝔓]
        (fun ω => ∫ x, f x ∂(ν ω : Measure X)) := by
    have hμread := hread μ hpast f
    have hνread := hread ν hν f
    have hμint : Integrable (fun ω => ∫ x, f x ∂(μ ω : Measure X)) 𝔓 :=
      Integrable.of_bound (hμread.mono (B.slab_le _ _) le_rfl).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun ω => f.norm_integral_le_norm _)
    have hνint : Integrable (fun ω => ∫ x, f x ∂(ν ω : Measure X)) 𝔓 :=
      Integrable.of_bound (hνread.mono (B.slab_le _ _) le_rfl).aestronglyMeasurable
        ‖f‖ (ae_of_all _ fun ω => f.norm_integral_le_norm _)
    apply ae_eq_of_finite_future_integrals B _ _
      (hμread.mono (B.slab_mono _ _ _ _ le_rfl le_top) le_rfl)
      (hνread.mono (B.slab_mono _ _ _ _ le_rfl le_top) le_rfl) hμint hνint
    intro k A hA
    let F := A.indicator (fun _ : Ω => (1 : ℝ))
    have hFa : Measurable F := (measurable_const.indicator hA).mono (B.slab_le _ _) le_rfl
    have hFb : ∃ C : ℝ, ∀ ω, |F ω| ≤ C := by
      refine ⟨1, fun ω => ?_⟩
      by_cases hω : ω ∈ A <;> simp [F, hω]
    let τ : ℕ → ℝ≥0 := fun n => (n + k + 1 : ℕ)
    have hτ : Tendsto τ atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp [τ]; exact_mod_cast (by omega : n ≤ n + k + 1))
        tendsto_natCast_atTop_atTop
    have hτpos (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
    have hFτ (n : ℕ) : Measurable[B.slab (-(τ n : ℝ)) ⊤] F := by
      apply (measurable_const.indicator hA).mono _ le_rfl
      apply B.slab_mono _ _ _ _ _ le_rfl
      apply EReal.neg_le_neg_iff.mpr
      dsimp [τ]
      exact_mod_cast (by omega : k ≤ n + k + 1)
    let η := fun n ω => D.pullbackLaw P (τ n) ω
    have hη (n : ℕ) : Measurable (fun ω => ∫ x, f x ∂(η n ω : Measure X)) := by
      have hm := (past_tests_of_measurable B (η n)
        ((measurable_pullbackLaw D P (τ n)).mono
          (B.slab_mono _ _ _ _ bot_le le_rfl) le_rfl)
        f f.continuous.measurable ⟨‖f‖, fun x => f.norm_coe_le_norm x⟩).2
      exact hm.mono (B.slab_le _ _) le_rfl
    have hfinite (n : ℕ) :
        (∫ ω, F ω * ∫ x, f x ∂(μ ω : Measure X) ∂𝔓) =
          ∫ ω, F ω * ∫ x, f x ∂(η n ω : Measure X) ∂𝔓 := by
      have hb : ∃ C : ℝ, ∀ z : Ω × X, |F z.1 * f z.2| ≤ C := by
        refine ⟨‖f‖, fun z => ?_⟩
        by_cases hz : z.1 ∈ A
        · simpa only [F, indicator_of_mem hz, one_mul, ← Real.norm_eq_abs] using f.norm_coe_le_norm z.2
        · simp only [F, indicator_of_notMem hz, zero_mul, abs_zero, norm_nonneg]
      have hd := (hμ.2 _ ((hFa.comp measurable_fst).mul
        (f.continuous.measurable.comp measurable_snd)) hb).2.2.2
      simp only [Pi.mul_apply, Function.comp_apply, integral_const_mul] at hd
      exact hd.symm.trans (finite_future_lift_test D ρ hρ μ hμ hpast P hP
        (τ n) (hτpos n) F (hFτ n) hFb f).2.2.2
    -- Bounded convergence passes the pullback weak limit through continuous tests.
    have hconv := tendsto_integral_of_dominated_convergence (fun _ : Ω => ‖f‖)
      (fun n => (hFa.mul (hη n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        change ‖F ω * ∫ x, f x ∂(η n ω : Measure X)‖ ≤ ‖f‖
        by_cases hω : ω ∈ A
        · simpa only [F, indicator_of_mem hω, one_mul] using f.norm_integral_le_norm (η n ω)
        · simp only [F, indicator_of_notMem hω, zero_mul, norm_zero, norm_nonneg])
      ((hlim τ hτ).mono fun ω hω => tendsto_const_nhds.mul
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto
          (ν ω) |>.comp hω))
    simp only [Pi.mul_apply] at hconv
    have hident : (∫ ω, F ω * ∫ x, f x ∂(μ ω : Measure X) ∂𝔓) =
        ∫ ω, F ω * ∫ x, f x ∂(ν ω : Measure X) ∂𝔓 := by
      apply tendsto_nhds_unique _ hconv
      simpa only [← hfinite] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
          ∫ ω, F ω * ∫ x, f x ∂(μ ω : Measure X) ∂𝔓) atTop _)
    have hAm : MeasurableSet A := (B.slab_le _ _) A hA
    have hprod (q : Ω → ℝ) : (fun ω => F ω * q ω) = A.indicator q := by
      funext ω
      by_cases hω : ω ∈ A
      · simp only [F, indicator_of_mem hω, one_mul]
      · simp only [F, indicator_of_notMem hω, zero_mul]
    rw [hprod, hprod, integral_indicator hAm, integral_indicator hAm] at hident
    exact hident
  -- One common event for the countable determining tests identifies whole probabilities.
  obtain ⟨f, _hf, _hint, hdet⟩ := PathLaws.exists_countable_probability_tests (X := X)
  filter_upwards [ae_all_iff.mpr (fun j => heq (f j))] with ω hω
  exact hdet (μ ω) (ν ω) hω

/-- The last step of `1to1`: ambient tests may be replaced by their conditional
expectations onto the noise field when both readouts are noise-measurable. -/
private theorem ambient_test_eq_of_noise_tests
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝔓 : Measure Ω} [IsProbabilityMeasure 𝔓] (B : WhiteNoiseBase 𝔓)
    (g h : Ω → ℝ) (hg : Measurable[B.noiseField] g) (hh : Measurable[B.noiseField] h)
    (hb : ∃ K : ℝ, ∀ ω, |g ω| ≤ K ∧ |h ω| ≤ K)
    (hnoise : ∀ F : Ω → ℝ, Measurable[B.noiseField] F →
      (∃ C : ℝ, ∀ ω, |F ω| ≤ C) →
      (∫ ω, F ω * g ω ∂𝔓) = ∫ ω, F ω * h ω ∂𝔓)
    (F : Ω → ℝ) (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
    Integrable (fun ω => F ω * g ω) 𝔓 ∧
    Integrable (fun ω => F ω * h ω) 𝔓 ∧
    (∫ ω, F ω * g ω ∂𝔓) = ∫ ω, F ω * h ω ∂𝔓 := by
  classical
  obtain ⟨C, hC⟩ := hFb
  obtain ⟨K, hK⟩ := hb
  have hm := B.slab_le ⊥ ⊤
  have hi : Integrable F 𝔓 :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
  have hprod (q : Ω → ℝ) (hq : Measurable[B.noiseField] q)
      (hqb : ∀ ω, |q ω| ≤ K) : Integrable (fun ω => F ω * q ω) 𝔓 := by
    apply Integrable.of_bound (hF.mul (hq.mono hm le_rfl)).aestronglyMeasurable (C * K)
    exact ae_of_all _ fun ω => (abs_mul _ _).trans_le
      (mul_le_mul (hC ω) (hqb ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω)))
  have hig := hprod g hg (fun ω => (hK ω).1)
  have hih := hprod h hh (fun ω => (hK ω).2)
  refine ⟨hig, hih, ?_⟩
  -- The conditional expectation is bounded only almost surely; cut off its exceptional set.
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  let E : Set Ω := {ω | |𝔓[F | B.noiseField] ω| ≤ C₀}
  have hCE : Measurable[B.noiseField] (𝔓[F | B.noiseField]) :=
    stronglyMeasurable_condExp.measurable
  have hE : MeasurableSet[B.noiseField] E := by
    have heq : E = (𝔓[F | B.noiseField]) ⁻¹' Icc (-C₀) C₀ := by
      ext ω
      change |𝔓[F | B.noiseField] ω| ≤ C₀ ↔
        -C₀ ≤ 𝔓[F | B.noiseField] ω ∧ 𝔓[F | B.noiseField] ω ≤ C₀
      exact abs_le
    rw [heq]
    exact hCE measurableSet_Icc
  let G := E.piecewise (𝔓[F | B.noiseField]) (fun _ => 0)
  have hG : Measurable[B.noiseField] G :=
    hCE.piecewise hE measurable_const
  have hGb : ∀ ω, |G ω| ≤ C₀ := by
    intro ω
    by_cases hω : ω ∈ E
    · simpa only [G, piecewise_eq_of_mem E _ _ hω] using (show |𝔓[F | B.noiseField] ω| ≤ C₀ from hω)
    · simpa only [G, piecewise_eq_of_notMem E _ _ hω, abs_zero] using hC₀
  have hGeq : G =ᵐ[𝔓] 𝔓[F | B.noiseField] := by
    have hbound : ∀ᵐ ω ∂𝔓, |𝔓[F | B.noiseField] ω| ≤ C₀ :=
      ae_bdd_abs_condExp_of_ae_bdd_abs
        (ae_of_all _ fun ω => (hC ω).trans (le_max_left _ _))
    filter_upwards [hbound] with ω hω
    exact piecewise_eq_of_mem E _ _ hω
  have hreplace (q : Ω → ℝ) (hq : Measurable[B.noiseField] q)
      (hiq : Integrable (fun ω => F ω * q ω) 𝔓) :
      (∫ ω, F ω * q ω ∂𝔓) = ∫ ω, G ω * q ω ∂𝔓 := by
    calc
      _ = ∫ ω, 𝔓[F * q | B.noiseField] ω ∂𝔓 := (integral_condExp hm).symm
      _ = ∫ ω, 𝔓[F | B.noiseField] ω * q ω ∂𝔓 :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hq.stronglyMeasurable hiq hi)
      _ = _ := integral_congr_ae (hGeq.symm.mul (EventuallyEq.refl _ _))
  -- The bounded noise test lies between the two ambient conditional-expectation identities.
  exact (hreplace g hg hig).trans ((hnoise G hG ⟨C₀, hGb⟩).trans (hreplace h hh hih).symm)

/-- `E1.i`–`E1.iv`: the four printed uniqueness conditions determine the lift.
The third condition is written using all bounded measurable state tests, as in the source. -/
theorem lift_unique_of_four_conditions_provider
    {Ω : Type*} {X : Type*} [mΩ : MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    {𝔓 : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure 𝔓]
    {B : KPZErgodicity.AppendixE.WhiteNoiseBase 𝔓} (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (hP : D.is_stationary P)
    (ρ ρ' : Measure (Ω × X))
    (hρ : D.is_invariant ρ) (hM : is_markovian B ρ)
    (hρP : ρ.map Prod.snd = (P : Measure X))
    (hprob : IsProbabilityMeasure ρ')
    (hbase : ρ'.map Prod.fst = 𝔓)
    (hinv : ∀ t : ℝ≥0, 0 < t → ρ'.map (D.skewProduct t) = ρ')
    (μ' : Ω → ProbabilityMeasure X) (hcond : is_conditional_law (𝔓 := 𝔓) ρ' μ')
    (hpast : has_past_measurable_tests B μ')
    (hstate : ρ'.map Prod.snd = (P : Measure X)) : ρ' = ρ := by
  let := hρ.1
  let := hprob
  -- Fix the past-measurable weak limit, without constructing an additional lift.
  obtain ⟨ν, hν, hlim⟩ := pullback_weak_limit D P hP
  rw [← PathLaws.probabilityMeasure_borel_eq] at hν
  have hlift : IsMarkovianInvariantLift D P ρ := ⟨hρ, hM, hρP⟩
  obtain ⟨μ, hμpast, hμ⟩ := hlift.2.1
  rw [← PathLaws.probabilityMeasure_borel_eq] at hμpast
  have hμlim := lift_kernel_eq_pullback_limit D ρ hlift.1 μ hμ hμpast P hlift.2.2 ν hν hlim
  have hρ'inv : D.is_invariant ρ' := ⟨hprob, hbase, hinv⟩
  have hμ'past := measurable_past_of_tests B μ' hpast
  have hμ'lim := lift_kernel_eq_pullback_limit D ρ' hρ'inv μ' hcond hμ'past P hstate ν hν hlim
  -- Continuous determining tests extend the noise identities to all bounded Borel state tests.
  have htests (f : X → ℝ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ x, |f x| ≤ K)
      (F : Ω → ℝ) (hF : Measurable F) (hFb : ∃ C : ℝ, ∀ ω, |F ω| ≤ C) :
      (∫ ω, F ω * ∫ x, f x ∂(μ' ω : Measure X) ∂𝔓) =
        ∫ ω, F ω * ∫ x, f x ∂(μ ω : Measure X) ∂𝔓 := by
    have hr (κ : Ω → ProbabilityMeasure X) (hκ : Measurable[B.pastField] κ) :=
      (past_tests_of_measurable B κ hκ f hf hb).2.mono
        (B.slab_mono _ _ _ _ le_rfl le_top) le_rfl
    obtain ⟨K, hK⟩ := hb
    have hbound (κ : Ω → ProbabilityMeasure X) (ω : Ω) :
        |∫ x, f x ∂(κ ω : Measure X)| ≤ K := by
      simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := (κ ω : Measure X)) (f := f)
          (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hK x)
    apply (ambient_test_eq_of_noise_tests B _ _ (hr μ' hμ'past) (hr μ hμpast)
      ⟨K, fun ω => ⟨hbound μ' ω, hbound μ ω⟩⟩ ?_ F hF hFb).2.2
    intro G _hG _hGb
    -- This is the full-noise identity obtained after the finite-future monotone class step.
    apply integral_congr_ae
    filter_upwards [hμ'lim, hμlim] with ω hω' hω
    rw [hω', hω]
  -- Product indicators determine the joint laws after the ambient-test extension.
  apply Measure.ext_prod
  intro A S hA hS
  let F := A.indicator (fun _ : Ω => (1 : ℝ))
  let f := S.indicator (fun _ : X => (1 : ℝ))
  have hF : Measurable F := measurable_const.indicator hA
  have hf : Measurable f := measurable_const.indicator hS
  have hFb : ∃ C : ℝ, ∀ ω, |F ω| ≤ C := by
    exact ⟨1, fun ω => by by_cases hω : ω ∈ A <;> simp [F, hω]⟩
  have hfb : ∃ K : ℝ, ∀ x, |f x| ≤ K := by
    exact ⟨1, fun x => by by_cases hx : x ∈ S <;> simp [f, hx]⟩
  have hm : Measurable (fun z : Ω × X => F z.1 * f z.2) :=
    (hF.comp measurable_fst).mul (hf.comp measurable_snd)
  have hb : ∃ C : ℝ, ∀ z : Ω × X, |F z.1 * f z.2| ≤ C := by
    refine ⟨1, fun z => ?_⟩
    by_cases hω : z.1 ∈ A <;> by_cases hx : z.2 ∈ S <;> simp [F, f, hω, hx]
  have hd' := (hcond.2 _ hm hb).2.2.2
  have hd := (hμ.2 _ hm hb).2.2.2
  simp only [integral_const_mul] at hd' hd
  have heq := hd'.trans ((htests f hf hfb F hF hFb).trans hd.symm)
  have hprod : (fun z : Ω × X => F z.1 * f z.2) = (A ×ˢ S).indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hω : z.1 ∈ A <;> by_cases hx : z.2 ∈ S <;> simp [F, f, hω, hx]
  rw [hprod, integral_indicator_const (1 : ℝ) (hA.prod hS),
    integral_indicator_const (1 : ℝ) (hA.prod hS)] at heq
  simp only [smul_eq_mul, mul_one] at heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

end KPZErgodicity.AppendixE

end
