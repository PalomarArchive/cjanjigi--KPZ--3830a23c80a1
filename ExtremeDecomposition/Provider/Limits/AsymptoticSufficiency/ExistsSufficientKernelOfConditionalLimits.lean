module

public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.HasConditionalKernelLimit
public import ExtremeDecomposition.Frozen.Limits.AsymptoticSufficiency.TendstoKernelMAE
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsSufficientStatisticFor
public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Proofs.SupportLimitRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

private theorem bounded_integrable {Ω : Type*} [m : MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : IsBoundedMeasurable m f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound hf.1.stronglyMeasurable.aestronglyMeasurable C
    (ae_of_all μ fun x => (Real.norm_eq_abs (f x)).symm ▸ hC x)

private theorem support_conditional_identity {Ω : Type*} [m : MeasurableSpace Ω]
    (W : Set (Ω → ℝ)) (hW : IsSupportSystem W) (m₀ : MeasurableSpace Ω)
    (hm₀ : m₀ ≤ m) (Q : @MarkovKernel Ω m) (P : @ProbabilityMeasure Ω m)
    (hWcond : ∀ f ∈ W, (P : @Measure Ω m)[f | m₀] =ᵐ[(P : @Measure Ω m)]
      (fun ω => ∫ x, f x ∂(Q.val ω))) :
    ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      (P : @Measure Ω m)[f | m₀] =ᵐ[(P : @Measure Ω m)]
        (fun ω => ∫ x, f x ∂(Q.val ω)) := by
  let : MeasurableSpace Ω := m
  let := Q.property
  let H : Set (Ω → ℝ) := {f | IsBoundedMeasurable m f ∧
    (P : @Measure Ω m)[f | m₀] =ᵐ[(P : @Measure Ω m)]
      (fun ω => ∫ x, f x ∂(Q.val ω))}
  have hWH : W ⊆ H := fun f hf => ⟨hW.2.1 f hf, hWcond f hf⟩
  have hadd : ∀ f ∈ H, ∀ g ∈ H, (fun x => f x + g x) ∈ H := by
    intro f hf g hg
    obtain ⟨Cf, hCf⟩ := hf.1.2
    obtain ⟨Cg, hCg⟩ := hg.1.2
    refine ⟨⟨hf.1.1.add hg.1.1, ⟨Cf + Cg, fun x =>
      (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩⟩, ?_⟩
    filter_upwards [condExp_add (bounded_integrable (m := m) hf.1 (P : @Measure Ω m)) (bounded_integrable (m := m) hg.1 (P : @Measure Ω m)) m₀,
      hf.2, hg.2] with ω hω hfω hgω
    rw [Pi.add_apply, hfω, hgω] at hω
    exact hω.trans (integral_add (bounded_integrable (m := m) hf.1 _)
      (bounded_integrable (m := m) hg.1 _)).symm
  have hmul : ∀ (c : ℝ) (f : Ω → ℝ), f ∈ H → (fun x => c * f x) ∈ H := by
    intro c f hf
    obtain ⟨C, hC⟩ := hf.1.2
    refine ⟨⟨measurable_const.mul hf.1.1, ⟨|c| * C, fun x => ?_⟩⟩, ?_⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
    · filter_upwards [condExp_smul c f m₀ (μ := (P : @Measure Ω m)), hf.2] with ω hω hfω
      simpa only [Pi.smul_apply, smul_eq_mul, hfω, integral_const_mul, Pi.smul_def] using hω
  have hlim : ∀ (f : ℕ → Ω → ℝ) (g : Ω → ℝ),
      (∀ n, f n ∈ H) → TendstoBoundedly f g → g ∈ H := by
    intro f g hf hfg
    obtain ⟨C, hC⟩ := hfg.2
    have hgmeas : @Measurable Ω ℝ m _ g := measurable_of_tendsto_metrizable
      (fun n => (hf n).1.1) (tendsto_pi_nhds.2 hfg.1)
    have hgBound : ∀ x, |g x| ≤ C := fun x =>
      le_of_tendsto ((hfg.1 x).abs) (Eventually.of_forall fun n => hC n x)
    have hg : IsBoundedMeasurable m g := ⟨hgmeas, C, hgBound⟩
    let F : ℕ → Ω → ℝ := fun n ω => ∫ x, f n x ∂(Q.val ω)
    let G : Ω → ℝ := fun ω => ∫ x, g x ∂(Q.val ω)
    have hFmeas : ∀ n, Measurable (F n) := fun n =>
      (hf n).1.1.stronglyMeasurable.integral_kernel.measurable
    have hGmeas : Measurable G := hgmeas.stronglyMeasurable.integral_kernel.measurable
    have hFbound : ∀ n ω, ‖F n ω‖ ≤ C := by
      intro n ω
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := Q.val ω)
          (ae_of_all _ fun x => (Real.norm_eq_abs (f n x)).symm ▸ hC n x)
    have hGbound : ∀ ω, ‖G ω‖ ≤ C := by
      intro ω
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := Q.val ω)
          (ae_of_all _ fun x => (Real.norm_eq_abs (g x)).symm ▸ hgBound x)
    have hFint : ∀ n, Integrable (F n) (P : @Measure Ω m) := fun n =>
      Integrable.of_bound (hFmeas n).stronglyMeasurable.aestronglyMeasurable C
        (ae_of_all _ (hFbound n))
    -- Bounded convergence applies to each probability row.
    have hFG : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
      intro ω
      exact tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (hf n).1.1.stronglyMeasurable.aestronglyMeasurable)
        (integrable_const C)
        (fun n => ae_of_all _ fun x => (Real.norm_eq_abs (f n x)).symm ▸ hC n x)
        (ae_of_all _ hfg.1)
    -- The limiting row moment has an m₀-measurable version.
    have hFm : ∀ n, AEStronglyMeasurable[m₀] (F n) (P : @Measure Ω m) := fun n =>
      stronglyMeasurable_condExp.aestronglyMeasurable.congr (hf n).2
    let L : Ω → ℝ := fun ω => liminf
      (fun n => (P : @Measure Ω m)[f n | m₀] ω) atTop
    have hLm : @Measurable Ω ℝ m₀ _ L :=
      Measurable.liminf (fun n => stronglyMeasurable_condExp.measurable)
    have hLG : L =ᵐ[(P : @Measure Ω m)] G := by
      filter_upwards [ae_all_iff.2 (fun n => (hf n).2)] with ω hω
      exact (Tendsto.congr' (Eventually.of_forall fun n => (hω n).symm)
        (hFG ω)).liminf_eq
    have hGm : AEStronglyMeasurable[m₀] G (P : @Measure Ω m) :=
      hLm.stronglyMeasurable.aestronglyMeasurable.congr hLG
    have hce : ∀ n, (P : @Measure Ω m)[f n | m₀] =ᵐ[(P : @Measure Ω m)]
        (P : @Measure Ω m)[F n | m₀] := by
      intro n
      exact (hf n).2.trans
        (condExp_of_aestronglyMeasurable' hm₀ (hFm n) (hFint n)).symm
    -- Conditional expectations respect these two bounded limits.
    have hlimits := tendsto_condExp_unique f F g G
      (fun n => bounded_integrable (m := m) (hf n).1 _) hFint
      (ae_of_all _ hfg.1) (ae_of_all _ hFG)
      (fun _ => C) (integrable_const C) (fun _ => C) (integrable_const C)
      (fun n => ae_of_all _ fun x => (Real.norm_eq_abs (f n x)).symm ▸ hC n x)
      (fun n => ae_of_all _ (hFbound n)) hce
    have hGint : Integrable G (P : @Measure Ω m) :=
      Integrable.of_bound hGmeas.stronglyMeasurable.aestronglyMeasurable C
        (ae_of_all _ hGbound)
    exact ⟨hg, hlimits.trans (condExp_of_aestronglyMeasurable' hm₀ hGm hGint)⟩
  intro f hf
  exact (hW.2.2.2 H hWH hadd hmul hlim f hf).2

/-- Dynkin's Lemma 4.1, (4.3): conditional limits reconstruct a sufficient
kernel, and the original kernels converge to it on every bounded measurable test. -/
theorem exists_sufficient_kernel_of_conditional_limits_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (M : Set (@ProbabilityMeasure Ω m)) (m₀ : MeasurableSpace Ω)
    (Qn : ℕ → @MarkovKernel Ω m) (hΩ : @IsBSpace Ω m) (hm₀ : m₀ ≤ m)
    (hlim : ∀ f : Ω → ℝ, IsBoundedMeasurable m f →
      @HasConditionalKernelLimit Ω m M m₀ Qn f) :
    ∃ Q : @MarkovKernel Ω m, @IsSufficientStatisticFor Ω m M m₀ Q ∧
      @TendstoKernelMAE Ω m M Qn Q := by
  let : MeasurableSpace Ω := m
  obtain ⟨W, hW⟩ := hΩ
  obtain ⟨D, Q, _hD, hDdef, hQ⟩ := exists_kernel_of_support_limits W hW Qn
  let : MeasurableSpace Ω := m
  let := Q.property
  -- Countably many applications of (4.2) give full measure to D.
  have hfull : ∀ P ∈ M, ∀ᵐ ω ∂(P : @Measure Ω m), ω ∈ D := by
    intro P hP
    have hall : ∀ᵐ ω ∂(P : @Measure Ω m), ∀ f ∈ W,
        (∀ n, Integrable f ((Qn n).val ω)) ∧
        Tendsto (fun n => ∫ x, f x ∂((Qn n).val ω)) atTop
          (𝓝 ((P : @Measure Ω m)[f | m₀] ω)) :=
      (ae_ball_iff hW.1).2 (fun f hf => (hlim f (hW.2.1 f hf)).2.2 P hP |>.2)
    filter_upwards [hall] with ω hω
    exact (hDdef ω).2 (fun f hf => ⟨(hω f hf).1, _, (hω f hf).2⟩)
  -- Uniqueness of limits identifies the support moments in (4.3).
  have hsupport : ∀ P ∈ M, ∀ f ∈ W,
      (P : @Measure Ω m)[f | m₀] =ᵐ[(P : @Measure Ω m)] (fun ω => ∫ x, f x ∂(Q.val ω)) := by
    intro P hP f hf
    filter_upwards [hfull P hP, (hlim f (hW.2.1 f hf)).2.2 P hP |>.2] with ω hω hlimω
    exact tendsto_nhds_unique hlimω.2 (hQ ω hω f hf).2.2
  -- Apply 4.2.B to extend (4.3) to all bounded measurable tests.
  have hall : ∀ P ∈ M, ∀ f, IsBoundedMeasurable m f →
      (P : @Measure Ω m)[f | m₀] =ᵐ[(P : @Measure Ω m)] (fun ω => ∫ x, f x ∂(Q.val ω)) :=
    fun P hP => support_conditional_identity W hW m₀ hm₀ Q P (hsupport P hP)
  refine ⟨Q, ⟨hm₀, ?_⟩, ?_⟩
  · intro f hf
    exact ⟨fun ω => ∫ x, f x ∂(Q.val ω),
      fun ω => ⟨bounded_integrable hf _, rfl⟩,
      fun P hP => ⟨(hlim f hf).2.2 P hP |>.1, hall P hP f hf⟩⟩
  · intro P hP f hf
    refine ⟨fun n ω => ∫ x, f x ∂((Qn n).val ω),
      fun ω => ∫ x, f x ∂(Q.val ω), ?_,
      fun ω => ⟨bounded_integrable hf _, rfl⟩, ?_⟩
    · intro n ω
      let := (Qn n).property
      exact ⟨bounded_integrable hf _, rfl⟩
    -- Combining (4.2) and (4.3) gives convergence on each bounded test.
    · filter_upwards [(hlim f hf).2.2 P hP |>.2, hall P hP f hf] with ω hω heq
      exact heq ▸ hω.2

end ExtremeDecomposition

end
