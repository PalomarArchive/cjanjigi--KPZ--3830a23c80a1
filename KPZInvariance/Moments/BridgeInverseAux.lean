module

public import KPZInvariance.Moments.BridgeProjection
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology ENNReal InnerProductSpace

namespace KPZInvariance

/-- Jensen and the Wick square-distance formula control bounded mixtures in
`L²`, as used in the projection passage of [BI-4.3]. -/
theorem wickMixture_sq_sub_le
    {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : H → Ω → ℝ) (hW : GaussianAnalysis.IsIsonormalProcess P W)
    (hjoint : Measurable (fun a : H × Ω => W a.1 a.2))
    (μ : Measure A) [IsProbabilityMeasure μ]
    (k l : A → H) (hk : Measurable k) (hl : Measurable l)
    (R : ℝ) (hkb : ∀ a, ‖k a‖ ≤ R) (hlb : ∀ a, ‖l a‖ ≤ R)
    (z w : Ω → ℝ) (hz : GaussianAnalysis.IsWickMixture P W μ k z)
    (hw : GaussianAnalysis.IsWickMixture P W μ l w)
    (hzw : Integrable (fun ω => (z ω - w ω) ^ 2) P) :
    Integrable (fun a => Real.exp (‖k a‖ ^ 2) + Real.exp (‖l a‖ ^ 2) -
      2 * Real.exp (inner ℝ (k a) (l a))) μ ∧
    (∫ ω, (z ω - w ω) ^ 2 ∂P) ≤
      ∫ a, Real.exp (‖k a‖ ^ 2) + Real.exp (‖l a‖ ^ 2) -
        2 * Real.exp (inner ℝ (k a) (l a)) ∂μ := by
  let d := fun a ω => GaussianAnalysis.wickExp W (k a) ω -
    GaussianAnalysis.wickExp W (l a) ω
  let q := fun a ω => (d a ω) ^ 2
  have hm (f : A → H) (hf : Measurable f) :
      Measurable (fun a : A × Ω => GaussianAnalysis.wickExp W (f a.1) a.2) :=
    ((hjoint.comp ((hf.comp measurable_fst).prodMk measurable_snd)).sub
      (((hf.comp measurable_fst).norm.pow_const 2).div_const 2)).exp
  have hqm : Measurable (fun a : A × Ω => q a.1 a.2) :=
    ((hm k hk).sub (hm l hl)).pow_const 2
  have hqi (a : A) : Integrable (q a) P :=
    (GaussianAnalysis.integral_sq_sub_wickExp_provider P W hW (k a) (l a)).1
  have hqe (a : A) : (∫ ω, q a ω ∂P) =
      Real.exp (‖k a‖ ^ 2) + Real.exp (‖l a‖ ^ 2) -
        2 * Real.exp (inner ℝ (k a) (l a)) :=
    (GaussianAnalysis.integral_sq_sub_wickExp_provider P W hW (k a) (l a)).2
  have hbound (a : A) : ‖∫ ω, ‖q a ω‖ ∂P‖ ≤ 2 * Real.exp (R ^ 2) := by
    have he : (∫ ω, ‖q a ω‖ ∂P) = ∫ ω, q a ω ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => Real.norm_of_nonneg (sq_nonneg _)
    rw [he, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _), hqe]
    have hk' := Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) (hkb a) 2)
    have hl' := Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) (hlb a) 2)
    linarith only [hk', hl', Real.exp_pos (inner ℝ (k a) (l a))]
  have hq : Integrable (fun a : A × Ω => q a.1 a.2) (μ.prod P) :=
    (integrable_prod_iff hqm.aestronglyMeasurable).2
      ⟨ae_of_all _ hqi, ⟨hqm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (ae_of_all _ hbound)⟩⟩
  -- Jensen is applied on each integrable path section before noise Fubini.
  have hj : ∀ᵐ ω ∂P, (z ω - w ω) ^ 2 ≤ ∫ a, q a ω ∂μ := by
    filter_upwards [hz, hw, hq.prod_left_ae] with ω hzω hwω hqω
    have hi : Integrable (fun a => d a ω) μ := hzω.1.sub hwω.1
    have he : z ω - w ω = ∫ a, d a ω ∂μ := by
      rw [hzω.2, hwω.2, integral_sub hzω.1 hwω.1]
    rw [he]
    exact (Even.convexOn_pow (by decide : Even (2 : ℕ))).map_integral_le
      (by fun_prop) isClosed_univ (ae_of_all _ fun _ => mem_univ _) hi hqω
  refine ⟨hq.integral_prod_left.congr (ae_of_all _ hqe), ?_⟩
  calc
    _ ≤ ∫ ω, ∫ a, q a ω ∂μ ∂P := integral_mono_ae hzw hq.integral_prod_right hj
    _ = ∫ a, ∫ ω, q a ω ∂P ∂μ := (integral_integral_swap hq).symm
    _ = _ := integral_congr_ae (ae_of_all _ hqe)

/-- Strongly convergent orthogonal projections give mixture convergence and
an almost-sure subsequence. The dominating Wick distance is the difference
of exponentials in [BI-4.3]. -/
theorem wickMixture_starProjection_tendsto_L2
    {H Ω A : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : H → Ω → ℝ) (hW : GaussianAnalysis.IsIsonormalProcess P W)
    (hjoint : Measurable (fun a : H × Ω => W a.1 a.2))
    (μ : Measure A) [IsProbabilityMeasure μ]
    (k : A → H) (hk : Measurable k)
    (K : ℕ → Submodule ℝ H) [∀ m, (K m).HasOrthogonalProjection]
    (R : ℝ) (hkb : ∀ a, ‖k a‖ ≤ R)
    (hlim : ∀ a, Tendsto (fun m => (K m).starProjection (k a)) atTop (𝓝 (k a)))
    (z : Ω → ℝ) (zm : ℕ → Ω → ℝ)
    (hz : GaussianAnalysis.IsWickMixture P W μ k z)
    (hzm : ∀ m, GaussianAnalysis.IsWickMixture P W μ
      (fun a => (K m).starProjection (k a)) (zm m))
    (hzL : MemLp z 2 P) (hzmL : ∀ m, MemLp (zm m) 2 P) :
    (∀ m, Integrable (fun ω => (zm m ω - z ω) ^ 2) P) ∧
    Tendsto (fun m => ∫ ω, (zm m ω - z ω) ^ 2 ∂P) atTop (𝓝 0) ∧
    ∃ q : ℕ → ℕ, StrictMono q ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => zm (q n) ω) atTop (𝓝 (z ω)) := by
  let km := fun m a => (K m).starProjection (k a)
  have hkm (m) : Measurable (km m) := (K m).starProjection.continuous.measurable.comp hk
  have hkmb (m a) : ‖km m a‖ ≤ R :=
    ((K m).norm_starProjection_apply_le _).trans (hkb a)
  -- Orthogonality makes the cross term the squared projected norm.
  have hcross (m a) : inner ℝ (km m a) (k a) = ‖km m a‖ ^ 2 := by
    simpa only [RCLike.re_to_real, km, Submodule.starProjection_apply, Submodule.norm_coe] using
      (K m).re_inner_starProjection_eq_normSq (k a)
  let F := fun m a => Real.exp (‖k a‖ ^ 2) - Real.exp (‖km m a‖ ^ 2)
  have hdistance (m a) : Real.exp (‖km m a‖ ^ 2) + Real.exp (‖k a‖ ^ 2) -
      2 * Real.exp (inner ℝ (km m a) (k a)) = F m a := by
    rw [hcross]
    dsimp only [F]
    ring
  have hnonneg (m a) : 0 ≤ F m a := sub_nonneg.mpr (Real.exp_le_exp.mpr
    (pow_le_pow_left₀ (norm_nonneg _) ((K m).norm_starProjection_apply_le _) 2))
  -- The source's distance is bounded by exp ‖k‖², uniformly in the projection.
  have hbound (m) : ∀ᵐ a ∂μ, ‖F m a‖ ≤ Real.exp (R ^ 2) := by
    apply ae_of_all
    intro a
    rw [Real.norm_of_nonneg (hnonneg m a)]
    exact (sub_le_self _ (Real.exp_pos _).le).trans
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) (hkb a) 2))
  have hmeas (m) : AEStronglyMeasurable (F m) μ :=
    ((hk.norm.pow_const 2).exp.sub ((hkm m).norm.pow_const 2).exp).aestronglyMeasurable
  have hpoint : ∀ᵐ a ∂μ, Tendsto (fun m => F m a) atTop (𝓝 0) := by
    apply ae_of_all
    intro a
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.exp (‖k a‖ ^ 2))
      atTop (𝓝 (Real.exp (‖k a‖ ^ 2)))).sub (((hlim a).norm.pow 2).exp)
    simpa only [← Real.exp_eq_exp_ℝ, sub_self, F, km] using ht
  have ht : Tendsto (fun m => ∫ a, F m a ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ => Real.exp (R ^ 2)) hmeas (integrable_const _) hbound hpoint
  -- Jensen transfers the pathwise Wick distance to the mixture distance.
  have hsq (m) := ((hzmL m).sub hzL).integrable_sq
  have hle (m) : (∫ ω, (zm m ω - z ω) ^ 2 ∂P) ≤ ∫ a, F m a ∂μ := by
    have hb := (wickMixture_sq_sub_le P W hW hjoint μ (km m) k
      (hkm m) hk R (hkmb m) hkb (zm m) z (hzm m) hz (hsq m)).2
    exact hb.trans_eq (integral_congr_ae (ae_of_all _ fun a => hdistance m a))
  have hconv : Tendsto (fun m => ∫ ω, (zm m ω - z ω) ^ 2 ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => integral_nonneg fun _ => sq_nonneg _) hle
  -- Pass from the squared L² distance to an almost-surely convergent subsequence.
  have heLp : Tendsto (fun m => eLpNorm (fun ω => zm m ω - z ω) 2 P) atTop (𝓝 0) := by
    have ht' := ENNReal.tendsto_ofReal
      (hconv.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    have heq (m : ℕ) : eLpNorm (fun ω => zm m ω - z ω) 2 P =
        ENNReal.ofReal ((∫ ω, (zm m ω - z ω) ^ 2 ∂P) ^ (1 / 2 : ℝ)) := by
      have he := ((hzmL m).sub hzL).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
      calc
        _ = eLpNorm (zm m - z) 2 P := eLpNorm_congr_ae
          (ae_of_all _ fun ω => by simp only [Pi.sub_apply])
        _ = _ := by simpa only [Pi.sub_apply, ENNReal.toReal_ofNat, Real.rpow_two,
          Real.norm_eq_abs, sq_abs, one_div] using he
    simpa only [heq, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), ENNReal.ofReal_zero] using ht'
  obtain ⟨q, hq, hqconv⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) heLp).exists_seq_tendsto_ae
  exact ⟨hsq, hconv, q, hq, hqconv⟩

end KPZInvariance
