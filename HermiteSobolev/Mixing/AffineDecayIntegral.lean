module

public import HermiteSobolev.Measure.AffineTransport
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Decay of affine correlations

The iterated shift and shear maps preserve planar volume. Consequently the
correlation of their pullbacks with any square-integrable test is integrable.
Compact support gives eventual vanishing pointwise, off the null fixed line
for shear. Dominated convergence and smooth compact-support L² approximation,
with a uniform Cauchy–Schwarz error bound, prove decay. This serves the closing
argument of `sec:WNsetting` preceding the application of `prop:mixing`.
-/

@[expose] public section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped Topology

/-- Each iterated shift correlation is integrable (`sec:WNsetting`). -/
theorem integrable_shift_correlation
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (s y : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => f (z.1 + n * s, z.2 + n * y) * g z) volume := by
  -- Volume preservation keeps the pulled-back test in L²; apply Hölder.
  exact (hf.comp_measurePreserving
    (measurePreserving_plane_shift (n * s) (n * y))).integrable_mul hg

/-- Each iterated shear correlation is integrable (`sec:WNsetting`). -/
theorem integrable_shear_correlation
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (s a : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => f (z.1, z.2 + n * a * (z.1 - s)) * g z)
      volume := by
  -- Each vertical fiber is translated, so the same Hölder argument applies.
  exact (hf.comp_measurePreserving
    (measurePreserving_plane_shear s (n * a))).integrable_mul hg

private theorem compact_correlation_zero
    (T : ℕ → (ℝ × ℝ) → ℝ × ℝ) (hT : ∀ n, Continuous (T n))
    (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hescape : ∀ᵐ z ∂volume, ∀ᶠ n in atTop, T n z ∉ tsupport f) :
    (∀ n, Integrable (fun z => f (T n z) * g z) volume) ∧
    Tendsto (fun n => ∫ z, f (T n z) * g z) atTop (𝓝 0) := by
  -- Use dominated convergence for compact tests, away from any null fixed set.
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  have hi (n : ℕ) : Integrable (fun z => f (T n z) * g z) volume :=
    ((hf.comp (hT n)).mul hg).integrable_of_hasCompactSupport hgc.mul_left
  refine ⟨hi, ?_⟩
  have hb : Integrable (fun z => C * ‖g z‖) volume :=
    (hg.integrable_of_hasCompactSupport hgc).norm.const_mul C
  have hl : ∀ᵐ z ∂volume,
      Tendsto (fun n => f (T n z) * g z) atTop (𝓝 0) := by
    filter_upwards [hescape] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with n hn
    simp only [image_eq_zero_of_notMem_tsupport hn, zero_mul]
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (fun z => C * ‖g z‖)
      (fun n => (hi n).aestronglyMeasurable) hb
      (fun n => ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)) hl)

private theorem integral_eq_inner_pullback
    (T : (ℝ × ℝ) → ℝ × ℝ) (hT : MeasurePreserving T volume volume)
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun z => f (T z) * g z) volume ∧
    (∫ z, f (T z) * g z) =
      inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ T hT (hf.toLp f)) (hg.toLp g) := by
  -- Hölder gives integrability before identifying the L² pairing.
  refine ⟨(hf.comp_measurePreserving hT).integrable_mul hg, ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) hT,
    hT.quasiMeasurePreserving.ae (hf.coeFn_toLp), hg.coeFn_toLp] with z hz hfz hgz
  change f (T z) * g z = (hg.toLp g z) * (Lp.compMeasurePreserving T hT (hf.toLp f) z)
  simp only [hz, Function.comp_apply, hfz, hgz, mul_comm]

private theorem extend_correlation_zero
    (T : ℕ → (ℝ × ℝ) → ℝ × ℝ)
    (hT : ∀ n, MeasurePreserving (T n) volume volume)
    (hc : ∀ f g : ℝ × ℝ → ℝ, Continuous f → HasCompactSupport f →
      Continuous g → HasCompactSupport g →
      (∀ n, Integrable (fun z => f (T n z) * g z) volume) ∧
      Tendsto (fun n => ∫ z, f (T n z) * g z) atTop (𝓝 0))
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∀ n, Integrable (fun z => f (T n z) * g z) volume) ∧
    Tendsto (fun n => ∫ z, f (T n z) * g z) atTop (𝓝 0) := by
  -- Volume preservation and Hölder control every correlation in the limit.
  refine ⟨fun n => (hf.comp_measurePreserving (hT n)).integrable_mul hg, ?_⟩
  let F := hf.toLp f
  let G := hg.toLp g
  let U (n : ℕ) : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ] Lp ℝ 2 volume :=
    Lp.compMeasurePreservingₗᵢ ℝ (T n) (hT n)
  have hd := Lp.dense_hasCompactSupport_contDiff
    (E := ℝ × ℝ) (F := ℝ) (μ := (volume : Measure (ℝ × ℝ))) (p := 2) (by norm_num)
  have hlim : Tendsto (fun n => inner ℝ (U n F) G) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    -- Approximate both tests in L², choosing errors for the two Cauchy–Schwarz terms.
    obtain ⟨F₀, hF₀, hdistF⟩ := hd.exists_dist_lt F (show 0 < ε / (4 * (‖G‖ + 1)) by positivity)
    obtain ⟨G₀, hG₀, hdistG⟩ := hd.exists_dist_lt G (show 0 < ε / (4 * (‖F₀‖ + 1)) by positivity)
    obtain ⟨f₀, hfeq, hfcomp, hfsmooth⟩ := hF₀
    obtain ⟨g₀, hgeq, hgcomp, hgsmooth⟩ := hG₀
    have hsmall : Tendsto (fun n => inner ℝ (U n F₀) G₀) atTop (𝓝 0) := by
      have heq (n : ℕ) : inner ℝ (U n F₀) G₀ = ∫ z, f₀ (T n z) * g₀ z := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_compMeasurePreserving F₀ (hT n),
          (hT n).quasiMeasurePreserving.ae hfeq, hgeq] with z hz hfz hgz
        change (G₀ z) * (Lp.compMeasurePreserving (T n) (hT n) F₀ z) = f₀ (T n z) * g₀ z
        simp only [hz, Function.comp_apply, hfz, hgz, mul_comm]
      simp_rw [heq]
      exact (hc f₀ g₀ hfsmooth.continuous hfcomp hgsmooth.continuous hgcomp).2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsmall (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have herror : ‖inner ℝ (U n F) G - inner ℝ (U n F₀) G₀‖ ≤
        ‖F - F₀‖ * ‖G‖ + ‖F₀‖ * ‖G - G₀‖ := by
      have heq : inner ℝ (U n F) G - inner ℝ (U n F₀) G₀ =
          inner ℝ (U n (F - F₀)) G + inner ℝ (U n F₀) (G - G₀) := by
        rw [map_sub, inner_sub_left, inner_sub_right]
        ring
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_inner_le_norm _ _).trans_eq (by rw [(U n).norm_map]))
        ((norm_inner_le_norm _ _).trans_eq (by rw [(U n).norm_map])))
    rw [dist_eq_norm] at hdistF hdistG
    have hfirst : ‖F - F₀‖ * ‖G‖ < ε / 4 := by
      have hh := (lt_div_iff₀ (show 0 < 4 * (‖G‖ + 1) by positivity)).1 hdistF
      nlinarith [norm_nonneg (F - F₀)]
    have hsecond : ‖F₀‖ * ‖G - G₀‖ < ε / 4 := by
      have hh := (lt_div_iff₀ (show 0 < 4 * (‖F₀‖ + 1) by positivity)).1 hdistG
      nlinarith [norm_nonneg (G - G₀)]
    have hlast := hN n hn
    simp only [dist_zero_right] at hlast ⊢
    have ht := norm_add_le
      (inner ℝ (U n F) G - inner ℝ (U n F₀) G₀) (inner ℝ (U n F₀) G₀)
    rw [sub_add_cancel] at ht
    linarith
  have heq (n : ℕ) := (integral_eq_inner_pullback _ (hT n) f g hf hg).2
  simpa only [heq] using hlim

/-- Nontrivial shift correlations of square-integrable tests vanish
(`sec:WNsetting`, closing proposition and `prop:mixing`). -/
theorem tendsto_shift_correlation_zero
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (s y : ℝ) (hsy : (s, y) ≠ (0, 0)) :
    (∀ n : ℕ, Integrable (fun z : ℝ × ℝ => f (z.1 + n * s, z.2 + n * y) * g z) volume) ∧
    Tendsto (fun n : ℕ => ∫ z : ℝ × ℝ, f (z.1 + n * s, z.2 + n * y) * g z) atTop (𝓝 0) := by
  apply extend_correlation_zero
    (fun n z => (z.1 + n * s, z.2 + n * y))
    (fun n => measurePreserving_plane_shift (n * s) (n * y))
    (f := f) (g := g) (hf := hf) (hg := hg)
  intro f₀ g₀ hf₀ hfc hg₀ hgc
  apply compact_correlation_zero _ (fun n => by fun_prop) f₀ g₀ hf₀ hfc hg₀ hgc
  -- Translation eventually leaves the compact support of the first test.
  obtain ⟨R, hR⟩ := hfc.exists_bound_of_continuousOn continuous_id.continuousOn
  apply ae_of_all
  intro z
  have hp : 0 < ‖(s, y)‖ := norm_pos_iff.mpr hsy
  have hd : Tendsto (fun n : ℕ => ‖(n : ℝ) • (s, y)‖) atTop atTop := by
    simpa only [norm_smul, Real.norm_natCast] using
      (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  filter_upwards [hd.eventually (eventually_gt_atTop (R + ‖z‖))] with n hn
  intro hm
  have hm' : z + (n : ℝ) • (s, y) ∈ tsupport f₀ := hm
  have ht : ‖(n : ℝ) • (s, y)‖ ≤ ‖z + (n : ℝ) • (s, y)‖ + ‖z‖ := by
    simpa only [add_sub_cancel_left] using (norm_sub_le (z + (n : ℝ) • (s, y)) z)
  have hb : ‖z + (n : ℝ) • (s, y)‖ ≤ R := hR _ hm'
  linarith

/-- Shear correlations of square-integrable tests vanish for nonzero shear
(`sec:WNsetting`, closing proposition and `prop:mixing`). -/
theorem tendsto_shear_correlation_zero
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (s a : ℝ) (ha : a ≠ 0) :
    (∀ n : ℕ, Integrable (fun z : ℝ × ℝ => f (z.1, z.2 + n * a * (z.1 - s)) * g z) volume) ∧
    Tendsto (fun n : ℕ => ∫ z : ℝ × ℝ, f (z.1, z.2 + n * a * (z.1 - s)) * g z) atTop (𝓝 0) := by
  apply extend_correlation_zero
    (fun n z => (z.1, z.2 + n * a * (z.1 - s)))
    (fun n => measurePreserving_plane_shear s (n * a))
    (f := f) (g := g) (hf := hf) (hg := hg)
  intro f₀ g₀ hf₀ hfc hg₀ hgc
  apply compact_correlation_zero _ (fun n => by fun_prop) f₀ g₀ hf₀ hfc hg₀ hgc
  -- Use dominated convergence away from the null fixed line {z.1 = s}.
  have hline : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ s := by
    have hs : ∀ᵐ t : ℝ ∂volume, t ≠ s := by simp [ae_iff]
    exact (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hs
  obtain ⟨R, hR⟩ := hfc.exists_bound_of_continuousOn continuous_snd.continuousOn
  filter_upwards [hline] with z hz
  have hp : 0 < ‖a * (z.1 - s)‖ :=
    norm_pos_iff.mpr (mul_ne_zero ha (sub_ne_zero.mpr hz))
  have hd : Tendsto (fun n : ℕ => ‖(n : ℝ) * a * (z.1 - s)‖) atTop atTop := by
    simpa only [mul_assoc, norm_mul, Real.norm_natCast] using
      (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  filter_upwards [hd.eventually (eventually_gt_atTop (R + ‖z.2‖))] with n hn
  intro hm
  have ht : ‖(n : ℝ) * a * (z.1 - s)‖ ≤
      ‖z.2 + (n : ℝ) * a * (z.1 - s)‖ + ‖z.2‖ := by
    simpa only [add_sub_cancel_left] using
      (norm_sub_le (z.2 + (n : ℝ) * a * (z.1 - s)) z.2)
  have hb : ‖z.2 + (n : ℝ) * a * (z.1 - s)‖ ≤ R := hR _ hm
  linarith

end HermiteSobolev
