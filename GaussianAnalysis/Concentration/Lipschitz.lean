module
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
import GaussianAnalysis.Concentration.SmoothBounded
import GaussianAnalysis.Concentration.Smoothing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Gaussian concentration for Lipschitz functions

A Lipschitz function of a standard Gaussian vector is integrable and its centered value has a
subgaussian moment generating function. This is the general concentration input used in the
proof of `lem:mombd`.
-/

open MeasureTheory ProbabilityTheory Metric Filter Topology
open scoped ENNReal NNReal InnerProductSpace

public section
namespace GaussianAnalysis

/-- The bounded unit-Lipschitz case, by smoothing. -/
private theorem hasSubgaussianMGF_of_lipschitz_one_bounded {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hlip : LipschitzWith 1 f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f (stdGaussian E) ∧
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) 1 (stdGaussian E) := by
  have hfc : Continuous f := hlip.continuous
  have hfi : Integrable f (stdGaussian E) :=
    (integrable_const C).mono' hfc.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  set a := ∫ y, f y ∂stdGaussian E with ha
  have hexpf : ∀ t, Integrable (fun x => Real.exp (t * (f x - a))) (stdGaussian E) := fun t =>
    (integrable_const (Real.exp (|t| * (C + |a|)))).mono'
      (Real.continuous_exp.comp (continuous_const.mul (hfc.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hC x]))
          (abs_nonneg t))
  refine ⟨hfi, hexpf, fun t => ?_⟩
  rw [NNReal.coe_one, one_mul]
  have key : ∀ ε : ℝ, 0 < ε →
      mgf (fun x => f x - a) (stdGaussian E) t ≤ Real.exp (2 * |t| * ε) * Real.exp (t ^ 2 / 2) := by
    intro ε hε
    obtain ⟨g, hg, hglip, ⟨Cg, hCg⟩, happ⟩ :=
      exists_smooth_bounded_lipschitz_approx f hlip ⟨C, hC⟩ ε hε
    obtain ⟨hgi, hsg⟩ :=
      stdGaussian_hasSubgaussianMGF_of_smooth_bounded g (hg.of_le (by simp)) hglip ⟨Cg, hCg⟩
    set b := ∫ y, g y ∂stdGaussian E with hb
    have hab : |a - b| ≤ ε := by
      rw [ha, hb, ← integral_sub hfi hgi, ← Real.norm_eq_abs]
      calc ‖∫ x, (f x - g x) ∂stdGaussian E‖ ≤ ∫ _x, ε ∂stdGaussian E :=
            norm_integral_le_of_norm_le (integrable_const ε) (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs, abs_sub_comm]; exact happ x)
        _ = ε := by simp
    have hpt : ∀ x, Real.exp (t * (f x - a)) ≤
        Real.exp (2 * |t| * ε) * Real.exp (t * (g x - b)) := by
      intro x
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : t * (f x - a) - t * (g x - b) ≤ |t| * (|f x - g x| + |a - b|) := by
        calc t * (f x - a) - t * (g x - b) = t * ((f x - g x) - (a - b)) := by ring
          _ ≤ |t * ((f x - g x) - (a - b))| := le_abs_self _
          _ = |t| * |(f x - g x) - (a - b)| := abs_mul _ _
          _ ≤ |t| * (|f x - g x| + |a - b|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg t)
      have h2 : |t| * (|f x - g x| + |a - b|) ≤ |t| * (ε + ε) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hab) (abs_nonneg t)
        rw [abs_sub_comm]; exact happ x
      linarith
    calc mgf (fun x => f x - a) (stdGaussian E) t
        = ∫ x, Real.exp (t * (f x - a)) ∂stdGaussian E := rfl
      _ ≤ ∫ x, Real.exp (2 * |t| * ε) * Real.exp (t * (g x - b)) ∂stdGaussian E :=
          integral_mono (hexpf t) ((hsg.integrable_exp_mul t).const_mul _) hpt
      _ = Real.exp (2 * |t| * ε) * mgf (fun x => g x - b) (stdGaussian E) t :=
          integral_const_mul _ _
      _ ≤ Real.exp (2 * |t| * ε) * Real.exp (t ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := hsg.mgf_le t
          rwa [NNReal.coe_one, one_mul] at this
  have hlim : Tendsto (fun ε : ℝ => Real.exp (2 * |t| * ε) * Real.exp (t ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (Real.exp (t ^ 2 / 2))) := by
    have hc : Continuous fun ε : ℝ => Real.exp (2 * |t| * ε) * Real.exp (t ^ 2 / 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- Exponential integrability of the norm under the standard Gaussian, from Fernique. -/
private theorem integrable_exp_mul_norm_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) :
    Integrable (fun x : E => Real.exp (c * ‖x‖)) (stdGaussian E) := by
  obtain ⟨C₀, hC₀, hint⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hint.const_mul (Real.exp (c ^ 2 / (4 * C₀)))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * C₀ * ‖x‖ - c)]

/-- The unit-Lipschitz case, by two-sided clamping and dominated convergence. -/
private theorem hasSubgaussianMGF_of_lipschitz_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hlip : LipschitzWith 1 f) :
    Integrable f (stdGaussian E) ∧
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) 1 (stdGaussian E) := by
  have hfc : Continuous f := hlip.continuous
  have hgrow : ∀ x, |f x| ≤ |f 0| + ‖x‖ := fun x => by
    have h := hlip.dist_le_mul x 0
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_zero_right] at h
    calc |f x| = |(f x - f 0) + f 0| := by ring_nf
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ ‖x‖ + |f 0| := by linarith
      _ = |f 0| + ‖x‖ := add_comm _ _
  have hnorm : Integrable (fun x : E => ‖x‖) (stdGaussian E) :=
    (IsGaussian.integrable_id (μ := stdGaussian E)).norm
  have hfi : Integrable f (stdGaussian E) :=
    ((integrable_const |f 0|).add hnorm).mono' hfc.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgrow x)
  refine ⟨hfi, ?_⟩
  set a := ∫ y, f y ∂stdGaussian E with ha
  set A := ∫ y, |f y| ∂stdGaussian E with hA
  have hdom : ∀ t c u : ℝ, ∀ x, |u| ≤ |f x| → |c| ≤ A → |Real.exp (t * (u - c))| ≤
      Real.exp (|t| * (|f 0| + A)) * Real.exp (|t| * ‖x‖) := by
    intro t c u x hu hc
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    have h1 : |u - c| ≤ |f 0| + A + ‖x‖ :=
      (abs_sub _ _).trans (by linarith [hgrow x])
    nlinarith [abs_nonneg t]
  have hbi : ∀ t : ℝ, Integrable
      (fun x : E => Real.exp (|t| * (|f 0| + A)) * Real.exp (|t| * ‖x‖)) (stdGaussian E) :=
    fun t => (integrable_exp_mul_norm_stdGaussian (|t|)).const_mul _
  have haA : |a| ≤ A := by
    rw [ha, hA]
    exact abs_integral_le_integral_abs
  have hexpf : ∀ t, Integrable (fun x => Real.exp (t * (f x - a))) (stdGaussian E) := fun t =>
    (hbi t).mono'
      (Real.continuous_exp.comp (continuous_const.mul (hfc.sub continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hdom t a (f x) x le_rfl haA)
  refine ⟨hexpf, fun t => ?_⟩
  -- clamps
  let F : ℕ → E → ℝ := fun N x => max (min (f x) N) (-(N : ℝ))
  have hFlip : ∀ N, LipschitzWith 1 (F N) := fun N => (hlip.min_const _).max_const _
  have hFb : ∀ N x, |F N x| ≤ N := by
    intro N x
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [abs_le]
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have hFf : ∀ N x, |F N x| ≤ |f x| := by
    intro N x
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [abs_le]
    constructor
    · exact le_max_of_le_left (le_min (neg_abs_le _) (by linarith [abs_nonneg (f x)]))
    · exact max_le ((min_le_left _ _).trans (le_abs_self _)) (by linarith [abs_nonneg (f x)])
  have hFc : ∀ N, Continuous (F N) := fun N => (hFlip N).continuous
  have hFlim : ∀ x, Tendsto (fun N => F N x) atTop (𝓝 (f x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with N hN
    have hN' : |f x| ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h1 : f x ≤ N := (le_abs_self _).trans hN'
    have h2 : -(N : ℝ) ≤ f x := by linarith [neg_abs_le (f x)]
    simp only [F, min_eq_left h1, max_eq_left h2]
  have hFint : ∀ N, Integrable (F N) (stdGaussian E) := fun N =>
    (integrable_const (N : ℝ)).mono' (hFc N).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFb N x)
  have hmean : Tendsto (fun N => ∫ x, F N x ∂stdGaussian E) atTop (𝓝 a) :=
    tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun N => (hFc N).aestronglyMeasurable) hfi.abs
      (fun N => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hFf N x)
      (ae_of_all _ hFlim)
  have hmeanA : ∀ N, |∫ x, F N x ∂stdGaussian E| ≤ A := fun N =>
    abs_integral_le_integral_abs.trans
      (integral_mono (hFint N).abs hfi.abs (fun x => hFf N x))
  have hmgf : Tendsto (fun N => mgf (fun x => F N x - ∫ y, F N y ∂stdGaussian E)
      (stdGaussian E) t) atTop (𝓝 (mgf (fun x => f x - a) (stdGaussian E) t)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => Real.exp (|t| * (|f 0| + A)) * Real.exp (|t| * ‖x‖))
      (fun N => (Real.continuous_exp.comp (continuous_const.mul
        ((hFc N).sub continuous_const))).aestronglyMeasurable) (hbi t)
      (fun N => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact hdom t _ (F N x) x (hFf N x) (hmeanA N))
      (ae_of_all _ fun x => ?_)
    exact (Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul ((hFlim x).sub hmean))
  refine le_of_tendsto' hmgf fun N => ?_
  have h := (hasSubgaussianMGF_of_lipschitz_one_bounded (F N) (hFlip N) N (hFb N)).2.mgf_le t
  exact h

/-- A Lipschitz function of a standard Gaussian vector is integrable and its centered value has
a subgaussian moment generating function. This is the general concentration input used in the
proof of `lem:mombd`. Source: `lem:mombd`. -/
theorem stdGaussian_hasSubgaussianMGF_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    Integrable f (stdGaussian E) ∧
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E) (L ^ 2)
      (stdGaussian E) := by
  rcases eq_or_ne L 0 with hL | hL
  · subst hL
    have hconst : ∀ x, f x = f 0 := fun x => by
      have h := hf.dist_le_mul x 0
      rw [NNReal.coe_zero, zero_mul] at h
      exact dist_le_zero.1 h
    have hfeq : f = fun _ => f 0 := funext hconst
    have h0 : (fun x => f x - ∫ y, f y ∂stdGaussian E) = fun _ => (0 : ℝ) := by
      rw [hfeq]
      funext x
      simp
    rw [h0, hfeq]
    refine ⟨integrable_const _, ?_⟩
    simp
  · have hLpos : (0 : ℝ) < L := by
      rcases L with ⟨L, hL0⟩
      exact lt_of_le_of_ne hL0 (fun h => hL (by ext; exact h.symm))
    let g : E → ℝ := fun x => (L : ℝ)⁻¹ * f x
    have hglip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
      simp only [g]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hLpos), ← Real.dist_eq,
        NNReal.coe_one, one_mul]
      calc (L : ℝ)⁻¹ * dist (f x) (f y) ≤ (L : ℝ)⁻¹ * (L * dist x y) :=
            mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_nonneg.2 hLpos.le)
        _ = dist x y := by field_simp
    obtain ⟨hgi, hsg⟩ := hasSubgaussianMGF_of_lipschitz_one g hglip
    have hfeq : f = fun x => (L : ℝ) * g x := by
      funext x
      simp only [g]
      field_simp
    have hmean : ∫ y, g y ∂stdGaussian E = (L : ℝ)⁻¹ * ∫ y, f y ∂stdGaussian E :=
      integral_const_mul _ _
    refine ⟨by rw [hfeq]; exact hgi.const_mul _, ?_⟩
    have hfun : ∀ x, f x - ∫ y, f y ∂stdGaussian E =
        (L : ℝ) * (g x - ∫ y, g y ∂stdGaussian E) := by
      intro x
      rw [hmean]
      simp only [g]
      field_simp
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine (hsg.integrable_exp_mul (t * L)).congr (ae_of_all _ fun x => ?_)
      simp only [hfun x]
      ring_nf
    · have heq : mgf (fun x => f x - ∫ y, f y ∂stdGaussian E) (stdGaussian E) t =
          mgf (fun x => g x - ∫ y, g y ∂stdGaussian E) (stdGaussian E) (t * L) := by
        simp only [mgf, hfun]
        congr 1
        funext x
        ring_nf
      rw [heq]
      refine (hsg.mgf_le (t * L)).trans_eq ?_
      rw [NNReal.coe_one, NNReal.coe_pow]
      ring_nf

end GaussianAnalysis
end
