module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Tensor products of Schwartz functions

Products of one-dimensional Schwartz functions in separate coordinates are Schwartz
on the product plane. The Leibniz estimate controls mixed derivatives, and the
binomial expansion of the sum of coordinate norms controls polynomial decay.
This supplies the tensor representatives used in `sec:WNsetting`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

/-- Differentiate a tensor representative in any direction by differentiating its
two factors (`sec:WNsetting`, `eq:HermiteEV`). -/
theorem fderiv_tensor (e : SchwartzMap (ℝ × ℝ) ℝ) (a c : ℝ → ℝ)
    (he : ∀ z, e z = a z.1 * c z.2) (ha : Differentiable ℝ a)
    (hc : Differentiable ℝ c) (v z : ℝ × ℝ) :
    fderiv ℝ e z v =
      v.1 * deriv a z.1 * c z.2 + v.2 * a z.1 * deriv c z.2 := by
  -- Identify the tensor and apply the product rule.
  rw [show (e : (ℝ × ℝ) → ℝ) = (fun z => a z.1 * c z.2) from funext he,
    fderiv_fun_mul (c := fun z : ℝ × ℝ => a z.1) (d := fun z : ℝ × ℝ => c z.2)
      (ha.comp differentiable_fst).differentiableAt
      (hc.comp differentiable_snd).differentiableAt]
  -- The chain rule along each projection selects the corresponding direction.
  have hfa := fderiv_comp z (f := Prod.fst) ha.differentiableAt differentiableAt_fst
  have hfc := fderiv_comp z (f := Prod.snd) hc.differentiableAt differentiableAt_snd
  simp only [Function.comp_def] at hfa hfc
  rw [hfa, hfc]
  simp [fderiv_fst, fderiv_snd, mul_comm, mul_left_comm, add_comm]

private theorem norm_iteratedFDeriv_comp_projection_le (u : SchwartzMap ℝ ℝ)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (n : ℕ) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (u ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ n u (L z)‖ := by
  rw [L.iteratedFDeriv_comp_right (u.smooth n) z le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n u (L z)‖ * ∏ _ : Fin n, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ n u (L z)‖ * 1 := by
      gcongr
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hL)
    _ = _ := mul_one _

private theorem tensor_decay (u v : SchwartzMap ℝ ℝ) (k n : ℕ) :
    ∃ C : ℝ, ∀ z : ℝ × ℝ,
      ‖z‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => u z.1 * v z.2) z‖ ≤ C := by
  let A := fun j i => SchwartzMap.seminorm ℝ j i u
  let B := fun j i => SchwartzMap.seminorm ℝ j i v
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
    (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * A j i * B (k - j) (n - i)),
    fun z => ?_⟩
  -- Pulling derivatives back along either projection does not increase their norms.
  have hu (i : ℕ) :
      ‖iteratedFDeriv ℝ i (fun z : ℝ × ℝ => u z.1) z‖ ≤
        ‖iteratedFDeriv ℝ i u z.1‖ :=
    norm_iteratedFDeriv_comp_projection_le u (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_fst_le ..) i z
  have hv (i : ℕ) :
      ‖iteratedFDeriv ℝ i (fun z : ℝ × ℝ => v z.2) z‖ ≤
        ‖iteratedFDeriv ℝ i v z.2‖ :=
    norm_iteratedFDeriv_comp_projection_le v (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_snd_le ..) i z
  -- Expand the decay weight and apply the one-dimensional seminorms term by term.
  have hweight (i : ℕ) :
      ‖z‖ ^ k * (‖iteratedFDeriv ℝ i u z.1‖ *
        ‖iteratedFDeriv ℝ (n - i) v z.2‖) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * A j i * B (k - j) (n - i) := by
    calc
      _ ≤ (‖z.1‖ + ‖z.2‖) ^ k * (‖iteratedFDeriv ℝ i u z.1‖ *
          ‖iteratedFDeriv ℝ (n - i) v z.2‖) := by
        gcongr
        exact (max_le_iff.mpr ⟨le_add_of_nonneg_right (norm_nonneg _),
          le_add_of_nonneg_left (norm_nonneg _)⟩ :
          max ‖z.1‖ ‖z.2‖ ≤ ‖z.1‖ + ‖z.2‖)
      _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          (‖z.1‖ ^ j * ‖iteratedFDeriv ℝ i u z.1‖) *
          (‖z.2‖ ^ (k - j) * ‖iteratedFDeriv ℝ (n - i) v z.2‖) := by
        rw [add_pow, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        gcongr
        · exact SchwartzMap.le_seminorm ℝ j i u z.1
        · exact SchwartzMap.le_seminorm ℝ (k - j) (n - i) v z.2
  -- The Leibniz bound assembles the mixed derivatives into a finite sum.
  calc
    _ ≤ ‖z‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun z : ℝ × ℝ => u z.1) z‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun z : ℝ × ℝ => v z.2) z‖ := by
      gcongr
      exact norm_iteratedFDeriv_mul_le
        ((u.smooth n).comp contDiff_fst) ((v.smooth n).comp contDiff_snd) z le_rfl
    _ ≤ ‖z‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i u z.1‖ * ‖iteratedFDeriv ℝ (n - i) v z.2‖ := by
      gcongr with i
      · exact hu i
      · exact hv (n - i)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (‖z‖ ^ k * (‖iteratedFDeriv ℝ i u z.1‖ *
          ‖iteratedFDeriv ℝ (n - i) v z.2‖)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hweight i) (Nat.cast_nonneg _)

/-- Separate-coordinate products have a unique Schwartz representative (`sec:WNsetting`). -/
theorem exists_unique_tensor_schwartz (u v : SchwartzMap ℝ ℝ) :
    ∃! w : SchwartzMap (ℝ × ℝ) ℝ, ∀ z : ℝ × ℝ, w z = u z.1 * v z.2 := by
  -- Smoothness and the decay estimates construct the tensor representative.
  let w : SchwartzMap (ℝ × ℝ) ℝ :=
    { toFun := fun z => u z.1 * v z.2
      smooth' := ((u.smooth ⊤).comp contDiff_fst).mul ((v.smooth ⊤).comp contDiff_snd)
      decay' := tensor_decay u v }
  -- Pointwise characterization determines the Schwartz map uniquely.
  exact ⟨w, fun _ => rfl, fun w' hw' => SchwartzMap.ext hw'⟩

end HermiteSobolev
