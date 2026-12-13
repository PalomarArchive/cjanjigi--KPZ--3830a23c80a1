module

public import GreensCDRP.Chaos.Positivity.PolymerKernelAccounting
public import GreensCDRP.Chaos.Positivity.PolymerKernelPointwise
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.WalshChaos.RhoKNorm
import RandomWalk.GaussianBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

/-! # L² convergence of the finite-polymer kernels

Discrete approximation used for the moment input in `lem:mombd`; the limiting kernel is
the kernel of `eq:SHEchaos`.

Split the discrete kernel into cells with and without a unit time gap. Gaussian bounds
dominate the latter by a dilation of the continuum kernel; deleting a point controls
the former by the preceding order. The local limit gives pointwise convergence,
and dominated convergence completes the L² limit.
-/

@[expose] public section

open MeasureTheory Filter Topology RandomWalk Classical
open scoped BigOperators ENNReal

namespace GreensCDRP.PolymerKernelLimit

/-- For each order the kernels are bounded in `L²` uniformly in `n`. Auxiliary to `lem:mombd`. -/
private theorem bounded {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hbound : ∀ (m : ℕ) (z : ℤ), 1 ≤ m →
      walkProbability m z ≤ C * (m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-c * (z : ℝ) ^ 2 / (m : ℝ)))
    (hlow : ∀ m : ℕ, 2 ≤ m → Even m → c * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ walkProbability m 0)
    {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n, eLpNorm (polymerKernel n K τ) 2 volume ≤ M := by
  -- Induct on the order: dominate the good part and delete a point from the bad part.
  induction K with
  | zero =>
    refine ⟨1, ENNReal.one_ne_top, fun n => ?_⟩
    have h := norm_formula (n := n) hτ 0
    rw [pow_zero, one_mul, kernelPart_zero, ENNReal.ofReal_one] at h
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, h, one_pow]
  | succ k' ih =>
    obtain ⟨M, hM, hbd⟩ := ih
    refine ⟨eLpNorm (dominatingKernel c C τ (k' + 1)) 2 volume +
      ENNReal.ofReal (Real.sqrt (((k' : ℝ) + 2) * Real.sqrt τ / 2)) * M,
      ENNReal.add_ne_top.2 ⟨(dominatingKernel_memLp' (C := C) hc hτ (k' + 1)).eLpNorm_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM⟩, fun n => ?_⟩
    have hdec : polymerKernel n (k' + 1) τ =
        kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) +
          kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a) := by
      rw [kernel_eq_kernelPart n (k' + 1) τ (Nat.succ_ne_zero k')]
      funext q
      exact kernelPart_split n (k' + 1) τ q
    rw [hdec]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_mono (kernelPart_measurable _ _ _ _).aestronglyMeasurable (fun q => ?_)
      obtain ⟨h0, h1⟩ := HasNoUnitGap_dominatingKernel hc hC hbound hlow (n := n) hτ q
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (dominatingKernel_nonneg hc hC _ q)]
      exact h1
    · refine (bad_le hτ k').trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (hbd n))
      apply Real.sqrt_le_sqrt
      have h1 : Real.sqrt (polymerMesh n τ) ≤ Real.sqrt τ := by
        apply Real.sqrt_le_sqrt
        unfold polymerMesh
        apply div_le_self hτ.le
        unfold polymerLength
        have : (1 : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * (n + 1))
        exact this
      have h2 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by positivity
      nlinarith

/-- Convergence of squared ENNReal values to zero implies convergence to zero; auxiliary to `lem:mombd`. -/
private theorem tendsto_of_sq {x : ℕ → ℝ≥0∞} (h : Tendsto (fun n => x n ^ 2) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have h2 := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ) : ℝ)⁻¹)).tendsto 0).comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  refine h2.congr (fun n => ?_)
  exact ENNReal.pow_rpow_inv_natCast two_ne_zero (x n)

end GreensCDRP.PolymerKernelLimit

namespace GreensCDRP

open PolymerKernelLimit

/-- The discrete polymer kernels converge in L² to the normalized kernel of
`eq:SHEchaos`, as needed for the moment input in `lem:mombd`. -/
theorem tendsto_polymerKernel_L2 :
    ∀ (τ : ℝ) (k : ℕ), 0 < τ →
      Tendsto (fun n : ℕ => eLpNorm
        (fun q => polymerKernel n k τ q - rhoK k 0 0 τ 0 q / heat τ 0) 2 volume)
        atTop (𝓝 0) := by
  intro τ k hτ
  obtain ⟨c, C, hc, hC, hbound, hlow⟩ := RandomWalk.walkProbability_gaussian_bounds
  have hh := HeatKernel.heat_pos hτ 0
  rcases k with _ | k'
  · -- Order zero: both kernels are the constant `1`.
    have h0 : ∀ n : ℕ, (fun q : Fin 0 → ℝ × ℝ =>
        polymerKernel n 0 τ q - rhoK 0 0 0 τ 0 q / heat τ 0) = 0 := by
      intro n
      funext q
      have hK0 : polymerKernel n 0 τ q = 1 := by
        unfold polymerKernel
        simp
      have hr : rhoK 0 0 0 τ 0 q = heat τ 0 := by
        rw [rhoK_eq, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
        have h1 : paddedCoordinates 0 τ q (Fin.succ 0) = (τ, 0) := paddedCoordinates_last' 0 τ q
        rw [h1, Fin.castSucc_zero, paddedCoordinates_zero]
        simp
      rw [hK0, hr, div_self hh.ne', sub_self, Pi.zero_apply]
    simp_rw [h0, eLpNorm_zero]
    exact tendsto_const_nhds
  · -- Positive order: split into the good and the bad parts.
    set f : (Fin (k' + 1) → ℝ × ℝ) → ℝ := fun q => rhoK (k' + 1) 0 0 τ 0 q / heat τ 0
    have hfL2 : MemLp f 2 volume := by
      have := (memLp_and_lintegral_normalized_rhoK_sq (k' + 1) 0 0 τ 0 hτ).1
      simpa only [sub_zero] using this
    obtain ⟨M, hM, hbd⟩ := bounded hc hC hbound hlow hτ k'
    have hdec : ∀ n, (fun q => polymerKernel n (k' + 1) τ q - f q) =
        (fun q => kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q -
          f q) +
          kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a) := by
      intro n
      funext q
      rw [kernel_eq_kernelPart n (k' + 1) τ (Nat.succ_ne_zero k'), kernelPart_split, Pi.add_apply]
      ring
    -- The good part converges by dominated convergence.
    have hG := dominatingKernel_memLp' (C := C) hc hτ (k' + 1)
    set H : (Fin (k' + 1) → ℝ × ℝ) → ℝ := fun q => dominatingKernel c C τ (k' + 1) q + ‖f q‖ with hHdef
    have hH : MemLp H 2 volume := hG.add hfL2.norm
    have hmeas : ∀ n, AEStronglyMeasurable (fun q =>
        kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q - f q)
        volume := fun n =>
      (kernelPart_measurable _ _ _ _).aestronglyMeasurable.sub hfL2.aestronglyMeasurable
    have hdom : ∀ n q, ‖kernelPart n (k' + 1) τ
        (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q - f q‖ ≤ ‖H q‖ := by
      intro n q
      obtain ⟨h0, h1⟩ := HasNoUnitGap_dominatingKernel hc hC hbound hlow (n := n) hτ q
      have hd := dominatingKernel_nonneg (τ := τ) hc hC (k' + 1) q
      have hHq : 0 ≤ H q := by
        simp only [hHdef]
        positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hHq]
      calc |kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q - f q|
          ≤ |kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q| +
            |f q| := abs_sub _ _
        _ ≤ H q := by
          rw [abs_of_nonneg h0, ← Real.norm_eq_abs]
          simp only [hHdef]
          linarith
    have hlim : ∀ q, Tendsto (fun n => kernelPart n (k' + 1) τ
        (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q - f q) atTop (𝓝 0) := by
      intro q
      have := (tendsto_HasNoUnitGap hτ (k' + 1) q).sub_const (f q)
      rwa [sub_self] at this
    have hDCT : Tendsto (fun n => eLpNorm (fun q => kernelPart n (k' + 1) τ
        (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q - f q) 2 volume)
        atTop (𝓝 0) := by
      apply tendsto_of_sq
      have hfin : ∫⁻ q, ‖H q‖ₑ ^ 2 ≠ ⊤ := by
        rw [← eLpNorm_sq hH.aestronglyMeasurable]
        exact ENNReal.pow_ne_top hH.eLpNorm_ne_top
      have hconv := tendsto_lintegral_of_dominated_convergence' (fun q => ‖H q‖ₑ ^ 2)
        (fun n => ((hmeas n).enorm).pow_const 2)
        (fun n => Eventually.of_forall (fun q => by
          have h1 := hdom n q
          show ‖_‖ₑ ^ 2 ≤ ‖H q‖ₑ ^ 2
          rw [← ofReal_norm, ← ofReal_norm]
          exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal h1) 2))
        hfin
        (Eventually.of_forall (fun q => by
          have h1 : Tendsto (fun n => ‖kernelPart n (k' + 1) τ
              (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q - f q‖ₑ ^ 2) atTop
              (𝓝 (‖(0 : ℝ)‖ₑ ^ 2)) :=
            ((ENNReal.continuous_pow 2).tendsto _).comp
              ((continuous_enorm.tendsto 0).comp (hlim q))
          rwa [enorm_zero, zero_pow two_ne_zero] at h1))
      rw [lintegral_zero] at hconv
      refine hconv.congr (fun n => ?_)
      exact (eLpNorm_sq (hmeas n)).symm
    -- The bad part tends to `0`.
    have hbad : ∀ n, eLpNorm
        (kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a)) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (((k' : ℝ) + 2) * Real.sqrt (polymerMesh n τ) / 2)) * M :=
      fun n => (bad_le hτ k').trans (mul_le_mul_of_nonneg_left (hbd n) zero_le)
    have hupper : Tendsto (fun n => eLpNorm (fun q => kernelPart n (k' + 1) τ
        (fun a => IsChronologicalTuple n (k' + 1) a ∧ HasNoUnitGap n (k' + 1) a) q - f q) 2 volume +
        ENNReal.ofReal (Real.sqrt (((k' : ℝ) + 2) * Real.sqrt (polymerMesh n τ) / 2)) * M)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => Real.sqrt (((k' : ℝ) + 2) * Real.sqrt (polymerMesh n τ) / 2))
          atTop (𝓝 0) := by
        have := (((sqrt_mesh_tendsto τ).const_mul ((k' : ℝ) + 2)).div_const 2).sqrt
        simpa using this
      have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hM)
      rw [ENNReal.ofReal_zero, zero_mul] at h2
      simpa using hDCT.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => zero_le) (fun n => ?_)
    simp only
    rw [hdec n]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl (hbad n))

end GreensCDRP

end
