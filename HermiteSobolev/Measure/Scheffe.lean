module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Scheffé convergence

Nonnegative integrable densities converging almost everywhere and in total mass
converge in integrated absolute difference. Domination of their minimum by the
limit density avoids any finiteness assumption on the reference measure.
This helper serves the finite-dimensional mixing argument in `prop:mixing`
of `sec:WNsetting`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

/-- Scheffé's lemma for nonnegative integrable densities, used in `prop:mixing`. -/
theorem _root_.MeasureTheory.tendsto_integral_abs_sub
    {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) ρ) (hg : Integrable g ρ)
    (hfn : ∀ n, 0 ≤ᵐ[ρ] f n) (hgn : 0 ≤ᵐ[ρ] g)
    (hlim : ∀ᵐ x ∂ρ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hmass : Tendsto (fun n => ∫ x, f n x ∂ρ)
      atTop (𝓝 (∫ x, g x ∂ρ))) :
    (∀ n, Integrable (fun x => |f n x - g x|) ρ) ∧
    Tendsto (fun n => ∫ x, |f n x - g x| ∂ρ) atTop (𝓝 0) := by
  -- The minima are nonnegative and dominated by the integrable limit density.
  have hbound (n : ℕ) : ∀ᵐ x ∂ρ, ‖min (f n x) (g x)‖ ≤ g x := by
    filter_upwards [hfn n, hgn] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
    exact min_le_right _ _
  have hmin_int (n : ℕ) : Integrable (fun x => min (f n x) (g x)) ρ :=
    hg.mono' (((hf n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable) (hbound n)
  -- Pointwise continuity of minimum gives convergence under the integral.
  have hmin_lim : Tendsto (fun n => ∫ x, min (f n x) (g x) ∂ρ)
      atTop (𝓝 (∫ x, g x ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence g
      (fun n => (hmin_int n).aestronglyMeasurable) hg hbound
    filter_upwards [hlim] with x hx
    simpa only [min_self] using hx.min (tendsto_const_nhds (x := g x))
  -- Integrate the scalar identity expressing absolute difference through minimum.
  have hidentity (n : ℕ) : (∫ x, |f n x - g x| ∂ρ) =
      (∫ x, f n x ∂ρ) + (∫ x, g x ∂ρ) -
        2 * (∫ x, min (f n x) (g x) ∂ρ) := by
    calc
      _ = ∫ x, f n x + g x - 2 * min (f n x) (g x) ∂ρ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          dsimp only
          rcases le_total (f n x) (g x) with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
          · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring)
      _ = _ := by
        rw [integral_sub (f := fun x => f n x + g x) ((hf n).add hg) ((hmin_int n).const_mul 2),
          integral_add (hf n) hg, integral_const_mul]
  -- Convergence of masses and minima cancels the limiting expression.
  refine ⟨fun n => ((hf n).sub hg).abs, ?_⟩
  simp_rw [hidentity]
  have h := (hmass.add (tendsto_const_nhds (x := ∫ x, g x ∂ρ))).sub
    (hmin_lim.const_mul 2)
  have hzero : (∫ x, g x ∂ρ) + (∫ x, g x ∂ρ) -
      2 * (∫ x, g x ∂ρ) = 0 := by ring
  rw [hzero] at h
  exact h

end HermiteSobolev
