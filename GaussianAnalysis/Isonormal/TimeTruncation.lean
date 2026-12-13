module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

/-!
# Time window truncations in L²

The G9 plan, helper H6: indicator truncations converge by dominated convergence
of the squared errors. Past support is preserved by the same truncations.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace GaussianAnalysis

local notation "PlaneL2" => Lp ℝ 2 (volume : Measure (ℝ × ℝ))

private theorem time_window_truncations (f : PlaneL2) :
    ∃ fₙ : ℕ → PlaneL2,
      (∀ n : ℕ, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
        z.1 ∉ Set.Icc (-(n : ℝ)) (n : ℝ) → fₙ n z = 0) ∧
      Tendsto fₙ atTop (𝓝 f) ∧
      (∀ n : ℕ, ⇑(fₙ n) =ᵐ[volume]
        ({z : ℝ × ℝ | z.1 ∈ Set.Icc (-(n : ℝ)) (n : ℝ)}).indicator f) := by
  classical
  let s : ℕ → Set (ℝ × ℝ) := fun n => {z | z.1 ∈ Set.Icc (-(n : ℝ)) (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_Icc.preimage measurable_fst
  let g : ℕ → (ℝ × ℝ) → ℝ := fun n => (s n).indicator f
  have hg (n : ℕ) : MemLp (g n) 2 volume := (Lp.memLp f).indicator (hs n)
  let fₙ : ℕ → PlaneL2 := fun n => (hg n).toLp (g n)
  refine ⟨fₙ, ?_, ?_, fun n => (hg n).coeFn_toLp⟩
  -- Indicator support holds also for n = 0, when the window is the singleton {0}.
  · intro n
    filter_upwards [(hg n).coeFn_toLp] with z hz
    intro h
    exact hz.trans (Set.indicator_of_notMem (show z ∉ s n from h) f)
  -- Every fixed time eventually lies in the expanding windows.
  have hmem (z : ℝ × ℝ) : ∀ᶠ n : ℕ in atTop, z ∈ s n := by
    obtain ⟨N, hN⟩ := exists_nat_ge |z.1|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hbound : |z.1| ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    exact abs_le.mp hbound
  -- The squared errors are measurable, dominated by |f|², and eventually zero.
  have hmeas (n : ℕ) : Measurable (fun z => ‖g n z - f z‖ₑ ^ (2 : ℝ)) := by
    exact (((Lp.stronglyMeasurable f).measurable.indicator (hs n)).sub
      (Lp.stronglyMeasurable f).measurable).enorm.pow_const _
  have hbound (n : ℕ) :
      (fun z => ‖g n z - f z‖ₑ ^ (2 : ℝ)) ≤ᵐ[volume]
        (fun z => ‖f z‖ₑ ^ (2 : ℝ)) := by
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : z ∈ s n
    · simp [g, Set.indicator_of_mem hz]
    · simp [g, Set.indicator_of_notMem hz]
  have hfin : (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂volume) ≠ ∞ := by
    exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (Lp.memLp f).eLpNorm_lt_top).ne
  have hlim : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      Tendsto (fun n => ‖g n z - f z‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    apply Filter.Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [hmem z] with n hn
    simp [g, Set.indicator_of_mem hn]
  have hint : Tendsto (fun n => ∫⁻ z, ‖g n z - f z‖ₑ ^ (2 : ℝ) ∂volume)
      atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence _ hmeas hbound hfin hlim
  -- Taking square roots gives convergence of the L² errors.
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' fₙ f).mpr
  have heq (n : ℕ) : eLpNorm (⇑(fₙ n) - ⇑f) 2 volume =
      (∫⁻ z, ‖g n z - f z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_congr_ae (((hg n).coeFn_toLp).sub EventuallyEq.rfl)]
    simpa only [ENNReal.toReal_ofNat, Pi.sub_apply] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ((hg n).sub (Lp.memLp f)).aestronglyMeasurable
  simp_rw [heq]
  convert (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).continuousAt.tendsto.comp hint using 1 <;> norm_num [Function.comp_def]

/-- G9 H6: every plane L² function is a limit of functions supported in bounded time windows. -/
theorem exists_time_window_truncations (f : PlaneL2) :
    ∃ fₙ : ℕ → PlaneL2,
      (∀ n : ℕ, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
        z.1 ∉ Set.Icc (-(n : ℝ)) (n : ℝ) → fₙ n z = 0) ∧
      Tendsto fₙ atTop (𝓝 f) := by
  obtain ⟨u, hu, hconv, _⟩ := time_window_truncations f
  exact ⟨u, hu, hconv⟩

/-- G9 H6: past-supported L² functions admit truncations supported in finite past windows. -/
theorem exists_past_window_truncations
    (f : PlaneL2)
    (hf : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
      0 < z.1 → f z = 0) :
    ∃ fₙ : ℕ → PlaneL2,
      (∀ n : ℕ, ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)),
        z.1 ∉ Set.Icc (-(n : ℝ)) 0 → fₙ n z = 0) ∧
      Tendsto fₙ atTop (𝓝 f) := by
  classical
  -- Preserve the original past support in the full-window indicators.
  obtain ⟨u, hu, hconv, heq⟩ := time_window_truncations f
  refine ⟨u, ?_, hconv⟩
  intro n
  filter_upwards [heq n, hf, hu n] with z hz hzero hsupport
  intro hout
  by_cases hin : z.1 ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
  · have hpos : 0 < z.1 := lt_of_not_ge (fun h => hout ⟨hin.1, h⟩)
    rw [hz, Set.indicator_of_mem (show z ∈ {z : ℝ × ℝ | z.1 ∈ Set.Icc (-(n : ℝ)) (n : ℝ)} from hin), hzero hpos]
  · exact hsupport hin

end GaussianAnalysis
