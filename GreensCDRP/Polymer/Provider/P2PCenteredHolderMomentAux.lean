module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import PathLaws.Brownian.Provider.CenteredBridgeLaw
public import GreensCDRP.Polymer.IntervalGrid
import Mathlib.Tactic

/-! Finite-grid adapters for `lem:Qbridge(ii)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set PathLaws
open scoped ENNReal

/-- In `lem:Qbridge(ii)`, endpoint pins identify path centering with the affine
centering used in the full finite-grid moment. -/
theorem centered_grid_lintegral_eq
    {s t y x γ : ℝ} (h : s < t) (Q : PathLaw s t)
    (hpins : Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1)
    {k : ℕ} (τ : Fin (k + 2) → ↥(Icc s t)) (i j : Fin (k + 2)) :
    (∫⁻ X, ENNReal.ofReal (|(centeredPath h X) (τ j) -
      (centeredPath h X) (τ i)| ^ γ) ∂Q.toMeasure) =
    ∫⁻ w : Fin (k + 2) → ℝ, ENNReal.ofReal
      (|(w j - ((t - (τ j).1) / (t - s) * y + ((τ j).1 - s) / (t - s) * x)) -
        (w i - ((t - (τ i).1) / (t - s) * y + ((τ i).1 - s) / (t - s) * x))| ^ γ)
      ∂pathMarginal Q τ := by
  have hl : ∀ᵐ X ∂Q.toMeasure, X ⟨s, le_rfl, h.le⟩ = y :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (ContinuousMap.measurable_eval _) measurable_const)).2 hpins.1
  have hr : ∀ᵐ X ∂Q.toMeasure, X ⟨t, h.le, le_rfl⟩ = x :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
      (ContinuousMap.measurable_eval _) measurable_const)).2 hpins.2
  rw [pathMarginal, lintegral_map (by fun_prop) (by
    change Measurable (fun X : Path s t => fun i => X (τ i))
    exact Measurable.of_eval fun i => ContinuousMap.measurable_eval (τ i))]
  apply lintegral_congr_ae
  filter_upwards [hl, hr] with X hl hr
  simp only [centeredPath, ContinuousMap.coe_mk, hl, hr, pathGrid]

end GreensCDRP

end
