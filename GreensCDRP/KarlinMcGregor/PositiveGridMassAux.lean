module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Convergence.PartitionKernel
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Tactic

/-! Compact-box estimates for the grid step in `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

/-- In the grid step of `prop:KMG`, the heat-bridge density has a positive
lower bound when all its coordinates, including both endpoints, lie in a compact box. -/
theorem heat_grid_density_uniform_pos {k : ℕ} (τ : Fin (k + 2) → ℝ)
    (hτ : StrictMono τ) (K : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : Fin (k + 2) → ℝ,
      (∀ i, q i ∈ Icc (-K) K) →
      d ≤ (∏ i : Fin (k + 1),
        heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc)) /
          heat (τ (Fin.last (k + 1)) - τ 0) (q (Fin.last (k + 1)) - q 0) := by
  let D := fun q : Fin (k + 2) → ℝ =>
    (∏ i : Fin (k + 1),
      heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc)) /
        heat (τ (Fin.last (k + 1)) - τ 0) (q (Fin.last (k + 1)) - q 0)
  have heatpos (a b : ℝ) (hab : a < b) (v : ℝ) : 0 < heat (b - a) v := by
    rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hab)), mul_one]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hends : τ 0 < τ (Fin.last (k + 1)) :=
    hτ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)
  have hpos (q : Fin (k + 2) → ℝ) : 0 < D q :=
    div_pos (Finset.prod_pos (fun i _ => heatpos _ _ (hτ Fin.castSucc_lt_succ) _))
      (heatpos _ _ hends _)
  -- Continuity and compactness turn pointwise positivity into one lower bound.
  have hheat (i j : Fin (k + 2)) (hij : i < j) :
      Continuous (fun q : Fin (k + 2) → ℝ => heat (τ j - τ i) (q j - q i)) := by
    have hc := (continuous_heat_mul_rnField_space 1 (τ i) (τ j) 0 (hτ hij)).comp
      ((continuous_apply j : Continuous (fun q : Fin (k + 2) → ℝ => q j)).prodMk
        (continuous_apply i))
    simpa only [Function.comp_def, ContinuousMap.one_apply, mul_one] using hc
  have hc : Continuous D :=
    (continuous_finsetProd _ (fun i _ => hheat i.castSucc i.succ Fin.castSucc_lt_succ)).div
      (hheat 0 (Fin.last (k + 1))
        (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega))
      (fun q => ne_of_gt (heatpos _ _ hends _))
  obtain ⟨d, hd, hbound⟩ :=
    (isCompact_Icc : IsCompact (Icc (fun _ : Fin (k + 2) => -K) (fun _ => K))).exists_forall_le'
      hc.continuousOn (fun q _ => hpos q)
  exact ⟨d, hd, fun q hq => hbound q ⟨fun i => (hq i).1, fun i => (hq i).2⟩⟩

/-- The quartic product in `lem:rndbd` is bounded uniformly on the coordinate
box used in `prop:KMG`. -/
theorem grid_quartic_weight_le {k : ℕ} (K : ℝ)
    (q : Fin (k + 2) → ℝ) (hq : ∀ i, q i ∈ Icc (-K) K) :
    (∏ i : Fin (k + 1), (1 + |q i.succ| ^ (4 : ℝ) + |q i.castSucc| ^ (4 : ℝ))) ≤
      (1 + K ^ (4 : ℝ) + K ^ (4 : ℝ)) ^ (k + 1) := by
  have hpow (i : Fin (k + 2)) : |q i| ^ (4 : ℝ) ≤ K ^ (4 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr (hq i)) (by norm_num)
  calc
    _ ≤ ∏ _i : Fin (k + 1), (1 + K ^ (4 : ℝ) + K ^ (4 : ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ => by positivity)
        (fun i _ => add_le_add (add_le_add le_rfl (hpow i.succ)) (hpow i.castSucc))
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The RN lower bound of `lem:rndbd` transfers a heat-grid lower mass bound
to the polymer grid, as used in `prop:KMG`. -/
theorem grid_mass_ge_of_rnDeriv {k : ℕ} (Q BB : Measure (Fin k → ℝ))
    (A : Set (Fin k → ℝ)) (hA : MeasurableSet A) (a : ℝ)
    (hRN : ∀ᵐ w ∂BB, w ∈ A → a ≤ (Q.rnDeriv BB w).toReal) :
    ENNReal.ofReal a * BB A ≤ Q A := by
  -- Integrate the almost-everywhere RN lower bound on the retained grid event.
  calc
    _ = ∫⁻ _w in A, ENNReal.ofReal a ∂BB := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in A, Q.rnDeriv BB w ∂BB := by
      apply setLIntegral_mono_ae' hA
      filter_upwards [hRN] with w hw hwA
      exact (ENNReal.ofReal_le_ofReal (hw hwA)).trans ENNReal.ofReal_toReal_le
    _ ≤ Q A := Measure.setLIntegral_rnDeriv_le A

end GreensCDRP

end
