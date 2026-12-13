module

public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import GreensCDRP.Polymer.BrownianLevelDensity
public import GreensCDRP.Polymer.GridCoordinates
public import PathLaws.Brownian.BridgeCovariance
import GaussianAnalysis.Probability.BridgeDensity
import Mathlib.Tactic

/-! An independent Gaussian characterization of the heat-product bridge grid law. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set PathLaws
open scoped ENNReal NNReal BigOperators

private theorem heat_pos_of_pos {d : ℝ} (hd : 0 < d) (v : ℝ) : 0 < heat d v := by
  rw [heat_eq_centered_gaussianPDFReal hd]
  exact gaussianPDFReal_pos _ _ _ (fun h => hd.ne' (congrArg NNReal.toReal h))

private theorem gaussian_transition {d e : ℝ} (hd : 0 < d) (he : 0 < e) (a b x : ℝ) :
    heat d (b - a) * heat e (x - b) =
      heat (d + e) (x - a) *
        heat (d * e / (d + e)) (b - a - d / (d + e) * (x - a)) := by
  rw [heat_eq_centered_gaussianPDFReal hd, heat_eq_centered_gaussianPDFReal he,
    heat_eq_centered_gaussianPDFReal (add_pos hd he),
    heat_eq_centered_gaussianPDFReal (div_pos (mul_pos hd he) (add_pos hd he))]
  rw [show x - b = (x - a) - (b - a) by ring,
    gaussianPDFReal_sub (b - a) (d / (d + e) * (x - a)), zero_add]
  have hvar (v : ℝ) (hv : 0 ≤ v) : v.toNNReal = NNReal.mk v hv :=
    NNReal.eq (Real.coe_toNNReal _ hv)
  simpa only [hvar d hd.le, hvar e he.le, hvar (d + e) (add_pos hd he).le,
    hvar (d * e / (d + e)) (div_pos (mul_pos hd he) (add_pos hd he)).le] using
    GaussianAnalysis.gaussianPDFReal_bridge_product d e (x - a) (b - a) hd he

private theorem heat_scale {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (z : ℝ) :
    heat v z / c = heat (c ^ 2 * v) (c * z) := by
  have hcv : 0 < c ^ 2 * v := by positivity
  rw [heat_eq_centered_gaussianPDFReal hv, heat_eq_centered_gaussianPDFReal hcv]
  have hvar : (NNReal.mk (c ^ 2) (sq_nonneg c)) * v.toNNReal = (c ^ 2 * v).toNNReal := by
    apply NNReal.eq
    simp [Real.toNNReal_of_nonneg hv.le, Real.toNNReal_of_nonneg hcv.le]
  have hscale := gaussianPDFReal_inv_mul (μ := 0) (v := v.toNNReal) hc.ne' (c * z)
  rw [inv_mul_cancel_left₀ hc.ne', abs_of_pos hc, mul_zero, hvar] at hscale
  rw [show NNReal.mk v hv.le = v.toNNReal from NNReal.eq (Real.coe_toNNReal _ hv.le).symm,
    show NNReal.mk (c ^ 2 * v) hcv.le = (c ^ 2 * v).toNNReal from
      NNReal.eq (Real.coe_toNNReal _ hcv.le).symm,
    hscale, mul_comm c, mul_div_cancel_right₀ _ hc.ne']

private theorem brownian_grid_levels {k : ℕ} (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hBM : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (ρ : Fin (k + 1) → ℝ≥0) (hρ : StrictMono ρ) (hρ0 : ρ 0 = 0) :
    (W : Measure C(ℝ≥0, ℝ)).map (fun w (i : Fin k) => w (ρ i.succ)) =
      (volume : Measure (Fin k → ℝ)).withDensity (fun z => ENNReal.ofReal
        (∏ i : Fin k, heat ((ρ i.succ : ℝ) - ρ i.castSucc)
          ((Fin.cons 0 z : Fin (k + 1) → ℝ) i.succ - (Fin.cons 0 z : Fin (k + 1) → ℝ) i.castSucc))) := by
  cases k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one]
    change _ = (volume : Measure (Fin 0 → ℝ)).withDensity 1
    rw [withDensity_one]
    ext S hS
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    have hUniv : S = univ := by
      obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
      exact Set.eq_univ_of_forall fun v => Subsingleton.elim z v ▸ hz
    rw [hUniv, Measure.map_apply
      (Measurable.of_eval fun (i : Fin 0) => ContinuousMap.measurable_eval (ρ i.succ))
      MeasurableSet.univ, Set.preimage_univ, measure_univ, volume_pi, Measure.pi_empty_univ]
  | succ k =>
    simpa only [zero_add] using brownian_grid_level_density W hBM ρ hρ hρ0 0

private noncomputable def affineCoordinates {ι : Type*} [Fintype ι]
    (r m : ι → ℝ) (hr : ∀ i, 0 < r i) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun z i := r i * z i + m i
  invFun z i := (z i - m i) / r i
  left_inv z := by ext i; simp [ne_of_gt (hr i)]
  right_inv z := by ext i; simp [mul_div_cancel₀, ne_of_gt (hr i)]
  measurable_toFun := by
    change Measurable (fun (z : ι → ℝ) i => r i * z i + m i)
    fun_prop
  measurable_invFun := by
    change Measurable (fun (z : ι → ℝ) i => (z i - m i) / r i)
    fun_prop

private theorem map_affineCoordinates_volume {ι : Type*} [Fintype ι]
    (r m : ι → ℝ) (hr : ∀ i, 0 < r i) :
    (volume : Measure (ι → ℝ)).map (affineCoordinates r m hr) =
      ENNReal.ofReal (∏ i, (r i)⁻¹) • volume := by
  classical
  let D := Matrix.diagonal r
  have hdet : D.det = ∏ i, r i := Matrix.det_diagonal
  have hpos : 0 < ∏ i, r i := Finset.prod_pos fun i _ => hr i
  have hD : (fun (z : ι → ℝ) i => r i * z i) = D.toLin' := by
    funext z i
    exact (Matrix.mulVec_diagonal r z i).symm
  change (volume : Measure (ι → ℝ)).map (fun z i => r i * z i + m i) = _
  change (volume : Measure (ι → ℝ)).map ((· + m) ∘ (fun z i => r i * z i)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hD,
    Real.map_matrix_volume_pi_eq_smul_volume_pi (hdet ▸ hpos.ne'), hdet,
    abs_of_pos (inv_pos.mpr hpos), Finset.prod_inv_distrib, Measure.map_smul _ (by fun_prop),
    (measurePreserving_add_right volume m).map_eq]

private theorem map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, ← lintegral_indicator (e.measurable hS), ← lintegral_indicator hS,
    lintegral_map ((hf.comp e.symm.measurable).indicator hS) e.measurable]
  congr 1
  funext z
  by_cases hz : e z ∈ S <;> simp [hz]

private theorem heat_grid_timeChange {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ)
    (y x : ℝ) (z : Fin k → ℝ) :
    let L := τ (Fin.last (k + 1)) - τ 0
    let r (i : Fin (k + 1)) := τ (Fin.last (k + 1)) - τ i.castSucc
    let q := pinnedCoordinates y x z
    let a (i : Fin (k + 1)) := (q i.castSucc - x) / r i - (y - x) / L
    (∏ i : Fin (k + 1), heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc)) /
        heat L (x - y) =
      ∏ i : Fin k, heat ((r i.succ)⁻¹ - (r i.castSucc)⁻¹) (a i.succ - a i.castSucc) /
        r i.succ := by
  intro L r q a
  have hr (i : Fin (k + 1)) : 0 < r i :=
    sub_pos.mpr (hτ (Fin.castSucc_lt_last i))
  let H (i : Fin (k + 1)) := heat (r i) (x - q i.castSucc)
  let K (i : Fin k) := heat ((r i.succ)⁻¹ - (r i.castSucc)⁻¹) (a i.succ - a i.castSucc) / r i.succ
  let G (i : Fin (k + 1)) := heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc)
  have hstep (i : Fin k) : G i.castSucc * H i.succ = H i.castSucc * K i := by
    let d := τ i.castSucc.succ - τ i.castSucc.castSucc
    have hd : 0 < d := sub_pos.mpr (hτ Fin.castSucc_lt_succ)
    have hde : d + r i.succ = r i.castSucc := by dsimp [d, r]; ring
    have hgap : (r i.succ)⁻¹ - (r i.castSucc)⁻¹ = d / (r i.succ * r i.castSucc) := by
      rw [← hde]
      field_simp [(hr i.succ).ne', show d + r i.succ ≠ 0 by rw [hde]; exact (hr _).ne']
      ring
    have harg : r i.succ * (a i.succ - a i.castSucc) =
        q i.castSucc.succ - q i.castSucc.castSucc -
          d / r i.castSucc * (x - q i.castSucc.castSucc) := by
      dsimp only [a]
      rw [Fin.castSucc_succ, ← hde]
      field_simp [(hr i.succ).ne', show d + r i.succ ≠ 0 by rw [hde]; exact (hr _).ne']
      ring
    have hscaled := heat_scale
      (show 0 < (r i.succ)⁻¹ - (r i.castSucc)⁻¹ by rw [hgap]; exact div_pos hd (mul_pos (hr _) (hr _)))
      (hr i.succ) (a i.succ - a i.castSucc)
    rw [harg, hgap,
      show r i.succ ^ 2 * (d / (r i.succ * r i.castSucc)) = d * r i.succ / r i.castSucc by
        field_simp [(hr i.succ).ne', (hr i.castSucc).ne']] at hscaled
    change heat d (q i.castSucc.succ - q i.castSucc.castSucc) *
      heat (r i.succ) (x - q i.succ.castSucc) = H i.castSucc * K i
    rw [← Fin.castSucc_succ, gaussian_transition hd (hr i.succ), hde]
    simpa only [K, hgap, Fin.castSucc_succ] using congrArg (H i.castSucc * ·) hscaled.symm
  have hlast : G (Fin.last k) = H (Fin.last k) := by
    simp [G, H, r, q, Fin.succ_last]
  have hzero : H 0 = heat L (x - y) := by simp [H, L, r, q]
  have hprod : (∏ i : Fin k, G i.castSucc) * (∏ i : Fin k, H i.succ) =
      (∏ i : Fin k, H i.castSucc) * (∏ i : Fin k, K i) := by
    simp only [← Finset.prod_mul_distrib, hstep]
  -- Cancel the intermediate endpoint factors in the product of Gaussian transitions.
  change (∏ i, G i) / heat L (x - y) = ∏ i, K i
  rw [← hzero, div_eq_iff (heat_pos_of_pos (hr 0) _).ne', Fin.prod_univ_castSucc G, hlast]
  apply mul_right_cancel₀ (b := ∏ i : Fin k, H i.succ)
    (Finset.prod_ne_zero_iff.mpr fun i _ => (heat_pos_of_pos (hr i.succ) _).ne')
  calc
    _ = ((∏ i : Fin k, G i.castSucc) * (∏ i : Fin k, H i.succ)) * H (Fin.last k) := by ring
    _ = (∏ i : Fin k, K i) * (∏ i : Fin (k + 1), H i) := by
      rw [hprod, Fin.prod_univ_castSucc H]
      ring
    _ = _ := by rw [Fin.prod_univ_succ H]; ring

/-- The heat-product marginal in `eq:p2pdef` is the law of scaled Brownian
evaluations at the clock `1 / (t - u) - 1 / (t - s)`. This realization gives
its joint Gaussian law, coordinate means and covariance for `lem:BBest`. -/
theorem exists_hasGaussianLaw_p2pFiniteDimLaw_one_zero {k : ℕ}
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hBM : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ) (y x : ℝ) :
    let s := τ 0
    let t := τ (Fin.last (k + 1))
    ∃ X : C(ℝ≥0, ℝ) → (Fin k → ℝ),
      HasLaw X (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp))
        (W : Measure C(ℝ≥0, ℝ)) ∧
      HasGaussianLaw X (W : Measure C(ℝ≥0, ℝ)) ∧
      (∀ i, MemLp (fun w => X w i) 2 (W : Measure C(ℝ≥0, ℝ)) ∧
        (∫ w, X w i ∂(W : Measure C(ℝ≥0, ℝ))) =
          y + (τ i.succ.castSucc - s) / (t - s) * (x - y)) ∧
      ∀ i j, cov[fun w => X w i, fun w => X w j; (W : Measure C(ℝ≥0, ℝ))] =
        min (τ i.succ.castSucc - s) (τ j.succ.castSucc - s) -
          (τ i.succ.castSucc - s) * (τ j.succ.castSucc - s) / (t - s) := by
  intro s t
  let L := t - s
  let r (i : Fin (k + 1)) := t - τ i.castSucc
  have hr (i : Fin (k + 1)) : 0 < r i := sub_pos.mpr (hτ (Fin.castSucc_lt_last i))
  have hr0 : r 0 = L := rfl
  have hL : 0 < L := hr 0
  have hclock : StrictMono (fun i : Fin (k + 1) => (r i)⁻¹ - L⁻¹) := by
    intro i j hij
    exact sub_lt_sub_right ((inv_lt_inv₀ (hr i) (hr j)).2
      (sub_lt_sub_left (hτ (Fin.castSucc_lt_castSucc_iff.mpr hij)) t)) _
  let ρ (i : Fin (k + 1)) : ℝ≥0 := ⟨(r i)⁻¹ - L⁻¹,
    by simpa only [hr0, sub_self] using hclock.monotone (Fin.zero_le i)⟩
  have hρ : StrictMono ρ := hclock
  have hρ0 : ρ 0 = 0 := NNReal.eq (show (r 0)⁻¹ - L⁻¹ = 0 by rw [hr0, sub_self])
  let m (i : Fin k) := x + r i.succ * ((y - x) / L)
  let e := affineCoordinates (fun i : Fin k => r i.succ) m (fun i => hr i.succ)
  let B (w : C(ℝ≥0, ℝ)) (i : Fin k) := w (ρ i.succ)
  let X := e ∘ B
  have hGaussian : HasGaussianLaw X (W : Measure C(ℝ≥0, ℝ)) :=
    show HasGaussianLaw (fun (w : C(ℝ≥0, ℝ)) (i : Fin k) => r i.succ * w (ρ i.succ) + m i) _ from
      hasGaussianLaw_preBrownian_affine_eval hBM.toIsPreBrownianReal (fun i => ρ i.succ)
        (fun i => r i.succ) m
  have hB : Measurable B := Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hm (i : Fin k) : m i = y + (τ i.succ.castSucc - s) / L * (x - y) := by
    dsimp only [m, r, L]
    field_simp [show t - s ≠ 0 from hL.ne']
    ring
  refine ⟨X, ⟨hGaussian.aemeasurable, ?_⟩, hGaussian,
    fun i => ⟨(hGaussian.eval i).memLp_two, ?_⟩, fun i j => ?_⟩
  · -- Pull back the Brownian level density through the diagonal affine change of scale.
    let f (z : Fin k → ℝ) := ENNReal.ofReal (∏ i : Fin k,
      heat ((ρ i.succ : ℝ) - ρ i.castSucc) ((Fin.cons 0 z : Fin (k + 1) → ℝ) i.succ - (Fin.cons 0 z : Fin (k + 1) → ℝ) i.castSucc))
    have hf : Measurable f := by
      apply Measurable.ennreal_ofReal
      apply Finset.measurable_prod
      intro i _
      have heval (l : Fin (k + 1)) : Measurable (fun z : Fin k → ℝ => (Fin.cons 0 z : Fin (k + 1) → ℝ) l) := by
        refine Fin.cases ?_ (fun j => ?_) l
        · exact measurable_const
        · exact measurable_pi_apply j
      exact (show Measurable (heat _) by unfold heat; fun_prop).comp ((heval _).sub (heval _))
    change (W : Measure C(ℝ≥0, ℝ)).map (e ∘ B) = _
    rw [← Measure.map_map e.measurable hB, brownian_grid_levels W hBM ρ hρ hρ0,
      map_withDensity_equiv e volume f hf, map_affineCoordinates_volume, withDensity_smul_measure,
      ← withDensity_smul _ (hf.comp e.symm.measurable)]
    unfold p2pFiniteDimLaw
    congr 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, ContinuousMap.one_apply, mul_one]
    dsimp only [f]
    rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (inv_pos.mpr (hr i.succ)).le)]
    congr 1
    rw [← Finset.prod_mul_distrib]
    rw [show (Fin.cons y (Fin.snoc z x) : Fin (k + 2) → ℝ) = pinnedCoordinates y x z from rfl,
      heat_grid_timeChange τ hτ y x z]
    apply Finset.prod_congr rfl
    intro i _
    let q := pinnedCoordinates y x z
    have hlevels (j : Fin (k + 1)) :
        (Fin.cons 0 (e.symm z) : Fin (k + 1) → ℝ) j = (q j.castSucc - x) / r j - (y - x) / L := by
      refine Fin.cases ?_ (fun l => ?_) j
      · simp [q, hr0]
      · change (z l - m l) / r l.succ = _
        simp only [q, pinnedCoordinates_interior]
        dsimp only [m]
        field_simp [(hr l.succ).ne']
        ring
    have hclockGap : (ρ i.succ : ℝ) - ρ i.castSucc =
        (r i.succ)⁻¹ - (r i.castSucc)⁻¹ := by
      change (r i.succ)⁻¹ - L⁻¹ - ((r i.castSucc)⁻¹ - L⁻¹) = _
      ring
    rw [hlevels, hlevels, hclockGap]
    exact (div_eq_inv_mul _ _).symm
  · -- The clock change preserves centering before the endpoint interpolant is added.
    change (∫ w, r i.succ * w (ρ i.succ) + m i ∂(W : Measure C(ℝ≥0, ℝ))) = _
    rw [integral_add ((hBM.integrable_eval _).const_mul _) (integrable_const _),
      integral_const_mul, hBM.integral_eval, mul_zero, zero_add]
    simpa using hm i
  · -- The Brownian covariance on the new clock simplifies to the bridge kernel.
    change cov[fun w => r i.succ * w (ρ i.succ) + m i,
        fun w => r j.succ * w (ρ j.succ) + m j; (W : Measure C(ℝ≥0, ℝ))] = _
    rw [covariance_add_const_left ((hBM.integrable_eval _).const_mul _),
      covariance_add_const_right ((hBM.integrable_eval _).const_mul _),
      covariance_const_mul_left, covariance_const_mul_right, hBM.covariance_fun_eval]
    wlog hij : i ≤ j generalizing i j
    · rw [min_comm, min_comm (τ i.succ.castSucc - s), mul_comm (r i.succ),
        mul_comm (τ i.succ.castSucc - s)]
      rw [mul_assoc, mul_comm (↑(min (ρ j.succ) (ρ i.succ)) : ℝ)]
      exact this j i (le_of_not_ge hij)
    rw [min_eq_left (hρ.monotone (Fin.succ_le_succ_iff.mpr hij)),
      min_eq_left (sub_le_sub_right
        (hτ.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hij))) _)]
    change r i.succ * (r j.succ * ((r i.succ)⁻¹ - L⁻¹)) = _
    have hcancel : r i.succ * (r j.succ * (r i.succ)⁻¹) = r j.succ := by
      rw [mul_left_comm, mul_inv_cancel₀ (hr i.succ).ne', mul_one]
    rw [mul_sub, mul_sub, hcancel, ← mul_assoc, ← div_eq_mul_inv]
    dsimp only [r, L]
    field_simp [show t - s ≠ 0 from hL.ne']
    ring

end GreensCDRP

end
