module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic
public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import GreensCDRP.Convergence.PartitionKernel

/-! Routine density and polynomial steps for `lem:rndbd`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- In the density calculation of `lem:rndbd`, multiplying a nonnegative real
reference density by the positive ratio gives the new density and its RN derivative. -/
theorem grid_rnDeriv_of_density_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (b r : α → ℝ) (hb : Measurable b) (hr : Measurable r)
    (hbpos : ∀ a, 0 ≤ b a) (hrpos : ∀ a, 0 < r a)
    [SigmaFinite (μ.withDensity (fun a => ENNReal.ofReal (b a)))] :
    let BB := μ.withDensity (fun a => ENNReal.ofReal (b a))
    let Q := μ.withDensity (fun a => ENNReal.ofReal (b a * r a))
    Q ≪ BB ∧ ∀ᵐ a ∂BB,
      Q.rnDeriv BB a = ENNReal.ofReal (r a) ∧
        Q.rnDeriv BB a < ∞ ∧ (Q.rnDeriv BB a).toReal = r a := by
  dsimp only
  -- Reweight the heat density by the normalized-field ratio.
  have hmul : μ.withDensity (fun a => ENNReal.ofReal (b a * r a)) =
      (μ.withDensity (fun a => ENNReal.ofReal (b a))).withDensity
        (fun a => ENNReal.ofReal (r a)) := by
    simp_rw [ENNReal.ofReal_mul (hbpos _)]
    exact withDensity_mul μ (ENNReal.measurable_ofReal.comp hb)
      (ENNReal.measurable_ofReal.comp hr)
  rw [hmul]
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  -- Identify the derivative on the reference measure's full event.
  filter_upwards [Measure.rnDeriv_withDensity
    (μ.withDensity (fun a => ENNReal.ofReal (b a)))
    (ENNReal.measurable_ofReal.comp hr)] with a ha
  simp only [Function.comp_def] at ha
  refine ⟨ha, ?_, ?_⟩
  · rw [ha]
    exact ENNReal.ofReal_lt_top
  · rw [ha]
    exact ENNReal.toReal_ofReal (hrpos a).le

/-- The elementary quadratic-to-quartic absorption used in `lem:rndbd`. -/
theorem grid_quadratic_weight_sq_le (a b : ℝ) :
    (1 + |a| ^ (2 : ℝ) + |b| ^ (2 : ℝ)) ^ 2 ≤
      3 * (1 + |a| ^ (4 : ℝ) + |b| ^ (4 : ℝ)) := by
  -- The three-term square is bounded by three times the sum of squares.
  have hfour (x : ℝ) : |x| ^ (4 : ℝ) = (x ^ 2) ^ 2 := by
    calc
      _ = |x| ^ (4 : ℕ) := Real.rpow_natCast _ 4
      _ = (|x| ^ 2) ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  simp only [hfour, Real.rpow_two, sq_abs]
  nlinarith only [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - 1),
    sq_nonneg (b ^ 2 - 1)]

/-- In `lem:rndbd`, each quadratic edge factor squared is absorbed by its
quartic edge factor, uniformly over the finite grid. -/
theorem grid_quadratic_product_sq_le {n : ℕ} (z : Fin (n + 1) → ℝ) :
    (∏ i : Fin n, (1 + |z i.succ| ^ (2 : ℝ) + |z i.castSucc| ^ (2 : ℝ))) ^ 2 ≤
      3 ^ n * ∏ i : Fin n, (1 + |z i.succ| ^ (4 : ℝ) + |z i.castSucc| ^ (4 : ℝ)) := by
  -- Apply the scalar estimate edge by edge, then collect the constant.
  rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ i : Fin n,
        (3 * (1 + |z i.succ| ^ (4 : ℝ) + |z i.castSucc| ^ (4 : ℝ))) :=
      Finset.prod_le_prod₀ (fun i _ => sq_nonneg _)
        (fun i _ => grid_quadratic_weight_sq_le _ _)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]

/-- The endpoint quadratic factor in `lem:rndbd` is bounded by the product
of the edge quadratic factors, including the endpoint-only grid. -/
theorem grid_endpoint_weight_le_product {k : ℕ} (z : Fin (k + 2) → ℝ) :
    1 + |z 0| ^ (2 : ℝ) + |z (Fin.last (k + 1))| ^ (2 : ℝ) ≤
      ∏ i : Fin (k + 1),
        (1 + |z i.succ| ^ (2 : ℝ) + |z i.castSucc| ^ (2 : ℝ)) := by
  classical
  norm_num only [Real.rpow_two, sq_abs]
  cases k with
  | zero =>
    change _ ≤ ∏ i : Fin 1, (1 + z i.succ ^ 2 + z i.castSucc ^ 2)
    rw [Fin.prod_univ_one]
    change 1 + z 0 ^ 2 + z 1 ^ 2 ≤ 1 + z 1 ^ 2 + z 0 ^ 2
    linarith
  | succ k =>
    let A (i : Fin (k + 2)) := 1 + z i.succ ^ 2 + z i.castSucc ^ 2
    have hA (i : Fin (k + 2)) : 1 ≤ A i := by
      dsimp only [A]
      nlinarith only [sq_nonneg (z i.succ), sq_nonneg (z i.castSucc)]
    -- Retain the first and last edges; all other factors are at least one.
    have hne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
    have hprod : A 0 * A (Fin.last (k + 1)) ≤ ∏ i, A i := by
      have hsub := Finset.prod_le_prod_of_subset_of_one_le₀
        (f := A) (Finset.subset_univ ({0, Fin.last (k + 1)} : Finset (Fin (k + 2))))
        (fun i _ => (hA i).trans' (by norm_num)) (fun i _ _ => hA i)
      simpa only [Finset.prod_pair hne] using hsub
    have hfirst : 1 + z 0 ^ 2 ≤ A 0 := by
      dsimp only [A]
      simp only [Fin.castSucc_zero]
      nlinarith only [sq_nonneg (z (0 : Fin (k + 2)).succ)]
    have hlast : 1 + z (Fin.last (k + 2)) ^ 2 ≤ A (Fin.last (k + 1)) := by
      dsimp only [A]
      simp only [Fin.succ_last]
      nlinarith only [sq_nonneg (z (Fin.last (k + 1)).castSucc)]
    -- The retained product contains both endpoint squares.
    calc
      _ ≤ (1 + z 0 ^ 2) * (1 + z (Fin.last (k + 2)) ^ 2) := by
        nlinarith only [mul_nonneg (sq_nonneg (z 0))
          (sq_nonneg (z (Fin.last (k + 2))))]
      _ ≤ A 0 * A (Fin.last (k + 1)) :=
        mul_le_mul hfirst hlast (by positivity) (by linarith only [hA 0])
      _ ≤ _ := hprod

/-- The numerical upper-bound step of `lem:rndbd`: the denominator weight
is absorbed into the product of the quadratic edge weights. -/
theorem grid_ratio_upper_of_quadratic_bounds {n : ℕ}
    (a A : Fin n → ℝ) (c d D : ℝ) (hc : 0 < c) (hd : 0 < d)
    (ha : ∀ i, 0 ≤ a i) (hA : ∀ i, 0 ≤ A i)
    (hupper : ∀ i, a i ≤ c * A i) (hden : d⁻¹ ≤ c * D)
    (hendpoint : D ≤ ∏ i, A i) :
    (∏ i, a i) / d ≤ c ^ (n + 1) * (∏ i, A i) ^ 2 := by
  -- Bound each normalized edge factor and the reciprocal denominator.
  have hprod : (∏ i, a i) ≤ c ^ n * ∏ i, A i := by
    calc
      _ ≤ ∏ i, c * A i := Finset.prod_le_prod₀ (fun i _ => ha i)
        (fun i _ => hupper i)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
  have hinv : d⁻¹ ≤ c * ∏ i, A i :=
    hden.trans (mul_le_mul_of_nonneg_left hendpoint hc.le)
  -- The same quadratic product now controls both numerator and denominator.
  calc
    _ = (∏ i, a i) * d⁻¹ := div_eq_mul_inv _ _
    _ ≤ (c ^ n * ∏ i, A i) * (c * ∏ i, A i) :=
      mul_le_mul hprod hinv (inv_nonneg.mpr hd.le)
        (mul_nonneg (pow_nonneg hc.le _) (Finset.prod_nonneg (fun i _ => hA i)))
    _ = _ := by rw [pow_succ]; ring

/-- The grid-density identity in `lem:rndbd`, relative to a finite heat-grid law. -/
theorem grid_rnDeriv_eq_ratio {k : ℕ} (z : NormalizedGreenFunction) (β y x : ℝ)
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ)
    (hden : 0 < z (⟨(τ 0, y, τ (Fin.last (k + 1)), x),
      hτ.monotone (Fin.zero_le _)⟩, β))
    (hstep : ∀ (w : Fin k → ℝ) (i : Fin (k + 1)),
      let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
      0 < z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β))
    [IsProbabilityMeasure (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp))] :
    let Q := p2pFiniteDimLaw z β y x τ hτ hden hstep
    let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
    Q ≪ BB ∧ ∀ᵐ w ∂BB,
      let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
      let R := (∏ i : Fin (k + 1),
        z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
          (hτ Fin.castSucc_lt_succ).le⟩, β)) /
        z (⟨(τ 0, y, τ (Fin.last (k + 1)), x), hτ.monotone (Fin.zero_le _)⟩, β)
      0 < R ∧ Q.rnDeriv BB w = ENNReal.ofReal R ∧ Q.rnDeriv BB w < ∞ ∧
        (Q.rnDeriv BB w).toReal = R := by
  classical
  let q (w : Fin k → ℝ) : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
  let a (w : Fin k → ℝ) (i : Fin (k + 1)) :=
    z (⟨(τ i.castSucc, q w i.castSucc, τ i.succ, q w i.succ),
      (hτ Fin.castSucc_lt_succ).le⟩, β)
  let d := z (⟨(τ 0, y, τ (Fin.last (k + 1)), x), hτ.monotone (Fin.zero_le _)⟩, β)
  let H (w : Fin k → ℝ) (i : Fin (k + 1)) :=
    heat (τ i.succ - τ i.castSucc) (q w i.succ - q w i.castSucc)
  let H₀ := heat (τ (Fin.last (k + 1)) - τ 0) (x - y)
  let b (w : Fin k → ℝ) := (∏ i, H w i) / H₀
  let R (w : Fin k → ℝ) := (∏ i, a w i) / d
  let Q := p2pFiniteDimLaw z β y x τ hτ hden hstep
  let BB := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)
  -- The padded coordinates, heat factors, and normalized factors are continuous.
  have hsnoc : Continuous (fun w : Fin k → ℝ => (Fin.snoc w x : Fin (k + 1) → ℝ)) :=
    Continuous.finSnoc (A := fun _ : Fin (k + 1) => ℝ) continuous_id continuous_const
  have hq : Continuous q :=
    Continuous.finCons (A := fun _ : Fin (k + 2) => ℝ) continuous_const hsnoc
  have hqi (i : Fin (k + 2)) : Continuous (fun w => q w i) := (continuous_apply i).comp hq
  have ha (i : Fin (k + 1)) : Continuous (fun w => a w i) :=
    z.continuous.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const)
  have hH (i : Fin (k + 1)) : Continuous (fun w => H w i) := by
    have hh := (continuous_heat_mul_rnField_space 1 (τ i.castSucc) (τ i.succ) 0
      (hτ Fin.castSucc_lt_succ)).comp ((hqi i.succ).prodMk (hqi i.castSucc))
    simpa only [Function.comp_def, ContinuousMap.one_apply, mul_one, H] using hh
  have hb : Continuous b := (continuous_finsetProd _ (fun i _ => hH i)).div_const H₀
  have hR : Continuous R := (continuous_finsetProd _ (fun i _ => ha i)).div_const d
  have heatpos (t u : ℝ) (ht : 0 < t) : 0 < heat t u := by
    rw [heat, Set.indicator_of_mem (Set.mem_Ioi.mpr ht), mul_one]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hH₀ : 0 < H₀ := heatpos _ _ (sub_pos.mpr
    (hτ (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega)))
  have hbpos (w : Fin k → ℝ) : 0 ≤ b w :=
    (div_pos (Finset.prod_pos (fun i _ => heatpos _ _
      (sub_pos.mpr (hτ Fin.castSucc_lt_succ)))) hH₀).le
  have hRpos (w : Fin k → ℝ) : 0 < R w :=
    div_pos (Finset.prod_pos (fun i _ => hstep w i)) hden
  -- Cancel the heat density and separate the normalized-field ratio.
  have hBB : BB = volume.withDensity (fun w => ENNReal.ofReal (b w)) := by
    simp only [BB, p2pFiniteDimLaw, ContinuousMap.one_apply, mul_one]
    rfl
  have hQ : Q = volume.withDensity (fun w => ENNReal.ofReal (b w * R w)) := by
    unfold Q p2pFiniteDimLaw
    congr 1
    funext w
    apply congrArg ENNReal.ofReal
    change (∏ i, H w i * a w i) / (H₀ * d) =
      ((∏ i, H w i) / H₀) * ((∏ i, a w i) / d)
    rw [Finset.prod_mul_distrib]
    exact mul_div_mul_comm _ _ _ _
  let : IsProbabilityMeasure (volume.withDensity (fun w => ENNReal.ofReal (b w))) := by
    rw [← hBB]
    infer_instance
  have hRN := grid_rnDeriv_of_density_mul volume b R hb.measurable hR.measurable hbpos hRpos
  dsimp only at hRN
  rw [← hBB, ← hQ] at hRN
  refine ⟨hRN.1, ?_⟩
  filter_upwards [hRN.2] with w hw
  exact ⟨hRpos w, hw⟩

/-- The two numerical quartic-product bounds used in `lem:rndbd`, from the
quadratic upper and reciprocal bounds supplied by D3. -/
theorem grid_ratio_quartic_bounds {k : ℕ} (q : Fin (k + 2) → ℝ)
    (a : Fin (k + 1) → ℝ) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (ha : ∀ i, 0 < a i)
    (hau : ∀ i, a i ≤ c * (1 + |q i.succ| ^ (2 : ℝ) + |q i.castSucc| ^ (2 : ℝ)))
    (hai : ∀ i, (a i)⁻¹ ≤ c * (1 + |q i.succ| ^ (2 : ℝ) + |q i.castSucc| ^ (2 : ℝ)))
    (hdu : d ≤ c * (1 + |q (Fin.last (k + 1))| ^ (2 : ℝ) + |q 0| ^ (2 : ℝ)))
    (hdi : d⁻¹ ≤ c * (1 + |q (Fin.last (k + 1))| ^ (2 : ℝ) + |q 0| ^ (2 : ℝ))) :
    let C := c ^ (k + 2) * 3 ^ (k + 1)
    let weight := ∏ i : Fin (k + 1),
      (1 + |q i.succ| ^ (4 : ℝ) + |q i.castSucc| ^ (4 : ℝ))
    C⁻¹ * weight⁻¹ ≤ (∏ i, a i) / d ∧ (∏ i, a i) / d ≤ C * weight := by
  classical
  let A (i : Fin (k + 1)) := 1 + |q i.succ| ^ (2 : ℝ) + |q i.castSucc| ^ (2 : ℝ)
  let D := 1 + |q (Fin.last (k + 1))| ^ (2 : ℝ) + |q 0| ^ (2 : ℝ)
  let weight := ∏ i : Fin (k + 1),
    (1 + |q i.succ| ^ (4 : ℝ) + |q i.castSucc| ^ (4 : ℝ))
  let C := c ^ (k + 2) * 3 ^ (k + 1)
  have hA (i) : 0 ≤ A i := by dsimp only [A]; positivity
  have hweight : 0 < weight := Finset.prod_pos (fun i _ => by positivity)
  have hC : 0 < C := mul_pos (pow_pos hc _) (pow_pos (by norm_num) _)
  have hend : D ≤ ∏ i, A i := by
    simpa only [D, A, add_right_comm] using grid_endpoint_weight_le_product q
  have habsorb := grid_quadratic_product_sq_le (n := k + 1) q
  -- The upper ratio uses the reciprocal denominator bound.
  have hu := grid_ratio_upper_of_quadratic_bounds a A c d D hc hd
    (fun i => (ha i).le) hA hau hdi hend
  have hu' : (∏ i, a i) / d ≤ C * weight := hu.trans
    (by simpa only [C, weight, A, Nat.add_assoc, mul_assoc] using
      mul_le_mul_of_nonneg_left habsorb (pow_nonneg hc.le (k + 2)))
  -- Apply the same argument to the reciprocal ratio for the lower bound.
  have hi := grid_ratio_upper_of_quadratic_bounds (fun i => (a i)⁻¹) A c d⁻¹ D hc
    (inv_pos.mpr hd) (fun i => (inv_pos.mpr (ha i)).le) hA hai
    (by simpa only [inv_inv] using hdu) hend
  have hi' : ((∏ i, a i) / d)⁻¹ ≤ C * weight := by
    have h : (∏ i, (a i)⁻¹) / d⁻¹ ≤ C * weight := hi.trans
      (by simpa only [C, weight, A, Nat.add_assoc, mul_assoc] using
        mul_le_mul_of_nonneg_left habsorb (pow_nonneg hc.le (k + 2)))
    simpa only [div_eq_mul_inv, inv_inv, Finset.prod_inv_distrib, mul_inv_rev, mul_comm] using h
  have hr : 0 < (∏ i, a i) / d := div_pos (Finset.prod_pos (fun i _ => ha i)) hd
  have hl := (inv_le_comm₀ hr (mul_pos hC hweight)).mp hi'
  change C⁻¹ * weight⁻¹ ≤ (∏ i, a i) / d ∧ (∏ i, a i) / d ≤ C * weight
  refine ⟨?_, hu'⟩
  calc
    C⁻¹ * weight⁻¹ = (C * weight)⁻¹ := by rw [mul_inv_rev]; ring
    _ ≤ _ := hl

end GreensCDRP

end
