module

public import HermiteSobolev.Space.SobolevMixed
public import HermiteSobolev.Frozen.Hermite.Oscillator
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Upper weighted Sobolev estimate

The second oscillator iterate is expanded and bounded using the mixed
weighted derivative estimates in `eq:SobWe`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HermiteSobolev

private abbrev D (v : Plane) (f : Schwartz) : Schwartz := LineDeriv.lineDerivOp v f
private abbrev W (p : Plane → ℝ) (f : Schwartz) : Schwartz := SchwartzMap.smulLeftCLM ℝ p f
private theorem d_add (v : Plane) (f g : Schwartz) : D v (f + g) = D v f + D v g :=
  LineDeriv.lineDerivOp_add v f g

private abbrev V (isTime : Bool) : Plane := if isTime then (1, 0) else (0, 1)
private abbrev X (isTime : Bool) (z : Plane) : ℝ := if isTime then z.1 else z.2

@[fun_prop] private theorem growth_X (isTime : Bool) : (X isTime).HasTemperateGrowth := by
  cases isTime
  · exact hasTemperateGrowth_snd
  · exact hasTemperateGrowth_fst

private theorem l_weight (f : Schwartz) :
    planeLaplacian (W quadraticPotential f) = W quadraticPotential (planeLaplacian f) +
      (4 : ℝ) • (W (fun z : Plane => z.1) (timeDeriv f) +
        W (fun z : Plane => z.2) (spaceDeriv f)) + (4 : ℝ) • f := by
  have htwice (isTime : Bool) :
      D (V isTime) (D (V isTime) (W quadraticPotential f)) =
        W quadraticPotential (D (V isTime) (D (V isTime) f)) +
          (4 : ℝ) • W (X isTime) (D (V isTime) f) + (2 : ℝ) • f := by
    have hs (g : Schwartz) : D (V isTime) ((2 : ℝ) • g) = (2 : ℝ) • D (V isTime) g :=
      LineDeriv.lineDerivOp_smul _ _ _
    have hQ (g : Schwartz) : D (V isTime) (W quadraticPotential g) =
        W quadraticPotential (D (V isTime) g) + (2 : ℝ) • W (X isTime) g :=
      lineDeriv_quadraticPotential_mul isTime g
    have hX : D (V isTime) (W (X isTime) f) = W (X isTime) (D (V isTime) f) + f :=
      lineDeriv_coordinate_mul isTime f
    rw [hQ, d_add, hs, hQ, hX]
    module
  ext z
  change D (V true) (D (V true) (W quadraticPotential f)) z +
    D (V false) (D (V false) (W quadraticPotential f)) z = _
  rw [htwice, htwice]
  simp (disch := fun_prop) only [W, X, V, planeLaplacian, ↓reduceIte, Bool.false_eq_true,
    add_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply, smul_eq_mul]
  change quadraticPotential z * timeDeriv (timeDeriv f) z + 4 * (z.1 * timeDeriv f z) + 2 * f z +
    (quadraticPotential z * spaceDeriv (spaceDeriv f) z + 4 * (z.2 * spaceDeriv f z) + 2 * f z) = _
  ring

private theorem oscillator_expand (f : Schwartz) (z : Plane) :
    oscillator (oscillator f) z = planeLaplacian (planeLaplacian f) z - 2 * quadraticPotential z * planeLaplacian f z -
      4 * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) + quadraticPotential z ^ 2 * f z - 4 * f z := by
  have ho (g : Schwartz) : oscillator g = -planeLaplacian g + W quadraticPotential g := by
    unfold oscillator planeLaplacian W quadraticPotential
    module
  have hl (g h : Schwartz) : planeLaplacian (-g + h) = -planeLaplacian g + planeLaplacian h := by
    change D (1, 0) (D (1, 0) (-g + h)) + D (0, 1) (D (0, 1) (-g + h)) = _
    simp only [D, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_neg]
    change -timeDeriv (timeDeriv g) + timeDeriv (timeDeriv h) +
      (-spaceDeriv (spaceDeriv g) + spaceDeriv (spaceDeriv h)) = _
    unfold planeLaplacian
    module
  rw [ho, ho, hl, l_weight]
  simp (disch := fun_prop) only [planeLaplacian, add_apply, neg_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply, smul_eq_mul]
  ring

/-- The squared L² norm of the second oscillator iterate is controlled by the weighted Sobolev expression
in the upper inequality of `eq:SobWe`. -/
theorem oscillator_le_sobolev_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Schwartz,
      Integrable (fun z : Plane => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
      ‖(oscillator (oscillator f)).toLp 2 volume‖ ^ 2 ≤
        C * ((∑ α ∈ sobolevMultiIndices, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2) +
          ∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) := by
  obtain ⟨C, hC, hmix⟩ := mixed_weighted_derivative_bounds
  refine ⟨5 * (42 + 20 * C), by positivity, fun f => ?_⟩
  obtain ⟨hw, hv, hj, hgrad, hlap⟩ := hmix f
  let w := ∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2
  let v := ∫ z : Plane, quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)
  let j := ∫ z : Plane, quadraticPotential z ^ 2 * planeLaplacian f z ^ 2
  change Integrable (fun z : Plane => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume at hw
  change Integrable (fun z : Plane => quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) volume at hv
  change Integrable (fun z : Plane => quadraticPotential z ^ 2 * planeLaplacian f z ^ 2) volume at hj
  have hf := (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) f).1
  have hh := (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (planeLaplacian (planeLaplacian f))).1
  have hzero := (partialDeriv_integral_sq_le f (0, 0) (by decide)).2
  change (∫ z : Plane, f z ^ 2) ≤ Schwartz.derivativeNormSq 4 f at hzero
  have hfourth := (planeLaplacian_integral_sq_bounds f).2.2.2
  have he0 : 0 ≤ Schwartz.derivativeNormSq 4 f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hw0 : 0 ≤ w := integral_nonneg (fun z => mul_nonneg
    (add_nonneg (by positivity) (by positivity)) (sq_nonneg _))
  -- Expand H² and bound the five summands pointwise by their squared sizes.
  have hpoint (z : Plane) : oscillator (oscillator f) z ^ 2 ≤
      5 * (planeLaplacian (planeLaplacian f) z ^ 2 + 4 * (quadraticPotential z ^ 2 * planeLaplacian f z ^ 2) +
        16 * (quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) +
        8 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) + 16 * f z ^ 2) := by
    rw [oscillator_expand]
    let terms : Fin 5 → ℝ := ![planeLaplacian (planeLaplacian f) z, -2 * (quadraticPotential z * planeLaplacian f z),
      -4 * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z), quadraticPotential z ^ 2 * f z, -4 * f z]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := terms)
    have hs : (planeLaplacian (planeLaplacian f) z - 2 * (quadraticPotential z * planeLaplacian f z) -
        4 * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) + quadraticPotential z ^ 2 * f z - 4 * f z) ^ 2 ≤
        5 * (planeLaplacian (planeLaplacian f) z ^ 2 + 4 * (quadraticPotential z * planeLaplacian f z) ^ 2 +
          16 * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) ^ 2 +
          (quadraticPotential z ^ 2 * f z) ^ 2 + 16 * f z ^ 2) := by
      convert hcs using 1 <;> simp [terms, Fin.sum_univ_succ] <;> ring
    have hdot : (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) ^ 2 ≤
        quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2) := by
      dsimp only [quadraticPotential]
      nlinarith only [sq_nonneg (z.1 * spaceDeriv f z - z.2 * timeDeriv f z)]
    have hweight := mul_le_mul_of_nonneg_right (quadraticPotential_pow_four_le z) (sq_nonneg (f z))
    nlinarith only [hs, hdot, hweight]
  -- Integrate the finite-sum bound, then insert the two mixed weighted estimates.
  have hi1 : Integrable (fun z : Plane => planeLaplacian (planeLaplacian f) z ^ 2 + 4 * (quadraticPotential z ^ 2 * planeLaplacian f z ^ 2)) volume :=
    hh.add (hj.const_mul 4)
  have hi2 : Integrable (fun z : Plane => planeLaplacian (planeLaplacian f) z ^ 2 + 4 * (quadraticPotential z ^ 2 * planeLaplacian f z ^ 2) +
      16 * (quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2))) volume :=
    hi1.add (hv.const_mul 16)
  have hi3 : Integrable (fun z : Plane => planeLaplacian (planeLaplacian f) z ^ 2 + 4 * (quadraticPotential z ^ 2 * planeLaplacian f z ^ 2) +
      16 * (quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) + 8 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2)) volume :=
    hi2.add (hw.const_mul 8)
  have hbound := integral_mono (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (oscillator (oscillator f))).1
    ((hi3.add (hf.const_mul 16)).const_mul 5) hpoint
  simp only [Pi.add_apply] at hbound
  rw [integral_const_mul, integral_add hi3 (hf.const_mul 16),
    integral_add hi2 (hw.const_mul 8), integral_add hi1 (hv.const_mul 16),
    integral_add hh (hj.const_mul 4), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).2] at hbound
  change _ ≤ 5 * ((∫ z : Plane, planeLaplacian (planeLaplacian f) z ^ 2) + 4 * j + 16 * v + 8 * w +
    16 * (∫ z : Plane, f z ^ 2)) at hbound
  change v ≤ C * (Schwartz.derivativeNormSq 4 f + w) at hgrad
  change j ≤ C * (Schwartz.derivativeNormSq 4 f + w) at hlap
  refine ⟨hw, ?_⟩
  change _ ≤ 5 * (42 + 20 * C) * (Schwartz.derivativeNormSq 4 f + w)
  nlinarith only [hbound, hfourth, hzero, hgrad, hlap, he0, hw0]

end HermiteSobolev
