module

public import HermiteSobolev.Space.SchwartzCalculus

/-!
# Coordinate integration by parts for weighted Sobolev estimates

The coordinate derivatives are used throughout, since the product plane has the
sup norm. Schwartz integration by parts and the polynomial product rule give
the two weighted identities used for the upper bound in `eq:SobWe`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped LineDeriv

namespace HermiteSobolev

private abbrev D (v : Plane) (f : Schwartz) : Schwartz := LineDeriv.lineDerivOp v f
private abbrev W (p : Plane → ℝ) (f : Schwartz) : Schwartz :=
  SchwartzMap.smulLeftCLM ℝ p f
private abbrev P (f g : Schwartz) : ℝ := inner ℝ (f.toLp 2 volume) (g.toLp 2 volume)
private theorem d_time (f : Schwartz) : D (1, 0) f = timeDeriv f := rfl
private theorem d_space (f : Schwartz) : D (0, 1) f = spaceDeriv f := rfl

/-- Products of Schwartz functions are integrable, as needed in `eq:SobWe`. -/
theorem schwartz_integrable_mul (f g : Schwartz) :
    Integrable (fun z : Plane => f z * g z) volume :=
  schwartz_integrable_product f g

/-- Polynomially weighted Schwartz pairings are integrable in `eq:SobWe`. -/
theorem schwartz_integrable_weight_mul (p : Plane → ℝ) (hp : p.HasTemperateGrowth)
    (f g : Schwartz) : Integrable (fun z : Plane => p z * f z * g z) volume := by
  exact schwartz_integrable_weight_product p hp f g

/-- The squared Schwartz `L²` norm is its square integral (`eq:SobWe`). -/
theorem schwartz_integral_sq (f : Schwartz) :
    Integrable (fun z : Plane => f z ^ 2) volume ∧
      (∫ z : Plane, f z ^ 2) = ‖f.toLp 2 volume‖ ^ 2 := by
  exact schwartz_integrable_sq_and_integral_eq_norm_sq f

private theorem p_integral (f g : Schwartz) :
    Integrable (fun z : Plane => f z * g z) volume ∧
      P f g = ∫ z : Plane, f z * g z :=
  schwartz_inner_toLp_eq_integral f g

private theorem d_add (v : Plane) (f g : Schwartz) : D v (f + g) = D v f + D v g :=
  LineDeriv.lineDerivOp_add v f g

private theorem p_add_left (f g h : Schwartz) : P (f + g) h = P f h + P g h := by
  rw [(p_integral _ _).2, (p_integral _ _).2, (p_integral _ _).2]
  simp only [add_apply, add_mul]
  exact integral_add (schwartz_integrable_product _ _) (schwartz_integrable_product _ _)

private theorem p_add_right (f g h : Schwartz) : P f (g + h) = P f g + P f h := by
  rw [(p_integral _ _).2, (p_integral _ _).2, (p_integral _ _).2]
  simp only [add_apply, mul_add]
  exact integral_add (schwartz_integrable_product _ _) (schwartz_integrable_product _ _)

private theorem p_smul_left (c : ℝ) (f g : Schwartz) : P (c • f) g = c * P f g := by
  rw [(p_integral _ _).2, (p_integral _ _).2]
  simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem p_weight (p : Plane → ℝ) (hp : p.HasTemperateGrowth) (f g : Schwartz) :
    Integrable (fun z : Plane => p z * f z * g z) volume ∧
      P (W p f) g = ∫ z : Plane, p z * f z * g z := by
  refine ⟨schwartz_integrable_weight_mul p hp f g, ?_⟩
  rw [(p_integral _ _).2]
  simp only [SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul]

private theorem p_d (v : Plane) (f g : Schwartz) : P f (D v g) = -P (D v f) g := by
  rw [(p_integral _ _).2, (p_integral _ _).2]
  exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g v

private theorem p_l (f g : Schwartz) : P (planeLaplacian f) g = P f (planeLaplacian g) := by
  simp only [planeLaplacian, p_add_left, p_add_right]
  have ht := p_d (1, 0) f (D (1, 0) g)
  have ht' := p_d (1, 0) (D (1, 0) f) g
  have hx := p_d (0, 1) f (D (0, 1) g)
  have hx' := p_d (0, 1) (D (0, 1) f) g
  change P (D (1, 0) (D (1, 0) f)) g + P (D (0, 1) (D (0, 1) f)) g =
    P f (D (1, 0) (D (1, 0) g)) + P f (D (0, 1) (D (0, 1) g))
  linarith only [ht, ht', hx, hx']

private theorem p_weight_swap (p : Plane → ℝ) (hp : p.HasTemperateGrowth)
    (f g : Schwartz) : P (W p f) g = P (W p g) f := by
  rw [(p_weight p hp _ _).2, (p_weight p hp _ _).2]
  congr 1
  ext z
  ring

private abbrev V (isTime : Bool) : Plane := if isTime then (1, 0) else (0, 1)
private abbrev X (isTime : Bool) (z : Plane) : ℝ := if isTime then z.1 else z.2

@[fun_prop] private theorem growth_X (isTime : Bool) : (X isTime).HasTemperateGrowth := by
  cases isTime
  · exact hasTemperateGrowth_snd
  · exact hasTemperateGrowth_fst

private theorem d_X (isTime : Bool) (f : Schwartz) :
    D (V isTime) (W (X isTime) f) = W (X isTime) (D (V isTime) f) + f :=
  lineDeriv_coordinate_mul isTime f

private theorem d_weight_Q (isTime : Bool) (f : Schwartz) :
    D (V isTime) (W quadraticPotential f) =
      W quadraticPotential (D (V isTime) f) + (2 : ℝ) • W (X isTime) f :=
  lineDeriv_quadraticPotential_mul isTime f

private theorem l_weight_Qsq (f : Schwartz) :
    planeLaplacian (W (fun z => quadraticPotential z ^ 2) f) = W (fun z => quadraticPotential z ^ 2) (planeLaplacian f) +
      (8 : ℝ) • (W (fun z => quadraticPotential z * z.1) (timeDeriv f) +
        W (fun z => quadraticPotential z * z.2) (spaceDeriv f)) + (16 : ℝ) • W quadraticPotential f := by
  have hfirst (isTime : Bool) (g : Schwartz) :
      D (V isTime) (W (fun z => quadraticPotential z ^ 2) g) =
        W (fun z => quadraticPotential z ^ 2) (D (V isTime) g) + W (fun z => 4 * quadraticPotential z * X isTime z) g := by
    apply lineDeriv_smulLeftCLM _ _ _ (by fun_prop)
      (by fun_prop)
    intro z
    rw [fderiv_quadraticPotential_sq]
    cases isTime <;> simp only [V, X, Bool.false_eq_true, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]
  have hsecond (isTime : Bool) (g : Schwartz) :
      D (V isTime) (W (fun z => 4 * quadraticPotential z * X isTime z) g) =
        W (fun z => 4 * quadraticPotential z * X isTime z) (D (V isTime) g) +
          W (fun z => 8 * X isTime z ^ 2 + 4 * quadraticPotential z) g := by
    apply lineDeriv_smulLeftCLM _ _ _ (by fun_prop) (by fun_prop)
    intro z
    rw [fderiv_quadraticPotential_coordinate]
    cases isTime <;> simp only [V, X, Bool.false_eq_true, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, pow_two] <;> ring
  have htwice (isTime : Bool) :
      D (V isTime) (D (V isTime) (W (fun z => quadraticPotential z ^ 2) f)) =
        W (fun z => quadraticPotential z ^ 2) (D (V isTime) (D (V isTime) f)) +
          (2 : ℝ) • W (fun z => 4 * quadraticPotential z * X isTime z) (D (V isTime) f) +
            W (fun z => 8 * X isTime z ^ 2 + 4 * quadraticPotential z) f := by
    rw [hfirst, d_add, hfirst, hsecond]
    module
  ext z
  change D (V true) (D (V true) (W (fun z => quadraticPotential z ^ 2) f)) z +
    D (V false) (D (V false) (W (fun z => quadraticPotential z ^ 2) f)) z = _
  rw [htwice, htwice]
  simp (disch := fun_prop) only [X, V, planeLaplacian, ↓reduceIte, Bool.false_eq_true,
    add_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply, smul_eq_mul]
  simp only [d_time, d_space, quadraticPotential]
  ring

/-- The weighted gradient is integrable in the upper bound of `eq:SobWe`. -/
theorem schwartz_integrable_weighted_gradient (f : Schwartz) :
    Integrable (fun z : Plane => (z.1 ^ 2 + z.2 ^ 2) *
      (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) volume := by
  convert (schwartz_integrable_weight_mul quadraticPotential (by fun_prop) (timeDeriv f) (timeDeriv f)).add
    (schwartz_integrable_weight_mul quadraticPotential (by fun_prop) (spaceDeriv f) (spaceDeriv f)) using 1
  ext z
  dsimp only [quadraticPotential, Pi.add_apply]
  ring

/-- Coordinate integration by parts gives the weighted gradient identity in `eq:SobWe`. -/
theorem weighted_gradient_ibp (f : Schwartz) :
    Integrable (fun z : Plane => (z.1 ^ 2 + z.2 ^ 2) *
      (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) volume ∧
    Integrable (fun z : Plane => (z.1 ^ 2 + z.2 ^ 2) * f z *
      (timeDeriv (timeDeriv f) z + spaceDeriv (spaceDeriv f) z)) volume ∧
    Integrable (fun z : Plane => f z ^ 2) volume ∧
    (∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) *
      (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) =
      -(∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) * f z *
        (timeDeriv (timeDeriv f) z + spaceDeriv (spaceDeriv f) z)) +
        2 * ∫ z : Plane, f z ^ 2 := by
  refine ⟨schwartz_integrable_weighted_gradient f,
    schwartz_integrable_weight_mul quadraticPotential (by fun_prop) f (planeLaplacian f),
    (schwartz_integral_sq f).1, ?_⟩
  -- Remove the coordinate cross terms by one more integration by parts.
  have hcross (isTime : Bool) : 2 * P (W (X isTime) f) (D (V isTime) f) = -P f f := by
    have h := p_d (V isTime) (W (X isTime) f) f
    rw [d_X, p_add_left, p_weight_swap _ (growth_X isTime) (D (V isTime) f) f] at h
    linarith only [h]
  have hcoord (isTime : Bool) :
      P (W quadraticPotential (D (V isTime) f)) (D (V isTime) f) =
        -P (W quadraticPotential f) (D (V isTime) (D (V isTime) f)) + P f f := by
    have h := p_d (V isTime) (W quadraticPotential f) (D (V isTime) f)
    rw [d_weight_Q, p_add_left, p_smul_left] at h
    linarith only [h, hcross isTime]
  have hsum := congrArg₂ (· + ·) (hcoord true) (hcoord false)
  have hg : (∫ z : Plane, quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) =
      P (W quadraticPotential (timeDeriv f)) (timeDeriv f) +
        P (W quadraticPotential (spaceDeriv f)) (spaceDeriv f) := by
    rw [(p_weight _ (by fun_prop) _ _).2, (p_weight _ (by fun_prop) _ _).2, ← integral_add
      (schwartz_integrable_weight_mul quadraticPotential (by fun_prop) _ _)
      (schwartz_integrable_weight_mul quadraticPotential (by fun_prop) _ _)]
    congr 1
    ext z
    ring
  change (∫ z : Plane, quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) = _
  rw [hg]
  have hl := p_add_right (W quadraticPotential f) (timeDeriv (timeDeriv f)) (spaceDeriv (spaceDeriv f))
  rw [(p_weight _ (by fun_prop) _ _).2] at hl
  change _ = -(∫ z : Plane, quadraticPotential z * f z * planeLaplacian f z) + 2 * ∫ z : Plane, f z ^ 2
  have hff : P f f = ∫ z : Plane, f z ^ 2 := by
    rw [(p_integral _ _).2]
    simp only [pow_two]
  change P (W quadraticPotential (timeDeriv f)) (timeDeriv f) + P (W quadraticPotential (spaceDeriv f)) (spaceDeriv f) =
    (-P (W quadraticPotential f) (timeDeriv (timeDeriv f)) + P f f) +
      (-P (W quadraticPotential f) (spaceDeriv (spaceDeriv f)) + P f f) at hsum
  rw [hff] at hsum
  change (∫ z : Plane, quadraticPotential z * f z * planeLaplacian f z) = _ at hl
  linarith only [hsum, hl]

/-- Two coordinate integrations by parts give the weighted Laplacian identity
used to absorb the second mixed term in `eq:SobWe`. -/
theorem weighted_laplacian_ibp (f : Schwartz) :
    let g := timeDeriv (timeDeriv f) + spaceDeriv (spaceDeriv f)
    let h := timeDeriv (timeDeriv g) + spaceDeriv (spaceDeriv g)
    Integrable (fun z : Plane => (z.1 ^ 2 + z.2 ^ 2) ^ 2 * g z ^ 2) volume ∧
    Integrable (fun z : Plane => (z.1 ^ 2 + z.2 ^ 2) ^ 2 * f z * h z) volume ∧
    Integrable (fun z : Plane => (z.1 ^ 2 + z.2 ^ 2) *
      (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) * g z) volume ∧
    Integrable (fun z : Plane => (z.1 ^ 2 + z.2 ^ 2) * f z * g z) volume ∧
    (∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) ^ 2 * g z ^ 2) =
      (∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) ^ 2 * f z * h z) -
        8 * (∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) *
          (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) * g z) -
        16 * ∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) * f z * g z := by
  let g := planeLaplacian f
  let h := planeLaplacian g
  have hi := schwartz_integrable_weight_mul (fun z => quadraticPotential z ^ 2) (by fun_prop) g g
  have hj := schwartz_integrable_weight_mul (fun z => quadraticPotential z ^ 2) (by fun_prop) f h
  have ht := schwartz_integrable_weight_mul (fun z => quadraticPotential z * z.1) (by fun_prop)
    (timeDeriv f) g
  have hx := schwartz_integrable_weight_mul (fun z => quadraticPotential z * z.2) (by fun_prop)
    (spaceDeriv f) g
  have hk : Integrable (fun z => quadraticPotential z * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) *
      g z) volume := by
    convert ht.add hx using 1
    ext z
    dsimp only [Pi.add_apply]
    ring
  refine ⟨by simpa only [g, planeLaplacian, quadraticPotential, pow_two, mul_assoc] using hi, hj, hk,
    schwartz_integrable_weight_mul quadraticPotential (by fun_prop) f g, ?_⟩
  -- Move both second derivatives, and then expand the polynomial product rule.
  have hparts := p_l (W (fun z => quadraticPotential z ^ 2) f) g
  rw [l_weight_Qsq, p_add_left, p_add_left, p_smul_left, p_add_left,
    p_smul_left] at hparts
  have hgrad :
      P (W (fun z => quadraticPotential z * z.1) (timeDeriv f)) g +
        P (W (fun z => quadraticPotential z * z.2) (spaceDeriv f)) g =
          ∫ z : Plane, quadraticPotential z * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) * g z := by
    rw [(p_weight _ (by fun_prop) _ _).2, (p_weight _ (by fun_prop) _ _).2,
      ← integral_add ht hx]
    congr 1
    ext z
    ring
  rw [hgrad, (p_weight _ (by fun_prop) _ _).2, (p_weight _ (by fun_prop) _ _).2,
    (p_weight _ (by fun_prop) _ _).2] at hparts
  have hsquare : (∫ z : Plane, quadraticPotential z ^ 2 * g z * g z) =
      ∫ z : Plane, quadraticPotential z ^ 2 * g z ^ 2 := by simp only [pow_two, mul_assoc]
  change (∫ z : Plane, quadraticPotential z ^ 2 * planeLaplacian f z * g z) + _ + _ = _ at hparts
  change (∫ z : Plane, quadraticPotential z ^ 2 * g z * g z) + _ + _ = _ at hparts
  rw [hsquare] at hparts
  change (∫ z : Plane, quadraticPotential z ^ 2 * g z ^ 2) =
    (∫ z : Plane, quadraticPotential z ^ 2 * f z * h z) -
      8 * (∫ z : Plane, quadraticPotential z * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) * g z) -
      16 * ∫ z : Plane, quadraticPotential z * f z * g z
  linarith only [hparts]

end HermiteSobolev
