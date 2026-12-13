module

public import HermiteSobolev.Frozen.Hermite.Oscillator
public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Hermite.Ladder
public import HermiteSobolev.Hermite.PlaneSchwartz
public import HermiteSobolev.Hermite.SchwartzL2
public import HermiteSobolev.Hermite.TensorSchwartz

/-!
# Oscillator pairings

Coordinate integration by parts and addition of the one-dimensional Hermite
eigenvalues give the coefficient identity `eq:HermiteEV` in `sec:WNsetting`.
-/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap LineDeriv

/-- Integration by parts in the time coordinate on Schwartz tests (`sec:WNsetting`). -/
theorem integral_timeDeriv_mul (f g : Schwartz) :
    Integrable (fun z => timeDeriv f z * g z) volume ∧
    Integrable (fun z => f z * timeDeriv g z) volume ∧
    (∫ z, timeDeriv f z * g z) = -(∫ z, f z * timeDeriv g z) := by
  refine ⟨schwartz_integrable_product (timeDeriv f) g, schwartz_integrable_product f (timeDeriv g), ?_⟩
  have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := volume) f g (1, 0)
  change (∫ z, f z * timeDeriv g z) = -(∫ z, timeDeriv f z * g z) at h
  linarith only [h]

/-- Integration by parts in the space coordinate on Schwartz tests (`sec:WNsetting`). -/
theorem integral_spaceDeriv_mul (f g : Schwartz) :
    Integrable (fun z => spaceDeriv f z * g z) volume ∧
    Integrable (fun z => f z * spaceDeriv g z) volume ∧
    (∫ z, spaceDeriv f z * g z) = -(∫ z, f z * spaceDeriv g z) := by
  refine ⟨schwartz_integrable_product (spaceDeriv f) g, schwartz_integrable_product f (spaceDeriv g), ?_⟩
  have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := volume) f g (0, 1)
  change (∫ z, f z * spaceDeriv g z) = -(∫ z, spaceDeriv f z * g z) at h
  linarith only [h]

private theorem oscillator_apply (f : Schwartz) (z : Plane) :
    oscillator f z = -timeDeriv (timeDeriv f) z - spaceDeriv (spaceDeriv f) z +
      (z.1 ^ 2 + z.2 ^ 2) * f z := by
  simp only [oscillator, sub_apply, neg_apply,
    add_apply, SchwartzMap.smulLeftCLM_apply_apply (g := fun z : Plane => z.1 ^ 2 + z.2 ^ 2) ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth.pow 2 |>.add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth.pow 2)), smul_eq_mul]

/-- The oscillator is symmetric on Schwartz tests (`eq:HermiteEV`). -/
theorem integral_oscillator_mul (f g : Schwartz) :
    Integrable (fun z => oscillator f z * g z) volume ∧
    Integrable (fun z => f z * oscillator g z) volume ∧
    (∫ z, oscillator f z * g z) = ∫ z, f z * oscillator g z := by
  refine ⟨schwartz_integrable_product (oscillator f) g, schwartz_integrable_product f (oscillator g), ?_⟩
  -- Two integrations by parts transfer each second derivative.
  have ht : (∫ z, timeDeriv (timeDeriv f) z * g z) =
      ∫ z, f z * timeDeriv (timeDeriv g) z := by
    have h₁ := (integral_timeDeriv_mul (timeDeriv f) g).2.2
    have h₂ := (integral_timeDeriv_mul f (timeDeriv g)).2.2
    linarith only [h₁, h₂]
  have hx : (∫ z, spaceDeriv (spaceDeriv f) z * g z) =
      ∫ z, f z * spaceDeriv (spaceDeriv g) z := by
    have h₁ := (integral_spaceDeriv_mul (spaceDeriv f) g).2.2
    have h₂ := (integral_spaceDeriv_mul f (spaceDeriv g)).2.2
    linarith only [h₁, h₂]
  -- Multiplication by the real potential is symmetric pointwise.
  let P := SchwartzMap.smulLeftCLM ℝ (fun z : Plane => z.1 ^ 2 + z.2 ^ 2)
  have hp : (∫ z, P f z * g z) = ∫ z, f z * P g z := by
    apply integral_congr_ae
    filter_upwards [] with z
    have hgrowth : (fun z : Plane => z.1 ^ 2 + z.2 ^ 2).HasTemperateGrowth :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth.pow 2).add
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth.pow 2)
    dsimp [P]
    rw [SchwartzMap.smulLeftCLM_apply_apply hgrowth,
      SchwartzMap.smulLeftCLM_apply_apply hgrowth]
    simp only [smul_eq_mul]
    ring
  -- Integrability of Schwartz products justifies splitting the three terms.
  change (∫ z, (-timeDeriv (timeDeriv f) - spaceDeriv (spaceDeriv f) + P f) z * g z) =
    ∫ z, f z * (-timeDeriv (timeDeriv g) - spaceDeriv (spaceDeriv g) + P g) z
  simp only [add_apply, sub_apply, neg_apply, add_mul, sub_mul, neg_mul,
    mul_add, mul_sub, mul_neg]
  rw [integral_add (f := fun z => -(timeDeriv (timeDeriv f) z * g z) - spaceDeriv (spaceDeriv f) z * g z) ((schwartz_integrable_product _ _).neg.sub (schwartz_integrable_product _ _))
      (schwartz_integrable_product _ _),
    integral_sub (f := fun z => -(timeDeriv (timeDeriv f) z * g z)) (schwartz_integrable_product _ _).neg (schwartz_integrable_product _ _), integral_neg,
    integral_add (f := fun z => -(f z * timeDeriv (timeDeriv g) z) - f z * spaceDeriv (spaceDeriv g) z) ((schwartz_integrable_product _ _).neg.sub (schwartz_integrable_product _ _))
      (schwartz_integrable_product _ _),
    integral_sub (f := fun z => -(f z * timeDeriv (timeDeriv g) z)) (schwartz_integrable_product _ _).neg (schwartz_integrable_product _ _), integral_neg,
    ht, hx, hp]

/-- The Hermite coefficient of the oscillator has eigenvalue twice the total
index plus two (`eq:HermiteEV`). -/
theorem Hermite.oscillator_coefficient (f : Schwartz) (m n : ℕ) :
    Integrable (fun z => oscillator f z * planeHermite (m, n) z) volume ∧
    Integrable (fun z => f z * planeHermite (m, n) z) volume ∧
    (∫ z, oscillator f z * planeHermite (m, n) z) =
      2 * (1 + (m : ℝ) + (n : ℝ)) * ∫ z, f z * planeHermite (m, n) z := by
  -- Use the characterized plane representative, with its same pointwise values.
  obtain ⟨e, hep, _⟩ := Hermite.exists_unique_plane_schwartz (m, n)
  have he' (z : Plane) : e z = hermite m z.1 * hermite n z.2 := hep z
  have hm := contDiff_hermite m
  have hn := contDiff_hermite n
  have dm := hm.differentiable (by simp)
  have dn := hn.differentiable (by simp)
  -- Differentiate the tensor twice in each coordinate.
  have ht (z : Plane) : timeDeriv e z = deriv (hermite m) z.1 * hermite n z.2 := by
    change fderiv ℝ e z (1, 0) = _
    simpa only [one_mul, zero_mul, zero_add, add_zero] using
      fderiv_tensor e _ _ he' dm dn (1, 0) z
  have hx (z : Plane) : spaceDeriv e z = hermite m z.1 * deriv (hermite n) z.2 := by
    change fderiv ℝ e z (0, 1) = _
    simpa only [one_mul, zero_mul, zero_add, add_zero] using
      fderiv_tensor e _ _ he' dm dn (0, 1) z
  have htt (z : Plane) : timeDeriv (timeDeriv e) z =
      deriv (deriv (hermite m)) z.1 * hermite n z.2 := by
    change fderiv ℝ (timeDeriv e) z (1, 0) = _
    simpa only [one_mul, zero_mul, zero_add, add_zero] using
      fderiv_tensor (timeDeriv e) _ _ ht
        ((hm.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).differentiable_deriv_two)
        dn (1, 0) z
  have hxx (z : Plane) : spaceDeriv (spaceDeriv e) z =
      hermite m z.1 * deriv (deriv (hermite n)) z.2 := by
    change fderiv ℝ (spaceDeriv e) z (0, 1) = _
    simpa only [one_mul, zero_mul, zero_add, add_zero] using
      fderiv_tensor (spaceDeriv e) _ _ hx dm
        ((hn.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).differentiable_deriv_two)
        (0, 1) z
  -- The two one-dimensional eigenvalues add to the plane eigenvalue.
  have hEV := Hermite.ladder.2.2.2
  have heigen (z : Plane) : oscillator e z =
      2 * (1 + (m : ℝ) + (n : ℝ)) * e z := by
    rw [oscillator_apply, htt, hxx, he']
    have hmt := hEV m z.1
    have hnx := hEV n z.2
    linear_combination hermite n z.2 * hmt + hermite m z.1 * hnx
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← hep] using schwartz_integrable_product (oscillator f) e
  · simpa only [← hep] using schwartz_integrable_product f e
  · simp only [← hep]
    rw [(integral_oscillator_mul f e).2.2]
    simp_rw [heigen]
    rw [show (fun z => f z * (2 * (1 + (m : ℝ) + (n : ℝ)) * e z)) =
      (fun z => (2 * (1 + (m : ℝ) + (n : ℝ))) * (f z * e z)) by
        funext z; ring, integral_const_mul]

/-- The oscillator coefficient identity of `eq:HermiteEV`. -/
theorem oscillator_hermite_coefficient_provider (f : Schwartz) (m n : ℕ) :
    Integrable (fun z => oscillator f z * planeHermite (m, n) z) volume ∧
    Integrable (fun z => f z * planeHermite (m, n) z) volume ∧
    (∫ z, oscillator f z * planeHermite (m, n) z) =
      2 * (1 + (m : ℝ) + (n : ℝ)) * ∫ z, f z * planeHermite (m, n) z :=
  Hermite.oscillator_coefficient f m n

end HermiteSobolev
