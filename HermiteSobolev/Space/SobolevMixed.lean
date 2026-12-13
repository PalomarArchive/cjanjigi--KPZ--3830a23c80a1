module

public import HermiteSobolev.Space.IntegrationByParts
public import HermiteSobolev.Space.SobolevEstimates

/-!
# Mixed weighted derivative bounds

The two coordinate integration-by-parts identities control the weighted
gradient and the weighted sum of the second coordinate derivatives. Pointwise
Cauchy–Schwarz and Young inequalities absorb the latter mixed term. These are
the mixed estimates in the upper bound of `eq:SobWe`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HermiteSobolev

private theorem q_square_le (z : Plane) : quadraticPotential z ^ 2 ≤ 1 + 8 * (z.1 ^ 8 + z.2 ^ 8) := by
  have h : quadraticPotential z ^ 2 ≤ 1 + quadraticPotential z ^ 4 := by
    nlinarith only [sq_nonneg (quadraticPotential z ^ 2 - 1), sq_nonneg (quadraticPotential z ^ 2)]
  linarith only [h, quadraticPotential_pow_four_le z]

private theorem mixed_young (z : Plane) (a b c d e : ℝ) :
    quadraticPotential z ^ 2 * a * e - 8 * (quadraticPotential z * (z.1 * b + z.2 * c) * d) - 16 * (quadraticPotential z * a * d) ≤
      (8 * ((z.1 ^ 8 + z.2 ^ 8) * a ^ 2) + e ^ 2) / 2 +
        64 * (quadraticPotential z * (b ^ 2 + c ^ 2)) + 256 * a ^ 2 + (1 / 2 : ℝ) * (quadraticPotential z ^ 2 * d ^ 2) := by
  -- Cauchy–Schwarz for the coordinate dot product, followed by Young absorption.
  have hdot : (z.1 * b + z.2 * c) ^ 2 ≤ quadraticPotential z * (b ^ 2 + c ^ 2) := by
    dsimp only [quadraticPotential]
    nlinarith only [sq_nonneg (z.1 * c - z.2 * b)]
  have hw := mul_le_mul_of_nonneg_right (quadraticPotential_pow_four_le z) (sq_nonneg a)
  nlinarith only [hw, hdot, sq_nonneg (quadraticPotential z ^ 2 * a - e),
    sq_nonneg (8 * (z.1 * b + z.2 * c) + quadraticPotential z * d / 2),
    sq_nonneg (16 * a + quadraticPotential z * d / 2)]

/-- A single positive constant controls both mixed weighted derivative terms
by the derivatives through order four and the eighth moments in `eq:SobWe`. -/
theorem mixed_weighted_derivative_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Schwartz,
      Integrable (fun z : Plane => (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) volume ∧
      Integrable (fun z : Plane =>
        (z.1 ^ 2 + z.2 ^ 2) * ((timeDeriv f z) ^ 2 + (spaceDeriv f z) ^ 2)) volume ∧
      Integrable (fun z : Plane =>
        (z.1 ^ 2 + z.2 ^ 2) ^ 2 *
          (timeDeriv (timeDeriv f) z + spaceDeriv (spaceDeriv f) z) ^ 2) volume ∧
      (∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) *
          ((timeDeriv f z) ^ 2 + (spaceDeriv f z) ^ 2)) ≤
        C * ((∑ α ∈ sobolevMultiIndices, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2) +
          ∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) ∧
      (∫ z : Plane, (z.1 ^ 2 + z.2 ^ 2) ^ 2 *
          (timeDeriv (timeDeriv f) z + spaceDeriv (spaceDeriv f) z) ^ 2) ≤
        C * ((∑ α ∈ sobolevMultiIndices, ‖(partialDeriv α f).toLp 2 volume‖ ^ 2) +
          ∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) := by
  refine ⟨2000, by norm_num, fun f => ?_⟩
  let g := planeLaplacian f
  let h := planeLaplacian g
  let w := ∫ z : Plane, (z.1 ^ 8 + z.2 ^ 8) * f z ^ 2
  let v := ∫ z : Plane, quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)
  let j := ∫ z : Plane, quadraticPotential z ^ 2 * g z ^ 2
  have hw := Schwartz.integrable_weight f
  obtain ⟨hv, hp, hf, hgrad⟩ := weighted_gradient_ibp f
  obtain ⟨hj, ha, hb, hc, hlap⟩ := weighted_laplacian_ibp f
  -- Fold the integrability witnesses to the same named functions used below.
  change Integrable (fun z : Plane => quadraticPotential z *
    (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) volume at hv
  change Integrable (fun z : Plane => quadraticPotential z ^ 2 * g z ^ 2) volume at hj
  change Integrable (fun z : Plane => quadraticPotential z ^ 2 * f z * h z) volume at ha
  change Integrable (fun z : Plane => quadraticPotential z *
    (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) * g z) volume at hb
  change Integrable (fun z : Plane => quadraticPotential z * f z * g z) volume at hc
  change j = (∫ z : Plane, quadraticPotential z ^ 2 * f z * h z) -
    8 * (∫ z : Plane, quadraticPotential z *
      (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) * g z) -
    16 * ∫ z : Plane, quadraticPotential z * f z * g z at hlap
  have hg := (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) g).1
  have hh := (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) h).1
  have hzero := (partialDeriv_integral_sq_le f (0, 0) (by decide)).2
  change (∫ z : Plane, f z ^ 2) ≤ Schwartz.derivativeNormSq 4 f at hzero
  obtain ⟨_, _, hsecond, hfourth⟩ := planeLaplacian_integral_sq_bounds f
  have he0 : 0 ≤ Schwartz.derivativeNormSq 4 f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hw0 : 0 ≤ w := integral_nonneg (fun z => mul_nonneg
    (add_nonneg (by positivity) (by positivity)) (sq_nonneg _))
  -- The first integration-by-parts identity and Young's inequality bound the gradient.
  have hfirst := integral_mono hp.neg
    (((hf.add (hw.const_mul 8)).add hg).div_const 2) (fun z =>
      show -(quadraticPotential z * f z * g z) ≤ (f z ^ 2 + 8 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) + g z ^ 2) / 2 from by
        have hq := mul_le_mul_of_nonneg_right (q_square_le z) (sq_nonneg (f z))
        nlinarith only [hq, sq_nonneg (quadraticPotential z * f z + g z)])
  simp only [Pi.neg_apply, Pi.add_apply] at hfirst
  have hsum : Integrable (fun z => f z ^ 2 + 8 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2)) volume :=
    hf.add (hw.const_mul 8)
  rw [integral_neg, integral_div, integral_add hsum hg,
    integral_add hf (hw.const_mul 8), integral_const_mul] at hfirst
  have hgradient : v ≤ 10 * (Schwartz.derivativeNormSq 4 f + w) := by
    change v = -(∫ z : Plane, quadraticPotential z * f z * g z) + 2 * ∫ z : Plane, f z ^ 2 at hgrad
    change -(∫ z : Plane, quadraticPotential z * f z * g z) ≤
      ((∫ z : Plane, f z ^ 2) + 8 * w + ∫ z : Plane, g z ^ 2) / 2 at hfirst
    change (∫ z : Plane, g z ^ 2) ≤ 4 * Schwartz.derivativeNormSq 4 f at hsecond
    linarith only [hgrad, hfirst, hzero, hsecond, he0, hw0]
  -- The twice-integrated identity bounds the second mixed term and absorbs half of it.
  have hi0 : Integrable (fun z => 8 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) + h z ^ 2) volume :=
    (hw.const_mul 8).add hh
  have hi1 : Integrable (fun z => (8 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) + h z ^ 2) / 2 +
      64 * (quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2))) volume :=
    hi0.div_const 2 |>.add (hv.const_mul 64)
  have hi2 : Integrable (fun z => (8 * ((z.1 ^ 8 + z.2 ^ 8) * f z ^ 2) + h z ^ 2) / 2 +
      64 * (quadraticPotential z * (timeDeriv f z ^ 2 + spaceDeriv f z ^ 2)) + 256 * f z ^ 2) volume :=
    hi1.add (hf.const_mul 256)
  have hleft : Integrable (fun z : Plane => quadraticPotential z ^ 2 * f z * h z -
      8 * (quadraticPotential z * (z.1 * timeDeriv f z + z.2 * spaceDeriv f z) * g z)) volume :=
    ha.sub (hb.const_mul 8)
  have hwhole := integral_mono (hleft.sub (hc.const_mul 16))
    (hi2.add (hj.const_mul (1 / 2 : ℝ)))
    (fun z => mixed_young z (f z) (timeDeriv f z) (spaceDeriv f z) (g z) (h z))
  simp only [Pi.sub_apply, Pi.add_apply] at hwhole
  rw [integral_sub hleft (hc.const_mul 16),
    integral_sub ha (hb.const_mul 8), integral_const_mul, integral_const_mul,
    integral_add hi2 (hj.const_mul (1 / 2 : ℝ)),
    integral_add hi1 (hf.const_mul 256),
    integral_add (hi0.div_const 2) (hv.const_mul 64),
    integral_div, integral_add (hw.const_mul 8) hh,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hwhole
  have h_weighted_laplacian_bound : j ≤ 2000 * (Schwartz.derivativeNormSq 4 f + w) := by
    rw [← hlap] at hwhole
    change j ≤ (8 * w + (∫ z : Plane, h z ^ 2)) / 2 + 64 * v +
      256 * (∫ z : Plane, f z ^ 2) + (1 / 2 : ℝ) * j at hwhole
    change (∫ z : Plane, h z ^ 2) ≤ 18 * Schwartz.derivativeNormSq 4 f at hfourth
    linarith only [hwhole, hgradient, hfourth, hzero, he0, hw0]
  refine ⟨hw, hv, hj, ?_, h_weighted_laplacian_bound⟩
  change v ≤ 2000 * (Schwartz.derivativeNormSq 4 f + w)
  exact hgradient.trans (mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg he0 hw0))

end HermiteSobolev
