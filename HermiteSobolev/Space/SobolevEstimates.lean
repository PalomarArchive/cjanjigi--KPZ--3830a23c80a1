module

public import HermiteSobolev.Space.SchwartzCalculus

/-!
# Finite estimates for the weighted Sobolev bounds

Polynomial comparison and the finite derivative sum control the coordinate
Laplacian and its second iterate in `eq:SobWe`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HermiteSobolev

/-- The fourth potential power is bounded by eight times the coordinate eighth powers (`eq:SobWe`). -/
theorem quadraticPotential_pow_four_le (z : Plane) : quadraticPotential z ^ 4 ≤ 8 * (z.1 ^ 8 + z.2 ^ 8) := by
  -- Square the two-coordinate Cauchy–Schwarz bound.
  have h : quadraticPotential z ^ 2 ≤ 2 * (z.1 ^ 4 + z.2 ^ 4) := by
    dsimp only [quadraticPotential]
    nlinarith only [sq_nonneg (z.1 ^ 2 - z.2 ^ 2)]
  calc
    quadraticPotential z ^ 4 = (quadraticPotential z ^ 2) ^ 2 := by ring
    _ ≤ (2 * (z.1 ^ 4 + z.2 ^ 4)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h 2
    _ ≤ 8 * (z.1 ^ 8 + z.2 ^ 8) := by
      nlinarith only [sq_nonneg (z.1 ^ 4 - z.2 ^ 4)]

/-- Each included derivative square is integrable and bounded by the finite derivative sum (`eq:SobWe`). -/
theorem partialDeriv_integral_sq_le (f : Schwartz) (α : ℕ × ℕ) (hα : α ∈ sobolevMultiIndices) :
    Integrable (fun z : Plane => partialDeriv α f z ^ 2) volume ∧
      (∫ z : Plane, partialDeriv α f z ^ 2) ≤ Schwartz.derivativeNormSq 4 f := by
  refine ⟨(schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1, ?_⟩
  rw [(schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).2]
  exact Schwartz.norm_sq_partialDeriv_le_derivativeNormSq 4 f α
    ((mem_derivativeMultiIndices 4 α).mp (by simpa only [derivativeMultiIndices_four] using hα))

private theorem time_add (f g : Schwartz) :
    timeDeriv (f + g) = timeDeriv f + timeDeriv g :=
  LineDeriv.lineDerivOp_add ((1, 0) : Plane) f g

private theorem space_add (f g : Schwartz) :
    spaceDeriv (f + g) = spaceDeriv f + spaceDeriv g :=
  LineDeriv.lineDerivOp_add ((0, 1) : Plane) f g

/-- The second Laplacian iterate expands into the three fourth-order derivatives (`eq:SobWe`). -/
theorem planeLaplacian_sq (f : Schwartz) : planeLaplacian (planeLaplacian f) =
    partialDeriv (4, 0) f + (2 : ℝ) • partialDeriv (2, 2) f + partialDeriv (0, 4) f := by
  -- Commute the coordinate second derivatives before collecting the mixed term.
  have hcomm : Function.Commute timeDeriv spaceDeriv := timeDeriv_comp_spaceDeriv
  have h := hcomm.iterate_iterate 2 2 f
  change timeDeriv (timeDeriv (spaceDeriv (spaceDeriv f))) =
    spaceDeriv (spaceDeriv (timeDeriv (timeDeriv f))) at h
  simp only [planeLaplacian, time_add, space_add]
  rw [← h]
  change timeDeriv (timeDeriv (timeDeriv (timeDeriv f))) +
    timeDeriv (timeDeriv (spaceDeriv (spaceDeriv f))) +
    (timeDeriv (timeDeriv (spaceDeriv (spaceDeriv f))) +
      spaceDeriv (spaceDeriv (spaceDeriv (spaceDeriv f)))) = _
  change _ = timeDeriv (timeDeriv (timeDeriv (timeDeriv f))) +
    (2 : ℝ) • timeDeriv (timeDeriv (spaceDeriv (spaceDeriv f))) +
      spaceDeriv (spaceDeriv (spaceDeriv (spaceDeriv f)))
  module

/-- The Laplacian and its second iterate have integrable squares bounded by factors four and eighteen (`eq:SobWe`). -/
theorem planeLaplacian_integral_sq_bounds (f : Schwartz) :
    Integrable (fun z : Plane => planeLaplacian f z ^ 2) volume ∧
    Integrable (fun z : Plane => planeLaplacian (planeLaplacian f) z ^ 2) volume ∧
    (∫ z : Plane, planeLaplacian f z ^ 2) ≤ 4 * Schwartz.derivativeNormSq 4 f ∧
      (∫ z : Plane, planeLaplacian (planeLaplacian f) z ^ 2) ≤ 18 * Schwartz.derivativeNormSq 4 f := by
  -- Bound the second and fourth coordinate derivatives by their common finite sum.
  have hb (α : ℕ × ℕ) (hα : α ∈ sobolevMultiIndices) := (partialDeriv_integral_sq_le f α hα).2
  have htt := hb (2, 0) (by decide)
  have hxx := hb (0, 2) (by decide)
  have htttt := hb (4, 0) (by decide)
  have httxx := hb (2, 2) (by decide)
  have hxxxx := hb (0, 4) (by decide)
  refine ⟨(schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1, (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1, ?_, ?_⟩
  · have h := integral_mono (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (planeLaplacian f)).1
      (((schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (partialDeriv (2, 0) f)).1.add
        (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (partialDeriv (0, 2) f)).1).const_mul 2)
      (fun z => show planeLaplacian f z ^ 2 ≤ 2 * (partialDeriv (2, 0) f z ^ 2 +
        partialDeriv (0, 2) f z ^ 2) from by
          change (timeDeriv (timeDeriv f) z + spaceDeriv (spaceDeriv f) z) ^ 2 ≤
            2 * (timeDeriv (timeDeriv f) z ^ 2 + spaceDeriv (spaceDeriv f) z ^ 2)
          nlinarith only [sq_nonneg (timeDeriv (timeDeriv f) z - spaceDeriv (spaceDeriv f) z)])
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_add (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1
      (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1] at h
    linarith only [h, htt, hxx]
  · have h := integral_mono (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (planeLaplacian (planeLaplacian f))).1
      ((((schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (partialDeriv (4, 0) f)).1.add
        (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (partialDeriv (2, 2) f)).1).add
          (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) (partialDeriv (0, 4) f)).1).const_mul 6)
      (fun z => show planeLaplacian (planeLaplacian f) z ^ 2 ≤ 6 * (partialDeriv (4, 0) f z ^ 2 +
        partialDeriv (2, 2) f z ^ 2 + partialDeriv (0, 4) f z ^ 2) from by
          rw [planeLaplacian_sq]
          simp only [add_apply, smul_apply, smul_eq_mul]
          nlinarith only [sq_nonneg (2 * partialDeriv (4, 0) f z - partialDeriv (2, 2) f z),
            sq_nonneg (partialDeriv (4, 0) f z - partialDeriv (0, 4) f z),
            sq_nonneg (partialDeriv (2, 2) f z - 2 * partialDeriv (0, 4) f z)])
    simp only [Pi.add_apply] at h
    have hi : Integrable (fun z : Plane => partialDeriv (4, 0) f z ^ 2 +
        partialDeriv (2, 2) f z ^ 2) volume :=
      (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1.add (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1
    rw [integral_const_mul, integral_add hi (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1,
      integral_add (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1 (schwartz_integrable_sq_and_integral_eq_norm_sq (μ := volume) _).1] at h
    linarith only [h, htttt, httxx, hxxxx]

end HermiteSobolev
