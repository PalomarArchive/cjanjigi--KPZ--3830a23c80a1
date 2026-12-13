module

public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel
public import KPZHorizon.Frozen.OCY.PoissonHeat.PN
public import KPZHorizon.OCY.MildInduction
public import PathLaws.Polymer.SemiDiscrete.KernelAux

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `lem:L1conv_bd`: the prelimit kernel is nonnegative in every environment. -/
theorem scaled_ocy_kernel_nonneg (B : Environment) (γ : InverseTemperature)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    0 ≤ scaledOcyKernel B γ N p := by
  unfold scaledOcyKernel
  split
  · exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le
      (zSd_nonneg_provider B γ _ _))
  · exact le_rfl

/-- H `lem:L1conv_bd`: the kernel vanishes strictly beyond the moving cutoff. -/
theorem scaled_ocy_kernel_eq_zero (B : Environment) (γ : InverseTemperature)
    (N : ℕ+) (t y x : ℝ) (ht : 0 < t)
    (hx : t * Real.sqrt (N : ℝ) + y < x) :
    scaledOcyKernel B γ N ⟨(0, x, t, y), ht⟩ = 0 := by
  have hs : 0 < Real.sqrt (N : ℝ) := by positivity
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hgap : ¬ ocyBrownianCoordinate N 0 x ≤ ocyBrownianCoordinate N t y := by
    unfold ocyBrownianCoordinate
    have h := mul_lt_mul_of_pos_right hx hs
    simp only [add_mul, mul_assoc] at h
    nlinarith
  exact dite_eq_right hgap

/-- H `lem:L1conv_bd`, `Ygamexp`: the exact first moment is the Poisson kernel,
including equality at the moving boundary. -/
theorem scaled_ocy_kernel_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (N : ℕ+) (γ : InverseTemperature) (t y x : ℝ) (ht : 0 < t) :
    Integrable (fun ω => scaledOcyKernel (fun r => B r ω) γ N
      ⟨(0, x, t, y), ht⟩) P ∧
    (∫ ω, scaledOcyKernel (fun r => B r ω) γ N ⟨(0, x, t, y), ht⟩ ∂P) =
      pN N t y 0 x := by
  -- On the ordered branch apply the Brownian first-moment identity.
  by_cases hxy : ocyBrownianCoordinate N 0 x ≤ ocyBrownianCoordinate N t y
  · have h := integral_ySd_impl P B hBmeas hB hindep γ
      ⟨(⌊0 * (N : ℝ)⌋, ⌊t * (N : ℝ)⌋),
        Int.floor_le_floor (mul_le_mul_of_nonneg_right ht.le (by positivity))⟩
      ⟨(ocyBrownianCoordinate N 0 x, ocyBrownianCoordinate N t y), hxy⟩
    have he : ocyBrownianCoordinate N t y - ocyBrownianCoordinate N 0 x =
        (t - 0) * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x) := by
      unfold ocyBrownianCoordinate; ring
    simpa only [scaledOcyKernel, dite_eq_left hxy, integral_const_mul]
      using And.intro (h.1.const_mul (Real.sqrt (N : ℝ)))
        (show Real.sqrt (N : ℝ) * (∫ ω, ySd (fun r => B r ω) γ _ _ ∂P) =
          pN N t y 0 x by rw [h.2, he]; rfl)
  -- A negative horizontal gap is the zero branch of q as well as the kernel.
  · have hgap : (t - 0) * (N : ℝ) + Real.sqrt (N : ℝ) * (y - x) < 0 := by
      have hh := lt_of_not_ge hxy
      unfold ocyBrownianCoordinate at hh
      nlinarith
    have hq : pN N t y 0 x = 0 := by
      unfold pN PathLaws.Poisson.q
      rw [dite_eq_right (fun h => (not_le_of_gt hgap) h.2), mul_zero]
    simp only [scaledOcyKernel, dite_eq_right hxy, hq, integral_zero]
    exact ⟨integrable_const 0, trivial⟩

end KPZHorizon
