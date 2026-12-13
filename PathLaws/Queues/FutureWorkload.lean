module

public import PathLaws.Queues.Basic
public import PathLaws.Frozen.KH.QueuesFutureWorkload.QueueFutureDomain
public import PathLaws.Frozen.KH.QueuesFutureWorkload.FutureWorkloadKernel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Future representation of the queue workload

H, `thm:ocy`, with the deterministic future-integral identity in KH-E57.
The positive cumulative weight has derivative equal to the queue weight.
Its reciprocal tends to zero on `queue_future_domain`.
-/

open MeasureTheory Filter Topology Set

namespace PathLaws.Queues

namespace FutureWorkload

private theorem kernel_eq (β : PositiveTemperature) (p : QueueInput β) (t u : ℝ) :
    futureWorkloadKernel β p t u =
      (Real.exp (β.1 * q β p t) * queueWeightIntegral β p t) *
        (queueWeight β p.1.1 p.1.2 u / queueWeightIntegral β p u ^ 2) := by
  have hb : β.1 ≠ 0 := β.2.ne'
  have ht : 0 < queueWeightIntegral β p t := (p.2.2 t).2.2
  have hu : 0 < queueWeightIntegral β p u := (p.2.2 u).2.2
  -- Separate the endpoint term from the logarithm of the cumulative weight.
  have hq : Real.exp (β.1 * q β p t) =
      Real.exp (β.1 * (p.1.1 t - p.1.2 t)) * queueWeightIntegral β p t := by
    rw [q_eq_log_weightIntegral]
    have he : β.1 * (p.1.1 t - p.1.2 t +
        β.1⁻¹ * Real.log (queueWeightIntegral β p t)) =
        β.1 * (p.1.1 t - p.1.2 t) + Real.log (queueWeightIntegral β p t) := by
      field_simp [hb]
    rw [he, Real.exp_add, Real.exp_log ht]
  -- In the output difference the normalization at zero cancels.
  have hV : -β.1 * (queueOutputDifference β p u - queueOutputDifference β p t) =
      β.1 * (p.1.1 t - p.1.2 t) + Real.log (queueWeightIntegral β p t) +
        Real.log (queueWeightIntegral β p t) + β.1 * (p.1.2 u - p.1.1 u) -
          (Real.log (queueWeightIntegral β p u) + Real.log (queueWeightIntegral β p u)) := by
    unfold queueOutputDifference d r
    simp_rw [q_eq_log_weightIntegral]
    field_simp [hb]
    ring
  -- Exponentiating gives the constant multiple of A'/A².
  rw [futureWorkloadKernel, hV, Real.exp_sub]
  simp only [Real.exp_add, Real.exp_log ht, Real.exp_log hu]
  rw [hq, queueWeight]
  ring

/-- H, `thm:ocy`, KH-E57: the future output increments give an integrable
kernel whose integral is the exponential workload. -/
theorem integrable_representation (β : PositiveTemperature) (p : QueueInput β)
    (hfuture : queue_future_domain β p) (t : ℝ) :
    IntegrableOn (futureWorkloadKernel β p t) (Ici t) ∧
      Real.exp (β.1 * q β p t) = ∫ u in Ici t, futureWorkloadKernel β p t u := by
  let A := queueWeightIntegral β p
  let w := queueWeight β p.1.1 p.1.2
  let K := fun u => w u / A u ^ 2
  have hpos (u : ℝ) : 0 < A u := (p.2.2 u).2.2
  -- The left-half-line fundamental theorem gives A' = w.
  have hAd (u : ℝ) : HasDerivAt A (w u) u :=
    hasDerivAt_integral_Iic (continuous_queueWeight β p.1.1 p.1.2)
      (fun y => (p.2.2 y).2.1) u
  -- Thus K is the nonnegative derivative of -1/A.
  have hKd (u : ℝ) : HasDerivAt (fun x => -(A x)⁻¹) (K u) u := by
    convert! ((hAd u).inv (hpos u).ne').neg using 1
    simp only [K, neg_div, neg_neg]
  have hKpos (u : ℝ) : 0 ≤ K u :=
    div_nonneg (Real.exp_pos _).le (sq_nonneg _)
  -- The future-domain assumption makes the reciprocal vanish at infinity.
  have hlim : Tendsto (fun u => -(A u)⁻¹) atTop (𝓝 0) := by
    have hrec : Tendsto (fun u => (A u)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp hfuture
    simpa only [neg_zero] using hrec.neg
  -- Nonnegativity and the finite endpoint limit give integrability and the mass.
  have hKi : IntegrableOn K (Ici t) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hKd u) (fun u _ => hKpos u) hlim
  have hmass : ∫ u in Ici t, K u = (A t)⁻¹ := by
    rw [integral_Ici_eq_integral_Ioi]
    simpa only [zero_sub, neg_neg] using
      integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hKd u) (fun u _ => hKpos u) hlim
  -- Restore the endpoint factor from the queue algebra.
  have heq : futureWorkloadKernel β p t =
      fun u => (Real.exp (β.1 * q β p t) * A t) * K u :=
    funext (kernel_eq β p t)
  rw [heq]
  refine ⟨hKi.const_mul _, ?_⟩
  rw [integral_const_mul, hmass, mul_assoc, mul_inv_cancel₀ (hpos t).ne', mul_one]

end FutureWorkload

end PathLaws.Queues
