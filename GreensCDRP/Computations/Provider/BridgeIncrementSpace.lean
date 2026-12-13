module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import GreensCDRP.Computations.Provider.BridgeSquareIntegral
import GreensCDRP.Computations.Provider.BridgeCrossSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Bridge spatial increments

Expand the squared difference and combine the square and cross integrals (corollary following
`lem:xybd`).
-/


public section
namespace GreensCDRP.Provider
open MeasureTheory

/-- Expand the squared difference and combine the square and cross integrals (corollary following
`lem:xybd`). -/
theorem integral_bridge_space_increment_sq_le :
    ∀ t : ℝ, 0 < t → ∀ x y : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          (heat (t - r) (y - z) * heat r z / heat t y -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          (heat (t - r) (y - z) * heat r z / heat t y -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          (heat (t - r) (y - z) * heat r z / heat t y -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
        |x - y| :=
 by
  intro t ht x y
  obtain ⟨hy, hyi, hye⟩ := GreensCDRP.Provider.integral_bridge_sq t ht y
  obtain ⟨hx, hxi, hxe⟩ := GreensCDRP.Provider.integral_bridge_sq t ht x
  obtain ⟨hc, hci, hcl, _⟩ := GreensCDRP.Provider.integral_bridge_mul_bridge_endpoint_bounds t ht x y
  -- Expand the squared difference into its square and cross terms.
  let A := fun r z : ℝ => heat (t - r) (y - z) ^ 2 * heat r z ^ 2 / heat t y ^ 2
  let B := fun r z : ℝ => heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2
  let C := fun r z : ℝ => heat (t - r) (y - z) * heat r z / heat t y *
    (heat (t - r) (x - z) * heat r z / heat t x)
  have hp (r z : ℝ) :
      (heat (t - r) (y - z) * heat r z / heat t y -
        heat (t - r) (x - z) * heat r z / heat t x) ^ 2 =
      A r z + B r z - 2 * C r z := by
    dsimp [A, B, C]
    simp only [sub_sq, div_pow, mul_pow]
    ring
  have hi (r : ℝ) (hr : r ∈ Set.Ioo 0 t) :
      Integrable (fun z => A r z + B r z - 2 * C r z) :=
    ((hy r hr).add (hx r hr)).sub ((hc r hr).const_mul 2)
  have he (r : ℝ) (hr : r ∈ Set.Ioo 0 t) :
      (∫ z : ℝ, (heat (t - r) (y - z) * heat r z / heat t y -
        heat (t - r) (x - z) * heat r z / heat t x) ^ 2) =
      (∫ z, A r z) + (∫ z, B r z) - 2 * (∫ z, C r z) := by
    simp_rw [hp]
    rw [integral_sub (f := fun z => A r z + B r z) (g := fun z => 2 * C r z) ((hy r hr).add (hx r hr)) ((hc r hr).const_mul 2),
      integral_add (hy r hr) (hx r hr), integral_const_mul]
  -- Integrate the expansion and apply the cross-term lower bound.
  have hout : IntegrableOn (fun r => (∫ z, A r z) + (∫ z, B r z) -
      2 * (∫ z, C r z)) (Set.Ioo 0 t) :=
    (hyi.add hxi).sub (hci.const_mul 2)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simpa only [hp] using hi r hr
  · exact hout.congr_fun (fun r hr => (he r hr).symm) measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo he,
      integral_sub (f := fun r => (∫ z, A r z) + (∫ z, B r z)) (g := fun r => 2 * (∫ z, C r z)) (hyi.add hxi) (hci.const_mul 2), integral_add hyi hxi,
      integral_const_mul]
    change (∫ r in Set.Ioo 0 t, ∫ z, A r z) +
      (∫ r in Set.Ioo 0 t, ∫ z, B r z) -
      2 * (∫ r in Set.Ioo 0 t, ∫ z, C r z) ≤ |x - y|
    rw [hye, hxe]
    rw [mul_comm Real.pi t] at hcl
    linarith

end GreensCDRP.Provider
