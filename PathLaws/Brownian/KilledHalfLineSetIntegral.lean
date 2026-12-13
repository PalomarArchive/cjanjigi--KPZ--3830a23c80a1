module

public import PathLaws.Frozen.BI.P8KilledHalfLine.KilledHalfLineDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Subtype and set integrals of the killed half-line density

Guarded set integrals on positive real times agree with integrals on the
positive-time subtype. These identifications connect the Green-kernel formula
with the Gaussian computation of [BI-4.7].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

attribute [local instance] Measure.Subtype.measureSpace

example (v : Ioi (0 : ℝ)) (a : ℝ≥0) (b : ℝ) :
    killedHalfLineDensity v a b =
      (Ioi (0 : ℝ)).indicator
        (fun y => gaussianPDFReal 0 (2 * v.1.toNNReal) (y - a) -
          gaussianPDFReal 0 (2 * v.1.toNNReal) (y + a)) b := rfl

example (v : Ioi (0 : ℝ)) (a : ℝ≥0) (b : ℝ) (hb : 0 < b) :
    killedHalfLineDensity v a b =
      gaussianPDFReal 0 (2 * v.1.toNNReal) (b - a) -
        gaussianPDFReal 0 (2 * v.1.toNNReal) (b + a) := by
  exact Set.indicator_of_mem hb _

/-- On positive times the guard selects the killed density. This is the
pointwise identification of the positive-time integrands in [BI-4.7]. -/
theorem killedHalfLineDensity_guard_eq_on_Ioi
    (a : ℝ≥0) (b v : ℝ) (hv : v ∈ Set.Ioi (0 : ℝ)) :
    (if h : 0 < v then killedHalfLineDensity ⟨v, h⟩ a b else 0) =
      killedHalfLineDensity ⟨v, hv⟩ a b := by
  -- Membership supplies the positive branch, independently of its proof term.
  exact dite_eq_left (show 0 < v from hv)

/-- Subtype integrability is equivalent to integrability of the guarded
set integrand on positive times in [BI-4.7]. -/
theorem integrable_killedHalfLineDensity_subtype_iff (a : ℝ≥0) (b : ℝ) :
    Integrable (fun v : Ioi (0 : ℝ) => killedHalfLineDensity v a b) volume ↔
      IntegrableOn
        (fun v : ℝ =>
          if h : 0 < v then killedHalfLineDensity ⟨v, h⟩ a b else 0)
        (Set.Ioi 0) volume := by
  -- The subtype measure is the comap of Lebesgue measure along inclusion.
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  -- On that subtype the inline guard always selects the density.
  have heq : (fun v : Ioi (0 : ℝ) =>
      if h : 0 < (v : ℝ) then killedHalfLineDensity ⟨v, h⟩ a b else 0) =
      (fun v => killedHalfLineDensity v a b) := by
    funext v
    exact killedHalfLineDensity_guard_eq_on_Ioi a b v.1 v.2
  change Integrable (fun v : Ioi (0 : ℝ) => killedHalfLineDensity v a b) volume ↔
    Integrable (fun v : Ioi (0 : ℝ) =>
      if h : 0 < (v : ℝ) then killedHalfLineDensity ⟨v, h⟩ a b else 0) volume
  rw [heq]

/-- Subtype integration agrees with the guarded set integral on positive
times in [BI-4.7]. -/
theorem integral_killedHalfLineDensity_subtype_eq (a : ℝ≥0) (b : ℝ) :
    (∫ v : Ioi (0 : ℝ), killedHalfLineDensity v a b) =
      (∫ v in Set.Ioi (0 : ℝ),
        if h : 0 < v then killedHalfLineDensity ⟨v, h⟩ a b else 0) := by
  -- Change the restricted integral to the comap measure on positive times.
  rw [← integral_subtype_comap measurableSet_Ioi]
  -- The guard disappears pointwise on the positive-time subtype.
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v =>
    (killedHalfLineDensity_guard_eq_on_Ioi a b v.1 v.2).symm

end

end PathLaws

end
