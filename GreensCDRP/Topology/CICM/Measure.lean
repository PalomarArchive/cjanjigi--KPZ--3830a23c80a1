module

public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

/-!
# Measures represented by CICM densities

The density measure in `eq:CICM` belongs to `eq:ICM`, as used in `thm:jcont`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- `eq:CICM`, `eq:ICM`: a strictly positive admissible density represents an admissible measure. -/
theorem cicm_withDensity_mem_icm (f : ↥cicm) :
    volume.withDensity (fun x => ENNReal.ofReal (f.1 x)) ∈ icm := by
  have hfm : Measurable (fun x => ENNReal.ofReal (f.1 x)) := f.2.1.measurable.ennreal_ofReal
  refine ⟨?_, ?_⟩
  · -- Strict positivity of the density excludes the zero measure.
    intro hz
    have he := (withDensity_eq_zero_iff hfm.aemeasurable).mp hz
    have hn := ae_of_all (volume : Measure ℝ) (fun x =>
      (ENNReal.ofReal_pos.2 (f.2.2.1 x)).ne')
    have hfalse : ∀ᵐ x ∂(volume : Measure ℝ), False :=
      (he.and hn).mono fun _ hx => hx.2 hx.1
    exact hfalse.exists.elim fun _ hx => hx
  · -- Gaussian integrals against the measure are the defining density integrals.
    intro a ha
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm (by fun_prop)]
    simpa only [Pi.mul_apply, ← ENNReal.ofReal_mul (le_of_lt (f.2.2.1 _)), mul_comm] using
      f.2.2.2 a ha

end GreensCDRP

end
