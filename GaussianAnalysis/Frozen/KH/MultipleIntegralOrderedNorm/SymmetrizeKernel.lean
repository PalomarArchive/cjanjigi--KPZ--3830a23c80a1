module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis.MultipleIntegral

noncomputable def symmetrizeKernel {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (k : ℕ)
    (f : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))) :
    Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) :=
  (Nat.factorial k : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin k),
      Lp.compMeasurePreserving _
        (measurePreserving_piCongrLeft (fun _ : Fin k => μ) σ) f

end GaussianAnalysis.MultipleIntegral

end
