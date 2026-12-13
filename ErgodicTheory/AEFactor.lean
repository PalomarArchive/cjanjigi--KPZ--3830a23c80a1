module

public import Mathlib.Dynamics.Ergodic.Ergodic

/-! Measure preservation and ergodicity under almost sure factors (`lm:attr2.i`). -/

@[expose] public section

open MeasureTheory Filter Set

namespace ErgodicTheory

variable {Ω Y : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω)

/-- An almost surely intertwining measurable factor preserves its image measure;
Appendix E, `lm:attr2.i`. -/
theorem measurePreserving_ae_factor
    [MeasurableSpace Y]
    (T : Ω → Ω) (S : Y → Y) (j : Ω → Y)
    (hT : MeasurePreserving T μ μ) (hS : Measurable S)
    (hj : Measurable j)
    (hcomm : (fun ω => j (T ω)) =ᵐ[μ] (fun ω => S (j ω))) :
    MeasurePreserving S (μ.map j) (μ.map j) := by
  refine ⟨hS, ?_⟩
  -- Compose pushforwards and use the almost sure intertwining identity.
  calc
    (μ.map j).map S = μ.map (S ∘ j) := Measure.map_map hS hj
    _ = μ.map (j ∘ T) := Measure.map_congr hcomm.symm
    _ = (μ.map T).map j := (Measure.map_map hj hT.measurable).symm
    _ = μ.map j := congrArg (Measure.map j) hT.map_eq

/-- Ergodicity passes through an almost surely intertwining measurable factor;
Appendix E, `lm:attr2.i`. -/
theorem ergodic_ae_factor
    [MeasurableSpace Y]
    (T : Ω → Ω) (S : Y → Y) (j : Ω → Y)
    (hT : Ergodic T μ) (hS : Measurable S) (hj : Measurable j)
    (hcomm : (fun ω => j (T ω)) =ᵐ[μ] (fun ω => S (j ω))) :
    Ergodic S (μ.map j) := by
  refine { measurePreserving_ae_factor μ T S j hT.toMeasurePreserving hS hj hcomm with
    aeconst_set := ?_ }
  intro A hA hSA
  -- Pull back the invariant event; the intertwining identity gives a.e. invariance.
  have hpre : T ⁻¹' (j ⁻¹' A) =ᵐ[μ] j ⁻¹' A := by
    filter_upwards [hcomm] with ω hω
    change (j (T ω) ∈ A) = (j ω ∈ A)
    rw [hω]
    exact congrArg (fun B : Set Y => j ω ∈ B) hSA
  -- Apply base ergodicity to the pulled-back event and transfer its dichotomy.
  have hzero := hT.quasiErgodic.ae_empty_or_univ₀ (hj hA).nullMeasurableSet hpre
  have hjpres : MeasurePreserving j μ (μ.map j) := ⟨hj, rfl⟩
  exact (hjpres.aeconst_preimage hA.nullMeasurableSet).mp
    (eventuallyEmptyOrUniv_iff'.mpr hzero)

end ErgodicTheory
