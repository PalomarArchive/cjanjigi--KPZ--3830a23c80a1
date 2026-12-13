module

public import KPZErgodicity.Main.BackwardPolymer.Uniqueness
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerWindowLaw

@[expose] public section

/-! Window marginal transfers from `is_backward_polymer`, using the definitions
`backwardPolymerWindow` and `backwardPolymerWindowLaw` and the uniqueness interface. -/

open MeasureTheory

namespace KPZErgodicity

-- Restriction is measurable because each window evaluation is a path evaluation.
private theorem measurable_backwardPolymerWindow (r t : ℝ) :
    Measurable (backwardPolymerWindow r t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  exact ContinuousMap.measurable_eval (⟨s.1, s.2.2⟩ : Set.Iic t)

/-- The mesh law in `is_backward_polymer` transfers to the window, including empty meshes. -/
theorem backwardPolymer_window_mesh (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (r t y : ℝ)
    (Q : BackwardPolymerLaw t) (hQ : is_backward_polymer z b lam sig t y Q)
    (n : ℕ) (τ : Fin (n + 1) → Set.Icc r t) (hτ : StrictMono τ)
    (hlast : (τ (Fin.last n)).1 = t) :
    let σ : Fin (n + 1) → Set.Iic t := fun i => ⟨(τ i).1, (τ i).2.2⟩
    have hσ : StrictMono σ := fun _ _ hij => hτ hij
    (backwardPolymerWindowLaw r t Q).toMeasure.map
      (fun X => fun i : Fin n => X (τ i.castSucc)) =
      volume.withDensity (fun u => ENNReal.ofReal
        (backwardPolymerMeshDensity z b lam sig t y n σ hσ u)) := by
  -- Transport the finite evaluation law through restriction.
  have heval : Measurable (fun X : GreensCDRP.Path r t =>
      fun i : Fin n => X (τ i.castSucc)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  simpa [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map heval (measurable_backwardPolymerWindow r t), Function.comp_def,
    backwardPolymerWindow, ContinuousMap.comp_apply] using hQ.2 n (fun i => ⟨(τ i).1, (τ i).2.2⟩) (fun _ _ hij => hτ hij) hlast

/-- The endpoint condition in `is_backward_polymer` holds almost surely on the window. -/
theorem backwardPolymer_window_endpoint (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (r t y : ℝ)
    (hrt : r ≤ t) (Q : BackwardPolymerLaw t)
    (hQ : is_backward_polymer z b lam sig t y Q) :
    ∀ᵐ X ∂(backwardPolymerWindowLaw r t Q).toMeasure, X ⟨t, hrt, le_rfl⟩ = y := by
  -- Pull the measurable endpoint event back to the original path law.
  rw [backwardPolymerWindowLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff (measurable_backwardPolymerWindow r t).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const)]
  exact hQ.1

end KPZErgodicity
