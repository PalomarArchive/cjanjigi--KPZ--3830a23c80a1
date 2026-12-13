module

public import KPZErgodicity.Main.GreenReconstruction.CountableRatioReadout
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsDenseGreenRatioLimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- Rational endpoint evaluations of the continuous cocycle in `eq:buslimhat`. -/
def rationalCocycleEvaluation (b : ContinuousCocycle) : (ℚ × ℚ) × (ℚ × ℚ) → ℝ :=
  fun q => b (rationalCocycleEndpoint q)

/-- Rational endpoint evaluations determine the continuous cocycle in `eq:buslimhat`. -/
theorem rationalCocycleEvaluation_injective : Function.Injective rationalCocycleEvaluation := by
  intro b c h
  have hdense : DenseRange rationalCocycleEndpoint :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  apply DFunLike.coe_injective
  apply hdense.equalizer b.continuous c.continuous
  exact h

/-- Rational evaluation is a measurable embedding for `cor:what->w`. -/
theorem measurableEmbedding_rationalCocycleEvaluation :
    MeasurableEmbedding rationalCocycleEvaluation := by
  apply Measurable.measurableEmbedding _ rationalCocycleEvaluation_injective
  exact Measurable.of_eval (fun q => ContinuousMap.measurable_eval _)

/-- The logarithms of the total ratio readouts in `eq:buslimhat`. -/
noncomputable def rationalCocycleLogReadout (lam : ℚ) (a : CountableGreenReadout) :
    (ℚ × ℚ) × (ℚ × ℚ) → ℝ :=
  fun q => Real.log (countableGreenRatioLimit lam q a)

/-- The logarithmic readout in `cor:what->w` is measurable. -/
theorem measurable_rationalCocycleLogReadout (lam : ℚ) :
    Measurable (rationalCocycleLogReadout lam) := by
  exact Measurable.of_eval (fun q => Real.measurable_log.comp
    (measurable_countableGreenRatioLimit lam q))

/-- The readouts admitting a continuous extension in `cor:what->w`. -/
def rationalCocycleConsistency (lam : ℚ) : Set CountableGreenReadout :=
  {a | ∃ b : ContinuousCocycle, ∀ q,
    b (rationalCocycleEndpoint q) = rationalCocycleLogReadout lam a q}

/-- The continuous-extension locus in `cor:what->w` is measurable. -/
theorem measurableSet_rationalCocycleConsistency (lam : ℚ) :
    MeasurableSet (rationalCocycleConsistency lam) := by
  have heq : rationalCocycleConsistency lam =
      rationalCocycleLogReadout lam ⁻¹' Set.range rationalCocycleEvaluation := by
    ext a
    simp only [rationalCocycleConsistency, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_range, rationalCocycleEvaluation, funext_iff]
  rw [heq]
  exact measurableEmbedding_rationalCocycleEvaluation.measurableSet_range.preimage
    (measurable_rationalCocycleLogReadout lam)

/-- The total continuous-cocycle lift in `cor:what->w`, zero off the extension locus. -/
noncomputable def rationalCocycleLift (lam : ℚ) (a : CountableGreenReadout) :
    ContinuousCocycle :=
  Function.extend rationalCocycleEvaluation id (fun _ => 0) (rationalCocycleLogReadout lam a)

/-- The total continuous-cocycle lift in `cor:what->w` is measurable. -/
theorem measurable_rationalCocycleLift (lam : ℚ) : Measurable (rationalCocycleLift lam) := by
  exact (measurableEmbedding_rationalCocycleEvaluation.measurable_extend
    measurable_id measurable_const).comp (measurable_rationalCocycleLogReadout lam)

/-- The lift in `cor:what->w` equals any continuous extension of its logarithmic values. -/
theorem rationalCocycleLift_eq_of_consistent (lam : ℚ) (a : CountableGreenReadout)
    (b : ContinuousCocycle) (h : ∀ q, b (rationalCocycleEndpoint q) =
      rationalCocycleLogReadout lam a q) : rationalCocycleLift lam a = b := by
  have heq : rationalCocycleEvaluation b = rationalCocycleLogReadout lam a := funext h
  rw [rationalCocycleLift, ← heq, rationalCocycleEvaluation_injective.extend_apply]
  rfl

/-- The lift in `cor:what->w` is zero when the logarithmic values have no continuous extension. -/
theorem rationalCocycleLift_eq_zero_of_not_consistent (lam : ℚ) (a : CountableGreenReadout)
    (h : a ∉ rationalCocycleConsistency lam) : rationalCocycleLift lam a = 0 := by
  apply Function.extend_apply'
  simpa only [rationalCocycleConsistency, Set.mem_ofPred_eq, not_exists,
    rationalCocycleEvaluation, funext_iff] using h

/-- A dense Green ratio limit is recovered by the lift in `eq:buslimhat`. -/
theorem rationalCocycleLift_countableGreenReadout (z : GreensCDRP.NormalizedGreenFunction)
    (lam : ℚ) (b : ContinuousCocycle) (h : is_dense_green_ratio_limit z lam b) :
    rationalCocycleLift lam (countableGreenReadout z) = b := by
  apply rationalCocycleLift_eq_of_consistent
  intro q
  obtain ⟨v, hv, ht⟩ := h q
  have hlim := countableGreenRatioLimit_eq_of_pointSource z lam q v _ hv ht
  simp only [rationalCocycleLogReadout, hlim, Real.log_exp]

end KPZErgodicity
end
