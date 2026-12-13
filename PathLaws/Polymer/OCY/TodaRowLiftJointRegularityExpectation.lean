module

public import PathLaws.Polymer.OCY.TodaRowLiftJointRegularityAssembly

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ContDiff Topology
namespace PathLaws.Polymer.OCY
open RowLiftAux

/-- Joint spatial regularity of the actual Brownian transition, by the exchange
formulas in `exists_finite_start_toda_row_lift_transition_c2`. -/
theorem toda_row_lift_transition_spatial_derivatives_joint_continuous (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (F : TodaState (n + 1) × TodaState n → ℝ)
    (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) :
    let E := TodaState (n + 1) × TodaState n
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    let U := fun (t : ℝ≥0) (z : E) => ∫ x, F x ∂P t z
    (∀ t z, Integrable F (P t z)) ∧
    Continuous (fun q : ℝ≥0 × E => fderiv ℝ (U q.1) q.2) ∧
    Continuous (fun q : ℝ≥0 × E => fderiv ℝ (fderiv ℝ (U q.1)) q.2) := by
  intro E P U
  let μ := (brownianInputLaw n W).prod W.toMeasure
  let ψ := Classical.choose (exists_finite_start_toda_row_lift_transition_c2 n)
  obtain ⟨hψ, hv, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_transition_c2 n)
  -- Transfer the fixed-time exchange identities to the actual kernel.
  have hx (t : ℝ≥0) := (Classical.choose_spec ((Classical.choose_spec
    (exists_finite_start_toda_row_lift_transition_c2 n)).2.2 W hW)).2.2.2.2 t F hF hFc
  simp only [toda_row_lift_spatial_time_kernel_eq n W hW] at hx
  have hexchange₁ (t : ℝ≥0) (z : E) := (hx t).2.2.2.2.1 z
  have hexchange₂ (t : ℝ≥0) (z : E) := (hx t).2.2.2.2.2 z
  have hmeas₁ (t : ℝ≥0) (z : E) := ((hx t).2.1 z).2.2.1.aestronglyMeasurable
  have hmeas₂ (t : ℝ≥0) (z : E) := ((hx t).2.1 z).2.2.2.1
  refine ⟨fun t z => (hx t).2.1 z |>.1, ?_⟩
  -- A single constant dominates each operator-valued integrand near the starting row.
  have hb := toda_common_driver_uniform_time_bounds n ψ hψ hv F hF hFc
  have hc (a : InputPaths n × C(ℝ≥0, ℝ)) :=
    (toda_common_driver_derivatives_joint_continuous n a ψ hψ hv F hF).2
  -- Exchange each derivative with expectation, then pass the limit by domination.
  constructor
  · simp_rw [show ∀ (t : ℝ≥0) (z : E), fderiv ℝ (U t) z = _ from fun t z => hexchange₁ t z]
    apply FeynmanKacRegularityAux.continuous_integral_of_spatial_local_domination μ _
      (fun p => hmeas₁ p.1 p.2) (fun a => (hc a).1)
    intro x
    obtain ⟨b, _, hbound⟩ := hb x
    refine ⟨fun _ => b, integrable_const b, ?_⟩
    intro t z hz a
    exact ((hbound t a).2 z (Metric.ball_subset_closedBall hz)).2.2.1
  · simp_rw [show ∀ (t : ℝ≥0) (z : E), fderiv ℝ (fderiv ℝ (U t)) z = _ from
      fun t z => hexchange₂ t z]
    apply FeynmanKacRegularityAux.continuous_integral_of_spatial_local_domination μ _
      (fun p => hmeas₂ p.1 p.2) (fun a => (hc a).2)
    intro x
    obtain ⟨b, _, hbound⟩ := hb x
    refine ⟨fun _ => b, integrable_const b, ?_⟩
    intro t z hz a
    exact ((hbound t a).2 z (Metric.ball_subset_closedBall hz)).2.2.2

end PathLaws.Polymer.OCY

end
