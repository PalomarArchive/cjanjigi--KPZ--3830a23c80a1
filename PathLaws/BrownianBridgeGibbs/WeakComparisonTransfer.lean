module

public import PathLaws.BrownianBridgeGibbs.Update
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction

namespace PathLaws.BrownianBridgeGibbs

/-- Exterior-tested bridge domination passes to a weak path-law limit.
The restrictions and the free bridge are those of `continuous_brownianBridgeLaw`;
see KM-OUTLINE-INT, continuum Gibbs transfer. -/
theorem weak_exterior_comparison {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    {ι : Type*} {L : Filter ι} [NeBot L]
    (μ : ι → ProbabilityMeasure C(ℝ, ℝ)) (ν : ProbabilityMeasure C(ℝ, ℝ))
    (hμ : Tendsto μ L (𝓝 ν))
    (g : (C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ)) →ᵇ ℝ)
    (f : C(Set.Icc a b, ℝ) →ᵇ ℝ)
    (hpre : ∀ᶠ i in L,
      (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) ∂(μ i : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          f (p.comp ⟨Subtype.val, continuous_subtype_val⟩) ∂(μ i : Measure C(ℝ, ℝ))) :
    Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ)))) (ν : Measure C(ℝ, ℝ)) ∧
    Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        f (p.comp ⟨Subtype.val, continuous_subtype_val⟩)) (ν : Measure C(ℝ, ℝ)) ∧
    (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
    ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        f (p.comp ⟨Subtype.val, continuous_subtype_val⟩) ∂(ν : Measure C(ℝ, ℝ)) := by
  -- Restriction to each closed interval is continuous for the compact-open topology.
  let O : C(ℝ, ℝ) → C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ) := fun p =>
    (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let V : C(ℝ, ℝ) → C(Set.Icc a b, ℝ) := fun p =>
    p.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hO : Continuous O := (ContinuousMap.continuous_precomp _).prodMk
    (ContinuousMap.continuous_precomp _)
  have hV : Continuous V := ContinuousMap.continuous_precomp _
  let G := g.compContinuous ⟨O, hO⟩
  let F := f.compContinuous ⟨V, hV⟩
  -- Weak continuity of the bridge law and integral evaluation gives the other test.
  let B : C(ℝ, ℝ) → ℝ := fun p =>
    ∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))
  have hB : Continuous B := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    ((continuous_brownianBridgeLaw hab W).comp
      ((continuous_eval_const a).prodMk (continuous_eval_const b)))
  let Bc : C(ℝ, ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨B, hB⟩ (2 * ‖f‖) (by
    intro x y
    have hx := f.norm_integral_le_norm (brownianBridgeLaw hab (x a) (x b) W : Measure C(Set.Icc a b, ℝ))
    have hy := f.norm_integral_le_norm (brownianBridgeLaw hab (y a) (y b) W : Measure C(Set.Icc a b, ℝ))
    calc
      dist (B x) (B y) ≤ ‖B x‖ + ‖B y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * ‖f‖ := by linarith)
  -- Apply weak convergence to both bounded continuous products and close the order.
  have hl := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (G * Bc)
  have hr := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (G * F)
  exact ⟨(G * Bc).integrable (μ := (ν : Measure C(ℝ, ℝ))), (G * F).integrable (μ := (ν : Measure C(ℝ, ℝ))), le_of_tendsto_of_tendsto hl hr hpre⟩

end PathLaws.BrownianBridgeGibbs
