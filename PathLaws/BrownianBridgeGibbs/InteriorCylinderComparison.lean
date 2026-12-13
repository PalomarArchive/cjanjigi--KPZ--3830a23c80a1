module

public import PathLaws.BrownianBridgeGibbs.ConditionalComparisonTests
public import PathLaws.Measure.IncreasingPathTestsAux
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Finite-evaluation approximation of interior segment tests. -/

@[expose] public section

namespace PathLaws.BrownianBridgeGibbs

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction NNReal

/-- The interior interpolation in `exists_interior_grid_interpolation` extends
the finite-evaluation premise to the full segment-test inequality used by
`ae_conditional_bridge_comparison`. -/
theorem integral_interior_test_le_of_finite_evaluations {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (ν : ProbabilityMeasure C(ℝ, ℝ))
    (g : (C(Iic a, ℝ) × C(Ici b, ℝ)) →ᵇ ℝ) (_hg : ∀ q, 0 ≤ g q)
    (hfin : ∀ (k : ℕ) (x : Fin k → Icc a b) (F : (Fin k → ℝ) →ᵇ ℝ),
      Monotone F →
      (∀ p : C(ℝ, ℝ), Integrable (fun v : C(Icc a b, ℝ) => F (fun i => v (x i)))
        (brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ))) →
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        (∫ v, F (fun i => v (x i)) ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ)))) (ν : Measure C(ℝ, ℝ)) →
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * F (fun i => p (x i).1)) (ν : Measure C(ℝ, ℝ)) →
      (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        (∫ v, F (fun i => v (x i)) ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * F (fun i => p (x i).1) ∂(ν : Measure C(ℝ, ℝ))) :
    ∀ f : C(Icc a b, ℝ) →ᵇ ℝ, Monotone f →
      (∀ p : C(ℝ, ℝ), Integrable f
        (brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ))) ∧
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ)))) (ν : Measure C(ℝ, ℝ)) ∧
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * f (p.comp ⟨Subtype.val, continuous_subtype_val⟩)) (ν : Measure C(ℝ, ℝ)) ∧
      (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
        (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * f (p.comp ⟨Subtype.val, continuous_subtype_val⟩) ∂(ν : Measure C(ℝ, ℝ)) := by
  classical
  intro f hf
  let O : C(ℝ, ℝ) → C(Iic a, ℝ) × C(Ici b, ℝ) := fun p =>
    (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let V : C(ℝ, ℝ) → C(Icc a b, ℝ) := fun p => p.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hO : Continuous O := (ContinuousMap.continuous_precomp _).prodMk (ContinuousMap.continuous_precomp _)
  have hV : Continuous V := ContinuousMap.continuous_precomp _
  -- Choose monotone interpolations with mesh tending to zero.
  choose k τ L _ hL hmono happrox using
    (fun n : ℕ => exists_interior_grid_interpolation hab ((2⁻¹ : ℝ) ^ n) (pow_pos (by norm_num) n))
  let x (n : ℕ) (i : Fin (k n)) : Icc a b := ⟨(τ n i).1, (τ n i).2.1.le, (τ n i).2.2.le⟩
  let F (n : ℕ) : (Fin (k n) → ℝ) →ᵇ ℝ := f.compContinuous ⟨L n, hL n⟩
  let A (n : ℕ) : C(Icc a b, ℝ) →ᵇ ℝ :=
    (F n).compContinuous ⟨fun v i => v (x n i), continuous_pi fun i => continuous_eval_const _⟩
  have hscale : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpath (v : C(Icc a b, ℝ)) : Tendsto (fun n => A n v) atTop (𝓝 (f v)) := by
    apply f.continuous.continuousAt.tendsto.comp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous v.continuous) (ε / 2) (half_pos hε)
    filter_upwards [hscale.eventually (gt_mem_nhds hδ)] with n hn
    exact (happrox n v (ε / 2) (half_pos hε).le (fun u w huw =>
      (hmod (huw.trans_lt hn)).le)).trans_lt (half_lt_self hε)
  have hbound (n : ℕ) (v : C(Icc a b, ℝ)) : ‖A n v‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  let B (H : C(Icc a b, ℝ) →ᵇ ℝ) (p : C(ℝ, ℝ)) :=
    ∫ v, H v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ))
  have hBcont (H : C(Icc a b, ℝ) →ᵇ ℝ) : Continuous (B H) :=
    (continuous_exterior_bridge_expectation hab W H).comp hO
  have hBi (H : C(Icc a b, ℝ) →ᵇ ℝ) : Integrable (fun p => g (O p) * B H p) (ν : Measure C(ℝ, ℝ)) := by
    apply (integrable_const (‖g‖ * ‖H‖)).mono' ((g.continuous.comp hO).mul (hBcont H)).measurable.aestronglyMeasurable
    exact ae_of_all _ (fun p => by
      change ‖g (O p) * B H p‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (g.norm_coe_le_norm _) (H.norm_integral_le_norm _) (norm_nonneg _) (norm_nonneg _))
  have hVi (H : C(Icc a b, ℝ) →ᵇ ℝ) : Integrable (fun p => g (O p) * H (V p)) (ν : Measure C(ℝ, ℝ)) :=
    ((g.compContinuous ⟨O, hO⟩) * (H.compContinuous ⟨V, hV⟩)).integrable (μ := (ν : Measure C(ℝ, ℝ)))
  refine ⟨fun p => f.integrable (μ := (brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ))), hBi f, hVi f, ?_⟩
  -- Bounded convergence first passes inside each free bridge expectation.
  have hbridge (p : C(ℝ, ℝ)) : Tendsto (fun n => B (A n) p) atTop (𝓝 (B f p)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro n; exact (A n).continuous.measurable.aestronglyMeasurable
    · exact integrable_const _
    · intro n; exact ae_of_all _ (hbound n)
    · exact ae_of_all _ hpath
  -- The same bound permits convergence under the whole-path law.
  have hcB : Tendsto (fun n => ∫ p, g (O p) * B (A n) p ∂(ν : Measure C(ℝ, ℝ))) atTop
      (𝓝 (∫ p, g (O p) * B f p ∂(ν : Measure C(ℝ, ℝ)))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro n; exact (hBi (A n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun p => by
        rw [norm_mul]
        apply mul_le_mul (g.norm_coe_le_norm _) _ (norm_nonneg _) (norm_nonneg _)
        simpa only [probReal_univ, mul_one] using
          (norm_integral_le_of_norm_le_const (μ := (brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ)))
            (ae_of_all _ (hbound n))))
    · exact ae_of_all _ (fun p => tendsto_const_nhds.mul (hbridge p))
  have hcV : Tendsto (fun n => ∫ p, g (O p) * A n (V p) ∂(ν : Measure C(ℝ, ℝ))) atTop
      (𝓝 (∫ p, g (O p) * f (V p) ∂(ν : Measure C(ℝ, ℝ)))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖f‖)
    · intro n; exact (hVi (A n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun p => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (hbound n _) (norm_nonneg _) (norm_nonneg _))
    · exact ae_of_all _ (fun p => tendsto_const_nhds.mul (hpath (V p)))
  -- Apply the finite-coordinate comparison and pass both sides to the limit.
  apply le_of_tendsto_of_tendsto hcB hcV
  apply Eventually.of_forall
  intro n
  exact hfin (k n) (x n) (F n) (fun u v huv => hf (hmono n u v huv))
    (fun p => (A n).integrable (μ := (brownianBridgeLaw hab (p a) (p b) W : Measure C(Icc a b, ℝ))))
    (hBi (A n)) (hVi (A n))

end PathLaws.BrownianBridgeGibbs
