module

public import PathLaws.Measure.IncreasingPathTestsAux
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

namespace PathLaws

open Set Filter MeasureTheory
open scoped Topology

/-- The path-test step of `prop:stochmon`: comparison on all strictly interior
increasing grid tests implies comparison on bounded continuous increasing path tests. -/
theorem integral_increasing_path_test_le_of_grids {s t : ℝ} (h : s < t)
    (Q R : ProbabilityMeasure C(Icc s t, ℝ))
    (hgrid : ∀ (k : ℕ) (τ : Fin k → Ioo s t), StrictMono τ →
      ∀ f : (Fin k → ℝ) → ℝ, Measurable f → Monotone f →
        (∃ C : ℝ, ∀ v, |f v| ≤ C) →
        let G := fun X : C(Icc s t, ℝ) =>
          f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩)
        Integrable G (Q : Measure C(Icc s t, ℝ)) ∧
        Integrable G (R : Measure C(Icc s t, ℝ)) ∧
        (∫ X, G X ∂Q) ≤ ∫ X, G X ∂R) :
    ∀ F : C(C(Icc s t, ℝ), ℝ), (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      (∀ X Y : C(Icc s t, ℝ), (∀ u, X u ≤ Y u) → F X ≤ F Y) →
      Integrable F (Q : Measure C(Icc s t, ℝ)) ∧
      Integrable F (R : Measure C(Icc s t, ℝ)) ∧
      (∫ X, F X ∂Q) ≤ ∫ X, F X ∂R := by
  classical
  intro F hbound hmono
  obtain ⟨C, hC⟩ := hbound
  -- Interpolate on successively finer, strictly interior dyadic midpoint grids.
  have hscale : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose k τ L hτ hL hLmono happrox using
    (fun n : ℕ => exists_interior_grid_interpolation h ((2⁻¹ : ℝ) ^ n)
      (pow_pos (by norm_num) n))
  let grid := fun (n : ℕ) (X : C(Icc s t, ℝ)) (i : Fin (k n)) =>
    X ⟨(τ n i).1, (τ n i).2.1.le, (τ n i).2.2.le⟩
  let A := fun (n : ℕ) (X : C(Icc s t, ℝ)) => F (L n (grid n X))
  -- The modulus of each continuous path gives uniform convergence of its interpolants.
  have hpath : ∀ X : C(Icc s t, ℝ),
      Tendsto (fun n => L n (grid n X)) atTop (𝓝 X) := by
    intro X
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous X.continuous) (ε / 2) (half_pos hε)
    filter_upwards [hscale.eventually (gt_mem_nhds hδ)] with n hn
    have herror : dist (L n (grid n X)) X ≤ ε / 2 :=
      happrox n X (ε / 2) (half_pos hε).le (fun u v huv =>
        (hmod (huv.trans_lt hn)).le)
    exact herror.trans_lt (half_lt_self hε)
  -- Each finite-dimensional test is measurable, increasing, and bounded by the same constant.
  have horder : ∀ n, Integrable (A n) (Q : Measure C(Icc s t, ℝ)) ∧
      Integrable (A n) (R : Measure C(Icc s t, ℝ)) ∧
      (∫ X, A n X ∂Q) ≤ ∫ X, A n X ∂R := by
    intro n
    exact hgrid (k n) (τ n) (hτ n) (fun v => F (L n v))
      (F.continuous.comp (hL n)).measurable
      (fun v w hvw => hmono _ _ (hLmono n v w hvw))
      ⟨C, fun v => hC (L n v)⟩
  have hlimit : ∀ X, Tendsto (fun n => A n X) atTop (𝓝 (F X)) :=
    fun X => F.continuous.continuousAt.tendsto.comp (hpath X)
  -- Bounded convergence passes both integral comparisons to the original path test.
  have hint : ∀ μ : Measure C(Icc s t, ℝ), IsFiniteMeasure μ → Integrable F μ := by
    intro μ hμ
    exact (integrable_const C).mono' F.continuous.measurable.aestronglyMeasurable
      (ae_of_all μ (fun X => (Real.norm_eq_abs (F X)).symm ▸ hC X))
  have hQ : Tendsto (fun n => ∫ X, A n X ∂Q) atTop (𝓝 (∫ X, F X ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (horder n).1.aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ (fun X => (Real.norm_eq_abs (A n X)).symm ▸ hC _))
      (ae_of_all _ hlimit)
  have hR : Tendsto (fun n => ∫ X, A n X ∂R) atTop (𝓝 (∫ X, F X ∂R)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (horder n).2.1.aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ (fun X => (Real.norm_eq_abs (A n X)).symm ▸ hC _))
      (ae_of_all _ hlimit)
  exact ⟨hint Q inferInstance, hint R inferInstance,
    le_of_tendsto_of_tendsto hQ hR (Eventually.of_forall (fun n => (horder n).2.2))⟩

end PathLaws
