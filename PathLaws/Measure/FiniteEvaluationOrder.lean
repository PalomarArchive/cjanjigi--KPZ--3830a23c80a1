module

public import PathLaws.Measure.IncreasingPathTestsAux
public import PathLaws.Measure.IncreasingBorelTests
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Increasing finite evaluation tests determine order of continuous path laws. -/

@[expose] public section

namespace PathLaws

open Set Filter MeasureTheory
open scoped Topology

private theorem exists_finite_evaluation_reconstruction {a b : ℝ}
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (x : Fin n → Icc a b) (L : (Fin n → ℝ) → C(Icc a b, ℝ)),
      Continuous L ∧ Monotone L ∧
      ∀ (X : C(Icc a b, ℝ)) (ε : ℝ), 0 ≤ ε →
        (∀ u v : Icc a b, dist u v ≤ δ → dist (X u) (X v) ≤ ε) →
        dist (L (fun i => X (x i))) X ≤ ε := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · -- Reuse the accepted affine reconstruction on an interior midpoint mesh.
    obtain ⟨n, τ, L, _, hL, hmono, happrox⟩ :=
      exists_interior_grid_interpolation hab δ hδ
    exact ⟨n, fun i => ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩,
      L, hL, hmono, happrox⟩
  · -- A path on a singleton is recovered from its single value.
    let u : Icc a a := ⟨a, le_rfl, le_rfl⟩
    let L : (Fin 1 → ℝ) → C(Icc a a, ℝ) :=
      fun v => ContinuousMap.const _ (v 0)
    refine ⟨1, fun _ => u, L, ?_, ?_, ?_⟩
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : (Fin 1 → ℝ) × Icc a a => p.1 0)
      fun_prop
    · intro v w hvw z
      exact hvw 0
    · intro X ε hε _
      have heq : L (fun _ => X u) = X := by
        ext z
        have hz : z = u := Subtype.ext (le_antisymm z.2.2 z.2.1)
        subst z
        rfl
      rw [heq, dist_self]
      exact hε
  · -- There is only one path on an empty interval; no samples are needed.
    have hempty : IsEmpty (Icc a b) := ⟨fun u => (not_le.mpr hba) (u.2.1.trans u.2.2)⟩
    let := hempty
    let L : (Fin 0 → ℝ) → C(Icc a b, ℝ) := fun _ => ContinuousMap.const _ 0
    refine ⟨0, Fin.elim0, L, continuous_const, ?_, ?_⟩
    · intro v w _ u
      exact isEmptyElim u
    · intro X ε hε _
      have heq : L (fun i => X (Fin.elim0 i)) = X := by
        ext u
        exact isEmptyElim u
      rw [heq, dist_self]
      exact hε

/-- Bounded continuous increasing tests of all finite joint evaluations compare
bounded continuous increasing path tests. This is the reconstruction and bounded
convergence step in KM-GEN-FINITE-PATH-ORDER, supplying the CONTDOM order-limit
argument. Empty and singleton time intervals are included. -/
theorem integral_increasing_continuous_path_test_le_of_finite_evaluations {a b : ℝ}
    (Q R : ProbabilityMeasure C(Icc a b, ℝ))
    (hfin : ∀ (n : ℕ) (x : Fin n → Icc a b) (f : C((Fin n → ℝ), ℝ)),
      (∃ C : ℝ, ∀ v, |f v| ≤ C) → Monotone f →
      Integrable (fun X : C(Icc a b, ℝ) => f (fun i => X (x i)))
        (Q : Measure C(Icc a b, ℝ)) ∧
      Integrable (fun X : C(Icc a b, ℝ) => f (fun i => X (x i)))
        (R : Measure C(Icc a b, ℝ)) ∧
      (∫ X : C(Icc a b, ℝ), f (fun i => X (x i)) ∂Q) ≤
        ∫ X : C(Icc a b, ℝ), f (fun i => X (x i)) ∂R) :
    ∀ F : C(C(Icc a b, ℝ), ℝ), (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      Monotone F →
      Integrable F (Q : Measure C(Icc a b, ℝ)) ∧
      Integrable F (R : Measure C(Icc a b, ℝ)) ∧
      (∫ X, F X ∂Q) ≤ ∫ X, F X ∂R := by
  classical
  intro F hbound hmono
  obtain ⟨C, hC⟩ := hbound
  -- Choose continuous increasing reconstructions at successively smaller scales.
  have hscale : Tendsto (fun m : ℕ => (2⁻¹ : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose n x L hL hLmono happrox using
    (fun m : ℕ => exists_finite_evaluation_reconstruction (a := a) (b := b)
      ((2⁻¹ : ℝ) ^ m) (pow_pos (by norm_num) m))
  let samples := fun (m : ℕ) (X : C(Icc a b, ℝ)) (i : Fin (n m)) => X (x m i)
  let A := fun (m : ℕ) (X : C(Icc a b, ℝ)) => F (L m (samples m X))
  -- Compact uniform continuity gives uniform convergence for each fixed path.
  have hpath : ∀ X : C(Icc a b, ℝ),
      Tendsto (fun m => L m (samples m X)) atTop (𝓝 X) := by
    intro X
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous X.continuous) (ε / 2) (half_pos hε)
    filter_upwards [hscale.eventually (gt_mem_nhds hδ)] with m hm
    have herror : dist (L m (samples m X)) X ≤ ε / 2 :=
      happrox m X (ε / 2) (half_pos hε).le (fun u v huv =>
        (hmod (huv.trans_lt hm)).le)
    exact herror.trans_lt (half_lt_self hε)
  -- Compose the path test with each reconstruction to obtain a finite vector test.
  have horder : ∀ m, Integrable (A m) (Q : Measure C(Icc a b, ℝ)) ∧
      Integrable (A m) (R : Measure C(Icc a b, ℝ)) ∧
      (∫ X, A m X ∂Q) ≤ ∫ X, A m X ∂R := by
    intro m
    exact hfin (n m) (x m) ⟨fun v => F (L m v), F.continuous.comp (hL m)⟩
      ⟨C, fun v => hC (L m v)⟩ (hmono.comp (hLmono m))
  have hlimit : ∀ X, Tendsto (fun m => A m X) atTop (𝓝 (F X)) :=
    fun X => F.continuous.continuousAt.tendsto.comp (hpath X)
  have hint (μ : Measure C(Icc a b, ℝ)) [IsFiniteMeasure μ] : Integrable F μ :=
    (integrable_const C).mono' F.continuous.measurable.aestronglyMeasurable
      (ae_of_all μ (fun X => (Real.norm_eq_abs (F X)).symm ▸ hC X))
  -- The common bound permits dominated convergence under each probability law.
  have hconv (μ : Measure C(Icc a b, ℝ)) [IsFiniteMeasure μ]
      (hA : ∀ m, Integrable (A m) μ) :
      Tendsto (fun m => ∫ X, A m X ∂μ) atTop (𝓝 (∫ X, F X ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (hA m).aestronglyMeasurable) (integrable_const C)
      (fun m => ae_of_all _ (fun X => (Real.norm_eq_abs (A m X)).symm ▸ hC _))
      (ae_of_all _ hlimit)
  exact ⟨hint Q, hint R, le_of_tendsto_of_tendsto
    (hconv Q (fun m => (horder m).1)) (hconv R (fun m => (horder m).2.1))
    (Eventually.of_forall (fun m => (horder m).2.2))⟩

/-- Bounded continuous increasing tests of every finite joint evaluation imply
comparison of every bounded Borel measurable increasing path test. This is the
finite-evaluation order step KM-GEN-FINITE-PATH-ORDER for the CONTDOM order-limit
argument, including empty and singleton time intervals. -/
theorem integral_increasing_borel_path_test_le_of_finite_evaluations {a b : ℝ}
    (Q R : ProbabilityMeasure C(Icc a b, ℝ))
    (hfin : ∀ (n : ℕ) (x : Fin n → Icc a b) (f : C((Fin n → ℝ), ℝ)),
      (∃ C : ℝ, ∀ v, |f v| ≤ C) → Monotone f →
      Integrable (fun X : C(Icc a b, ℝ) => f (fun i => X (x i)))
        (Q : Measure C(Icc a b, ℝ)) ∧
      Integrable (fun X : C(Icc a b, ℝ) => f (fun i => X (x i)))
        (R : Measure C(Icc a b, ℝ)) ∧
      (∫ X : C(Icc a b, ℝ), f (fun i => X (x i)) ∂Q) ≤
        ∫ X : C(Icc a b, ℝ), f (fun i => X (x i)) ∂R) :
    ∀ G : C(Icc a b, ℝ) → ℝ, Measurable G →
      (∃ C : ℝ, ∀ X, |G X| ≤ C) → Monotone G →
      Integrable G (Q : Measure C(Icc a b, ℝ)) ∧
      Integrable G (R : Measure C(Icc a b, ℝ)) ∧
      (∫ X, G X ∂Q) ≤ ∫ X, G X ∂R := by
  -- Apply the accepted continuous-to-Borel extension after the reconstruction step.
  exact integral_increasing_borel_path_test_le_of_continuous Q R
    (integral_increasing_continuous_path_test_le_of_finite_evaluations Q R hfin)

end PathLaws
