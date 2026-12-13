module

public import PathLaws.Measure.IncreasingPathTestsAux
public import PathLaws.BrownianBridgeGibbs.ConditionalComparisonTests
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Finite-evaluation approximation of exterior path tests. -/

@[expose] public section

namespace PathLaws.BrownianBridgeGibbs

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

/-- The interpolations supplied by `exists_interior_grid_interpolation` can be
chosen to converge to each continuous path as the mesh tends to zero. -/
theorem exists_convergent_interior_grid_interpolation {s t : ℝ} (h : s < t) :
    ∃ (k : ℕ → ℕ) (τ : ∀ n, Fin (k n) → Ioo s t)
      (L : ∀ n, (Fin (k n) → ℝ) → C(Icc s t, ℝ)),
      (∀ n, Continuous (L n)) ∧
      ∀ X : C(Icc s t, ℝ),
        Tendsto (fun n => L n (fun i =>
          X ⟨(τ n i).1, (τ n i).2.1.le, (τ n i).2.2.le⟩)) atTop (𝓝 X) := by
  -- Choose the accepted interpolations on a sequence of shrinking meshes.
  have hscale : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose k τ L hτ hL hmono happrox using
    (fun n : ℕ => exists_interior_grid_interpolation h ((2⁻¹ : ℝ) ^ n)
      (pow_pos (by norm_num) n))
  refine ⟨k, τ, L, hL, ?_⟩
  -- Uniform continuity of each path turns the mesh estimate into convergence.
  intro X
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous X.continuous) (ε / 2) (half_pos hε)
  filter_upwards [hscale.eventually (gt_mem_nhds hδ)] with n hn
  have herror : dist (L n (fun i =>
      X ⟨(τ n i).1, (τ n i).2.1.le, (τ n i).2.2.le⟩)) X ≤ ε / 2 :=
    happrox n X (ε / 2) (half_pos hε).le (fun u v huv =>
      (hmod (huv.trans_lt hn)).le)
  exact herror.trans_lt (half_lt_self hε)


private noncomputable def leftProjection (a : ℝ) (m : ℕ) : C(Iic a, Icc (a - m - 1) a) := by
  have h : a - m - 1 ≤ a := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  exact ⟨fun x => Set.projIcc _ _ h x.1, continuous_projIcc.comp continuous_subtype_val⟩

private noncomputable def rightProjection (b : ℝ) (m : ℕ) : C(Ici b, Icc b (b + m + 1)) := by
  have h : b ≤ b + m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  exact ⟨fun x => Set.projIcc _ _ h x.1, continuous_projIcc.comp continuous_subtype_val⟩

private def leftRestriction (a : ℝ) (m : ℕ) : C(Icc (a - m - 1) a, Iic a) :=
  ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

private def rightRestriction (b : ℝ) (m : ℕ) : C(Icc b (b + m + 1), Ici b) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

private theorem tendsto_leftClamp (a : ℝ) (X : C(Iic a, ℝ)) :
    Tendsto (fun m : ℕ => (X.comp (leftRestriction a m)).comp (leftProjection a m))
      atTop (𝓝 X) := by
  -- A compact set has a lower bound, so a sufficiently large window contains it.
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨c, hc⟩ := (hK.image continuous_subtype_val).bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt (a - c)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro x hx
  have hcx : c ≤ (x : ℝ) := hc ⟨x, hx, rfl⟩
  have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hxmem : (x : ℝ) ∈ Icc (a - m - 1) a := ⟨by linarith, x.2⟩
  simpa only [ContinuousMap.coe_comp, Function.comp_apply, leftRestriction,
    leftProjection, ContinuousMap.coe_mk, Set.projIcc_of_mem _ hxmem, dist_self] using hε

private theorem tendsto_rightClamp (b : ℝ) (X : C(Ici b, ℝ)) :
    Tendsto (fun m : ℕ => (X.comp (rightRestriction b m)).comp (rightProjection b m))
      atTop (𝓝 X) := by
  -- A compact set has an upper bound, so a sufficiently large window contains it.
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨c, hc⟩ := (hK.image continuous_subtype_val).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (c - b)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro x hx
  have hcx : (x : ℝ) ≤ c := hc ⟨x, hx, rfl⟩
  have hNm : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hxmem : (x : ℝ) ∈ Icc b (b + m + 1) := ⟨x.2, by linarith⟩
  simpa only [ContinuousMap.coe_comp, Function.comp_apply, rightRestriction,
    rightProjection, ContinuousMap.coe_mk, Set.projIcc_of_mem _ hxmem, dist_self] using hε


/-- Finite exterior evaluations determine the bounded continuous exterior tests
in `ae_conditional_bridge_comparison`, with bounded whole-path weights. The
integrability guards on the cylinder premise hold automatically for these tests. -/
theorem integral_exterior_test_le_of_finite_evaluations {a b : ℝ} (_hab : a < b)
    (ν : ProbabilityMeasure C(ℝ, ℝ)) (A B : C(ℝ, ℝ) →ᵇ ℝ)
    (hfin : ∀ (j k : ℕ) (x : Fin j → Iic a) (y : Fin k → Ici b)
      (f : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ), (∀ z, 0 ≤ f z) →
      Integrable (fun p => f (fun i => p (x i).1, fun i => p (y i).1) * A p) (ν : Measure C(ℝ, ℝ)) →
      Integrable (fun p => f (fun i => p (x i).1, fun i => p (y i).1) * B p) (ν : Measure C(ℝ, ℝ)) →
      (∫ p, f (fun i => p (x i).1, fun i => p (y i).1) * A p ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, f (fun i => p (x i).1, fun i => p (y i).1) * B p ∂(ν : Measure C(ℝ, ℝ))) :
    ∀ g : (C(Iic a, ℝ) × C(Ici b, ℝ)) →ᵇ ℝ, (∀ q, 0 ≤ g q) →
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * A p) (ν : Measure C(ℝ, ℝ)) ∧
      Integrable (fun p => g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * B p) (ν : Measure C(ℝ, ℝ)) ∧
      (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * A p ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
        p.comp ⟨Subtype.val, continuous_subtype_val⟩) * B p ∂(ν : Measure C(ℝ, ℝ)) := by
  classical
  intro g hg
  let O : C(ℝ, ℝ) → C(Iic a, ℝ) × C(Ici b, ℝ) := fun p =>
    (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩)
  have hO : Continuous O := (ContinuousMap.continuous_precomp _).prodMk
    (ContinuousMap.continuous_precomp _)
  refine ⟨?_, ?_, ?_⟩
  · exact ((g.compContinuous ⟨O, hO⟩) * A).integrable (μ := (ν : Measure C(ℝ, ℝ)))
  · exact ((g.compContinuous ⟨O, hO⟩) * B).integrable (μ := (ν : Measure C(ℝ, ℝ)))
  -- Choose interpolation sequences on both windows, independently for each clamp.
  have hl (m : ℕ) : a - m - 1 < a := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hr (m : ℕ) : b < b + m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  choose kl τl Ll hLl hliml using fun m => exists_convergent_interior_grid_interpolation (hl m)
  choose kr τr Lr hLr hlimr using fun m => exists_convergent_interior_grid_interpolation (hr m)
  let xl (m n : ℕ) (i : Fin (kl m n)) : Iic a :=
    ⟨(τl m n i).1, (τl m n i).2.2.le⟩
  let xr (m n : ℕ) (i : Fin (kr m n)) : Ici b :=
    ⟨(τr m n i).1, (τr m n i).2.1.le⟩
  let R (m n : ℕ) (v : (Fin (kl m n) → ℝ) × (Fin (kr m n) → ℝ)) :
      C(Iic a, ℝ) × C(Ici b, ℝ) :=
    ((Ll m n v.1).comp (leftProjection a m), (Lr m n v.2).comp (rightProjection b m))
  have hR (m n : ℕ) : Continuous (R m n) := by
    exact (((ContinuousMap.continuous_precomp _).comp (hLl m n)).comp continuous_fst).prodMk
      (((ContinuousMap.continuous_precomp _).comp (hLr m n)).comp continuous_snd)
  let F (m n : ℕ) : ((Fin (kl m n) → ℝ) × (Fin (kr m n) → ℝ)) →ᵇ ℝ :=
    g.compContinuous ⟨R m n, hR m n⟩
  let T (m : ℕ) (q : C(Iic a, ℝ) × C(Ici b, ℝ)) :=
    ((q.1.comp (leftRestriction a m)).comp (leftProjection a m),
     (q.2.comp (rightRestriction b m)).comp (rightProjection b m))
  have hT (m : ℕ) : Continuous (T m) := by
    exact (((ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_precomp _)).comp
      continuous_fst).prodMk
      (((ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_precomp _)).comp
      continuous_snd)
  let H (m n : ℕ) (p : C(ℝ, ℝ)) :=
    F m n (fun i => p (xl m n i).1, fun i => p (xr m n i).1)
  -- On a fixed window, uniform interpolation convergence survives precomposition.
  have hmesh (m : ℕ) (p : C(ℝ, ℝ)) :
      Tendsto (fun n => H m n p) atTop (𝓝 (g (T m (O p)))) := by
    have hl' := (ContinuousMap.continuous_precomp (leftProjection a m)).continuousAt.tendsto.comp
      (hliml m ((O p).1.comp (leftRestriction a m)))
    have hr' := (ContinuousMap.continuous_precomp (rightProjection b m)).continuousAt.tendsto.comp
      (hlimr m ((O p).2.comp (rightRestriction b m)))
    apply g.continuous.continuousAt.tendsto.comp
    simpa only [← nhds_prod_eq, Function.comp_def, ContinuousMap.coe_comp, ContinuousMap.coe_mk, O, R, T, xl, xr, leftRestriction, rightRestriction] using hl'.prodMk hr'
  have hHcont (m n : ℕ) : Continuous (H m n) := by
    exact (F m n).continuous.comp ((continuous_pi fun i => continuous_eval_const _).prodMk
      (continuous_pi fun i => continuous_eval_const _))
  have hbound (m n : ℕ) (p : C(ℝ, ℝ)) : ‖H m n p‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  -- Dominated convergence passes the finite-test inequalities through each mesh.
  have hfixed (m : ℕ) :
      (∫ p, g (T m (O p)) * A p ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (T m (O p)) * B p ∂(ν : Measure C(ℝ, ℝ)) := by
    have hc (D : C(ℝ, ℝ) →ᵇ ℝ) :
        Tendsto (fun n => ∫ p, H m n p * D p ∂(ν : Measure C(ℝ, ℝ))) atTop
          (𝓝 (∫ p, g (T m (O p)) * D p ∂(ν : Measure C(ℝ, ℝ)))) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖D‖)
      · intro n
        exact ((hHcont m n).mul D.continuous).measurable.aestronglyMeasurable
      · exact integrable_const _
      · intro n
        exact ae_of_all _ (fun p => by
          rw [norm_mul]
          exact mul_le_mul (hbound m n p) (D.norm_coe_le_norm p) (norm_nonneg _) (norm_nonneg _))
      · exact ae_of_all _ (fun p => (hmesh m p).mul tendsto_const_nhds)
    have hi (n : ℕ) (D : C(ℝ, ℝ) →ᵇ ℝ) :
        Integrable (fun p => H m n p * D p) (ν : Measure C(ℝ, ℝ)) := by
      apply (integrable_const (‖g‖ * ‖D‖)).mono'
        ((hHcont m n).mul D.continuous).measurable.aestronglyMeasurable
      exact ae_of_all _ (fun p => by
        change ‖H m n p * D p‖ ≤ ‖g‖ * ‖D‖
        rw [norm_mul]
        exact mul_le_mul (hbound m n p) (D.norm_coe_le_norm p) (norm_nonneg _) (norm_nonneg _))
    apply le_of_tendsto_of_tendsto (hc A) (hc B)
    exact Eventually.of_forall (fun n => hfin _ _ (xl m n) (xr m n) (F m n) (fun z => hg _)
      (hi n A) (hi n B))
  -- The clamped exterior paths converge on every compact set.
  have hclamp (p : C(ℝ, ℝ)) : Tendsto (fun m => g (T m (O p))) atTop (𝓝 (g (O p))) := by
    apply g.continuous.continuousAt.tendsto.comp
    simpa only [← nhds_prod_eq, Prod.mk.eta] using
      ((tendsto_leftClamp a (O p).1).prodMk (tendsto_rightClamp b (O p).2))
  -- A second bounded convergence limit removes the clamps.
  have hc (D : C(ℝ, ℝ) →ᵇ ℝ) :
      Tendsto (fun m => ∫ p, g (T m (O p)) * D p ∂(ν : Measure C(ℝ, ℝ))) atTop
        (𝓝 (∫ p, g (O p) * D p ∂(ν : Measure C(ℝ, ℝ)))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ * ‖D‖)
    · intro m
      exact (((g.continuous.comp ((hT m).comp hO)).mul D.continuous).measurable.aestronglyMeasurable)
    · exact integrable_const _
    · intro m
      exact ae_of_all _ (fun p => by
        rw [norm_mul]
        exact mul_le_mul (g.norm_coe_le_norm _) (D.norm_coe_le_norm p) (norm_nonneg _) (norm_nonneg _))
    · exact ae_of_all _ (fun p => (hclamp p).mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto (hc A) (hc B) (Eventually.of_forall hfixed)

end PathLaws.BrownianBridgeGibbs
