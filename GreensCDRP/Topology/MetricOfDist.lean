module

public import Mathlib.Topology.MetricSpace.Polish
import Mathlib

/-!
# Metric structures given by a distance function

Helper item Q02 of the Run 028 ICM/CICM blueprint (revision 2, module B). Every statement is
generic in the carrier `X` and takes the metric structure `M` explicitly, so no instance search on
a concrete carrier (in particular `↥cicm`, which has an ambient pointwise topology) is involved.
-/

public section

namespace GreensCDRP

open Filter Topology TopologicalSpace

/-- B1: a distance function satisfying the metric axioms is the distance of a metric structure. -/
theorem exists_metricSpace_of_dist {X : Type*} (d : X → X → ℝ) (h0 : ∀ x, d x x = 0)
    (hc : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (he : ∀ x y, d x y = 0 → x = y) :
    ∃ M : MetricSpace X, ∀ x y, @dist X M.toDist x y = d x y :=
  ⟨{ dist := d, dist_self := h0, dist_comm := hc, dist_triangle := ht,
     eq_of_dist_eq_zero := fun {x y} h => he x y h }, fun _ _ => rfl⟩

/-- B2: two metric structures with the same distance are equal. -/
theorem metricSpace_eq_of_dist_eq {X : Type*} (M₁ M₂ : MetricSpace X)
    (h : ∀ x y, @dist X M₁.toDist x y = @dist X M₂.toDist x y) : M₁ = M₂ :=
  MetricSpace.ext (show (⟨M₁.toDist.dist⟩ : Dist X) = ⟨M₂.toDist.dist⟩ from
    congrArg Dist.mk (funext fun x => funext fun y => h x y))

/-- B3: a topology in which every distance function `dist x ·` is continuous is finer than the
metric topology. -/
theorem le_topology_of_continuous_dist {X : Type*} (M : MetricSpace X) (τ : TopologicalSpace X)
    (h : ∀ x, Continuous[τ, _] fun y => @dist X M.toDist x y) :
    τ ≤ M.toUniformSpace.toTopologicalSpace :=
by
  let _ := M
  rw [TopologicalSpace.le_def]
  intro U hU
  refine (@isOpen_iff_forall_mem_open X τ U).2 fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨{y | dist x y < ε}, fun y hy => hball (Metric.mem_ball'.2 hy), ?_, ?_⟩
  · exact (h x).isOpen_preimage _ isOpen_Iio
  · show dist x x < ε
    rw [dist_self]
    exact hε

/-- B4: sequential continuity for the metric topology, stated through the distance. -/
theorem continuous_of_tendsto_dist {X Y : Type*} [TopologicalSpace Y] (M : MetricSpace X)
    (g : X → Y)
    (h : ∀ (u : ℕ → X) (x : X), Tendsto (fun n => @dist X M.toDist (u n) x) atTop (𝓝 0) →
      Tendsto (fun n => g (u n)) atTop (𝓝 (g x))) :
    Continuous[M.toUniformSpace.toTopologicalSpace, _] g :=
by
  let _ := M
  exact continuous_iff_seqContinuous.2 fun u x hu => h u x (tendsto_iff_dist_tendsto_zero.1 hu)

/-- B5: completeness, stated through the distance. -/
theorem completeSpace_of_dist {X : Type*} (M : MetricSpace X)
    (h : ∀ u : ℕ → X, (∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, @dist X M.toDist (u p) (u q) < ε) →
      ∃ x, Tendsto (fun n => @dist X M.toDist (u n) x) atTop (𝓝 0)) :
    @CompleteSpace X M.toUniformSpace :=
by
  let _ := M
  exact Metric.complete_of_cauchySeq_tendsto fun u hu =>
    (h u (Metric.cauchySeq_iff.1 hu)).imp fun x hx => tendsto_iff_dist_tendsto_zero.2 hx

/-- B6: a topology coarser than a second-countable topology is separable. -/
theorem separableSpace_of_le {X : Type*} {σ τ : TopologicalSpace X}
    (hσ : @SecondCountableTopology X σ) (h : σ ≤ τ) : @SeparableSpace X τ :=
  @DenseRange.separableSpace X X σ (@SecondCountableTopology.to_separableSpace X σ hσ) τ id
    (Function.Surjective.denseRange Function.surjective_id) (continuous_id_of_le h)

/-- B7: a complete separable metric inducing `τ` makes `τ` Polish. -/
theorem polishSpace_of_metric {X : Type*} (τ : TopologicalSpace X) (M : MetricSpace X)
    (hτ : M.toUniformSpace.toTopologicalSpace = τ) (hC : @CompleteSpace X M.toUniformSpace)
    (hS : @SeparableSpace X M.toUniformSpace.toTopologicalSpace) : @PolishSpace X τ :=
by
  subst hτ
  let _ := M
  infer_instance

end GreensCDRP

end
