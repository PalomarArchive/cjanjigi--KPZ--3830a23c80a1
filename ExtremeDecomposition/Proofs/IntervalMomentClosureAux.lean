module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.HasSupportClosureProperty
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ExtremeDecomposition

/-- The bounded monotone-class step in Dynkin §4.2.B: on the interval, a linear
class closed under bounded limits and containing continuous tests contains every
bounded Borel test. Closed-set cutoffs supply the generating indicators. -/
theorem boundedMeasurable_mem_of_continuous_unitInterval_mem
    (H : Set (unitInterval → ℝ))
    (hadd : ∀ f ∈ H, ∀ g ∈ H, (fun x => f x + g x) ∈ H)
    (hscale : ∀ (c : ℝ) (f : unitInterval → ℝ), f ∈ H → (fun x => c * f x) ∈ H)
    (hlim : ∀ (f : ℕ → unitInterval → ℝ) (g : unitInterval → ℝ),
      (∀ n, f n ∈ H) → TendstoBoundedly f g → g ∈ H)
    (hcont : ∀ f : C(unitInterval, ℝ), (f : unitInterval → ℝ) ∈ H)
    (f : unitInterval → ℝ) (hf : IsBoundedMeasurable inferInstance f) : f ∈ H := by
  classical
  have hconst (c : ℝ) : (fun _ : unitInterval => c) ∈ H :=
    hcont (ContinuousMap.const _ c)
  have hsub (u v : unitInterval → ℝ) (hu : u ∈ H) (hv : v ∈ H) :
      (fun x => u x - v x) ∈ H := by
    simpa only [neg_one_mul, sub_eq_add_neg] using hadd u hu _ (hscale (-1) v hv)
  -- Continuous cutoffs converge boundedly to each closed-set indicator.
  have hclosed (s : Set unitInterval) (hs : IsClosed s) :
      s.indicator (fun _ => (1 : ℝ)) ∈ H := by
    let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by positivity
    let u : ℕ → C(unitInterval, ℝ) := fun n =>
      ⟨fun x => (thickenedIndicator (hδ n) s x : ℝ),
        NNReal.continuous_coe.comp (thickenedIndicator (hδ n) s).continuous⟩
    have hpoint := thickenedIndicator_tendsto_indicator_closure hδ
      tendsto_one_div_add_atTop_nhds_zero_nat s
    refine hlim (fun n => u n) _ (fun n => hcont (u n)) ⟨?_, 1, ?_⟩
    · intro x
      have hx := NNReal.continuous_coe.continuousAt.tendsto.comp
        ((tendsto_pi_nhds.mp hpoint) x)
      simpa only [u, ContinuousMap.coe_mk, Function.comp_def, hs.closure_eq, NNReal.coe_indicator,
        NNReal.coe_one] using hx
    · intro n x
      change |(thickenedIndicator (hδ n) s x : ℝ)| ≤ 1
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hδ n) s x
  -- The indicator class is a Dynkin system containing the closed-set π-system.
  have hindicator (s : Set unitInterval) (hs : MeasurableSet s) :
      s.indicator (fun _ => (1 : ℝ)) ∈ H := by
    refine MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed ?_ (fun t ht => hclosed t ht) ?_ ?_ s hs
    · simpa only [Set.indicator_empty] using hconst 0
    · intro t _ ht
      rw [Set.indicator_compl]
      exact hsub _ _ (hconst 1) ht
    · intro s hdisj _ hmem
      let v : ℕ → unitInterval → ℝ := fun n =>
        (⋃ i ∈ Finset.range n, s i).indicator (fun _ => 1)
      have hv (n : ℕ) : v n ∈ H := by
        have hsum (t : Finset ℕ) : (fun x => ∑ i ∈ t, (s i).indicator (fun _ => (1 : ℝ)) x) ∈ H := by
          induction t using Finset.induction_on with
          | empty => simpa only [Finset.sum_empty] using hconst 0
          | @insert i t hi ih =>
            simpa only [Finset.sum_insert hi] using hadd _ (hmem i) _ ih
        change (⋃ i ∈ Finset.range n, s i).indicator (fun _ => (1 : ℝ)) ∈ H
        rw [Finset.indicator_biUnion _ _ (hdisj.set_pairwise _)]
        exact hsum _
      refine hlim v _ hv ⟨?_, 1, ?_⟩
      · intro x
        by_cases hx : x ∈ ⋃ i, s i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_gt_atTop i] with n hn
          have hxn : x ∈ ⋃ j ∈ Finset.range n, s j :=
            Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn, hi⟩⟩
          simp only [v, Set.indicator_of_mem hxn, Set.indicator_of_mem hx]
        · have hxn (n : ℕ) : x ∉ ⋃ i ∈ Finset.range n, s i := by
            intro h
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
            obtain ⟨_, hxi⟩ := Set.mem_iUnion.mp hi
            exact hx (Set.mem_iUnion.mpr ⟨i, hxi⟩)
          simpa only [v, Set.indicator_of_notMem (hxn _), Set.indicator_of_notMem hx] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · intro n x
        by_cases hx : x ∈ ⋃ i ∈ Finset.range n, s i <;>
          simp only [v, Set.indicator, hx, ↓reduceIte, abs_one, abs_zero, zero_le_one, le_refl]
  -- Finite linear combinations give all simple tests.
  have hsimple (u : SimpleFunc unitInterval ℝ) : (u : unitInterval → ℝ) ∈ H := by
    induction u using SimpleFunc.induction with
    | @const c s hs =>
      have heq : (fun x => c * s.indicator (fun _ => (1 : ℝ)) x) =
          (SimpleFunc.piecewise s hs (SimpleFunc.const _ c) (SimpleFunc.const _ 0) :
            unitInterval → ℝ) := by
        ext x
        rw [← Set.indicator_const_mul]
        simp only [mul_one, SimpleFunc.piecewise_apply,
          SimpleFunc.const_apply, Set.indicator_apply]
      rw [← heq]
      exact hscale c _ (hindicator s hs)
    | add _ hu hv => exact hadd _ hu _ hv
  -- Bounded simple approximations retain the bound of the Borel test.
  obtain ⟨hfmeas, C, hC⟩ := hf
  have hstrong : StronglyMeasurable f := hfmeas.stronglyMeasurable
  have hCnonneg : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  refine hlim (fun n => hstrong.approxBounded C n) f
    (fun n => hsimple _) ⟨?_, C, ?_⟩
  · intro x
    exact hstrong.tendsto_approxBounded_of_norm_le (hC x)
  · intro n x
    exact hstrong.norm_approxBounded_le hCnonneg n x

end ExtremeDecomposition

end
