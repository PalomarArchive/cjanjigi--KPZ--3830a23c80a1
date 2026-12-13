module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic

/-!
Positive continuous extension from rational values with compact-window bounds.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PathLaws

/-- Uniform continuity and a positive lower bound on each rational window,
as used in Appendix D, `lm:density`. -/
def RegularRationalValues (u : ℚ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    UniformContinuousOn u {q : ℚ | -(k : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ k} ∧
    ∃ m : ℕ, 0 < m ∧
      ∀ q : ℚ, -(k : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ k →
        1 / (m : ℝ) ≤ u q

private theorem window_limits (u : ℚ → ℝ) (hu : RegularRationalValues u)
    (x : ℝ) : ∃ c, Tendsto u (comap ((↑) : ℚ → ℝ) (𝓝 x)) (𝓝 c) := by
  -- Work inside a larger compact window so rational approximations stay in it.
  obtain ⟨k, hk⟩ := exists_nat_gt (|x| + 1)
  have hk1 : 1 ≤ k := by
    have := abs_nonneg x
    exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  let s : Set ℚ := {q | -(k : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ k}
  have hn : Ioo (-(k : ℝ)) k ∈ 𝓝 x := Ioo_mem_nhds (by linarith [neg_abs_le x])
    (by linarith [le_abs_self x])
  have hclosure : closure (((↑) : ℚ → ℝ) '' s) ∈ 𝓝 x := by
    apply mem_of_superset hn
    exact (Rat.denseRange_cast.subset_closure_image_preimage_of_isOpen isOpen_Ioo).trans
      (closure_mono (image_mono (fun q hq => ⟨hq.1.le, hq.2.le⟩)))
  -- Uniform continuity and completeness give the sequence-independent local limit.
  exact uniform_extend_subtype (hu k hk1).1.restrict
    Rat.isUniformEmbedding_coe_real Rat.denseRange_cast hclosure
    (isClosed_le continuous_const Rat.continuous_coe_real |>.inter
      (isClosed_le Rat.continuous_coe_real continuous_const)) (fun _ h => h)

/-- Rational values satisfying the compact-window conditions have a unique
positive continuous extension (Appendix D, `lm:density`). -/
theorem exists_unique_positive_continuous_extension
    (u : ℚ → ℝ) (hu : RegularRationalValues u) :
    ∃! f : C(ℝ, ℝ), (∀ x, 0 < f x) ∧ ∀ q : ℚ, f q = u q := by
  -- The dense extension glues the local limits and recovers every rational value.
  let di := Rat.isDenseEmbedding_coe_real.isDenseInducing
  let f : C(ℝ, ℝ) := ⟨di.extend u, di.continuous_extend (window_limits u hu)⟩
  have hq : ∀ q : ℚ, f q = u q := di.extend_eq' (window_limits u hu)
  -- Pass the positive lower bound from a surrounding window to its limit.
  have hpos : ∀ x, 0 < f x := by
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt (|x| + 1)
    have hk1 : 1 ≤ k := by
      exact_mod_cast (show (1 : ℝ) ≤ k by linarith [abs_nonneg x])
    obtain ⟨m, hm, hbound⟩ := (hu k hk1).2
    have := di.comap_nhds_neBot x
    have ht : Tendsto u (comap ((↑) : ℚ → ℝ) (𝓝 x)) (𝓝 (f x)) := by
      obtain ⟨c, hc⟩ := window_limits u hu x
      change Tendsto u _ (𝓝 (di.extend u x))
      rwa [di.extend_eq_of_tendsto hc]
    have he : ∀ᶠ q : ℚ in comap ((↑) : ℚ → ℝ) (𝓝 x), 1 / (m : ℝ) ≤ u q := by
      apply (eventually_comap.mpr ?_)
      filter_upwards [Ioo_mem_nhds (show -(k : ℝ) < x by linarith [neg_abs_le x])
        (show x < (k : ℝ) by linarith [le_abs_self x])] with y hy
      intro q hqy
      exact hbound q (hqy ▸ hy.1.le) (hqy ▸ hy.2.le)
    exact lt_of_lt_of_le (by positivity) (ge_of_tendsto ht he)
  refine ⟨f, ⟨hpos, hq⟩, ?_⟩
  -- Continuous extensions agreeing on the dense rational set are equal.
  intro g hg
  apply ContinuousMap.ext
  exact congrFun (di.extend_unique hg.2 g.continuous).symm

end PathLaws
