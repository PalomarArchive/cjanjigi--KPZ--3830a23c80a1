module

public import KPZHorizon.Frozen.HorizonReflection.HorizonReflectedFamily
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Algebra.Group.Order

@[expose] public section

open MeasureTheory Filter Topology

namespace KPZHorizon

/-- H `itm:reflinv`, with KH-E23: spatial reflection of the profile at drift
`-alpha` converges locally uniformly as `alpha` approaches `lam` from above. -/
theorem tendsto_horizon_reflected_family_from_above (F : HorizonPath) (lam : ℝ) :
    Tendsto (fun alpha : ℝ =>
      (F.1 (-alpha)).comp ⟨fun x : ℝ => -x, continuous_neg⟩)
      (𝓝[>] lam) (𝓝 (horizonReflectedFamily F lam)) := by
  -- Negating drift exchanges the two strict one-sided filters.
  have hneg : Tendsto (fun alpha : ℝ => -alpha) (𝓝[>] lam) (𝓝[<] (-lam)) :=
    (Filter.neg_nhdsGT (a := lam)).le
  -- The càdlàg left limit is taken in the continuous-profile topology.
  have hleft := (F.2.tendsto_nhdsLT_leftLim (-lam)).comp hneg
  -- Continuous precomposition reflects the spatial variable in that topology.
  exact (ContinuousMap.continuous_precomp
    (⟨fun x : ℝ => -x, continuous_neg⟩ : C(ℝ, ℝ))).tendsto
      (horizonLeftProfile F (-lam)) |>.comp hleft

/-- H `itm:reflinv`, with KH-E23: the reflected family is measurable for the
coordinate sigma algebra on horizon paths. -/
theorem measurable_horizon_reflected_family : Measurable horizonReflectedFamily := by
  apply Measurable.of_eval
  intro lam
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  -- A fixed sequence of drifts approaches `lam` strictly from above.
  let a : ℕ → ℝ := fun n => lam + 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝[>] lam) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [a, add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Eventually.of_forall fun n => by
        change lam < lam + 1 / ((n : ℝ) + 1)
        exact lt_add_of_pos_right lam (by positivity)
  -- Each approximating coordinate is measurable by the defining sigma algebra.
  have hm (n : ℕ) : Measurable (fun F : HorizonPath => F.1 (-a n) (-x)) :=
    (ContinuousMap.measurable_eval (-x)).comp
      ((measurable_pi_apply (-a n)).comp (comap_measurable (fun F : HorizonPath => F.1)))
  -- Evaluation preserves the profile limit, so measurable limits give the coordinate.
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro F
  exact (continuous_eval_const x).tendsto
    (horizonReflectedFamily F lam) |>.comp
      ((tendsto_horizon_reflected_family_from_above F lam).comp ha)

end KPZHorizon

end
