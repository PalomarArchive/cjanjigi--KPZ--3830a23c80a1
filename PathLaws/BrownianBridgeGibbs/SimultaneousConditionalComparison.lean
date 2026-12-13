module

public import PathLaws.BrownianBridgeGibbs.ConditionalComparisonTests
public import PathLaws.Measure.ProbabilityWeakBorel
public import PathLaws.Measure.IncreasingBorelTests
public import PathLaws.Frozen.KM.OCYGibbs.IsStochasticallyDominated

/-! Simultaneous conditional bridge comparison. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PathLaws.BrownianBridgeGibbs

/-- Weighted exterior tests imply simultaneous conditional stochastic order;
this is the observation-space form of `ae_conditional_bridge_comparison_of_observation`,
extended by `integral_increasing_borel_path_test_le_of_continuous`. -/
theorem ae_conditional_bridge_stochastically_dominated_of_observation
    {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y] [NormalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Ω → C(Set.Icc a b, ℝ)) (O : Ω → Y) (hV : Measurable V) (hO : Measurable O)
    [(μ.map O).WeaklyRegular] (e₀ e₁ : Y → ℝ) (he₀ : Continuous e₀) (he₁ : Continuous e₁)
    (htest : ∀ f : C(Set.Icc a b, ℝ) →ᵇ ℝ, Monotone f →
      ∀ g : Y →ᵇ ℝ, (∀ y, 0 ≤ g y) →
      (∫ ω, g (O ω) * (∫ v, f v ∂(brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W :
        Measure C(Set.Icc a b, ℝ))) ∂μ) ≤ ∫ ω, g (O ω) * f (V ω) ∂μ) :
    ∀ᵐ ω ∂μ, PathLaws.is_stochastically_dominated
      (brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W : Measure C(Set.Icc a b, ℝ))
      (condDistrib V O μ (O ω)) := by
  classical
  let X := C(Set.Icc a b, ℝ)
  let T := {f : X →ᵇ ℝ // Monotone f}
  let : SecondCountableTopology (ProbabilityMeasure X) := PathLaws.probabilityMeasure_secondCountableTopology
  let U : T → Set (ProbabilityMeasure X × ProbabilityMeasure X) := fun f =>
    {q | (∫ x, f.1 x ∂(q.2 : Measure X)) < ∫ x, f.1 x ∂(q.1 : Measure X)}
  -- Strict violations are open in the product of weak probability topologies.
  have hU : ∀ f, IsOpen (U f) := by
    intro f
    exact isOpen_lt ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.1).comp continuous_snd)
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.1).comp continuous_fst)
  obtain ⟨S, hSc, hcover⟩ := isOpen_iUnion_countable U hU
  let : Countable S := hSc.to_subtype
  -- Intersect the fixed-test conull events for the selected tests.
  have hae : ∀ᵐ ω ∂μ, ∀ f : S,
      (∫ v, f.1.1 v ∂(brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W : Measure X)) ≤
      ∫ v, f.1.1 v ∂condDistrib V O μ (O ω) := by
    rw [ae_all_iff]
    intro f
    exact (ae_conditional_bridge_comparison_of_observation hab W μ V O hV hO e₀ e₁ he₀ he₁
      f.1.1 (htest f.1.1 f.1.2)).2.mono (fun _ h => h.2.2)
  filter_upwards [hae] with ω hω
  let Q : ProbabilityMeasure X := brownianBridgeLaw hab (e₀ (O ω)) (e₁ (O ω)) W
  let R : ProbabilityMeasure X := ⟨condDistrib V O μ (O ω), inferInstance⟩
  -- A violation by any test belongs to a selected open violation set.
  have hall : ∀ f : T, (∫ x, f.1 x ∂(Q : Measure X)) ≤ ∫ x, f.1 x ∂(R : Measure X) := by
    intro f
    by_contra hn
    have hm : (Q, R) ∈ ⋃ f, U f := mem_iUnion.mpr ⟨f, lt_of_not_ge hn⟩
    rw [← hcover] at hm
    obtain ⟨g, hg, hviol⟩ := mem_iUnion₂.mp hm
    exact (not_lt_of_ge (hω ⟨g, hg⟩)) hviol
  -- Extend from continuous tests to the frozen measurable-test order.
  intro F hF hbound hmono
  apply PathLaws.integral_increasing_borel_path_test_le_of_continuous Q R ?_ F hF hbound
  · exact fun x y hxy => hmono hxy
  · intro F hFbound hFmono
    obtain ⟨C, hC⟩ := hFbound
    let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound F (2 * C) (by
      intro x y
      calc
        dist (F x) (F y) ≤ ‖F x‖ + ‖F y‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * C := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          linarith only [hC x, hC y])
    have hfmono : Monotone f := fun x y hxy => hFmono x y hxy
    exact ⟨f.integrable (μ := (Q : Measure X)), f.integrable (μ := (R : Measure X)), hall ⟨f, hfmono⟩⟩

/-- The exterior-tested inequalities imply one simultaneous conditional stochastic
order. This is the countable-test form of `ae_conditional_bridge_comparison`,
followed by `integral_increasing_borel_path_test_le_of_continuous`. -/
theorem ae_conditional_bridge_stochastically_dominated {a b : ℝ} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (ν : ProbabilityMeasure C(ℝ, ℝ))
    (htest : ∀ f : C(Set.Icc a b, ℝ) →ᵇ ℝ, Monotone f →
      ∀ g : (C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ)) →ᵇ ℝ, (∀ q, 0 ≤ g q) →
      (∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          (∫ v, f v ∂(brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))) ∂(ν : Measure C(ℝ, ℝ))) ≤
      ∫ p, g (p.comp ⟨Subtype.val, continuous_subtype_val⟩,
          p.comp ⟨Subtype.val, continuous_subtype_val⟩) *
          f (p.comp ⟨Subtype.val, continuous_subtype_val⟩) ∂(ν : Measure C(ℝ, ℝ))) :
    ∀ᵐ p ∂(ν : Measure C(ℝ, ℝ)),
      PathLaws.is_stochastically_dominated
        (brownianBridgeLaw hab (p a) (p b) W : Measure C(Set.Icc a b, ℝ))
        (condDistrib
          (fun p : C(ℝ, ℝ) => p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc a b, ℝ)))
          (fun p : C(ℝ, ℝ) => (p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Iic a, ℝ)),
            p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici b, ℝ))))
          (ν : Measure C(ℝ, ℝ))
          (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩)) := by
  let : LocallyCompactSpace (Set.Iic a) := isClosed_Iic.locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici b) := isClosed_Ici.locallyCompactSpace
  -- Restrict the full path to the segment and its two exterior half-lines.
  let O : C(ℝ, ℝ) → C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ) := fun p =>
    (p.comp ⟨Subtype.val, continuous_subtype_val⟩, p.comp ⟨Subtype.val, continuous_subtype_val⟩)
  let V : C(ℝ, ℝ) → C(Set.Icc a b, ℝ) := fun p =>
    p.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hO : Continuous O := (ContinuousMap.continuous_precomp _).prodMk (ContinuousMap.continuous_precomp _)
  have hV : Continuous V := ContinuousMap.continuous_precomp _
  -- Specialize the simultaneous comparison to endpoint evaluation.
  exact ae_conditional_bridge_stochastically_dominated_of_observation hab W
    (ν : Measure C(ℝ, ℝ)) V O hV.measurable hO.measurable
    (fun q => q.1 ⟨a, le_rfl⟩) (fun q => q.2 ⟨b, le_rfl⟩)
    ((continuous_eval_const (⟨a, le_rfl⟩ : Set.Iic a)).comp continuous_fst)
    ((continuous_eval_const (⟨b, le_rfl⟩ : Set.Ici b)).comp continuous_snd) htest

end PathLaws.BrownianBridgeGibbs
