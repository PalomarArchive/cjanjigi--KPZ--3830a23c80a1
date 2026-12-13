module

public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathSkeletonMeasurable
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace ExtremeDecomposition

/-- Rational observations determine a continuous path, as required for the Q2
continuous-path consequence of Dynkin §9.2. -/
theorem continuousPathSkeleton_injective {E : Type*} [TopologicalSpace E] [T2Space E] :
    Function.Injective (continuousPathSkeleton (E := E)) := by
  intro f g h
  -- Equality on the dense rational times extends to every real time.
  have h_dense : (f : ℝ → E) = g :=
    Rat.denseRange_cast.equalizer f.continuous g.continuous h
  exact ContinuousMap.coe_injective h_dense

private theorem uniformContinuousOn_iff_rat_tests {E : Type*} [PseudoMetricSpace E]
    (f : ℚ → E) (s : Set ℚ) :
    UniformContinuousOn f s ↔
      ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
        ∀ p ∈ s, ∀ q ∈ s, dist p q < (δ : ℝ) → dist (f p) (f q) < (ε : ℝ) := by
  constructor
  · intro h ε hε
    obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp h (ε : ℝ)
      (Rat.cast_pos.mpr hε)
    obtain ⟨δ, hδ, hδd⟩ := exists_pos_rat_lt hd
    exact ⟨δ, hδ, fun p hp q hq hpq => hdist p hp q hq (hpq.trans hδd)⟩
  · intro h
    refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
    obtain ⟨e, he, heε⟩ := exists_pos_rat_lt hε
    obtain ⟨δ, hδ, hdist⟩ := h e he
    exact ⟨δ, Rat.cast_pos.mpr hδ,
      fun p hp q hq hpq => (hdist p hp q hq hpq).trans heε⟩

private theorem measurableSet_uniformContinuousOn_rat {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (s : Set ℚ) :
    MeasurableSet {f : ℚ → E | UniformContinuousOn f s} := by
  -- Rational tolerances and rational pairs make all the tests countable.
  have htests : {f : ℚ → E | UniformContinuousOn f s} =
      {f | ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧
        ∀ p ∈ s, ∀ q ∈ s, dist p q < (δ : ℝ) → dist (f p) (f q) < (ε : ℝ)} :=
    Set.ext fun f => uniformContinuousOn_iff_rat_tests f s
  rw [htests, measurableSet_setOfPred]
  refine Measurable.forall fun ε => Measurable.imp measurable_const ?_
  refine Measurable.exists fun δ => Measurable.and measurable_const ?_
  refine Measurable.forall fun p => Measurable.imp measurable_const ?_
  refine Measurable.forall fun q => Measurable.imp measurable_const ?_
  refine Measurable.imp measurable_const ?_
  exact measurableSet_setOfPred.mp
    (measurableSet_lt ((measurable_pi_apply p).dist (measurable_pi_apply q)) measurable_const)

private theorem mem_range_continuousPathSkeleton_iff {E : Type*} [MetricSpace E]
    [CompleteSpace E] (f : ℚ → E) :
    f ∈ range (continuousPathSkeleton (E := E)) ↔
      ∀ n : ℕ, UniformContinuousOn f
        ((fun q : ℚ => (q : ℝ)) ⁻¹' Icc (-(n : ℝ)) n) := by
  constructor
  · rintro ⟨g, rfl⟩ n
    -- A continuous path is uniformly continuous on each compact real window.
    have hwindow := isCompact_Icc.uniformContinuousOn_of_continuous
      (g.continuous.continuousOn (s := Icc (-(n : ℝ)) n))
    exact hwindow.comp Rat.isUniformEmbedding_coe_real.uniformContinuous.uniformContinuousOn
      (fun _ hq => hq)
  · intro hwindow
    -- Complete-metric extension on a window supplies a limit at every real time.
    have hlimits (t : ℝ) :
        ∃ c : E, Tendsto f (comap (fun q : ℚ => (q : ℝ)) (𝓝 t)) (𝓝 c) := by
      obtain ⟨n, hn⟩ := exists_nat_gt |t|
      have ht : t ∈ Ioo (-(n : ℝ)) n := abs_lt.mp hn
      have hcover : closure ((fun q : ℚ => (q : ℝ)) ''
          ((fun q : ℚ => (q : ℝ)) ⁻¹' Icc (-(n : ℝ)) n)) ∈ 𝓝 t := by
        refine mem_of_superset (Ioo_mem_nhds ht.1 ht.2) ?_
        exact (Rat.denseRange_cast.subset_closure_image_preimage_of_isOpen isOpen_Ioo).trans
          (closure_mono (image_mono (preimage_mono Ioo_subset_Icc_self)))
      exact uniform_extend_subtype (uniformContinuousOn_iff_restrict.mp (hwindow n))
        Rat.isUniformEmbedding_coe_real Rat.denseRange_cast hcover
        (isClosed_Icc.preimage Rat.continuous_coe_real) (fun _ hq => hq)
    -- The dense extension uses the unique local limits, so overlapping windows agree.
    let d := Rat.isDenseEmbedding_coe_real.isDenseInducing
    let g : C(ℝ, E) := ⟨d.extend f, d.continuous_extend hlimits⟩
    refine ⟨g, funext fun q => ?_⟩
    exact d.extend_eq' hlimits q

private theorem measurableSet_range_continuousPathSkeleton {E : Type*}
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] :
    MeasurableSet (range (continuousPathSkeleton (E := E))) := by
  -- The range is precisely the intersection of the countable window tests.
  have hrange : range (continuousPathSkeleton (E := E)) =
      {f : ℚ → E | ∀ n : ℕ, UniformContinuousOn f
        ((fun q : ℚ => (q : ℝ)) ⁻¹' Icc (-(n : ℝ)) n)} :=
    Set.ext fun f => mem_range_continuousPathSkeleton_iff f
  rw [hrange, ofPred_forall]
  exact MeasurableSet.iInter fun n => measurableSet_uniformContinuousOn_rat _

/-- Continuous paths admit a Borel coding by their rational observations. This is
the Q2 continuous-path consequence of Dynkin §9.2, with the Borel range and
measurable reconstruction supplied by compact-window extension. -/
theorem continuousPathSkeleton_measurableEmbedding {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] :
    MeasurableEmbedding (continuousPathSkeleton (E := E)) := by
  classical
  -- Choose a complete metric compatible with the approved Polish topology.
  let := upgradeIsCompletelyMetrizable E
  have hBorel : MeasurableSet (range (continuousPathSkeleton (E := E))) :=
    measurableSet_range_continuousPathSkeleton
  -- On the range choose its unique continuous reconstruction.
  let g : range (continuousPathSkeleton (E := E)) → ContinuousMarkovPath E :=
    fun f => Classical.choose f.property
  have hg (f : range (continuousPathSkeleton (E := E))) :
      continuousPathSkeleton (g f) = f.val := Classical.choose_spec f.property
  have hleft : Function.LeftInverse g
      (rangeFactorization (continuousPathSkeleton (E := E))) := by
    intro f
    exact continuousPathSkeleton_injective (hg (rangeFactorization _ f))
  -- Each real observation is the limit of measurable rational observations.
  have hmeas : Measurable g := by
    refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
    obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
    have hcoords (n : ℕ) : Measurable (fun f : range
        (continuousPathSkeleton (E := E)) => f.val (u n)) :=
      (measurable_pi_apply (u n)).comp measurable_subtype_coe
    have hlim (f : range (continuousPathSkeleton (E := E))) :
        Tendsto (fun n => f.val (u n)) atTop (𝓝 (g f t)) := by
      have hpath := (g f).continuous.continuousAt.tendsto.comp hu
      have heq (n : ℕ) : g f (u n : ℝ) = f.val (u n) := congrFun (hg f) (u n)
      exact hpath.congr' (Eventually.of_forall heq)
    exact measurable_of_tendsto_metrizable hcoords (tendsto_pi_nhds.mpr hlim)
  exact MeasurableEmbedding.of_measurable_inverse_on_range
    continuousPathSkeleton_measurable_provider hBorel hmeas hleft

end ExtremeDecomposition

end
