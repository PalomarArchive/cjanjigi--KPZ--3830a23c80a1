module

public import KPZInvariance.Setting
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import GaussianAnalysis.Operators.SpatialConvolutionAux
public import GaussianAnalysis.Mollifier.Real
public import GaussianAnalysis.Isonormal.JointRepresentative
public import GaussianAnalysis.Exponential.Wick
public import PathLaws.Brownian.VectorFiltration
public import PathLaws.Brownian.TwoSided
public import PathLaws.Brownian.BridgeDisintegration
public import GreensCDRP.Noise.SpaceTimeNoise
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.Compact

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import KPZInvariance.Frozen.BI.K2PathKernels.FrozenPathFunction

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace KPZInvariance

/-! Provider prerequisites for the literal path kernels; [BI-3.1]. -/

/-- The rescaled mollifier has compact support, as required in the literal
construction of `hε`, `k_X` and `k'_X`; [BI-3.1]. -/
theorem rescale_hasCompactSupport_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) : HasCompactSupport (φ.rescale ε) :=
  φ.rescale_compactSupport ε

/-- The integrability condition accompanying the literal initial-height
formula for every continuous `B`; [BI-3.1]. -/
theorem mollifiedHeight_integrable_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (B : C(ℝ, ℝ)) (y : ℝ) :
    Integrable (fun v => φ.rescale ε v * (B (y - v) - B (-v))) := by
  apply ((φ.rescale_properties_provider ε).1.continuous.mul
    ((B.continuous.comp (continuous_const.sub continuous_id)).sub
      (B.continuous.comp continuous_neg))).integrable_of_hasCompactSupport
  exact (rescale_hasCompactSupport_provider φ ε).mul_right


/-- Compact spatial support and the bounded range of a continuous finite path
put the literal test in space-time `L²`; [BI-3.1]. -/
theorem frozenPathFunction_memLp_provider (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    MemLp (frozenPathFunction s T f X) 2 volume := by
  obtain ⟨R, hsupport⟩ := hc.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  have hmeas : Measurable (frozenPathFunction s T f X) :=
    (hf.comp (((X.IccExtend T.2).continuous.comp
      (continuous_const.sub continuous_fst)).sub continuous_snd)).measurable.indicator
        (measurableSet_Ioo.prod MeasurableSet.univ)
  have hcompact : HasCompactSupport (frozenPathFunction s T f X) := by
    apply ((isCompact_Icc (a := s) (b := s + T)).prod
      (isCompact_Icc (a := -(‖X‖ + R)) (b := ‖X‖ + R))).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro q hq
    have htime : q ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ) := by
      by_contra hn
      exact hq (indicator_of_notMem hn _)
    have hne : f (X.IccExtend T.2 (s + T - q.1) - q.2) ≠ 0 := by
      have hq' : frozenPathFunction s T f X q ≠ 0 := hq
      simpa only [frozenPathFunction, indicator_of_mem htime] using hq'
    have hb := hsupport _ (subset_closure hne)
    have hx : ‖X.IccExtend T.2 (s + T - q.1)‖ ≤ ‖X‖ :=
      X.norm_coe_le_norm _
    have hz : |q.2| ≤ ‖X‖ + R := by
      have htriangle := norm_sub_le (X.IccExtend T.2 (s + T - q.1))
        (X.IccExtend T.2 (s + T - q.1) - q.2)
      rw [sub_sub_cancel, Real.norm_eq_abs] at htriangle
      exact htriangle.trans (add_le_add hx hb)
    exact ⟨⟨htime.1.1.le, htime.1.2.le⟩, abs_le.mp hz⟩
  apply hcompact.memLp_of_bound hmeas.aestronglyMeasurable (max M 0)
  filter_upwards with q
  by_cases hq : q ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ)
  · simpa only [frozenPathFunction, indicator_of_mem hq] using
      (hM (X.IccExtend T.2 (s + T - q.1) - q.2)).trans (le_max_left M 0)
  · simp only [frozenPathFunction, indicator_of_notMem hq, norm_zero, le_max_iff,
      le_refl, or_true]

end KPZInvariance
