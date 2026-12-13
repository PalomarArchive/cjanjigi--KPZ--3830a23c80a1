module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shift
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `sec:prob-space`, `S7`, `S9`, `women`, `thm:She1`: only the standing
probability-space and noise-action assumptions, with the defining Green-field law. -/
structure SHEModel (Ω : Type*) [MeasurableSpace Ω] where
  /-- `sec:prob-space`: the topology on the source sample space. -/
  topology : TopologicalSpace Ω
  /-- `sec:prob-space`: the assumed Polish topology of the source sample space. -/
  polish : @PolishSpace Ω topology
  /-- `sec:prob-space`: Borel events are in the source probability σ-algebra. -/
  borel_le : @borel Ω topology ≤ (inferInstance : MeasurableSpace Ω)
  /-- `sec:prob-space`: the source measure P on the sample space. -/
  probability : Measure Ω
  /-- `sec:prob-space`: P has total mass one. -/
  isProbability : IsProbabilityMeasure probability
  /-- `sec:prob-space`: the source probability space is complete. -/
  complete : probability.IsComplete
  /-- `sec:prob-space`: the source noise W is indexed by Lebesgue L² of the plane. -/
  noise : GreensCDRP.SpaceTimeNoise Ω
  /-- `sec:prob-space`: the assumed Gaussian white-noise law of W. -/
  whiteNoise : GreensCDRP.IsWhiteNoise probability noise
  /-- `women`, `thm:She1`: the constructed continuous normalized Green-field data. -/
  green : GreensCDRP.NormalizedGreenField Ω
  /-- `women`, `thm:She1`: the defining normalized-chaos law of the supplied field. -/
  rnField : GreensCDRP.IsNormalizedGreenField probability noise green
  /-- `sec:prob-space`, `S9`: temporal automorphisms, as measurable bijections
  with measurable inverses, for every real shift. -/
  noiseShift : ℝ → Ω ≃ᵐ Ω
  /-- `sec:prob-space`, `S9`: time zero acts as the identity. -/
  shift_zero : ∀ ω, noiseShift 0 ω = ω
  /-- `sec:prob-space`, `S9`: time addition agrees with composition. -/
  shift_add : ∀ u v ω, noiseShift (u + v) ω = noiseShift u (noiseShift v ω)
  /-- `sec:prob-space`: each source automorphism is continuous; its inverse
  is the negative-time automorphism. No joint continuity in the shift is assumed. -/
  shiftContinuous : ∀ u, @Continuous Ω Ω topology topology (noiseShift u)
  /-- `sec:prob-space`, `S9`: every temporal automorphism preserves P. -/
  shiftPreserving : ∀ u, MeasurePreserving (noiseShift u) probability probability
  /-- `S7`, `S9`: W(f) after shift u equals W applied to the L² translation
  f(t-u,x). Tests are compared almost everywhere on the plane; the sample-space
  event may depend on u and the fixed L² test, as in D11. -/
  noise_covariance : ∀ (u : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
    (g : ℝ × ℝ → ℝ) =ᵐ[volume] GreensCDRP.shiftFun (-u) 0 (f : ℝ × ℝ → ℝ) →
    (fun ω => noise f (noiseShift u ω)) =ᵐ[probability] noise g

end KPZErgodicity.AppendixCExtension

end
