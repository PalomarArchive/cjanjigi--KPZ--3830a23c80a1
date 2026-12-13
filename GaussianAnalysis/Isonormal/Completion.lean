module

public import GaussianAnalysis.Isonormal.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Completion of an isonormal process

Completing the sample-space measure preserves finite-dimensional Gaussian laws,
means, covariance integrals and almost-everywhere linearity. The process itself
is unchanged, with its coordinates measurable for the completed sigma-algebra.
-/

@[expose] public section

namespace GaussianAnalysis

open MeasureTheory ProbabilityTheory
attribute [local instance_reducible] NullMeasurableSpace

/-- Completion preserves an isonormal process (Nualart 2006, Definition 1.1.1):
its finite-dimensional laws, integrable moments and a.e. linearity are unchanged. -/
theorem isIsonormalProcess_completion
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ)
    (hW : GaussianAnalysis.IsIsonormalProcess P W) :
    letI : MeasurableSpace Ω :=
      @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P
    GaussianAnalysis.IsIsonormalProcess P.completion W := by
  -- Restricting the completion recovers the original measure.
  have hle : ‹MeasurableSpace Ω› ≤
      @NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P :=
    fun _ hs => hs.nullMeasurableSet
  have htrim : P.completion.trim hle = P := by
    apply Measure.ext
    intro s hs
    exact (trim_measurableSet_eq _ hs).trans (Measure.completion_apply P s)
  have hmeas (f : H) : @Measurable Ω ℝ
      (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P) _ (W f) :=
    fun _ hs => (hW.1 f hs).nullMeasurableSet
  refine ⟨hmeas, ?_, ?_, ?_, ?_⟩
  · -- Finite-dimensional pushforwards are unchanged by completion.
    constructor
    intro S
    have hF : Measurable (fun ω => S.restrict (fun f => W f ω)) :=
      Measurable.of_eval fun f => hW.1 f
    have hFc : @Measurable Ω _
        (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P) _
        (fun ω => S.restrict (fun f => W f ω)) :=
      fun _ hs => (hF hs).nullMeasurableSet
    refine ⟨hFc.aemeasurable, ?_⟩
    have hmap : @Measure.map Ω _
        (@NullMeasurableSpace.instMeasurableSpace Ω ‹MeasurableSpace Ω› P) _
        (fun ω => S.restrict (fun f => W f ω)) P.completion =
        P.map (fun ω => S.restrict (fun f => W f ω)) := by
      apply Measure.ext
      intro s hs
      rw [Measure.map_apply hFc hs, Measure.map_apply hF hs]
      exact Measure.completion_apply P _
    erw [hmap]
    exact (hW.2.1.hasGaussianLaw S).isGaussian_map
  · -- Transfer integrability and the zero mean through the restriction.
    intro f
    constructor
    · apply integrable_of_integrable_trim hle
      rw [htrim]
      exact (hW.2.2.1 f).1
    · erw [integral_trim hle (hW.1 f).stronglyMeasurable, htrim]
      exact (hW.2.2.1 f).2
  · -- Completion has the same almost-everywhere filter.
    intro a b f g
    exact hW.2.2.2.1 a b f g
  · -- Transfer the integrable covariance products and their integrals.
    intro f g
    constructor
    · apply integrable_of_integrable_trim hle
      rw [htrim]
      exact (hW.2.2.2.2 f g).1
    · erw [integral_trim hle (f := fun ω => W f ω * W g ω)
        ((hW.1 f).mul (hW.1 g)).stronglyMeasurable, htrim]
      exact (hW.2.2.2.2 f g).2

end GaussianAnalysis

end
