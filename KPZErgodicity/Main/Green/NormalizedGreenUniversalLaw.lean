module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Chaos.Law.ChaosSeries
import PathLaws.Measure.FiniteEvaluationExt
import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
import Mathlib.Tactic

/-! The normalized Green field law follows from its chaos expansions and
finite evaluation determination of continuous path laws. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter

/-- Finite dimensional laws of normalized Green fields agree across white
noise realizations, including zero duration (the diagonal value is one).
Source: `chaosSeriesSum_joint_identDistrib` and the normalized-field
representation in `IsNormalizedGreenField`. -/
theorem normalizedGreenField_fin_identDistrib_of_whiteNoise
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    (W : GreensCDRP.SpaceTimeNoise Ω) (W' : GreensCDRP.SpaceTimeNoise Ω')
    (hW : GreensCDRP.IsWhiteNoise P W) (hW' : GreensCDRP.IsWhiteNoise P' W')
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField P' W' Z')
    (n : ℕ) (s y t x β : Fin n → ℝ) (hst : ∀ j, s j ≤ t j) :
    IdentDistrib (fun ω j => Z ω (⟨(s j, y j, t j, x j), hst j⟩, β j))
      (fun ω j => Z' ω (⟨(s j, y j, t j, x j), hst j⟩, β j)) P P' := by
  classical
  obtain ⟨hZm, I, hI, hpt⟩ := hZ
  obtain ⟨hZ'm, I', hI', hpt'⟩ := hZ'
  -- Replace every diagonal coordinate by a strict-duration tuple for chaos.
  let τ : Fin n → ℝ := fun j => if s j < t j then t j else s j + 1
  have hτ (j : Fin n) : s j < τ j := by
    dsimp only [τ]
    split_ifs with h
    · exact h
    · linarith
  choose V hV heq using fun j => (hpt (s j) (y j) (τ j) (x j) (β j) (hτ j).le).1 (hτ j)
  choose V' hV' heq' using fun j =>
    (hpt' (s j) (y j) (τ j) (x j) (β j) (hτ j).le).1 (hτ j)
  have hchaos := GreensCDRP.chaosSeriesSum_joint_identDistrib P P' W W' I I'
    n β (fun j k q => GreensCDRP.rhoK k (s j) (y j) (τ j) (x j) q /
      GreensCDRP.heat (τ j - s j) (x j - y j)) V V' hW hW'
    (fun k _ => hI k) (fun k _ => hI' k) hV hV'
  -- Mask the auxiliary strict coordinates back to one on both sides.
  let mask : (Fin n → ℝ) → Fin n → ℝ := fun v j => if s j < t j then v j else 1
  have hm : Measurable mask := measurable_pi_iff.2 fun j => by
    dsimp only [mask]
    split_ifs
    · exact measurable_pi_apply j
    · exact measurable_const
  have hmasked := hchaos.comp hm
  have hleft : (fun ω j => Z ω (⟨(s j, y j, t j, x j), hst j⟩, β j)) =ᵐ[P]
      fun ω => mask (fun j => 1 + (V j : Ω → ℝ) ω) := by
    simp only [Filter.EventuallyEq, funext_iff]
    apply ae_all_iff.2
    intro j
    by_cases h : s j < t j
    · filter_upwards [heq j] with ω hω
      simpa only [mask, τ, h, ite_true] using hω
    · have he : s j = t j := le_antisymm (hst j) (le_of_not_gt h)
      filter_upwards [(hpt (s j) (y j) (t j) (x j) (β j) (hst j)).2.1 he] with ω hω
      simpa only [mask, h, ite_false] using hω
  have hright : (fun ω j => Z' ω (⟨(s j, y j, t j, x j), hst j⟩, β j)) =ᵐ[P']
      fun ω => mask (fun j => 1 + (V' j : Ω' → ℝ) ω) := by
    simp only [Filter.EventuallyEq, funext_iff]
    apply ae_all_iff.2
    intro j
    by_cases h : s j < t j
    · filter_upwards [heq' j] with ω hω
      simpa only [mask, τ, h, ite_true] using hω
    · have he : s j = t j := le_antisymm (hst j) (le_of_not_gt h)
      filter_upwards [(hpt' (s j) (y j) (t j) (x j) (β j) (hst j)).2.1 he] with ω hω
      simpa only [mask, h, ite_false] using hω
  exact (IdentDistrib.of_ae_eq
    (Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).comp hZm).aemeasurable
      hleft).trans (hmasked.trans (IdentDistrib.of_ae_eq
        (Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).comp hZ'm).aemeasurable
          hright).symm)

/-- The entire continuous normalized Green fields have the same law across
white noise realizations, including the temperature coordinate.
Source: `normalizedGreenField_fin_identDistrib_of_whiteNoise` and
`PathLaws.identDistrib_continuous_of_fin_eval`. -/
theorem normalizedGreenField_identDistrib_of_whiteNoise
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : GreensCDRP.SpaceTimeNoise Ω) (W' : GreensCDRP.SpaceTimeNoise Ω')
    (hW : GreensCDRP.IsWhiteNoise P W) (hW' : GreensCDRP.IsWhiteNoise P' W')
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField P' W' Z') :
    IdentDistrib Z Z' P P' := by
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
  have hm : Measurable Z := hZ.1
  have hm' : Measurable Z' := hZ'.1
  -- Continuous path laws are determined by all finite evaluations.
  apply PathLaws.identDistrib_continuous_of_fin_eval hm.aemeasurable hm'.aemeasurable
  intro n q
  simpa only [Prod.eta, Subtype.eta] using
    normalizedGreenField_fin_identDistrib_of_whiteNoise P P' W W' hW hW' Z Z' hZ hZ' n
      (fun j => (q j).1.1.1) (fun j => (q j).1.1.2.1)
      (fun j => (q j).1.1.2.2.1) (fun j => (q j).1.1.2.2.2)
      (fun j => (q j).2) (fun j => (q j).1.2)

end KPZErgodicity

end
