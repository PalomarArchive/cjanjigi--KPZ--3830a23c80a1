module

public import GreensCDRP.Frozen.Assumptions.KolmogorovChentsovDyadicSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.Provider.KolmogorovChentsovIsotropic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Run 057 item KT: Kolmogorov-Chentsov with measurability for a sub-σ-algebra

A random field on the dyadic points of a unit box with `m`-measurable values and the
Kolmogorov moment bound has a continuous modification on the whole box whose evaluations are
`m`-measurable and which agrees almost surely with the field at each dyadic point.

Origin: Run 055 (R3, field assembly); intake audit T (Run 057).
-/

public section

namespace GreensCDRP

open MeasureTheory

theorem exists_continuous_measurable_kc_trimmed {Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) (d : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Ico 0 1)
    (X : ↥(kolmogorovChentsovDyadicSet d δ) → Ω → ℝ) (hX : ∀ r, Measurable[m] (X r))
    (A α ν : ℝ) (hA : 0 ≤ A) (hα : 0 < α) (hν : 0 < ν)
    (hmom : ∀ r s : ↥(kolmogorovChentsovDyadicSet d δ),
      ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂P ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (((d + 2 : ℕ) : ℝ) + α))) :
    ∃ Y : ↥(kolmogorovChentsovIndexSet d δ) → Ω → ℝ,
      (∀ ω, Continuous fun s => Y s ω) ∧
      (∀ s, Measurable[m] (Y s)) ∧
      (∀ s : ↥(kolmogorovChentsovIndexSet d δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet d δ,
        ∀ᵐ ω ∂P, Y s ω = X ⟨s.1, hs⟩ ω) := by
  have hprob : @IsProbabilityMeasure Ω m (P.trim hm) := ⟨by
    rw [trim_measurableSet_eq hm (@MeasurableSet.univ Ω m)]
    exact measure_univ⟩
  obtain ⟨Y, hc, hYm, hYeq, _⟩ :=
    @GreensCDRP.Provider.kolmogorov_chentsov_isotropic d δ hδ ℝ inferInstance inferInstance inferInstance
      inferInstance inferInstance Ω m (P.trim hm) hprob X hX A α ν hA hα hν
      (fun r s => by
        have hd : Measurable[m] (fun ω => dist (X s ω) (X r ω)) :=
          @Measurable.dist ℝ Ω inferInstance inferInstance inferInstance m inferInstance
            (X s) (X r) (hX s) (hX r)
        have hp : Measurable[m] (fun ω => dist (X s ω) (X r ω) ^ ν) := hd.pow_const ν
        have he : Measurable[m] (fun ω => ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν)) :=
          hp.ennreal_ofReal
        rw [lintegral_trim hm he]
        exact hmom r s)
  exact ⟨Y, hc, hYm, fun s hs => ae_of_ae_trim hm (hYeq s hs)⟩

end GreensCDRP

end
