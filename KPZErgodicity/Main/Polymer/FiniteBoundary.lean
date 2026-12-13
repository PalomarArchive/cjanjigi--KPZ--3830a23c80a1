module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.StochLE
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Polymer.M2MFiniteDimLaw
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import KPZErgodicity.Main.Evolution.MeasureFlow
public import KPZErgodicity.Main.Evolution.Composition
public import KPZErgodicity.Main.Evolution.GreenSlab
public import KPZErgodicity.Main.Evolution.MildIdentification

public import KPZErgodicity.Frozen.Main.FinitePolymer.IsIcmDiracPolymer
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRfInteriorDensity
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRfBoundaryDensity
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRfKernel
public import KPZErgodicity.Frozen.Main.FinitePolymer.PiRxDensity
public import KPZErgodicity.Frozen.Main.FinitePolymer.PolymerFutureSigma

@[expose] public section

/-! Finite polymers, `sec:CDRP`, `pi-rf`, `pi-rx`; KM-E11. -/

open MeasureTheory
open scoped ENNReal

namespace KPZErgodicity

/-- `Poly_{(t,y),(r,f)}`, `pi-rf`: the endpoint-inclusive ICM–Dirac law,
expressed by the sealed measure-to-measure polymer relation. -/


example (z : GreensCDRP.NormalizedGreenFunction)
    (r t : ℝ) (hrt : r < t) (f : Measure ℝ) (y : ℝ)
    (M : GreensCDRP.PathLaw r t) :
    is_icm_dirac_polymer z r t hrt f y M ↔
      f ∈ GreensCDRP.icm ∧ ∃ Q : ℝ → ℝ → GreensCDRP.PathLaw r t,
        GreensCDRP.IsM2MPolymer z 1 r t hrt f (Measure.dirac y) Q M := Iff.rfl

/-- `pi_{r,f}(s,w | s',w')`, `pi-rf`: the interior Lebesgue density.
Both superpositions are integrable, positive and finite on its declared domain. -/


example (z : GreensCDRP.NormalizedGreenFunction)
    (r s s' : ℝ) (hrs : r < s) (hss' : s < s') (f : ↥GreensCDRP.icm)
    (w w' : ℝ) (hnum) (hden) :
    piRfInteriorDensity z r s s' hrs hss' f w w' hnum hden =
      GreensCDRP.sheGreen z 1 ⟨(s, w, s', w'), hss'⟩ *
        (GreensCDRP.superposition z 1 r s w hrs f.1).toReal /
        (GreensCDRP.superposition z 1 r s' w' (hrs.trans hss') f.1).toReal := rfl

/-- `pi_{r,f}(r,w | s',w')`, `pi-rf`: the density at the initial boundary,
relative to `f(dw)`, with an integrable, positive finite normalizer. -/
-- ERRATUM KM-E11: at time r the reference measure is f, including when f is Dirac.


example (z : GreensCDRP.NormalizedGreenFunction)
    (r s' : ℝ) (hrs' : r < s') (f : ↥GreensCDRP.icm) (w w' : ℝ) (hden) :
    piRfBoundaryDensity z r s' hrs' f w w' hden =
      GreensCDRP.sheGreen z 1 ⟨(r, w, s', w'), hrs'⟩ /
        (GreensCDRP.superposition z 1 r s' w' hrs' f.1).toReal := rfl

/-- `pi_{r,f}(s,dw | s',w')`, `pi-rf`: the measure kernel including `s = r`.
The interior formula uses the sealed extended superposition directly. -/
-- ERRATUM KM-E11: use f.withDensity at s = r and volume.withDensity at s > r.


example (z : GreensCDRP.NormalizedGreenFunction)
    (r s s' : ℝ) (hrs : r ≤ s) (hss' : s < s') (f : ↥GreensCDRP.icm)
    (w' : ℝ) (hden) :
    piRfKernel z r s s' hrs hss' f w' hden =
      if h : r = s then
        f.1.withDensity (fun w =>
          ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(r, w, s', w'), hrs.trans_lt hss'⟩) /
            GreensCDRP.superposition z 1 r s' w' (hrs.trans_lt hss') f.1)
      else volume.withDensity (fun w =>
        ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(s, w, s', w'), hss'⟩) *
          GreensCDRP.superposition z 1 r s w (lt_of_le_of_ne hrs h) f.1 /
          GreensCDRP.superposition z 1 r s' w' (hrs.trans_lt hss') f.1) := by
  classical
  rfl

/-- `pi_{r,x}(s,w | s',w')`, `pi-rx`: the point-to-point interior density,
defined only for a positive denominator and strictly ordered times. -/


example (z : GreensCDRP.NormalizedGreenFunction)
    (r s s' : ℝ) (hrs : r < s) (hss' : s < s') (x w w' : ℝ) (hden) :
    piRxDensity z r s s' hrs hss' x w w' hden =
      GreensCDRP.sheGreen z 1 ⟨(s, w, s', w'), hss'⟩ *
        GreensCDRP.sheGreen z 1 ⟨(r, x, s, w), hrs⟩ /
        GreensCDRP.sheGreen z 1 ⟨(r, x, s', w'), hrs.trans hss'⟩ := rfl

/-- The future coordinate sigma-algebra in the backward Markov description,
`sec:CDRP`, retaining the coordinate at the conditioning time. -/


example (r s' t : ℝ) (hrs' : r ≤ s') :
    polymerFutureSigma r s' t hrs' =
      ⨆ u : ↥(Set.Icc s' t), (borel ℝ).comap (fun X : GreensCDRP.Path r t =>
        X ⟨u.1, hrs'.trans u.2.1, u.2.2⟩) := rfl

end KPZErgodicity

end
