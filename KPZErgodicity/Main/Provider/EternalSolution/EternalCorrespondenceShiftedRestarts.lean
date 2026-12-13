module

public import KPZErgodicity.Frozen.Main.EternalSolution.EternalCorrespondenceFormula
public import KPZErgodicity.Frozen.Main.EternalSolution.ComparisonRestartTimes
public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.Topology.CICM.Basic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

/-- `f->u1`: normalizing the initial profile divides its physical value by the
initial profile's value at zero. Both values retain their physical guards. -/
private theorem normalized_start_value_eq (z : GreensCDRP.NormalizedGreenFunction)
    (s t x : ℝ) (hst : s < t) (p : AppendixCExtension.Profile)
    (g : AppendixCExtension.State) (hident : g = AppendixCExtension.normalize p)
    (v w : ℝ)
    (hv : GreensCDRP.she_solution_value z 1 s t x hst p.1 v)
    (hw : GreensCDRP.she_solution_value z 1 s t x hst g.1.1 w) :
    w = v / p.1 0 := by
  -- Compare the real integrals in the two guarded physical values.
  calc
    w = ∫ y : ℝ, GreensCDRP.greenFunction z 1 s y t x hst * g.1.1 y :=
      hw.2.2.2.2.2.2
    _ = ∫ y : ℝ, (GreensCDRP.greenFunction z 1 s y t x hst * p.1 y) / p.1 0 := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hident]
      change GreensCDRP.greenFunction z 1 s y t x hst * (p.1 y / p.1 0) = _
      exact (mul_div_assoc _ _ _).symm
    _ = v / p.1 0 := by rw [integral_div, ← hv.2.2.2.2.2.2]

/-- `lm:u-f`, `u999`, with KM-E7: corresponding representatives have simultaneous
rational and shifted rational restarts for each fixed real shift, together with
the given eternal solution's covariance at every time. -/
theorem eternal_correspondence_shifted_restarts_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D)
    (f : InvariantProfile D) (u : EternalSolution M B) :
    eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
      (Quotient.mk (eternalSolutionSetoid M B) u) →
    ∀ r : ℝ, ∀ᵐ ω ∂M.probability,
      is_eternal_restart_on M B (comparisonRestartTimes r) f.1 u.1 ω ∧
      ∀ t : ℝ, AppendixCExtension.normalize ((u.1 (B.theta r ω)).1 t) =
        AppendixCExtension.normalize ((u.1 ω).1 (t + r)) := by
  intro hcorr
  -- Keep the rational restart event and the identification of these representatives.
  obtain ⟨hrational, hzero⟩ := eternal_correspondence_formula M B D hD f u hcorr
  intro r
  -- For this fixed shift, pull back the time-zero identity at each shifted rational.
  have hshift (q : ℚ) : ∀ᵐ ω ∂M.probability,
      f.1 (B.theta ((q : ℝ) + r) ω) =
        AppendixCExtension.normalize ((u.1 ω).1 ((q : ℝ) + r)) := by
    have hpull := (B.measure_preserving ((q : ℝ) + r)).quasiMeasurePreserving.ae hzero
    filter_upwards [hpull, u.2.2.2 ((q : ℝ) + r)] with ω hz hcov
    exact hz.trans (by simpa only [zero_add] using hcov 0)
  have hall : ∀ᵐ ω ∂M.probability, ∀ q : ℚ,
      f.1 (B.theta ((q : ℝ) + r) ω) =
        AppendixCExtension.normalize ((u.1 ω).1 ((q : ℝ) + r)) :=
    ae_all_iff.mpr hshift
  -- One physical-value event works for every initial datum and every start.
  let : IsProbabilityMeasure M.probability := M.isProbability
  have hphysical := GreensCDRP.she_solution_from_data_exists_general
    M.probability M.noise M.whiteNoise M.green M.rnField
  filter_upwards [hrational, hall, u.2.2.1, u.2.2.2 r, hphysical]
    with ω hrat hident heternal hcov hphys
  refine ⟨?_, hcov⟩
  intro s hs hs0
  rcases hs with hs | hs
  · exact hrat s hs hs0
  · obtain ⟨q, rfl⟩ := hs
    let s : ℝ := (q : ℝ) + r
    let g : AppendixCExtension.State := f.1 (B.theta s ω)
    have hg : GreensCDRP.she_initial_data g.1.1 :=
      ⟨g.1.2.1.measurable.aemeasurable, g.1.2.2.1,
        fun _ ha => GreensCDRP.integrable_cicm g.1 ha⟩
    obtain ⟨U, hU, _⟩ := hphys g.1.1 hg 1 zero_lt_one s
    -- Integral comparison identifies every readout using the same initial scale.
    have hvalue (t : ℝ) (hst : s < t) (x : ℝ) :
        U (⟨t, hst⟩, x) = (((u.1 ω).1 t).1 x) / (((u.1 ω).1 s).1 0) :=
      normalized_start_value_eq (M.green ω) s t x hst ((u.1 ω).1 s) g
        (hident q) _ _ ((heternal s t hst.le x).2 hst) (hU (⟨t, hst⟩, x))
    -- Normalization at (0,0) fixes the shared denominator.
    have hden : U (⟨0, hs0⟩, 0) = 1 / (((u.1 ω).1 s).1 0) := by
      rw [hvalue 0 hs0 0, (u.1 ω).2]
    have hpos : 0 < (((u.1 ω).1 s).1 0) := ((u.1 ω).1 s).2.2.1 0
    refine ⟨U (⟨0, hs0⟩, 0), hU (⟨0, hs0⟩, 0), ?_⟩
    intro t hst x
    refine ⟨U (⟨t, hst⟩, x), hU (⟨t, hst⟩, x), ?_⟩
    rw [hvalue t hst x, hden, div_div_div_cancel_right₀ hpos.ne', div_one]

end KPZErgodicity

end
