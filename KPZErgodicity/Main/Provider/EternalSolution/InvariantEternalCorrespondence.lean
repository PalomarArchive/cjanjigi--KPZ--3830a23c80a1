module

public import KPZErgodicity.Main.Evolution.EternalGraphSolution
public import KPZErgodicity.Main.Evolution.EternalZeroGraph
public import KPZErgodicity.Frozen.Main.EternalSolution.EternalCorrespondenceFormula

/-! The correspondence of invariant profiles and eternal solutions (`lm:u-f`, KM-E7). -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

private theorem eternal_solution_ae_eq_of_correspondence
    {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D)
    (f : InvariantProfile D) (u v : EternalSolution M B)
    (hu : eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
      (Quotient.mk (eternalSolutionSetoid M B) u))
    (hv : eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
      (Quotient.mk (eternalSolutionSetoid M B) v)) :
    u.1 =ᵐ[M.probability] v.1 := by
  -- `f->u1`: both reconstructions use the same invariant representative.
  have hrestart_u := (eternal_correspondence_formula M B D hD f u hu).1
  have hrestart_v := (eternal_correspondence_formula M B D hD f v hv).1
  -- KM-E7: intersect the events before quantifying over all times and positions.
  filter_upwards [hrestart_u, hrestart_v] with ω huω hvω
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  -- A common rational start lies strictly before both the terminal time and zero.
  obtain ⟨s, hs⟩ := exists_rat_lt (min t 0)
  have hst : (s : ℝ) < t := hs.trans_le (min_le_left t 0)
  have hs0 : (s : ℝ) < 0 := hs.trans_le (min_le_right t 0)
  have hsrat : (s : ℝ) ∈ rationalRestartTimes := ⟨s, rfl⟩
  obtain ⟨du, hdu, hnu⟩ := huω s hsrat hs0
  obtain ⟨dv, hdv, hnv⟩ := hvω s hsrat hs0
  -- The denominator witnesses equal the same real superposition value.
  have hden : du = dv := hdu.2.2.2.2.2.1.trans hdv.2.2.2.2.2.1.symm
  apply Subtype.ext
  funext x
  obtain ⟨nu, hnu, hux⟩ := hnu t hst x
  obtain ⟨nv, hnv, hvx⟩ := hnv t hst x
  -- The numerator witnesses also equal the same real superposition value.
  have hnum : nu = nv := hnu.2.2.2.2.2.1.trans hnv.2.2.2.2.2.1.symm
  exact hux.trans ((congrArg₂ (fun n d : ℝ => n / d) hnum hden).trans hvx.symm)

/-- `lm:u-f` (KM-E7): time-zero normalization gives a bijective correspondence
between almost-sure classes of invariant profiles and normalized eternal solutions. -/
theorem invariant_eternal_correspondence_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D) :
    (∀ F : InvariantProfileClass D, ∃! U : EternalSolutionClass M B,
      eternal_correspondence F U) ∧
    (∀ U : EternalSolutionClass M B, ∃! F : InvariantProfileClass D,
      eternal_correspondence F U) := by
  constructor
  · intro F
    refine Quotient.inductionOn F ?_
    intro f
    -- `f->u`: use the accepted eternal-path construction and its time-zero identity.
    obtain ⟨u, hzero⟩ := exists_eternal_solution_of_invariant_graph M B D hD f
    have hcorr : eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
        (Quotient.mk (eternalSolutionSetoid M B) u) :=
      ⟨f, u, rfl, rfl, hzero⟩
    refine ⟨Quotient.mk (eternalSolutionSetoid M B) u, hcorr, ?_⟩
    intro V
    refine Quotient.inductionOn V ?_
    intro v hcorr_v
    -- Equality of the entire paths on one event gives equality of solution classes.
    apply Quotient.sound
    exact eternal_solution_ae_eq_of_correspondence M B D hD f v u hcorr_v hcorr
  · intro U
    refine Quotient.inductionOn U ?_
    intro u
    -- `lm:u-f`: normalization at time zero gives an invariant graph pointwise.
    let f : InvariantProfile D :=
      ⟨fun ω => AppendixCExtension.normalize ((u.1 ω).1 0),
        is_she_invariant_graph_normalize_eternal_zero M B D hD u⟩
    have hcorr : eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
        (Quotient.mk (eternalSolutionSetoid M B) u) :=
      ⟨f, u, rfl, rfl, ae_of_all _ (fun _ => rfl)⟩
    refine ⟨Quotient.mk (invariantProfileSetoid D) f, hcorr, ?_⟩
    intro G
    refine Quotient.inductionOn G ?_
    intro g hcorr_g
    -- `f->u1`: both invariant representatives recover the same time-zero profile.
    have hzero_g := (eternal_correspondence_formula M B D hD g u hcorr_g).2
    have hzero_f := (eternal_correspondence_formula M B D hD f u hcorr).2
    apply Quotient.sound
    change g.1 =ᵐ[M.probability] f.1
    filter_upwards [hzero_g, hzero_f] with ω hg hf
    exact hg.trans hf.symm

end KPZErgodicity

end
