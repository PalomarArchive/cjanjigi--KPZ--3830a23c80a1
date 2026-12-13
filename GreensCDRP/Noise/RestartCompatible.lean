module

public import GreensCDRP.MildSolutions.Provider.NoiseFiltrationCompatible
public import GreensCDRP.Noise.SigmaBasic

/-! Review probe (Run 097, group ICR): route row R3H22. The natural filtration from the
initial time `s`, used only at times `t ≥ r`, is compatible with the noise from the
intermediate time `r`. This is the filtration for which the restarted datum
`z ↦ Z(r,z | s,y)` is known at time `r`, as A7 requires. Complete proof from A2 (PROVED). -/

public section
namespace GreensCDRP

open MeasureTheory

universe u

theorem isNoiseCompatible_noiseFiltration_restart (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s r : ℝ) (hsr : s ≤ r) :
    IsNoiseCompatible P W r (fun t ht => noiseFiltration P W s t (hsr.trans ht)) := by
  obtain ⟨h1, h2, h3, h4⟩ := GreensCDRP.Provider.isNoiseCompatible_noiseFiltration Ω P W hW s
  refine ⟨fun t _ => h1 t _, fun t t' _ htt' => h2 t t' _ htt', fun t hrt => ?_,
    fun t _ => h4 t _⟩
  rcases hsr.lt_or_eq with hs | hs
  · exact (noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.2 hsr) le_rfl).trans
      (h3 t (hs.trans hrt))
  · subst hs
    exact h3 t hrt

end GreensCDRP
end
