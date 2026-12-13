module

public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousStateClass
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
import KPZErgodicity.Main.State.QuotientReadouts
import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart

/-! Compatibility of the continuous slice with the full quotient evolution,
as defined in `CICM` and `Sst`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

/-- `CICM`, `Sst`: every regular sample evolves a continuous initial state
inside the continuous slice of the full Radon quotient. -/
theorem continuous_slice_evolution_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (ω : AppendixCExtension.Sample M) (s : ℝ) (t : Set.Ici s)
    (f : AppendixCExtension.State) (q : AppendixD.RadonQuotient) :
    is_quotient_evolution (M.green ω.1) ⟨(s, t.1), t.2⟩ (continuousStateClass f) q ↔
      continuousStateClass (AppendixCExtension.sols M s t ω f) = q := by
  -- `Sst`: use the all-sample graph of the accepted quotient action.
  obtain ⟨S, hgraph, _, hinitial, _⟩ := exists_measurable_quotient_evolution_provider M
  rw [hgraph]
  suffices hvalue : S ω.1 ⟨(s, t.1), t.2⟩ (continuousStateClass f) =
      continuousStateClass (AppendixCExtension.sols M s t ω f) by
    rw [hvalue]
  -- `Sst`: both actual evolutions are the identity at equal times.
  by_cases htime : t.1 = s
  · have ht : t = ⟨s, le_rfl⟩ := Subtype.ext htime
    subst t
    rw [hinitial, AppendixCExtension.sols_initial]
  have hstrict : s < t.1 := lt_of_le_of_ne t.2 (Ne.symm htime)
  -- `CICM`: the existing sample certificate gives a positive finite profile.
  let p := AppendixCExtension.solutionProfile M s t ω.1 f.1 ((ω.2 s f.1).valid t)
  have hreadout (x : ℝ) :
      ENNReal.ofReal (p.1 x) = AppendixCExtension.physicalSolution M s t ω.1 f.1 x := by
    exact ENNReal.ofReal_toReal (((ω.2 s f.1).valid t).1 x).2.ne
  -- `Sst`: the measure evolution is the literal Green superposition density.
  have hevolution : sheEvolution (M.green ω.1) t.1 s t.2
      (AppendixCExtension.density f.1) = AppendixCExtension.density p := by
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hstrict,
      AppendixCExtension.density]
    congr 1
    funext x
    rw [hreadout]
    simp only [AppendixCExtension.physicalSolution, dite_eq_left hstrict,
      AppendixCExtension.density]
  -- `CICM`: both density measures have actual noncemetery representatives.
  have hrepresentative : S ω.1 ⟨(s, t.1), t.2⟩ (continuousStateClass f) =
      AppendixD.quotientProjection (radonState (AppendixCExtension.density p)) := by
    apply (hgraph ω.1 _ _ _).mp
    refine ⟨radonState (AppendixCExtension.density f.1), rfl, ?_⟩
    rw [radonState_density]
    change AppendixD.quotientProjection
      (radonState (sheEvolution (M.green ω.1) t.1 s t.2
        (AppendixCExtension.density f.1))) = _
    rw [hevolution]
  -- `CICM`: normalization at zero removes exactly one positive finite scalar.
  let a : ℝ≥0 := ⟨p.1 0, (p.2.2.1 0).le⟩
  have ha : 0 < a := p.2.2.1 0
  have hscale : AppendixCExtension.density p =
      a • AppendixCExtension.density (AppendixCExtension.normalize p).1 := by
    have hfactor : (fun x => ENNReal.ofReal (p.1 x)) =
        (a : ℝ≥0∞) • (fun x => ENNReal.ofReal (p.1 x / p.1 0)) := by
      funext x
      change ENNReal.ofReal (p.1 x) = (a : ℝ≥0∞) *
        ENNReal.ofReal (p.1 x / p.1 0)
      rw [← ENNReal.ofReal_coe_nnreal]
      rw [← ENNReal.ofReal_mul (p := (a : ℝ)) (q := p.1 x / p.1 0) a.2]
      exact congrArg ENNReal.ofReal (mul_div_cancel₀ (p.1 x) (p.2.2.1 0).ne').symm
    change volume.withDensity (fun x => ENNReal.ofReal (p.1 x)) =
      a • volume.withDensity (fun x => ENNReal.ofReal (p.1 x / p.1 0))
    rw [hfactor]
    exact withDensity_smul' (a : ℝ≥0∞) _ ENNReal.coe_ne_top
  -- `Sst`: the same positive scaling identifies the two quotient outputs.
  have hclass : AppendixD.quotientProjection (radonState (AppendixCExtension.density p)) =
      continuousStateClass (AppendixCExtension.normalize p) := by
    change AppendixD.quotientProjection (radonState (AppendixCExtension.density p)) =
      AppendixD.quotientProjection
        (radonState (AppendixCExtension.density (AppendixCExtension.normalize p).1))
    apply Quotient.sound
    rw [radonState_density, radonState_density]
    exact ⟨a, ha, hscale⟩
  exact hrepresentative.trans hclass

end KPZErgodicity

end
