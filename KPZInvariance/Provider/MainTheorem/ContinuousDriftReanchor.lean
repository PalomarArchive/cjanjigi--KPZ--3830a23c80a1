module

public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

open MeasureTheory

namespace KPZInvariance

/-- The drift and reanchoring map is continuous and measurable on positive profiles; [BI-7.2]. -/
theorem continuous_driftReanchor_provider (lam T : ℝ) :
    Continuous (driftReanchor lam T) ∧ Measurable (driftReanchor lam T) := by
  -- Joint evaluation controls the shifted numerator and the positive denominator.
  have hc : Continuous (driftReanchor lam T) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hn : Continuous (fun p : PositiveProfile × ℝ => p.1.1 (p.2 + lam * T)) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_snd.add continuous_const))
    have hd : Continuous (fun p : PositiveProfile × ℝ => p.1.1 (lam * T)) :=
      (continuous_eval_const _).comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.mul continuous_snd).rexp.mul hn).div hd
      (fun p => (p.1.2 _).ne')
  exact ⟨hc, hc.measurable⟩

end KPZInvariance
