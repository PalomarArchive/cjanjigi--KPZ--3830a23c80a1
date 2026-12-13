module

public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianTiltFamily
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianInitialMeasure
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianFuturePoint
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrementPath
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartValue
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.FiniteStartIncrements
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartSample
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.ICM
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity


example (B : C(ℝ, ℝ)) (lam x : ℝ) :
    (brownianTiltFamily B lam).1 x = Real.exp (B x + lam * x) := rfl

example (B : C(ℝ, ℝ)) (lam x : ℝ) :
    KPZInvariance.driftReanchor lam 0 (brownianTiltFamily B 0) x =
      Real.exp (lam * x) * Real.exp (B x) / Real.exp (B 0) := by
  simp [KPZInvariance.driftReanchor, brownianTiltFamily, KPZInvariance.initialProfile]


example (B : C(ℝ, ℝ)) (lam : ℝ) : brownianInitialMeasure B lam =
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (B x + lam * x))) := rfl


example (T : ℝ) : BrownianFuturePoint T = (Set.Ici T × ℝ) := rfl


example (T : ℝ) : FiniteStartIncrementPath T =
    C((Set.Ici T × ℝ) × (Set.Ici T × ℝ), ℝ) := rfl


example : BrownianStartSolution =
    {u : C(Set.Ici (0 : ℝ) × ℝ, ℝ) // ∀ p, 0 < u p} := rfl


example (S : ℝ) (u : BrownianStartSolution) (t : ℝ) (hst : S ≤ t) (x : ℝ) :
    brownianStartValue S u t hst x = u.1 (⟨t - S, sub_nonneg.mpr hst⟩, x) := rfl


example (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam S : ℝ) (u : BrownianStartSolution) :
    is_brownian_start_solution z B lam S u ↔
      (∀ x : ℝ, u.1 (⟨0, le_rfl⟩, x) = Real.exp (B x + lam * x)) ∧
      ∀ (r : ℝ) (hr : 0 < r) (x : ℝ),
        GreensCDRP.she_solution_value z 1 S (S + r) x (lt_add_of_pos_right S hr)
          (fun y => Real.exp (B y + lam * y)) (u.1 (⟨r, hr.le⟩, x)) := Iff.rfl


example (S T : ℝ) (hst : S ≤ T) (u : BrownianStartSolution)
    (p : BrownianFuturePoint T × BrownianFuturePoint T) :
    finiteStartIncrements S T hst u p =
      Real.log (u.1 (⟨p.2.1.1 - S, sub_nonneg.mpr (hst.trans p.2.1.2)⟩, p.2.2)) -
      Real.log (u.1 (⟨p.1.1.1 - S, sub_nonneg.mpr (hst.trans p.1.1.2)⟩, p.1.2)) := rfl


example (Ω : Type*) : BrownianStartSample Ω = (Ω × C(ℝ, ℝ)) := rfl


example (Ω : Type*) : BrownianStartFamily Ω =
    ((ℝ × ℝ) → (Ω × C(ℝ, ℝ)) → BrownianStartSolution) := rfl

end KPZErgodicity

end
