module

public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreenDomain
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreen
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartFutureRestriction
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianFutureGreenRestriction
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartSpatialIncrements
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import KPZErgodicity.Frozen.Main.BrownianRestart.IsFiniteStartNormalizedSlice
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawSpace
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawReadout
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLaw
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawKernel
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawRestriction

public import KPZErgodicity.Main.Busemann.BrownianStart
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsNormalizedSliceSuperpositionProfile
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Defs

@[expose] public section

/-! # Future laws of finite Brownian starts

Draft for approval; never imported by production code. Source: KPZ resubmission
SHA-256 48e06978df2a1443039e5c79f1173d34ca79ca68ba763907daafe39afadb9426.
Labels: lm:stat, PS=PT, blam-dist, and the finite-start law before lm:tight.
No statement errata apply. The Green coordinate is restricted to the future
only for PS=PT; the dense-slope law retains the full original noise coordinate.

The sealed BI inputs brownian_normalized_superposition_cicmSlice_joint_law and
brownian_normalized_superposition_restart provide the fixed-slope proof route.
Only their definition modules are imported. The normalized restart profile is
the existing CicmSlice and uses IsNormalizedSliceSuperpositionProfile.
The variable-start kernel is a literal pushforward; no characterized law or
solution is selected from an unproved existence result. Measurable physical
versions exist by the preceding file, and their Borel laws are unchanged on
completion of the source product measure. The case S = T is included.
-/

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity


example (T : ℝ) : BrownianFutureGreenDomain T =
    {p : ↥GreensCDRP.strictTimeOrderedQuadruples // T ≤ p.1.1} := rfl


example (z : GreensCDRP.NormalizedGreenFunction) (T : ℝ)
    (p : BrownianFutureGreenDomain T) : brownianFutureGreen z T p =
      GreensCDRP.heat (p.1.1.2.2.1 - p.1.1.1) (p.1.1.2.2.2 - p.1.1.2.1) *
        GreensCDRP.normalizedGreen z 1 p.1.1.1 p.1.1.2.1 p.1.1.2.2.1
          p.1.1.2.2.2 p.1.2.le := rfl


example (T R : ℝ) (htr : T ≤ R) (b : FiniteStartIncrementPath T)
    (p : BrownianFuturePoint R × BrownianFuturePoint R) :
    finiteStartFutureRestriction T R htr b p =
      b ((⟨p.1.1.1, htr.trans p.1.1.2⟩, p.1.2),
        (⟨p.2.1.1, htr.trans p.2.1.2⟩, p.2.2)) := rfl


example (T R : ℝ) (htr : T ≤ R) (g : C(BrownianFutureGreenDomain T, ℝ))
    (p : BrownianFutureGreenDomain R) :
    brownianFutureGreenRestriction T R htr g p = g ⟨p.1, htr.trans p.2⟩ := rfl


example (S T : ℝ) (hst : S ≤ T) (u : BrownianStartSolution) (x y : ℝ) :
    finiteStartSpatialIncrements S T hst u (x, y) =
      Real.log (brownianStartValue S u T hst y) -
        Real.log (brownianStartValue S u T hst x) := rfl


example (B : C(ℝ, ℝ)) (lam x y : ℝ) :
    brownianSpatialIncrements B lam (x, y) = B y - B x + lam * (y - x) := rfl


example (S T : ℝ) (hst : S ≤ T) (u : BrownianStartSolution)
    (v : KPZInvariance.CicmSlice) : is_finite_start_normalized_slice S T hst u v ↔
      ∀ x : ℝ, v.1.1 x = u.1 (⟨T - S, sub_nonneg.mpr hst⟩, x) /
        u.1 (⟨T - S, sub_nonneg.mpr hst⟩, 0) := Iff.rfl


example (Ω : Type*) (D : Set ℝ) (T : ℝ) : FiniteStartLawSpace Ω D T =
    (Ω × (D → C((Set.Ici T × ℝ) × (Set.Ici T × ℝ), ℝ))) := rfl


example {Ω : Type*} (D : Set ℝ) (T : ℝ) (U : BrownianStartFamily Ω)
    (S : Set.Iic T) (p : BrownianStartSample Ω) : finiteStartLawReadout D T U S p =
      (p.1, fun lam : D => finiteStartIncrements S T S.2 (U (S, lam) p)) := rfl


example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (BM : Measure C(ℝ, ℝ))
    (D : Set ℝ) (T : ℝ) (U : BrownianStartFamily Ω) (S : Set.Iic T)
    (hreadout : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM)) :
    finiteStartLaw P BM D T U S hreadout =
      Measure.mapₗ (hreadout.mk (finiteStartLawReadout D T U S)) (P.prod BM) := rfl

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (BM : Measure C(ℝ, ℝ))
    (D : Set ℝ) (T : ℝ) (U : BrownianStartFamily Ω) (S : Set.Iic T)
    (hreadout : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM)) :
    finiteStartLaw P BM D T U S hreadout = (P.prod BM).map (fun p =>
      (p.1, fun lam : D => finiteStartIncrements S T S.2 (U (S, lam) p))) :=
  Measure.mapₗ_mk_apply_of_aemeasurable hreadout


example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (BM : Measure C(ℝ, ℝ))
    (D : Set ℝ) (T : ℝ) (U : BrownianStartFamily Ω)
    (hreadout : ∀ S : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM))
    (h : Measurable (fun S => finiteStartLaw P BM D T U S (hreadout S)))
    (S : Set.Iic T) : finiteStartLawKernel P BM D T U hreadout h S =
      Measure.mapₗ ((hreadout S).mk (finiteStartLawReadout D T U S)) (P.prod BM) := rfl


example {Ω : Type*} (D : Set ℝ) (T R : ℝ) (htr : T ≤ R)
    (p : FiniteStartLawSpace Ω D T) : finiteStartLawRestriction D T R htr p =
      (p.1, fun lam => finiteStartFutureRestriction T R htr (p.2 lam)) := rfl

end KPZErgodicity

end
