module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K17bSlice.IsBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K17bSlice.IsNormalizedBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsSliceSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsNormalizedSliceSuperpositionProfile
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import KPZInvariance.Invariance.MainPrep.RestartAlgebra
public import GreensCDRP.Readable.SuperpositionSemigroup

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

/-- Deterministic restart divides the original superposition by its time-t
value at zero, which cancels after normalization; [BI-7.5]. One common event
works for every later time and every spatial evaluation. -/
theorem brownian_normalized_superposition_restart_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (U : Ω → CicmSlice)
    (hU_profile : ∀ᵐ ω ∂P,
      IsNormalizedBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst
        (cicmSliceInclusion (U ω))) :
    ∀ᵐ ω ∂P, ∃ Vt : C(ℝ, ℝ),
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst Vt ∧
      ∀ (r : ℝ) (htr : t < r), ∃ V R : C(ℝ, ℝ),
        IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s r (hst.trans htr) V ∧
        IsSliceSuperpositionProfile (Z ω) (U ω) t r htr R ∧
        (∀ x : ℝ, R x = V x / Vt 0) ∧
        IsNormalizedSliceSuperpositionProfile (Z ω) (U ω) t r htr
          (fun x => V x / V 0) := by
  -- One common event supplies all later times and every spatial evaluation.
  filter_upwards [hU_profile, brownian_superposition_ae_provider P S Z hZ lam s,
    GreensCDRP.isRnField_ae_positive Ω P S.W S.white_noise Z hZ,
    initialProfile_ae_admissible_provider P S lam,
    GreensCDRP.Readable.superposition_semigroup Ω P S.W S.white_noise Z hZ]
    with ω hu hb hz hi hs
  let Vt : C(ℝ, ℝ) :=
    ⟨fun x => ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
      initialProfile (S.B ω) lam y, (hb t hst).2⟩
  have hVt : IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst Vt :=
    ⟨fun x => ⟨((hb t hst).1 x).1, ((hb t hst).1 x).2.1⟩, fun _ => rfl⟩
  refine ⟨Vt, hVt, ?_⟩
  intro r htr
  let V : C(ℝ, ℝ) :=
    ⟨fun x => ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y r x (hst.trans htr) *
      initialProfile (S.B ω) lam y, (hb r (hst.trans htr)).2⟩
  have hV : IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s r (hst.trans htr) V :=
    ⟨fun x => ⟨((hb r (hst.trans htr)).1 x).1,
      ((hb r (hst.trans htr)).1 x).2.1⟩, fun _ => rfl⟩
  -- Apply the common semigroup to this sample's admissible initial measure.
  have : IsLocallyFiniteMeasure
      (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam)) := hi.2.2.2.2.1
  have hsem (x : ℝ) :=
    (hs (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam))
      s 0 r x 1 t hst htr).1
  obtain ⟨R, hR, heq, hn⟩ := slice_restart_of_superposition_semigroup
    (Z ω) (S.B ω) lam s t r hst htr (U ω) Vt V hz hVt hV hu hsem
  exact ⟨V, R, hV, hR, heq, hn⟩

end KPZInvariance
