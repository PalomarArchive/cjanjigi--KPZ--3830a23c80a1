module

public import KPZInvariance.Setting
public import KPZInvariance.Frozen.BI.K17bSlice.IsBrownianSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.PositiveProfile

/-! Positive continuous superposition versions for [BI-7.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- At arbitrary drift and strict deterministic times, the Brownian
superposition has a measurable positive continuous version; [BI-7.2],
using the common-event version from [BI-2.2]. -/
theorem exists_positive_brownian_superposition_version
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) :
    ∃ V : Ω → PositiveProfile, Measurable V ∧
      ∀ᵐ ω ∂P, IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (V ω).1 := by
  classical
  -- K1 supplies a common positive continuous superposition version.
  obtain ⟨V, hVm, hV⟩ := exists_brownian_superposition_continuous_provider P S Z hZ lam s
  obtain ⟨E, hEae, hEm, hE⟩ := hV.exists_measurable_mem
  let v : Ω → C(ℝ, ℝ) := fun ω =>
    ⟨fun x => V ω (⟨t, hst.le⟩, x),
      (V ω).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hvm : Measurable v := ContinuousMap.measurable_iff_eval.mpr
    (fun x => (ContinuousMap.measurable_eval
      ((⟨t, hst.le⟩ : Set.Ici s), x)).comp hVm)
  -- On the exceptional event choose the constant positive profile.
  let u : Ω → C(ℝ, ℝ) := E.piecewise v (fun _ => ContinuousMap.const ℝ 1)
  have hum : Measurable u := hvm.piecewise hEm measurable_const
  have hup (ω : Ω) (x : ℝ) : 0 < u ω x := by
    by_cases hω : ω ∈ E
    · change 0 < (E.piecewise v (fun _ => ContinuousMap.const ℝ 1) ω) x
      rw [Set.piecewise_eq_of_mem E v _ hω]
      exact (hE ω hω).2.1 _
    · change 0 < (E.piecewise v (fun _ => ContinuousMap.const ℝ 1) ω) x
      rw [Set.piecewise_eq_of_notMem E v _ hω]
      exact zero_lt_one
  refine ⟨fun ω => ⟨u ω, hup ω⟩, hum.subtype_mk, ?_⟩
  -- Retain the full integral characterization on the original common event.
  filter_upwards [hEae] with ω hω
  have hu (x : ℝ) : u ω x = v ω x := by
    dsimp only [u]
    rw [Set.piecewise_eq_of_mem E v _ hω]
  have hi := (hE ω hω).2.2 (t) hst
  refine ⟨fun x => ⟨(hi x).1, ?_⟩, fun x => (hu x).trans (hi x).2⟩
  rw [← (hi x).2]
  exact (hE ω hω).2.1 _

end KPZInvariance
