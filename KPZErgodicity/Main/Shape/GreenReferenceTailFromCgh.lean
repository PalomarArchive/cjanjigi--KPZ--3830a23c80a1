module

public import KPZErgodicity.Main.Shape.CghGridGuards
public import KPZErgodicity.Main.Shape.CghGuardedModulus
public import KPZErgodicity.Main.Shape.GreenGridOscillationTransfer
public import KPZErgodicity.Main.Shape.GreenReferenceBoundedTail
public import PathLaws.Brownian.Existence.OneSided

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The measurable path version used by `cgh_guarded_modulus_le` represents the
actual unknown-centered narrow-wedge profile on a common probability-one event;
compare `cghParabolicProfileVersion_aemeasurable` and `eq:Upsilon`. -/
theorem cgh_unknown_centered_measurable_profile
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) (a₀ : ℝ) :
    ∃ H : Ω → C(ℝ, ℝ), Measurable H ∧
      ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
        H ω v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
          (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * v) -
            a₀ * d) + v ^ 2 / 2 := by
  let k : ℝ := (d : ℝ) ^ (-(1 / 3 : ℝ)) * ((d : ℝ) / 24 + a₀ * d)
  let q : C(ℝ, ℝ) := ⟨fun v => v ^ 2 / 2 + k, by fun_prop⟩
  let F : Ω → C(ℝ, ℝ) := fun ω => cghParabolicProfileVersion Z d 0 ω - q
  -- Subtract the deterministic parabola and center from the accepted path version.
  have hF : AEMeasurable F P := by
    apply PathLaws.aemeasurable_continuousMap_of_eval
    intro v
    exact ((ContinuousMap.measurable_eval v).comp_aemeasurable
      (cghParabolicProfileVersion_aemeasurable P W hW Z hZ d 0)).sub_const _
  refine ⟨hF.mk F, hF.measurable_mk, ?_⟩
  -- One common event supplies positivity and equality of the measurable modification.
  filter_upwards [cgh_green_positive_ae P W hW Z hZ, hF.ae_eq_mk] with ω hz heq
  refine ⟨hz, fun v => ?_⟩
  rw [← heq]
  simp only [F, ContinuousMap.sub_apply, q, ContinuousMap.coe_mk,
    cghParabolicProfileVersion_apply Z d 0 ω hz, zero_add,
    cghParabolicHeight, cghScaledHeight, one_mul]
  dsimp [k]
  ring

/-- The failure of the four guards for any measurable modification of the
unknown-centered profile is controlled by `cgh_unknown_centered_grid_guard_fail_le`.
The same mean witness works for all duration and window parameters. -/
theorem cgh_unknown_centered_version_guard_fail_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ m : Set.Ioi (0 : ℝ) → ℝ,
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) ∧
      ∃ a₀ : ℝ,
        IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ ∧
        Filter.Tendsto (fun d : Set.Ioi (0 : ℝ) => m d / d.1)
          (Filter.comap Subtype.val Filter.atTop) (nhds a₀) ∧
        ∀ η C d_star : ℝ, 0 < η → 0 < C → 1 ≤ d_star →
          ∃ b : ℝ, 0 < b ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧
            ∀ n : ℕ, n₀ ≤ n → ∀ d : Set.Ioi (0 : ℝ),
              d_star ≤ d.1 → d.1 ≤ 2 * C * (n : ℝ) →
              ∀ a : Set.Ioc (0 : ℝ) 1, ∀ H : Ω → C(ℝ, ℝ),
                (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
                  H ω v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
                    (narrowWedgeHeight ⟨Z ω, hz⟩ d
                      ((d : ℝ) ^ (2 / 3 : ℝ) * v) - a₀ * d) + v ^ 2 / 2) →
                P {ω | ¬ (|H ω ((a : ℝ) - 2) + ((a : ℝ) - 2) ^ 2 / 2| ≤ η * n / 4 ∧
                  |H ω 0 + 0 ^ 2 / 2| ≤ η * n / 4 ∧
                  |H ω a + (a : ℝ) ^ 2 / 2| ≤ η * n / 4 ∧
                  |H ω 2 + 2 ^ 2 / 2| ≤ η * n / 4)} ≤
                  ENNReal.ofReal (8 * Real.exp (-b * (n : ℝ))) := by
  obtain ⟨m, hm, a₀, hlub, hlim, hguard⟩ :=
    cgh_unknown_centered_grid_guard_fail_le P W hW Z hZ
  refine ⟨m, hm, a₀, hlub, hlim, ?_⟩
  intro η C d_star hη hC hdstar
  obtain ⟨b, hb, n₀, hn₀, hbound⟩ := hguard η C d_star hη hC hdstar
  refine ⟨b, hb, n₀, hn₀, ?_⟩
  intro n hn d hdl hdu a H hH
  -- Transfer every guard at once on the common event for the version.
  have hsub : {ω | ¬ (|H ω ((a : ℝ) - 2) + ((a : ℝ) - 2) ^ 2 / 2| ≤ η * n / 4 ∧
      |H ω 0 + 0 ^ 2 / 2| ≤ η * n / 4 ∧
      |H ω a + (a : ℝ) ^ 2 / 2| ≤ η * n / 4 ∧
      |H ω 2 + 2 ^ 2 / 2| ≤ η * n / 4)} ≤ᵐ[P]
      {ω | ∃ hz : green_positive (Z ω),
        ∃ y ∈ ({(0 : ℝ) + (a : ℝ) - 2, 0, 0 + (a : ℝ), 0 + 2} : Set ℝ),
          η * (n : ℝ) / 4 < |(d : ℝ) ^ (-(1 / 3 : ℝ)) *
            (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * y) -
              a₀ * d) + y ^ 2 / 2|} := by
    filter_upwards [hH] with ω ⟨hz, heq⟩ hfail
    simp only [not_and_or, not_le] at hfail
    rcases hfail with h | h | h | h
    · exact ⟨hz, (a : ℝ) - 2, by simp, by simpa only [← heq] using h⟩
    · exact ⟨hz, 0, by simp, by simpa only [← heq] using h⟩
    · exact ⟨hz, a, by simp, by simpa only [← heq] using h⟩
    · exact ⟨hz, 2, by simp, by simpa only [← heq] using h⟩
  -- Apply the accepted four-point bound after the a.e. event inclusion.
  exact (measure_mono_ae hsub).trans (hbound n hn d hdl hdu a 0)

/-- The deterministic centering cancels from the increments in the accepted
`greenGridSpatialOscillation_eq_cghLocalOscillation` scaling identity. -/
theorem cgh_centered_profile_grid_oscillation
    (z : PositiveGreenFunction) (d : Set.Ioi (0 : ℝ)) (hd : 1 ≤ (d : ℝ))
    (a₀ : ℝ) (H : C(ℝ, ℝ))
    (hH : ∀ v : ℝ, H v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      (narrowWedgeHeight z d ((d : ℝ) ^ (2 / 3 : ℝ) * v) - a₀ * d) + v ^ 2 / 2) :
    greenGridSpatialOscillation z d = (d : ℝ) ^ (1 / 3 : ℝ) *
      sSup ((fun v => |(H v + v ^ 2 / 2) - (H 0 + 0 ^ 2 / 2)|) ''
        Set.Icc 0 (cghGridEpsilon d hd : ℝ)) := by
  rw [greenGridSpatialOscillation_eq_cghLocalOscillation z d hd]
  congr 1
  -- The two corrected heights differ by the same deterministic constant.
  have hincr (v : ℝ) : cghParabolicHeight z d v - cghParabolicHeight z d 0 =
      (H v + v ^ 2 / 2) - (H 0 + 0 ^ 2 / 2) := by
    rw [hH v, hH 0]
    simp only [cghParabolicHeight, cghScaledHeight, one_mul]
    ring
  simp only [cghLocalOscillation, zero_add, hincr]

/-- The exact scaling identity transfers the reference oscillation event to
`cgh_guarded_modulus_le` and the failure of its four guards, after accounting
for the a.e. change of path version. -/
theorem cgh_centered_reference_event_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : GreensCDRP.NormalizedGreenField Ω) (d : Set.Ioi (0 : ℝ))
    (hd : 1 ≤ (d : ℝ)) (a₀ s : ℝ) (H : Ω → C(ℝ, ℝ))
    (hH : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
      H ω v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * v) -
          a₀ * d) + v ^ 2 / 2) :
    let a := (cghGridEpsilon d hd : ℝ)
    let h := fun ω v => H ω v + v ^ 2 / 2
    let G := {ω | |h ω (a - 2)| ≤ s / 4 ∧ |h ω 0| ≤ s / 4 ∧
      |h ω a| ≤ s / 4 ∧ |h ω 2| ≤ s / 4}
    P {ω | ∃ hz : green_positive (Z ω), s < greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
      P (G ∩ {ω | s * Real.sqrt a ≤
        sSup ((fun v => |h ω v - h ω 0|) '' Set.Icc 0 a)}) + P Gᶜ := by
  intro a h G
  -- Scale the threshold and split according to the four guards.
  have hsub : {ω | ∃ hz : green_positive (Z ω), s <
      greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤ᵐ[P]
      (G ∩ {ω | s * Real.sqrt a ≤
        sSup ((fun v => |h ω v - h ω 0|) '' Set.Icc 0 a)}) ∪ Gᶜ := by
    filter_upwards [hH] with ω ⟨hz, heq⟩ hevent
    obtain ⟨hz', hosc⟩ := hevent
    by_cases hg : ω ∈ G
    · left
      refine ⟨hg, ?_⟩
      have he : greenGridSpatialOscillation ⟨Z ω, hz'⟩ d =
          (d : ℝ) ^ (1 / 3 : ℝ) *
            sSup ((fun v => |h ω v - h ω 0|) '' Set.Icc 0 a) := by
        exact cgh_centered_profile_grid_oscillation ⟨Z ω, hz⟩ d hd a₀ (H ω) heq
      rw [he] at hosc
      have hc : 0 < (d : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos d.2 _
      have hscale : (d : ℝ) ^ (-(1 / 3 : ℝ)) * (d : ℝ) ^ (1 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add d.2]
        norm_num
      have ht := (mul_lt_mul_of_pos_left hosc hc).le
      rw [← mul_assoc, hscale, one_mul] at ht
      change s * Real.sqrt a ≤ sSup ((fun v => |h ω v - h ω 0|) '' Set.Icc 0 a)
      simpa only [a, sqrt_cghGridEpsilon, mul_comm] using ht
    · exact Or.inr hg
  -- The a.e. inclusion is sufficient even without a complete sample space.
  exact (measure_mono_ae hsub).trans (measure_union_le _ _)

/-- The reverse-guard failure in `cgh_guarded_modulus_le` is contained in
failure of its four-point guard. -/
theorem cgh_reverse_guard_failure_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : Ω → C(ℝ, ℝ)) (a s : ℝ) :
    let h := fun ω v => H ω v + v ^ 2 / 2
    let G := {ω | |h ω (a - 2)| ≤ s / 4 ∧ |h ω 0| ≤ s / 4 ∧
      |h ω a| ≤ s / 4 ∧ |h ω 2| ≤ s / 4}
    let R := {ω | -s / 4 ≤ h ω (a - 2) ∧ h ω a ≤ s / 4}
    P Rᶜ ≤ P Gᶜ := by
  intro h G R
  -- Both reverse inequalities are among the four absolute-value guards.
  apply measure_mono
  intro ω hω hg
  exact hω ⟨by linarith only [(abs_le.mp hg.1).1], (abs_le.mp hg.2.2.1).2⟩

/-- The retained rise remainder in `cgh_guarded_modulus_le` costs at most
another two copies of the four-guard failure probability. -/
theorem cgh_guarded_modulus_le_guard_failure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s : ℝ) (hs : 4 ≤ s)
    (hforward :
      let O := fun ω => ((H ω).restrict (Set.Iic (0 : ℝ)), (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (0 : ℝ) (2 : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2} ≤
        (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) (H ω 0) (H ω 2) W : Measure C(Set.Icc (0 : ℝ) 2, ℝ))
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2})
    (hreverse :
      letI := interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
      let O := fun ω => ((H ω).restrict (Set.Iic ((a : ℝ) - 2)), (H ω).restrict (Set.Ici (a : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc ((a : ℝ) - 2) (a : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2} ≤
        (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ))
          (H ω ((a : ℝ) - 2)) (H ω a) W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2})
    (hrise : ∀ (c : ℝ≥0) (hc : c < a),
      let r := s * Real.sqrt (a : ℝ)
      let h₂ : (c : ℝ) < 2 := by
        have hca : (c : ℝ) < a := hc
        linarith only [hca, haSmall]
      let O := fun ω => ((H ω).restrict (Set.Iic (c : ℝ)),
        (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (c : ℝ) (2 : ℝ))
      let C := condDistrib V O P
      let F := fun ω => PathLaws.brownianBridgeLaw h₂ (H ω c) (H ω 2) W
      let U := fun ω => {p : C(Set.Icc (c : ℝ) (2 : ℝ), ℝ) |
        H ω 0 + r / 2 ≤ p ⟨a, hc.le, by linarith only [haSmall]⟩ + (a : ℝ)^2 / 2}
      ∀ᵐ ω ∂P, (F ω : Measure _) (U ω) ≤ C (O ω) (U ω)) :
    let r := s * Real.sqrt (a : ℝ)
    let h := fun ω u => H ω u + u ^ 2 / 2
    let G := {ω | |h ω ((a : ℝ) - 2)| ≤ s / 4 ∧ |h ω 0| ≤ s / 4 ∧
      |h ω a| ≤ s / 4 ∧ |h ω 2| ≤ s / 4}
    P (G ∩ {ω | r ≤ sSup ((fun u => |h ω u - h ω 0|) '' Set.Icc 0 a)}) ≤
      ENNReal.ofReal (24 * Real.exp (-(s ^ 2) / 32)) + 2 * P Gᶜ := by
  intro r h G
  let E := {ω | (H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
    ∃ u : ℝ≥0, u ≤ a ∧ h ω u - h ω 0 = r}
  let B := {ω | h ω 0 + r / 2 ≤ h ω a}
  let R := {ω | -s / 4 ≤ h ω ((a : ℝ) - 2) ∧ h ω a ≤ s / 4}
  -- Apply the accepted modulus estimate with its explicit retained-rise remainder.
  have hmod := cgh_guarded_modulus_le P H hH W hW a ha haSmall s hs hforward hreverse hrise
  change P (G ∩ {ω | r ≤ sSup ((fun u => |h ω u - h ω 0|) '' Set.Icc 0 a)}) ≤
    ENNReal.ofReal (24 * Real.exp (-(s ^ 2) / 32)) + 2 * P (E ∩ B ∩ Rᶜ) at hmod
  -- Reverse-guard failure is contained in failure of the full guard.
  have hrem : P (E ∩ B ∩ Rᶜ) ≤ P Gᶜ :=
    (measure_mono (show E ∩ B ∩ Rᶜ ⊆ Rᶜ from fun _ hω => hω.2)).trans
      (cgh_reverse_guard_failure_le P H a s)
  exact hmod.trans (add_le_add le_rfl (mul_le_mul_right hrem 2))

/-- Combining `cgh_centered_reference_event_le` with
`cgh_guarded_modulus_le_guard_failure`, using the accepted bound
`cgh_guarded_modulus_le`, gives the reference oscillation bound
with the three exterior comparisons and three copies of guard failure. -/
theorem cgh_centered_reference_modulus_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s : ℝ) (hs : 4 ≤ s)
    (Z : GreensCDRP.NormalizedGreenField Ω) (d : Set.Ioi (0 : ℝ))
    (hd : 1 ≤ (d : ℝ)) (a₀ : ℝ)
    (haGrid : (a : ℝ) = (cghGridEpsilon d hd : ℝ))
    (hactual : ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
      H ω v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * v) -
          a₀ * d) + v ^ 2 / 2)
    (hforward :
      let O := fun ω => ((H ω).restrict (Set.Iic (0 : ℝ)), (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (0 : ℝ) (2 : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2} ≤
        (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) (H ω 0) (H ω 2) W : Measure C(Set.Icc (0 : ℝ) 2, ℝ))
        {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
          p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2})
    (hreverse :
      letI := interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
      let O := fun ω => ((H ω).restrict (Set.Iic ((a : ℝ) - 2)), (H ω).restrict (Set.Ici (a : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc ((a : ℝ) - 2) (a : ℝ))
      ∀ᵐ ω ∂P, condDistrib V O P (O ω)
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2} ≤
        (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ))
          (H ω ((a : ℝ) - 2)) (H ω a) W : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
        {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
          p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2})
    (hrise : ∀ (c : ℝ≥0) (hc : c < a),
      let r := s * Real.sqrt (a : ℝ)
      let h₂ : (c : ℝ) < 2 := by
        have hca : (c : ℝ) < a := hc
        linarith only [hca, haSmall]
      let O := fun ω => ((H ω).restrict (Set.Iic (c : ℝ)),
        (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (c : ℝ) (2 : ℝ))
      let C := condDistrib V O P
      let F := fun ω => PathLaws.brownianBridgeLaw h₂ (H ω c) (H ω 2) W
      let U := fun ω => {p : C(Set.Icc (c : ℝ) (2 : ℝ), ℝ) |
        H ω 0 + r / 2 ≤ p ⟨a, hc.le, by linarith only [haSmall]⟩ + (a : ℝ)^2 / 2}
      ∀ᵐ ω ∂P, (F ω : Measure _) (U ω) ≤ C (O ω) (U ω)) :
    let h := fun ω u => H ω u + u ^ 2 / 2
    let G := {ω | |h ω ((a : ℝ) - 2)| ≤ s / 4 ∧ |h ω 0| ≤ s / 4 ∧
      |h ω a| ≤ s / 4 ∧ |h ω 2| ≤ s / 4}
    P {ω | ∃ hz : green_positive (Z ω), s < greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
      ENNReal.ofReal (24 * Real.exp (-(s ^ 2) / 32)) + 3 * P Gᶜ := by
  intro h G
  -- The reference event is contained a.e. in the guarded event or guard failure.
  have href := cgh_centered_reference_event_le P Z d hd a₀ s H hactual
  rw [← haGrid] at href
  -- The retained rise remainder is itself a guard failure.
  have hmod := cgh_guarded_modulus_le_guard_failure P H hH W hW a ha haSmall s hs
    hforward hreverse hrise
  calc
    _ ≤ P (G ∩ {ω | s * Real.sqrt (a : ℝ) ≤
      sSup ((fun u => |h ω u - h ω 0|) '' Set.Icc 0 a)}) + P Gᶜ := href
    _ ≤ (ENNReal.ofReal (24 * Real.exp (-(s ^ 2) / 32)) + 2 * P Gᶜ) + P Gᶜ :=
      add_le_add hmod le_rfl
    _ = _ := by rw [add_assoc, show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul]

/-- The Gaussian term from `cgh_guarded_modulus_le` and the four-point guard
term share a positive linear exponential rate when the index is at least one. -/
theorem cgh_reference_exponential_absorption (η b n : ℝ)
    (hη : 0 < η) (hb : 0 < b) (hn : 1 ≤ n) :
    0 < min (η ^ 2 / 32) b ∧
      24 * Real.exp (-(η * n) ^ 2 / 32) + 24 * Real.exp (-b * n) ≤
        48 * Real.exp (-(min (η ^ 2 / 32) b) * n) := by
  have hc : 0 < min (η ^ 2 / 32) b := lt_min (by positivity) hb
  refine ⟨hc, ?_⟩
  -- At n ≥ 1 the quadratic Gaussian exponent dominates a linear exponent.
  have hn2 : n ≤ n ^ 2 := by nlinarith only [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n - 1 by linarith)]
  have hquad : -(η * n) ^ 2 / 32 ≤ -(min (η ^ 2 / 32) b) * n := by
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (η ^ 2 / 32) b) (show 0 ≤ n by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ η ^ 2 / 32 by positivity)
    nlinarith only [h₁, h₂]
  have hlinear : -b * n ≤ -(min (η ^ 2 / 32) b) * n := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (η ^ 2 / 32) b) (show 0 ≤ n by linarith)
    linarith only [h]
  -- Bound the two exponentials separately and add their coefficients.
  have hq := Real.exp_le_exp.mpr hquad
  have hl := Real.exp_le_exp.mpr hlinear
  linarith only [hq, hl]

/-- The scale `cghGridEpsilon` enters the small-interval range required by
`cgh_guarded_modulus_le` uniformly beyond a fixed duration. -/
theorem cgh_grid_epsilon_eventually_small :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ d : Set.Ioi (0 : ℝ), ∀ hd : 1 ≤ (d : ℝ),
      H ≤ (d : ℝ) → (cghGridEpsilon d hd : ℝ) ≤ 1 / 100 := by
  let H : ℝ := (100 : ℝ) ^ (3 / 2 : ℝ)
  have hH : 1 ≤ H := Real.one_le_rpow (by norm_num) (by norm_num)
  refine ⟨H, hH, ?_⟩
  intro d hd hlarge
  -- A negative power decreases with duration.
  change (d : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 100
  calc
    _ ≤ H ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_nonpos (by positivity) hlarge (by norm_num)
    _ = (100 : ℝ) ^ (-1 : ℝ) := by
      dsimp [H]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100)]
      congr 1
      norm_num
    _ = 1 / 100 := by norm_num

/-- The reference tail in `lm:Z-grid` follows from the three exterior
comparisons of `cgh_guarded_modulus_le` for the actual mean-centered profile. -/
theorem green_reference_tail_from_cgh
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (C : ℝ) (hC : 0 < C)
    (hcompare : ∀ (m : Set.Ioi (0 : ℝ) → ℝ),
      (∀ d, GreensCDRP.normalized_green_mean_value P Z d (m d)) →
      ∀ a₀ : ℝ, IsLUB (Set.range (fun d : Set.Ioi (0 : ℝ) => m d / d.1)) a₀ →
      ∀ (d : Set.Ioi (0 : ℝ)) (hd : 1 ≤ (d : ℝ)),
      ∀ (H : Ω → C(ℝ, ℝ)), Measurable H →
      (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ v : ℝ,
        H ω v + v ^ 2 / 2 = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
          (narrowWedgeHeight ⟨Z ω, hz⟩ d ((d : ℝ) ^ (2 / 3 : ℝ) * v) -
            a₀ * d) + v ^ 2 / 2) →
      ∀ (B : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (B : Measure C(ℝ≥0, ℝ)) →
      let a : ℝ≥0 := ⟨(cghGridEpsilon d hd : ℝ), (cghGridEpsilon d hd).2.1.le⟩
      ∀ (haSmall : (a : ℝ) ≤ 1 / 100) (s : ℝ), 4 ≤ s →
      (let O := fun ω => ((H ω).restrict (Set.Iic (0 : ℝ)), (H ω).restrict (Set.Ici (2 : ℝ)))
        let V := fun ω => (H ω).restrict (Set.Icc (0 : ℝ) (2 : ℝ))
        ∀ᵐ ω ∂P, condDistrib V O P (O ω)
          {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
            p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2} ≤
          (PathLaws.brownianBridgeLaw (by norm_num : (0 : ℝ) < 2) (H ω 0) (H ω 2) B : Measure C(Set.Icc (0 : ℝ) 2, ℝ))
          {p | ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
            p u + u.1 ^ 2 / 2 ≤ H ω 0 - s * Real.sqrt (a : ℝ) / 2}) ∧
      (letI := interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
        let O := fun ω => ((H ω).restrict (Set.Iic ((a : ℝ) - 2)), (H ω).restrict (Set.Ici (a : ℝ)))
        let V := fun ω => (H ω).restrict (Set.Icc ((a : ℝ) - 2) (a : ℝ))
        ∀ᵐ ω ∂P, condDistrib V O P (O ω)
          {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
            p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2} ≤
          (PathLaws.brownianBridgeLaw (by linarith only : (a : ℝ) - 2 < (a : ℝ))
            (H ω ((a : ℝ) - 2)) (H ω a) B : Measure C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ))
          {p | ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
            p u + u.1 ^ 2 / 2 ≤ H ω a + (a : ℝ) ^ 2 / 2 - s * Real.sqrt (a : ℝ) / 2}) ∧
      (∀ (c : ℝ≥0) (hc : c < a),
        let r := s * Real.sqrt (a : ℝ)
        let h₂ : (c : ℝ) < 2 := by
          have hca : (c : ℝ) < a := hc
          linarith only [hca, haSmall]
        let O := fun ω => ((H ω).restrict (Set.Iic (c : ℝ)),
          (H ω).restrict (Set.Ici (2 : ℝ)))
        let V := fun ω => (H ω).restrict (Set.Icc (c : ℝ) (2 : ℝ))
        let C := condDistrib V O P
        let F := fun ω => PathLaws.brownianBridgeLaw h₂ (H ω c) (H ω 2) B
        let U := fun ω => {p : C(Set.Icc (c : ℝ) (2 : ℝ), ℝ) |
          H ω 0 + r / 2 ≤ p ⟨a, hc.le, by linarith only [haSmall]⟩ + (a : ℝ)^2 / 2}
        ∀ᵐ ω ∂P, (F ω : Measure _) (U ω) ≤ C (O ω) (U ω))) :
    ∀ η : ℝ, 0 < η → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ (n : ℕ+), n₀ ≤ (n : ℕ) →
        ∀ d : Set.Ioi (0 : ℝ), 1 ≤ (d : ℝ) →
        (d : ℝ) ≤ 2 * (C + 2) * (n : ℝ) →
        P {ω | ∃ hz : green_positive (Z ω), η * (n : ℝ) <
          greenGridSpatialOscillation ⟨Z ω, hz⟩ d} ≤
            ENNReal.ofReal (A * Real.exp (-b * (n : ℝ))) := by
  -- Fix the duration cutoff and obtain the guard estimate with its mean witness.
  obtain ⟨D, hD, hsmall⟩ := cgh_grid_epsilon_eventually_small
  obtain ⟨m, hm, a₀, ha₀, _, hguard⟩ :=
    cgh_unknown_centered_version_guard_fail_le P W hW Z hZ
  obtain ⟨B, hB, _⟩ := PathLaws.existsUnique_isBrownianReal_eval
  obtain ⟨A₀, b₀, hA₀, hb₀, hbounded⟩ :=
    green_reference_bounded_duration_tail P W hW Z hZ D hD
  intro η hη
  obtain ⟨b₁, hb₁, N₁, hN₁, hpoint⟩ :=
    hguard η (C + 2) D hη (by linarith only [hC]) hD
  -- Choose one prefactor, rate and grid index for both duration ranges.
  let bL := min (η ^ 2 / 32) b₁
  let b := min (b₀ * η) bL
  have hbL : 0 < bL := lt_min (by positivity) hb₁
  have hb : 0 < b := lt_min (mul_pos hb₀ hη) hbL
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (4 / η)
  refine ⟨max A₀ 48, b, hA₀.trans_le (le_max_left _ _), hb,
    max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro n hn d hd hdu
  have hn₁ : N₁ ≤ (n : ℕ) := (le_max_left _ _).trans hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hN₁.trans hn₁
  have hn₂ : (N₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right N₁ N₂).trans hn
  have hs : 4 ≤ η * (n : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp (hN₂.trans hn₂)
  have hwiden (A q : ℝ) (hA : 0 ≤ A) (hA' : A ≤ max A₀ 48) (hq : b ≤ q) :
      ENNReal.ofReal (A * Real.exp (-q * (n : ℝ))) ≤
        ENNReal.ofReal (max A₀ 48 * Real.exp (-b * (n : ℝ))) := by
    -- Decreasing the rate and increasing the prefactor only enlarge the bound.
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul hA' (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hq) (by positivity))) (Real.exp_pos _).le
      (hA.trans hA')
  by_cases hdD : (d : ℝ) ≤ D
  · -- For bounded duration use the slab estimate at the grid threshold.
    have ht := hbounded d hd hdD (η * (n : ℝ)) (by positivity)
    rw [show -b₀ * (η * (n : ℝ)) = -(b₀ * η) * (n : ℝ) by ring] at ht
    exact ht.trans (hwiden A₀ (b₀ * η) hA₀.le (le_max_left _ _) (min_le_left _ _))
  · -- Apply the comparisons to a measurable version of the actual centered profile.
    have hlarge := (lt_of_not_ge hdD).le
    obtain ⟨H, hH, hactual⟩ := cgh_unknown_centered_measurable_profile P W hW Z hZ d a₀
    let ε := cghGridEpsilon d hd
    let a : ℝ≥0 := ⟨(ε : ℝ), ε.2.1.le⟩
    have ha : 0 < a := ε.2.1
    have haSmall : (a : ℝ) ≤ 1 / 100 := hsmall d hd hlarge
    obtain ⟨hf, hr, hu⟩ :=
      hcompare m hm a₀ ha₀ d hd H hH hactual B hB haSmall (η * (n : ℝ)) hs
    have ht := cgh_centered_reference_modulus_le P H hH B hB a ha haSmall
      (η * (n : ℝ)) hs Z d hd a₀ rfl hactual hf hr hu
    -- All three failure terms use the same four-point estimate.
    have hg := hpoint (n : ℕ) hn₁ d hlarge hdu ε H hactual
    have ht' := ht.trans (add_le_add le_rfl (mul_le_mul_right hg 3))
    have hsum : ENNReal.ofReal (24 * Real.exp (-(η * (n : ℝ)) ^ 2 / 32)) +
        3 * ENNReal.ofReal (8 * Real.exp (-b₁ * (n : ℝ))) ≤
          ENNReal.ofReal (48 * Real.exp (-bL * (n : ℝ))) := by
      -- Combine in real arithmetic and absorb the Gaussian exponent.
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show 3 * (8 * Real.exp (-b₁ * (n : ℝ))) =
        24 * Real.exp (-b₁ * (n : ℝ)) by ring]
      exact (cgh_reference_exponential_absorption η b₁ n hη hb₁ hn').2
    exact ht'.trans (hsum.trans (hwiden 48 bL (by norm_num) (le_max_right _ _) (min_le_right _ _)))

end KPZErgodicity

end
