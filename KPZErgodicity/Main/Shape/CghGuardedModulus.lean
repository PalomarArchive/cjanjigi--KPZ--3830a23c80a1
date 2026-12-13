module

public import KPZErgodicity.Main.Shape.CghGuardedFall
public import KPZErgodicity.Main.Shape.CghRiseAggregation
import Mathlib.Tactic

/-! Compact-interval crossing for the CGH `p.locreg` modulus estimate. -/

@[expose] public section

namespace KPZErgodicity

/-- The compact-interval crossing step used with the accepted
`cgh_guarded_rise_le_of_deterministic_comparison`: a supremum crossing is
realized at a point of the interval. -/
theorem cgh_modulus_crossing_point (f : C(ℝ, ℝ)) (a r : ℝ) (ha : 0 ≤ a)
    (h : r ≤ sSup ((fun u => |f u - f 0|) '' Set.Icc 0 a)) :
    ∃ u ∈ Set.Icc 0 a, r ≤ |f u - f 0| := by
  -- A continuous absolute increment attains its maximum on the compact interval.
  have hf : Continuous (fun u => |f u - f 0|) := by fun_prop
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨le_rfl, ha⟩⟩ hf.continuousOn
  have hgreat : IsGreatest ((fun u => |f u - f 0|) '' Set.Icc 0 a) |f u - f 0| := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hmax hv
  -- Identify the attained maximum with the stated supremum.
  exact ⟨u, hu, hgreat.csSup_eq ▸ h⟩

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- CGH `p.locreg`: `cgh_guarded_forward_fall_le`,
`cgh_guarded_reverse_fall_le`, and
`cgh_guarded_rise_le_of_deterministic_comparison` bound the guarded modulus,
with an explicit cost for reverse-guard failure after retention. -/
theorem cgh_guarded_modulus_le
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
    let E := {ω | (H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
      ∃ u : ℝ≥0, u ≤ a ∧ h ω u - h ω 0 = r}
    let B := {ω | h ω 0 + r / 2 ≤ h ω a}
    let R := {ω | -s / 4 ≤ h ω ((a : ℝ) - 2) ∧ h ω a ≤ s / 4}
    P (G ∩ {ω | r ≤ sSup ((fun u => |h ω u - h ω 0|) '' Set.Icc 0 a)}) ≤
      ENNReal.ofReal (24 * Real.exp (-(s ^ 2) / 32)) + 2 * P (E ∩ B ∩ Rᶜ) := by
  classical
  intro r h G E B R
  let D : Set Ω := {ω | (H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
    ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
      H ω u.1 + u.1 ^ 2 / 2 ≤ H ω 0 - r / 2}
  let T : Set Ω := {ω | (-s / 4 ≤ h ω ((a : ℝ) - 2) ∧ h ω a ≤ s / 4) ∧
    ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
      h ω u.1 ≤ h ω a - r / 2}
  have ha0 : (0 : ℝ) ≤ a := a.coe_nonneg
  have ha2 : (a : ℝ) ≤ 2 := by linarith only [haSmall]
  have hr : 0 ≤ r := mul_nonneg (by linarith only [hs]) (Real.sqrt_nonneg _)
  -- The accepted retention theorem applies with only the exterior guards at 0 and 2.
  have hret := cgh_guarded_rise_le_of_deterministic_comparison P H hH W hW a ha haSmall s hs hrise
  have hretain : (1 / 2 : ℝ≥0∞) * P E ≤ P (E ∩ B) := by
    norm_num [E, B, h, r] at hret ⊢
    exact hret.2.2.2
  have hcross := hret.2.2.1
  have hdown : P D ≤ ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
    simpa only [D, r] using cgh_guarded_forward_fall_le P H hH W hW a ha haSmall s hs hforward
  have hback : P T ≤ ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
    simpa only [T, h, r] using cgh_guarded_reverse_fall_le P H hH W hW a ha haSmall s hs hreverse
  -- Retention with reverse guards gives a reverse fall at the initial point.
  have hretained : E ∩ B ⊆ T ∪ (E ∩ B ∩ Rᶜ) := by
    intro ω hω
    by_cases hg : ω ∈ R
    · left
      refine ⟨hg, ⟨⟨0, ?_, ha0⟩, le_rfl, ?_⟩⟩
      · linarith only [ha2]
      · have hb := hω.2
        change h ω 0 + r / 2 ≤ h ω a at hb
        linarith only [hb]
    · exact Or.inr ⟨hω, hg⟩
  have hretbound : P (E ∩ B) ≤ P T + P (E ∩ B ∩ Rᶜ) :=
    (measure_mono hretained).trans (measure_union_le _ _)
  have hEbound : P E ≤ 2 * (P T + P (E ∩ B ∩ Rᶜ)) := by
    calc
      P E = 2 * ((1 / 2 : ℝ≥0∞) * P E) := by
        have hc : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
          simpa only [one_div] using ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ⊤)
        rw [← mul_assoc, hc, one_mul]
      _ ≤ 2 * (P T + P (E ∩ B ∩ Rᶜ)) := by gcongr; exact hretain.trans hretbound
  -- Compactness gives a crossing point, which is either a forward fall or a rise.
  have hsplit : G ∩ {ω | r ≤ sSup ((fun u => |h ω u - h ω 0|) '' Set.Icc 0 a)} ⊆ D ∪ E := by
    intro ω hω
    have hg0 : H ω 0 ≤ s / 4 := by
      have q := (abs_le.mp hω.1.2.1).2
      norm_num [h] at q ⊢
      exact q
    have hg2 : -s / 4 ≤ H ω 2 + 2 := by
      have q := (abs_le.mp hω.1.2.2.2).1
      norm_num [h] at q
      linarith only [q]
    let f : C(ℝ, ℝ) := ⟨h ω, by dsimp [h]; fun_prop⟩
    obtain ⟨u, hu, huval⟩ := cgh_modulus_crossing_point f a r ha0 hω.2
    change r ≤ |h ω u - h ω 0| at huval
    rcases (le_abs.mp huval).symm with hfall | hrise'
    · left
      refine ⟨⟨hg0, hg2⟩, ⟨⟨u, hu.1, hu.2.trans ha2⟩, hu.2, ?_⟩⟩
      have h0 : h ω 0 = H ω 0 := by simp [h]
      change h ω u ≤ H ω 0 - r / 2
      rw [← h0]
      linarith only [hfall, hr]
    · right
      have hc : ω ∈ {ω | (H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
          ∃ u : ℝ≥0, u ≤ a ∧ r ≤ h ω u - h ω 0} := by
        refine ⟨⟨hg0, hg2⟩, ⟨⟨u, hu.1⟩, ?_, hrise'⟩⟩
        exact hu.2
      apply (show E = {ω | (H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
          ∃ u : ℝ≥0, u ≤ a ∧ r ≤ h ω u - h ω 0} by
        norm_num [E, h, r] at hcross ⊢
        exact hcross).symm ▸ hc
  have hcoeff : ENNReal.ofReal (24 * Real.exp (-(s ^ 2) / 32)) =
      ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) +
        2 * ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  calc
    _ ≤ P D + P E := (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ P D + 2 * (P T + P (E ∩ B ∩ Rᶜ)) := add_le_add le_rfl hEbound
    _ ≤ ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) +
        2 * (ENNReal.ofReal (8 * Real.exp (-(s ^ 2) / 32)) + P (E ∩ B ∩ Rᶜ)) := by
      gcongr
    _ = _ := by rw [mul_add, ← add_assoc, ← hcoeff]

end KPZErgodicity
