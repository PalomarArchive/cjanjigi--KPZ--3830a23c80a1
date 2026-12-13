module

public import KPZErgodicity.Main.Shape.CghSpatialShift
public import KPZErgodicity.Main.Shape.CghConditionalDomination
public import KPZErgodicity.Main.Shape.CghCenteredBridgeEvents
public import KPZErgodicity.Main.Shape.CghGuardedFall
public import KPZErgodicity.Main.Shape.CghRiseAggregation
import Mathlib.Tactic

/-! Provider for CGH `p.locreg`, `eq:hBound`. -/

@[expose] public section

namespace KPZErgodicity
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

-- Split an absolute crossing into a fall or an actual positive hit, and then
-- split the hit according to terminal retention.
private theorem crossing_split (f : C(ℝ, ℝ)) (a r : ℝ) (hr : 0 ≤ r)
    (h : ∃ u ∈ Set.Icc (0 : ℝ) a, r ≤ |f u - f 0|) :
    (∃ u ∈ Set.Icc (0 : ℝ) a, f u ≤ f 0 - 3 * r / 8) ∨
    ((∃ u ∈ Set.Icc (0 : ℝ) a, f u - f 0 = r) ∧
      (f 0 + 3 * r / 8 ≤ f a ∨ f a < f 0 + 3 * r / 8)) := by
  -- Separate a downward crossing from an upward crossing.
  obtain ⟨u, hu, huval⟩ := h
  rcases (le_abs.mp huval).symm with hfall | hrise
  · left
    exact ⟨u, hu, by linarith only [hfall, hr]⟩
  · right
    -- Continuity realizes the upward threshold before the crossing point.
    have hcont : Continuous (fun x => f x - f 0) := f.continuous.sub continuous_const
    have hmem : r ∈ Set.Icc ((fun x => f x - f 0) 0) ((fun x => f x - f 0) u) := by
      constructor
      · simpa only [sub_self] using hr
      · exact hrise
    obtain ⟨v, hv, he⟩ := intermediate_value_Icc hu.1 hcont.continuousOn hmem
    -- Retention and its strict failure partition the terminal height.
    exact ⟨⟨v, ⟨hv.1, hv.2.trans hu.2⟩, he⟩, (lt_or_ge (f a) (f 0 + 3 * r / 8)).symm⟩


/-- CGH `p.locreg`, `eq:hBound`: the guarded local fluctuation has a uniform Gaussian tail. -/
theorem cgh_local_regularity_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (ε : Set.Ioc (0 : ℝ) 1) (t : Set.Ioi (0 : ℝ)) (s : ℝ≥0),
        4 ≤ (s : ℝ) → ∀ x : ℝ,
          P (cghLocalFluctuationEvent Z t ε s x) ≤
            ENNReal.ofReal (c₁ * Real.exp (-c₂ * (s : ℝ) ^ 2)) := by
  classical
  refine ⟨17 * Real.exp ((32 : ℝ)^2 / 8192), 1 / 8192, by positivity, by norm_num, ?_⟩
  intro ε t s hs x
  rw [measure_cghLocalFluctuationEvent_eq_zero P W hW Z hZ t ε s x]
  by_cases hs32 : 32 ≤ (s : ℝ)
  · -- Choose the actual scaled height and its simultaneous interval domination.
    obtain ⟨B, hB, _⟩ := PathLaws.existsUnique_isBrownianReal_eval
    obtain ⟨H, hH, hactual, horder⟩ := cgh_first_curve_dominates_free_bridge P W hW Z hZ t B hB
    let a : ℝ≥0 := ⟨ε, ε.2.1.le⟩
    have ha : 0 < a := ε.2.1
    have ha1 : (a : ℝ) ≤ 1 := ε.2.2
    let r : ℝ := (s : ℝ) * Real.sqrt a
    have hr : 0 ≤ r := mul_nonneg s.coe_nonneg (Real.sqrt_nonneg _)
    -- The forward fall is a closed decreasing event on the first interval.
    have hf := cgh_guarded_forward_full_width_fall_le P H hH B hB a ha ha1 s hs32 (by
      have ho := horder 0 2 (by norm_num)
      filter_upwards [ho] with ω hω
      unfold conditionalCghTopLaw cghTopExterior cghTopSegment at hω
      exact cgh_order_parabolic_fall _ _ hω {u | u.1 ≤ (a : ℝ)}
        (isClosed_le continuous_subtype_val continuous_const)
        (H ω 0 - 3 * (s : ℝ) * Real.sqrt a / 8))
    -- The reverse fall is decreasing on the interval ending at a.
    have hb := cgh_guarded_reverse_full_width_fall_le P H hH B hB a ha ha1 s hs32 (by
      let _ : StandardBorelSpace C(Set.Icc ((a : ℝ) - 2) (a : ℝ), ℝ) :=
        interval_standard_borel ((a : ℝ) - 2) (a : ℝ)
      have ho := horder ((a : ℝ) - 2) a (by linarith only)
      filter_upwards [ho] with ω hω
      unfold conditionalCghTopLaw cghTopExterior cghTopSegment at hω
      exact cgh_order_parabolic_fall _ _ hω {u | 0 ≤ u.1}
        (isClosed_le continuous_const continuous_subtype_val)
        (H ω a + (a : ℝ)^2 / 2 - 3 * (s : ℝ) * Real.sqrt a / 8))
    -- At each strict deterministic cap, compare the lower endpoint event.
    have ht := cgh_guarded_rise_bad_retention_le_of_deterministic_comparison P H hH B hB a ha ha1 s hs32 (by
      intro c hc
      have hc2 : (c : ℝ) < 2 := by have hc' : (c : ℝ) < a := hc; linarith only [hc', ha1]
      let _ : StandardBorelSpace C(Set.Icc (c : ℝ) 2, ℝ) := interval_standard_borel c 2
      have ho := horder c 2 hc2
      filter_upwards [ho] with ω hω
      unfold conditionalCghTopLaw cghTopExterior cghTopSegment at hω
      let u : Set.Icc (c : ℝ) 2 := ⟨a, hc.le, by linarith only [ha1]⟩
      have hh := cgh_order_parabolic_fall _ _ hω ({u} : Set (Set.Icc (c : ℝ) 2))
        isClosed_singleton (min ((s : ℝ) / 4) (H ω 0 + 3 * r / 8))
      simpa only [Set.mem_singleton_iff, exists_eq_left, u, r] using hh)
    -- The exact profile event is covered by the two falls and bad retention.
    rw [measure_cghLocalFluctuationEvent_eq_height_event P W hW Z hZ t H hactual ε s]
    let D : Set Ω := {ω | (H ω 0 ≤ (s : ℝ) / 4 ∧ -(s : ℝ) / 4 ≤ H ω 2 + 2) ∧
      ∃ u : Set.Icc (0 : ℝ) 2, u.1 ≤ (a : ℝ) ∧
        H ω u.1 + u.1 ^ 2 / 2 ≤ H ω 0 - 3 * (s : ℝ) * Real.sqrt a / 8}
    let R : Set Ω := {ω | (-(s : ℝ) / 4 ≤ H ω ((a : ℝ) - 2) + ((a : ℝ) - 2)^2 / 2 ∧
      H ω a + (a : ℝ)^2 / 2 ≤ (s : ℝ) / 4) ∧
      ∃ u : Set.Icc ((a : ℝ) - 2) (a : ℝ), 0 ≤ u.1 ∧
        H ω u.1 + u.1^2 / 2 ≤ H ω a + (a : ℝ)^2 / 2 - 3 * (s : ℝ) * Real.sqrt a / 8}
    let T : Set Ω := {ω | ((H ω 0 ≤ (s : ℝ) / 4 ∧ -(s : ℝ) / 4 ≤ H ω 2 + 2) ∧
      ∃ u : ℝ≥0, u ≤ a ∧ H ω u + (u : ℝ)^2 / 2 - H ω 0 = r) ∧
      H ω a + (a : ℝ)^2 / 2 ≤ (s : ℝ) / 4 ∧
      H ω a + (a : ℝ)^2 / 2 < H ω 0 + 3 * r / 8}
    have hsub : {ω | (∃ u ∈ Set.Icc (0 : ℝ) (ε : ℝ),
          (s : ℝ) * Real.sqrt (ε : ℝ) ≤
            |(H ω u + u ^ 2 / 2) - (H ω 0 + 0 ^ 2 / 2)|) ∧
        (-(s : ℝ) / 4 ≤ H ω ((ε : ℝ) - 2) + ((ε : ℝ) - 2) ^ 2 / 2 ∧
          H ω ((ε : ℝ) - 2) + ((ε : ℝ) - 2) ^ 2 / 2 ≤ (s : ℝ) / 4) ∧
        (-(s : ℝ) / 4 ≤ H ω 0 + 0 ^ 2 / 2 ∧ H ω 0 + 0 ^ 2 / 2 ≤ (s : ℝ) / 4) ∧
        (-(s : ℝ) / 4 ≤ H ω ε + (ε : ℝ) ^ 2 / 2 ∧ H ω ε + (ε : ℝ) ^ 2 / 2 ≤ (s : ℝ) / 4) ∧
        (-(s : ℝ) / 4 ≤ H ω 2 + 2 ^ 2 / 2 ∧ H ω 2 + 2 ^ 2 / 2 ≤ (s : ℝ) / 4)} ⊆ D ∪ R ∪ T := by
      intro ω hω
      let f : C(ℝ, ℝ) := ⟨fun u => H ω u + u^2 / 2, by fun_prop⟩
      have hcross : ∃ u ∈ Set.Icc (0 : ℝ) a, r ≤ |f u - f 0| := by
        obtain ⟨u, hu, huv⟩ := hω.1
        refine ⟨u, ?_, ?_⟩
        · exact hu
        · change (s : ℝ) * Real.sqrt (ε : ℝ) ≤ |(H ω u + u ^ 2 / 2) - (H ω 0 + 0 ^ 2 / 2)|
          exact huv
      have hg0 : H ω 0 ≤ (s : ℝ) / 4 := by simpa using hω.2.2.1.2
      have hg2 : -(s : ℝ) / 4 ≤ H ω 2 + 2 := by norm_num at hω; linarith only [hω.2.2.2.2.1]
      rcases crossing_split f a r hr hcross with hfall | ⟨⟨u, hu, huval⟩, hret | hbad⟩
      · left; left
        obtain ⟨u, hu, huv⟩ := hfall
        refine ⟨⟨hg0, hg2⟩, ⟨⟨u, hu.1, by linarith only [hu.2, ha1]⟩, hu.2, ?_⟩⟩
        dsimp [f, r] at huv
        norm_num at huv ⊢
        linarith only [huv]
      · left; right
        refine ⟨⟨hω.2.1.1, hω.2.2.2.1.2⟩, ⟨⟨0, by linarith only [ha1], a.coe_nonneg⟩, le_rfl, ?_⟩⟩
        dsimp only [f, r] at hret
        norm_num at hret ⊢
        linarith only [hret]
      · right
        refine ⟨⟨⟨hg0, hg2⟩, ⟨⟨u, hu.1⟩, hu.2, ?_⟩⟩, hω.2.2.2.1.2, ?_⟩
        · change H ω u + u ^ 2 / 2 - H ω 0 = r
          simpa [f] using huval
        · simpa [f] using hbad
    -- Widen both fall rates to the common rate and sum the three bounds.
    have hsum : P (D ∪ R ∪ T) ≤ ENNReal.ofReal (17 * Real.exp (-(s : ℝ)^2 / 8192)) := by
      have hf' : P D ≤ ENNReal.ofReal (8 * Real.exp (-(s : ℝ)^2 / 2048)) := hf
      have hb' : P R ≤ ENNReal.ofReal (8 * Real.exp (-(s : ℝ)^2 / 2048)) := hb
      have ht' : P T ≤ ENNReal.ofReal (Real.exp (-(s : ℝ)^2 / 8192)) := by
        convert ht using 1
        congr 1
      have he : Real.exp (-(s : ℝ)^2 / 2048) ≤ Real.exp (-(s : ℝ)^2 / 8192) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [sq_nonneg (s : ℝ)]
      have hw : ENNReal.ofReal (8 * Real.exp (-(s : ℝ)^2 / 2048)) ≤
          ENNReal.ofReal (8 * Real.exp (-(s : ℝ)^2 / 8192)) := ENNReal.ofReal_le_ofReal (by nlinarith only [he])
      calc
        _ ≤ P D + P R + P T := (measure_union_le _ _).trans (add_le_add_left (measure_union_le D R) (P T))
        _ ≤ ENNReal.ofReal (8 * Real.exp (-(s : ℝ)^2 / 8192)) +
              ENNReal.ofReal (8 * Real.exp (-(s : ℝ)^2 / 8192)) +
              ENNReal.ofReal (Real.exp (-(s : ℝ)^2 / 8192)) := by
          exact add_le_add (add_le_add (hf'.trans hw) (hb'.trans hw)) ht'
        _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    calc
      _ ≤ P (D ∪ R ∪ T) := measure_mono hsub
      _ ≤ ENNReal.ofReal (17 * Real.exp (-(s : ℝ)^2 / 8192)) := hsum
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have he : (1 : ℝ) ≤ Real.exp ((32 : ℝ)^2 / 8192) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by norm_num)
        have hp := Real.exp_pos (-(s : ℝ)^2 / 8192)
        have hex : -(1 / 8192 : ℝ) * (s : ℝ)^2 = -(s : ℝ)^2 / 8192 := by ring
        rw [hex]
        nlinarith only [he, hp]
  · -- Below 32, the universal prefactor absorbs the unit probability bound.
    have hunit : P (cghLocalFluctuationEvent Z t ε s 0) ≤ 1 := by
      simpa only [measure_univ] using measure_mono (μ := P) (Set.subset_univ _)
    have hsq : (s : ℝ)^2 ≤ 32^2 := by nlinarith only [s.coe_nonneg, not_le.mp hs32, sq_nonneg ((s : ℝ) - 32)]
    have hexp : 1 ≤ Real.exp ((32 : ℝ)^2 / 8192) * Real.exp (-(1 / 8192 : ℝ) * (s : ℝ)^2) := by
      rw [← Real.exp_add]
      have hx : (0 : ℝ) ≤ (32 : ℝ)^2 / 8192 + -(1 / 8192 : ℝ) * (s : ℝ)^2 := by nlinarith only [hsq]
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hx
    exact hunit.trans (by rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal; nlinarith only [hexp])

end KPZErgodicity

end
