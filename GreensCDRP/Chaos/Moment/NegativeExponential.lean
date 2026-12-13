module

public import GreensCDRP.Chaos.Moment.NegativeSubmultiplicativity
import GreensCDRP.Chaos.Positivity.NegativeMoment
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Chaos.Law.Root
import Mathlib.Tactic

/-! # Exponential bounds for negative CDRP moments

The unit-horizon bound, iteration of submultiplicativity, and temperature scaling
give the exponential bound required by amended E13/D2 for `prop:rncont`(iii)
(arXiv:2208.11255v3, lines 963–967 and 1008–1018).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private lemma field_temperature_root {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : IsNormalizedGreenField P W Z) (t β : ℝ) (ht : 0 < t) (hβ : β ≠ 0) :
    IdentDistrib (fun ω => Z ω (⟨(0, 0, t, 0), ht.le⟩, β))
      (fun ω => Z ω (⟨(0, 0, β ^ 4 * t, 0), (mul_pos (by positivity) ht).le⟩, 1)) P P := by
  obtain ⟨hm, I, hI, hpt⟩ := hZ
  have hτ : 0 < β ^ 4 * t := mul_pos (by positivity) ht
  obtain ⟨V, hV, he⟩ := (hpt 0 0 t 0 β ht.le).1 ht
  obtain ⟨V₁, hV₁, he₁⟩ := (hpt 0 0 (β ^ 4 * t) 0 1 hτ.le).1 hτ
  have hd := normalized_chaos_temperature_root_identDistrib P W I 0 0 t 0 β V V₁ hW
    (fun k _ => hI k) ht hβ (by simpa only [sub_zero] using hV)
    (by simpa only [sub_zero] using hV₁)
  exact (IdentDistrib.of_ae_eq ((ContinuousMap.measurable_eval _).comp hm).aemeasurable he).trans
    (hd.trans (IdentDistrib.of_ae_eq
      ((ContinuousMap.measurable_eval _).comp hm).aemeasurable he₁).symm)

/-- The negative CDRP root moment grows at most exponentially in time
(`lem:mombd` and amended E13/D2 for `prop:rncont`(iii), arXiv:2208.11255v3,
lines 699–718 and 1008–1018). The constant depends only on the moment order. -/
theorem isRnField_negative_root_moment_exponential :
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (t : ℝ) (ht : 0 ≤ t),
        Integrable (fun ω => Z ω (⟨(0, 0, t, 0), ht⟩, 1) ^ (-q)) P ∧
        (∫ ω, Z ω (⟨(0, 0, t, 0), ht⟩, 1) ^ (-q) ∂P) ≤ C * Real.exp (C * t) := by
  intro q hq
  -- Unit-horizon finiteness is uniform in the probability space and the noise.
  obtain ⟨C₀, _, hunit₀⟩ := normalized_chaos_uniform_negative_moment q 1 1 hq one_pos one_pos
  let A := max 1 C₀
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A, hApos, ?_⟩
  intro Ω _ P _ W hW Z hZ
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  let m : ℝ≥0 → ℝ := fun t => ∫ ω, Z ω (⟨(0, 0, t, 0), t.2⟩, 1) ^ (-q) ∂P
  have hmi (t : ℝ≥0) : Integrable (fun ω => Z ω (⟨(0, 0, t, 0), t.2⟩, 1) ^ (-q)) P := by
    by_cases ht : t = 0
    · subst t
      have he := (hZ.2.choose_spec.2 0 0 0 0 1 le_rfl).2.1 rfl
      exact (integrable_const 1).congr (by
        filter_upwards [he] with ω hω
        change (1 : ℝ) = Z ω (⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, 1) ^ (-q)
        rw [hω, Real.one_rpow])
    · exact isRnField_integrable_negative_power P W hW Z hZ q hq 0 0 t 0 1
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
  have hm0 (t : ℝ≥0) : 0 ≤ m t := integral_nonneg_of_ae (by
    filter_upwards [hpos] with ω hp
    exact Real.rpow_nonneg (hp _ _ _ _ _ _).le _)
  have hunit (t : ℝ≥0) (ht : 0 < t) (ht1 : t ≤ 1) : m t ≤ A := by
    obtain ⟨_, I, hI, hpt⟩ := hZ
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨V, hV, he⟩ := (hpt 0 0 t 0 1 t.2).1 ht'
    obtain ⟨_, _, _, hb⟩ := hunit₀ Ω P W hW I hI 0 0 t 0 1 V t.2
      (by rw [sub_zero]; exact_mod_cast ht1) (by norm_num) hV
    calc
      m t = ∫ ω, (1 + V ω) ^ (-q) ∂P := integral_congr_ae (he.fun_comp (fun z : ℝ => z ^ (-q)))
      _ ≤ C₀ := hb
      _ ≤ A := le_max_right _ _
  -- Repeatedly remove a unit interval. The last positive interval has length at most one.
  have hiterate (n : ℕ) : ∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ (n : ℝ) + 1 → m t ≤ A ^ (n + 1) := by
    induction n with
    | zero =>
      intro t ht ht1
      norm_num only [Nat.cast_zero, zero_add] at ht1
      simpa only [Nat.zero_add, pow_one] using hunit t ht (by exact_mod_cast ht1)
    | succ n ih =>
      intro t ht htn
      by_cases ht1 : t ≤ 1
      · exact (hunit t ht ht1).trans (by
          simpa only [pow_one] using pow_le_pow_right₀ hA (show 1 ≤ n + 1 + 1 by omega))
      · have hlarge : (1 : ℝ) < t := lt_of_not_ge ht1
        let a : ℝ≥0 := ⟨t - 1, (sub_pos.mpr hlarge).le⟩
        have ha : (0 : ℝ) < a := sub_pos.mpr hlarge
        have ha1 : (a : ℝ) + 1 = t := sub_add_cancel _ _
        have hasmall : (a : ℝ) ≤ (n : ℝ) + 1 := by
          change (t : ℝ) - 1 ≤ (n : ℝ) + 1
          push_cast at htn
          linarith only [htn]
        have hb := (isRnField_negative_moment_submultiplicative P W hW Z hZ q a 1 hq ha one_pos).2.2.2
        have hb' : m t ≤ m a * m 1 := by simpa only [m, NNReal.coe_one, ha1] using hb
        calc
          m t ≤ m a * m 1 := hb'
          _ ≤ A ^ (n + 1) * A := mul_le_mul (ih a ha hasmall) (hunit 1 one_pos le_rfl)
            (hm0 1) (pow_nonneg hApos.le _)
          _ = A ^ (n + 1 + 1) := (pow_succ _ _).symm
  intro t ht
  refine ⟨hmi ⟨t, ht⟩, ?_⟩
  by_cases hz : t = 0
  · subst t
    have he := (hZ.2.choose_spec.2 0 0 0 0 1 le_rfl).2.1 rfl
    have hepow : (fun ω => Z ω (⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, 1) ^ (-q)) =ᵐ[P]
        fun _ => (1 : ℝ) := by
      filter_upwards [he] with ω hω
      rw [hω, Real.one_rpow]
    rw [integral_congr_ae hepow]
    simpa only [integral_const, probReal_univ, one_smul, mul_zero,
      Real.exp_zero, mul_one] using hA
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hb := hiterate ⌊t⌋₊ ⟨t, ht⟩ htpos (Nat.lt_floor_add_one t).le
    have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
    have hexp : A ^ ⌊t⌋₊ ≤ Real.exp (A * t) := by
      calc
        A ^ ⌊t⌋₊ = (Real.exp (Real.log A)) ^ ⌊t⌋₊ := by rw [Real.exp_log hApos]
        _ = Real.exp ((⌊t⌋₊ : ℝ) * Real.log A) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (A * t) := by
          apply Real.exp_le_exp.mpr
          calc
            (⌊t⌋₊ : ℝ) * Real.log A ≤ t * Real.log A :=
              mul_le_mul_of_nonneg_right (Nat.floor_le ht) hlogA
            _ ≤ t * A := mul_le_mul_of_nonneg_left
              ((Real.log_le_sub_one_of_pos hApos).trans (sub_le_self _ zero_le_one)) ht
            _ = A * t := mul_comm _ _
    exact hb.trans (by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left hexp hApos.le)

/-- The extended negative CDRP envelope at horizon `2T` is bounded by
`C_q exp(C_q T B⁴)` (`eq:Mobsca` and amended E13/D2 for `prop:rncont`(iii),
arXiv:2208.11255v3, lines 699–718 and 1008–1018). This is the envelope appearing
internally in the restored reciprocal Hölder estimate; its constant depends only on `q`. -/
theorem isRnField_negative_envelope_exponential :
    ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T B : ℝ, 0 ≤ T →
        let a := -q
        let w : ℝ → ℝ≥0∞ := fun z =>
          if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a
        (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * T)),
          Integrable (fun ω => Z ω (⟨(0, 0, t, 0), ht.1⟩, B) ^ a) P) ∧
        (⨆ (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * T)),
          ∫⁻ ω, w (Z ω (⟨(0, 0, t, 0), ht.1⟩, B)) ∂P) ≤
            ENNReal.ofReal (C * Real.exp (C * T * B ^ 4)) := by
  intro q hq
  obtain ⟨A, hA, hb⟩ := isRnField_negative_root_moment_exponential q hq
  refine ⟨2 * A, by positivity, ?_⟩
  intro Ω _ P _ W hW Z hZ T B hT a w
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc 0 (2 * T)) :
      Integrable (fun ω => Z ω (⟨(0, 0, t, 0), ht.1⟩, B) ^ (-q)) P ∧
      (∫ ω, Z ω (⟨(0, 0, t, 0), ht.1⟩, B) ^ (-q) ∂P) ≤
        A * Real.exp (A * (B ^ 4 * t)) := by
    by_cases hz : t = 0 ∨ B = 0
    · have he : ∀ᵐ ω ∂P, Z ω (⟨(0, 0, t, 0), ht.1⟩, B) = 1 := by
        rcases hz with hz | hz
        · exact (hZ.2.choose_spec.2 0 0 t 0 B ht.1).2.1 hz.symm
        · exact (hZ.2.choose_spec.2 0 0 t 0 B ht.1).2.2 hz
      have hτ : B ^ 4 * t = 0 := by
        rcases hz with hz | hz
        · rw [hz, mul_zero]
        · rw [hz, zero_pow (by decide : (4 : ℕ) ≠ 0), zero_mul]
      obtain ⟨_, hb₀⟩ := hb Ω P W hW Z hZ 0 le_rfl
      have he₀ := (hZ.2.choose_spec.2 0 0 0 0 1 le_rfl).2.1 rfl
      have hge : 1 ≤ A := by
        have hepow : (fun ω => Z ω (⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, 1) ^ (-q)) =ᵐ[P]
            fun _ => (1 : ℝ) := by
          filter_upwards [he₀] with ω hω
          rw [hω, Real.one_rpow]
        rw [integral_congr_ae hepow] at hb₀
        simpa only [integral_const, probReal_univ, one_smul,
          mul_zero, Real.exp_zero, mul_one] using hb₀
      refine ⟨(integrable_const 1).congr ?_, ?_⟩
      · filter_upwards [he] with ω hω
        rw [hω, Real.one_rpow]
      · have hepow : (fun ω => Z ω (⟨(0, 0, t, 0), ht.1⟩, B) ^ (-q)) =ᵐ[P]
            fun _ => (1 : ℝ) := by
          filter_upwards [he] with ω hω
          rw [hω, Real.one_rpow]
        rw [integral_congr_ae hepow]
        simpa only [integral_const, probReal_univ, one_smul,
          hτ, mul_zero, Real.exp_zero, mul_one] using hge
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm fun h => hz (Or.inl h))
      have hB : B ≠ 0 := fun h => hz (Or.inr h)
      have hd := (field_temperature_root P W hW Z hZ t B htpos hB).comp
        (measurable_id.pow_const (-q))
      obtain ⟨hi, hbound⟩ := hb Ω P W hW Z hZ (B ^ 4 * t) (mul_nonneg (by positivity) ht.1)
      exact ⟨hd.symm.integrable_snd hi, hd.integral_eq.trans_le hbound⟩
  refine ⟨fun t ht => (hpoint t ht).1, iSup₂_le fun t ht => ?_⟩
  -- Positivity identifies the penalized extended weight with the real negative power.
  have he : (fun ω => w (Z ω (⟨(0, 0, t, 0), ht.1⟩, B))) =ᵐ[P]
      fun ω => ENNReal.ofReal (Z ω (⟨(0, 0, t, 0), ht.1⟩, B) ^ (-q)) := by
    filter_upwards [hpos] with ω hp
    have hx := hp 0 0 t 0 B ht.1
    simp only [w, a, neg_ne_zero.mpr hq.ne', neg_neg_iff_pos, hq, true_and,
      not_le.mpr hx, ite_false, abs_of_pos hx, ENNReal.ofReal_rpow_of_pos hx]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal (hpoint t ht).1 (by
    filter_upwards [hpos] with ω hp
    exact Real.rpow_nonneg (hp _ _ _ _ _ _).le _)]
  apply ENNReal.ofReal_le_ofReal
  refine (hpoint t ht).2.trans ?_
  have hexp : A * (B ^ 4 * t) ≤ (2 * A) * T * B ^ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht.2
      (mul_nonneg hA.le (by positivity : 0 ≤ B ^ 4))]
  exact mul_le_mul (by linarith only [hA]) (Real.exp_le_exp.mpr hexp)
    (Real.exp_nonneg _) (by positivity)

end GreensCDRP

end
