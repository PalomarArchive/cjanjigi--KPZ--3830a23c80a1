module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Chaos.Moment.Weight
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.Chaos.Moment.EnvelopeScaling
import GreensCDRP.WalshChaos.ChaosSumConventions
import GreensCDRP.Continuity.RnFieldLowerJensen
import Mathlib.Tactic

/-! # A common chaos family and CDRP moment envelopes

The representation of `eq:rnchaos` and the envelopes of `lem:mombd` are shared
by the anisotropic and same-order isotropic proofs of `prop:rncont`.
-/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal

/-- One family of multiple Wiener integrals and chaos sums represents the field
pointwise almost surely, including the diagonal (`eq:rnchaos`, `prop:rncont`). -/
theorem IsNormalizedGreenField.exists_chaosFamily {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z) :
    ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) ∧
      ∃ V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
        (∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
          (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x)) ∧
        ∀ (s y t x β : ℝ) (h : s ≤ t),
          (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω := by
  classical
  obtain ⟨-, I, hI, hpt⟩ := hZ
  -- Extend the strict-time chaos representation to the diagonal.
  have hex : ∀ (b s y t x : ℝ) (h : s ≤ t), ∃ V : Lp ℝ 2 P,
      HasChaosSeriesSum P I b (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V ∧
        (fun ω => Z ω (⟨(s, y, t, x), h⟩, b)) =ᵐ[P] fun ω => 1 + V ω := by
    intro b s y t x h
    obtain ⟨hlt, heq, -⟩ := hpt s y t x b h
    rcases h.lt_or_eq with hst | hst
    · exact hlt hst
    · refine ⟨0, ?_, ?_⟩
      · subst hst
        exact hasChaosSeriesSum_normalized_diagonal P I s y x b
      · filter_upwards [heq hst, Lp.coeFn_zero ℝ 2 P] with ω hω h0
        rw [hω, h0, Pi.zero_apply, add_zero]
  -- Choose all representatives for the same multiple-integral family.
  let V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P := fun b s y t x =>
    if h : s ≤ t then Classical.choose (hex b s y t x h) else 0
  refine ⟨I, hI, V, ?_, ?_⟩
  · intro b s y t x h
    simp only [V, h, ↓reduceDIte]
    exact (Classical.choose_spec (hex b s y t x h)).1
  · intro s y t x b h
    simp only [V, h, ↓reduceDIte]
    exact (Classical.choose_spec (hex b s y t x h)).2

/-- The field and its supplied chaos family have the same envelope, for the same
parameters and representatives (`lem:mombd`, `eq:rnchaos`). -/
lemma rnField_moment_envelope_eq_chaos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hrep : ∀ (s y t x β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω)
    (b β H : ℝ) :
    (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P) =
      ⨆ (r : ℝ) (_ : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (1 + V β 0 0 r 0 ω) ∂P := by
  refine iSup_congr fun r => iSup_congr fun hr => lintegral_congr_ae ?_
  filter_upwards [hrep 0 0 r 0 β hr.1] with ω h
  rw [h]

/-- The root law bounds a negative point moment by the envelope at the same
temperature; the diagonal is included (`lem:cov`, `lem:mombd`, `prop:rncont`). -/
lemma rnField_negative_point_moment_le_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    (hW : IsWhiteNoise P W)
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hV : ∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x))
    (hrep : ∀ (s y t x β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω)
    {b H : ℝ} (hb : b < 0) (hH : 0 ≤ H) (s y t x β : ℝ) (h : s ≤ t) (hdur : t - s ≤ H) :
    ∫⁻ ω, ENNReal.ofReal (Z ω (⟨(s, y, t, x), h⟩, β)) ^ b ∂P ≤
      ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P := by
  have hroot : ∀ c r : ℝ, 0 ≤ r → HasChaosSeriesSum P I c
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V c 0 0 r 0) := fun c r hr => by
    simpa only [sub_zero] using hV c 0 0 r 0 hr
  rw [rnField_moment_envelope_eq_chaos hrep b β H]
  rw [lintegral_congr_ae (by filter_upwards [hrep s y t x β h] with ω e; rw [e])]
  rcases h.lt_or_eq with hst | hst
  · -- the root law of a single point
    have h0 : HasChaosSeriesSum P I β (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0)
        (V β 0 0 (t - s) 0) := hroot β (t - s) (by linarith)
    have hid := normalized_chaos_root_identDistrib P W I s y t x β (V β s y t x)
      (V β 0 0 (t - s) 0) hW (fun k _ => hI k) hst (hV β s y t x h) h0
    have hg : Measurable fun z : ℝ => ENNReal.ofReal z ^ b :=
      ENNReal.measurable_ofReal.pow_const b
    have hl := (hid.comp hg).lintegral_eq
    simp only [Function.comp_apply] at hl
    rw [hl]
    refine le_iSup₂_of_le (t - s) ⟨by linarith, hdur⟩ (le_of_eq ?_)
    refine lintegral_congr fun ω => ?_
    rw [momentWeight_of_neg hb]
  · -- the diagonal: the field is `1`
    subst hst
    have hd := (normalized_chaos_diagonal_ae_eq_one P I s y x β (V β s y s x)
      (hV β s y s x le_rfl)).2
    have hd0 := (normalized_chaos_diagonal_ae_eq_one P I 0 0 0 β (V β 0 0 0 0)
      (hV β 0 0 0 0 le_rfl)).2
    rw [lintegral_congr_ae (by filter_upwards [hd] with ω e; rw [e])]
    refine le_iSup₂_of_le 0 ⟨le_rfl, hH⟩ (le_of_eq ?_)
    have h1 : (∫⁻ ω, momentWeight b (1 + V β 0 0 0 0 ω) ∂P) = ∫⁻ _, momentWeight b 1 ∂P :=
      lintegral_congr_ae (by filter_upwards [hd0] with ω e; rw [e])
    rw [h1, momentWeight_of_neg hb]

/-- After the root law, monotonicity in absolute temperature bounds a negative
point moment by the envelope at `B ≥ |β|` (`lem:mombd`, `prop:rncont`). -/
lemma rnField_negative_point_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    (hW : IsWhiteNoise P W)
    {I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)}
    (hI : ∀ k, IsMultipleWienerIntegral P W k (I k))
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P}
    (hV : ∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
      (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x))
    (hrep : ∀ (s y t x β : ℝ) (h : s ≤ t),
      (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V β s y t x ω)
    {b H B : ℝ} (hb : b < 0) (hH : 0 ≤ H) (s y t x β : ℝ) (h : s ≤ t) (hdur : t - s ≤ H)
    (hβ : |β| ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (Z ω (⟨(s, y, t, x), h⟩, β)) ^ b ∂P ≤
      ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (Z ω (⟨(0, 0, r, 0), hr.1⟩, B)) ∂P := by
  have hroot : ∀ c r : ℝ, 0 ≤ r → HasChaosSeriesSum P I c
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V c 0 0 r 0) := fun c r hr => by
    simpa only [sub_zero] using hV c 0 0 r 0 hr
  have hmono : (⨆ (r : ℝ) (_ : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (1 + V β 0 0 r 0 ω) ∂P) ≤
      ⨆ (r : ℝ) (_ : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (1 + V B 0 0 r 0 ω) ∂P :=
    normalized_chaos_envelope_mono_temperature.{_} b Ω P W hW I hI
      (fun c r => V c 0 0 r 0) hroot H β B hH hβ
  refine (rnField_negative_point_moment_le_fixed hW hI hV hrep hb hH s y t x β h hdur).trans ?_
  rw [rnField_moment_envelope_eq_chaos hrep b β H, rnField_moment_envelope_eq_chaos hrep b B H]
  exact hmono

/-- Lyapunov bounds a negative envelope by the square root of its doubled-order
envelope (`lem:mombd`, reciprocal argument of `prop:rncont`). -/
lemma moment_envelope_le_sqrt_double {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b b' H : ℝ} (G : (r : ℝ) → r ∈ Set.Icc 0 H → Ω → ℝ)
    (hb : b < 0) (hb' : b' = 2 * b) :
    (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (G r hr ω) ∂P) ≤
      (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b' (G r hr ω) ∂P) ^ ((1 : ℝ) / 2) := by
  subst hb'
  refine iSup₂_le fun r hr => ?_
  have hJ := lintegral_rpow_le_rpow_lintegral_rpow Ω P (fun ω => momentWeight b (G r hr ω)) 1 2
    one_pos (by norm_num)
  simp only [ENNReal.rpow_one] at hJ
  calc ∫⁻ ω, momentWeight b (G r hr ω) ∂P
      ≤ (∫⁻ ω, momentWeight b (G r hr ω) ^ (2 : ℝ) ∂P) ^ ((1 : ℝ) / 2) := hJ
    _ = (∫⁻ ω, momentWeight (2 * b) (G r hr ω) ∂P) ^ ((1 : ℝ) / 2) := by
        simp only [momentWeight_two_mul_of_neg hb]
    _ ≤ _ := by
        gcongr
        exact le_iSup₂_of_le r hr le_rfl

/-- The moment envelope is at least one when the horizon contains the diagonal,
using only its almost-sure unit value (`lem:mombd`, `prop:rncont`). -/
theorem rnField_moment_envelope_one_le_of_diagonal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (a H b : ℝ) (hH : 0 ≤ H)
    (hZ1 : ∀ᵐ ω ∂P, Z ω (⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, b) = 1) :
    1 ≤ ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω,
      momentWeight a (Z ω (⟨(0, 0, r, 0), hr.1⟩, b)) ∂P := by
  -- Include the zero-duration point in the envelope.
  refine le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, hH⟩ (le_of_eq ?_)
  refine Eq.symm ((lintegral_congr_ae ?_).trans (by
    simp only [lintegral_const, measure_univ, mul_one] : ∫⁻ _ω, (1 : ℝ≥0∞) ∂P = 1))
  filter_upwards [hZ1] with ω hω
  rw [hω, momentWeight_one]

/-- A field supplies the diagonal premise of the unit envelope bound
(`eq:rnchaos`, `lem:mombd`, amended E13). -/
lemma IsNormalizedGreenField.one_le_moment_envelope {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z)
    (a H β : ℝ) (hH : 0 ≤ H) :
    1 ≤ ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H),
      ∫⁻ ω, momentWeight a (Z ω (⟨(0, 0, r, 0), hr.1⟩, β)) ∂P := by
  exact rnField_moment_envelope_one_le_of_diagonal P Z a H β hH
    ((hZ.2.choose_spec.2 0 0 0 0 β le_rfl).2.1 rfl)

/-- If the doubled negative envelope is at least one, Lyapunov also bounds the
original envelope by it (`lem:mombd`, reciprocal argument of `prop:rncont`). -/
lemma moment_envelope_le_double {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b H : ℝ}
    (G : (r : ℝ) → r ∈ Set.Icc 0 H → Ω → ℝ) (hb : b < 0)
    (hD : 1 ≤ ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H),
      ∫⁻ ω, momentWeight (2 * b) (G r hr ω) ∂P) :
    (⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight b (G r hr ω) ∂P) ≤
      ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H), ∫⁻ ω, momentWeight (2 * b) (G r hr ω) ∂P := by
  refine (moment_envelope_le_sqrt_double G hb rfl).trans ?_
  exact (ENNReal.rpow_le_rpow_of_exponent_le hD (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq
    (ENNReal.rpow_one _)

end GreensCDRP
end
