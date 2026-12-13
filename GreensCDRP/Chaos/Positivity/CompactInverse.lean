module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GreensCDRP.Chaos.Positivity.InverseHolder
import GreensCDRP.Chaos.Positivity.NegativeMoment
import GreensCDRP.Chaos.Moment.Compact
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Run 087 intake: pos_I3

Inverse normalized chaos increments satisfy uniform moment bounds on compact parameter sets.

Origin: Run 085 (drafting), audited in Run 087 (group IPb)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- Compact inverse increments of two sums on the same noise, with no positive duration cutoff. -/
theorem normalized_chaos_compact_inverse_moment_le :
    ∀ p B T K : ℝ, 70 < p → 1 ≤ B → 1 ≤ T → 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ I : (k : ℕ) →
        (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ (s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ) (V₁ V₂ : Lp ℝ 2 P),
      s₁ ≤ t₁ → s₂ ≤ t₂ →
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K → |β₁| ≤ B → |β₂| ≤ B →
      HasChaosSeriesSum P I β₁
        (fun k r => rhoK k s₁ y₁ t₁ x₁ r / heat (t₁ - s₁) (x₁ - y₁)) V₁ →
      HasChaosSeriesSum P I β₂
        (fun k r => rhoK k s₂ y₂ t₂ x₂ r / heat (t₂ - s₂) (x₂ - y₂)) V₂ →
      (∫⁻ ω, ENNReal.ofReal |(1 + V₁ ω)⁻¹ - (1 + V₂ ω)⁻¹| ^ p ∂P) ≤
        ENNReal.ofReal (C *
          (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |β₁ - β₂| ^ p)) := by
  intro p B T K hp hB hT hK
  obtain ⟨C₁, hC₁, hMF⟩ := normalized_chaos_compact_increment_moment_le.{u} (2 * p) (by linarith)
  obtain ⟨C₂, hC₂, hM2⟩ := normalized_chaos_uniform_negative_moment.{u} (4 * p) B (2 * T)
    (by linarith) (by linarith) (by linarith)
  have hMpos : 0 < C₁ * Real.exp (C₁ * B ^ 4 * T) * K ^ (2 * p) := by positivity
  refine ⟨(C₁ * Real.exp (C₁ * B ^ 4 * T) * K ^ (2 * p)) ^ (1 / 2 : ℝ) * C₂ ^ (1 / 2 : ℝ),
    by positivity, ?_⟩
  intro Ω _ P W hW I hI s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ V₁ V₂ h₁ h₂ hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂
    hx₂ hβ₁ hβ₂ hV₁ hV₂
  have hX₁ : Measurable fun ω => 1 + V₁ ω :=
    measurable_const.add (Lp.stronglyMeasurable V₁).measurable
  have hX₂ : Measurable fun ω => 1 + V₂ ω :=
    measurable_const.add (Lp.stronglyMeasurable V₂).measurable
  have hd₁ : t₁ - s₁ ≤ 2 * T := by
    linarith [(abs_le.mp hs₁).1, (abs_le.mp ht₁).2]
  have hd₂ : t₂ - s₂ ≤ 2 * T := by
    linarith [(abs_le.mp hs₂).1, (abs_le.mp ht₂).2]
  obtain ⟨hp₁, hU₁, -, -⟩ := hM2 Ω P W hW I hI s₁ y₁ t₁ x₁ β₁ V₁ h₁ hd₁ hβ₁ hV₁
  obtain ⟨hp₂, hU₂, -, -⟩ := hM2 Ω P W hW I hI s₂ y₂ t₂ x₂ β₂ V₂ h₂ hd₂ hβ₂ hV₂
  have hA := hMF Ω P W hW I hI T K B s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ V₁ V₂ hT hK hB h₁ h₂ hs₁ ht₁
    hs₂ ht₂ hy₁ hx₁ hy₂ hx₂ hβ₁ hβ₂ hV₁ hV₂
  have hI1 := inverse_increment_moment_le.{u} Ω P (fun ω => 1 + V₁ ω) (fun ω => 1 + V₂ ω) p
    (1 / 2) (1 / 4) hX₁ hX₂ (by linarith) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by filter_upwards [hp₁, hp₂] with ω a b; exact ⟨a, b⟩)
  have e1 : p / (1 / 2 : ℝ) = 2 * p := by ring
  have e2 : -p / (1 / 4 : ℝ) = -(4 * p) := by ring
  dsimp only at hI1
  simp only [e1, e2, add_sub_add_left_eq_sub] at hI1
  obtain ⟨hbd, -, -, -⟩ := hI1 (hA.trans_lt ENNReal.ofReal_lt_top)
    (hU₁.trans_lt ENNReal.ofReal_lt_top) (hU₂.trans_lt ENNReal.ofReal_lt_top)
  -- real bookkeeping
  set M := C₁ * Real.exp (C₁ * B ^ 4 * T) * K ^ (2 * p) with hM
  set S₂ := |s₁ - s₂| ^ (2 * p / 14) + |t₁ - t₂| ^ (2 * p / 14) +
    |y₁ - y₂| ^ (2 * p / 2) + |x₁ - x₂| ^ (2 * p / 2) + |β₁ - β₂| ^ (2 * p) with hS₂
  have hS₂0 : 0 ≤ S₂ := by positivity
  have hsub : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      (x + y) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) :=
    fun x y hx hy => Real.rpow_add_le_add_rpow hx hy (by norm_num) (by norm_num)
  have hhalf : ∀ a e : ℝ, 0 ≤ a → (a ^ e) ^ (1 / 2 : ℝ) = a ^ (e / 2) := by
    intro a e ha
    rw [← Real.rpow_mul ha]
    ring_nf
  have hsq : S₂ ^ (1 / 2 : ℝ) ≤ |s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14) +
      |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |β₁ - β₂| ^ p := by
    have ha : (|s₁ - s₂| ^ (2 * p / 14)) ^ (1 / 2 : ℝ) = |s₁ - s₂| ^ (p / 14) := by
      rw [hhalf _ _ (abs_nonneg _)]; ring_nf
    have hb : (|t₁ - t₂| ^ (2 * p / 14)) ^ (1 / 2 : ℝ) = |t₁ - t₂| ^ (p / 14) := by
      rw [hhalf _ _ (abs_nonneg _)]; ring_nf
    have hc : (|y₁ - y₂| ^ (2 * p / 2)) ^ (1 / 2 : ℝ) = |y₁ - y₂| ^ (p / 2) := by
      rw [hhalf _ _ (abs_nonneg _)]; ring_nf
    have hd : (|x₁ - x₂| ^ (2 * p / 2)) ^ (1 / 2 : ℝ) = |x₁ - x₂| ^ (p / 2) := by
      rw [hhalf _ _ (abs_nonneg _)]; ring_nf
    have he : (|β₁ - β₂| ^ (2 * p)) ^ (1 / 2 : ℝ) = |β₁ - β₂| ^ p := by
      rw [hhalf _ _ (abs_nonneg _)]; ring_nf
    have q1 := hsub (|s₁ - s₂| ^ (2 * p / 14) + |t₁ - t₂| ^ (2 * p / 14) +
      |y₁ - y₂| ^ (2 * p / 2) + |x₁ - x₂| ^ (2 * p / 2)) (|β₁ - β₂| ^ (2 * p))
      (by positivity) (by positivity)
    have q2 := hsub (|s₁ - s₂| ^ (2 * p / 14) + |t₁ - t₂| ^ (2 * p / 14) +
      |y₁ - y₂| ^ (2 * p / 2)) (|x₁ - x₂| ^ (2 * p / 2)) (by positivity) (by positivity)
    have q3 := hsub (|s₁ - s₂| ^ (2 * p / 14) + |t₁ - t₂| ^ (2 * p / 14))
      (|y₁ - y₂| ^ (2 * p / 2)) (by positivity) (by positivity)
    have q4 := hsub (|s₁ - s₂| ^ (2 * p / 14)) (|t₁ - t₂| ^ (2 * p / 14))
      (by positivity) (by positivity)
    rw [ha, hb] at q4
    rw [hc] at q3
    rw [hd] at q2
    rw [he] at q1
    rw [hS₂]
    linarith
  calc (∫⁻ ω, ENNReal.ofReal |(1 + V₁ ω)⁻¹ - (1 + V₂ ω)⁻¹| ^ p ∂P)
      ≤ (∫⁻ ω, ENNReal.ofReal |V₁ ω - V₂ ω| ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) *
          (∫⁻ ω, ENNReal.ofReal (1 + V₁ ω) ^ (-(4 * p)) ∂P) ^ (1 / 4 : ℝ) *
          (∫⁻ ω, ENNReal.ofReal (1 + V₂ ω) ^ (-(4 * p)) ∂P) ^ (1 / 4 : ℝ) := hbd
    _ ≤ ENNReal.ofReal (M * S₂) ^ (1 / 2 : ℝ) * ENNReal.ofReal C₂ ^ (1 / 4 : ℝ) *
          ENNReal.ofReal C₂ ^ (1 / 4 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal ((M * S₂) ^ (1 / 2 : ℝ) * C₂ ^ (1 / 4 : ℝ) * C₂ ^ (1 / 4 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hC₂.le (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow hMpos.le hS₂0, mul_assoc _ (C₂ ^ (1 / 4 : ℝ)),
          ← Real.rpow_add hC₂]
        norm_num only
        calc M ^ (1 / 2 : ℝ) * S₂ ^ (1 / 2 : ℝ) * C₂ ^ (1 / 2 : ℝ)
            = M ^ (1 / 2 : ℝ) * C₂ ^ (1 / 2 : ℝ) * S₂ ^ (1 / 2 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- The same compact bound for evaluations of any supplied prepositive continuous field. -/
theorem isRnField_compact_inverse_moment_le :
    ∀ p B T K : ℝ, 70 < p → 1 ≤ B → 1 ≤ T → 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ : ℝ) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂),
      |s₁| ≤ T → |t₁| ≤ T → |s₂| ≤ T → |t₂| ≤ T →
      |y₁| ≤ K → |x₁| ≤ K → |y₂| ≤ K → |x₂| ≤ K → |β₁| ≤ B → |β₂| ≤ B →
      (∫⁻ ω, ENNReal.ofReal
        |(Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β₁))⁻¹ -
          (Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β₂))⁻¹| ^ p ∂P) ≤
        ENNReal.ofReal (C *
          (|s₁ - s₂| ^ (p / 14) + |t₁ - t₂| ^ (p / 14) +
            |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |β₁ - β₂| ^ p)) := by
  intro p B T K hp hB hT hK
  obtain ⟨C, hC, hsum⟩ := normalized_chaos_compact_inverse_moment_le.{u} p B T K hp hB hT hK
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW Z hZ s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ h₁ h₂ hs₁ ht₁ hs₂ ht₂ hy₁ hx₁ hy₂ hx₂
    hβ₁ hβ₂
  obtain ⟨-, I, hI, hpt⟩ := hZ
  have hrep : ∀ (s y t x β : ℝ) (h : s ≤ t), ∃ V : Lp ℝ 2 P,
      HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V ∧
        (fun ω => Z ω (⟨(s, y, t, x), h⟩, β)) =ᵐ[P] fun ω => 1 + V ω := by
    intro s y t x β h
    obtain ⟨hlt, heq, -⟩ := hpt s y t x β h
    rcases h.lt_or_eq with hst | hst
    · exact hlt hst
    · refine ⟨0, ?_, ?_⟩
      · subst hst
        exact hasChaosSeriesSum_normalized_diagonal P I s y x β
      · filter_upwards [heq hst, Lp.coeFn_zero ℝ 2 P] with ω hω h0
        rw [hω, h0, Pi.zero_apply, add_zero]
  obtain ⟨V₁, hV₁, hZ₁⟩ := hrep s₁ y₁ t₁ x₁ β₁ h₁
  obtain ⟨V₂, hV₂, hZ₂⟩ := hrep s₂ y₂ t₂ x₂ β₂ h₂
  have hcongr : (fun ω => ENNReal.ofReal
      |(Z ω (⟨(s₁, y₁, t₁, x₁), h₁⟩, β₁))⁻¹ - (Z ω (⟨(s₂, y₂, t₂, x₂), h₂⟩, β₂))⁻¹| ^ p) =ᵐ[P]
      fun ω => ENNReal.ofReal |(1 + V₁ ω)⁻¹ - (1 + V₂ ω)⁻¹| ^ p := by
    filter_upwards [hZ₁, hZ₂] with ω e₁ e₂
    rw [e₁, e₂]
  rw [lintegral_congr_ae hcongr]
  exact hsum Ω P W hW I hI s₁ y₁ t₁ x₁ β₁ s₂ y₂ t₂ x₂ β₂ V₁ V₂ h₁ h₂ hs₁ ht₁ hs₂ ht₂ hy₁ hx₁
    hy₂ hx₂ hβ₁ hβ₂ hV₁ hV₂

end GreensCDRP

end
