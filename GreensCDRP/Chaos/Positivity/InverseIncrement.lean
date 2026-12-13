module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Positivity.InverseHolder
import GreensCDRP.Chaos.Positivity.NegativeMoment
import GreensCDRP.Chaos.Moment.EndpointPositive
import GreensCDRP.Chaos.Moment.PositiveEnvelope
import GreensCDRP.Chaos.Moment.EnvelopeScaling
import GreensCDRP.Chaos.Law.Root
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Run 087 intake: pos_I2

Inverse normalized chaos increments satisfy the moment bounds of `prop:nogapbd`.

Origin: Run 085 (drafting), audited in Run 087 (group IPb)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

universe u

/-- The inverse displays of `prop:nogapbd`, with E2, the printed envelope orders and horizon. -/
theorem normalized_chaos_inverse_increment_moment_le :
    ∀ p : ℝ, 14 < p →
      ∀ θ₁ θ₂ : ℝ, θ₁ ∈ Set.Ioo 0 1 → θ₂ ∈ Set.Ioo 0 1 → θ₁ + 2 * θ₂ = 1 →
      ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
      IsWhiteNoise P W →
      ∀ I : (k : ℕ) →
        (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
      (∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
        (fun k r => rhoK k s y t x r / heat (t - s) (x - y)) (V β s y t x)) →
      ∀ s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ : ℝ, s₁ ≤ t₁ → s₂ ≤ t₂ →
      let T := max 1 (max |t₁ - t₂| (max (t₁ - s₁) (t₂ - s₂)))
      let K := max 1 (max |x₁ - x₂| (max |y₁ - y₂|
        (max |x₁ - y₁| (max |x₁ - y₂| (max |x₂ - y₁| |x₂ - y₂|)))))
      let X : ℝ → ℝ → ℝ → ℝ → ℝ → Ω → ℝ := fun b s y t x ω =>
        1 + V b s y t x ω
      let w : ℝ → ℝ → ℝ≥0∞ := fun q z =>
        if q = 0 then 1 else if q < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ q
      let D : ℝ → ℝ → ℝ≥0∞ := fun q b =>
        ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 T), ∫⁻ ω, w q (X b 0 0 r 0 ω) ∂P
      let A₁₄ := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
        |t₁ - t₂| ^ (p / 14) + |s₁ - s₂| ^ (p / 14)
      let A₄ := |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) +
        |t₁ - t₂| ^ (p / 4) + |s₁ - s₂| ^ (p / 4)
      ∀ B : ℝ, 1 ≤ B → ∀ β₁ β₂ : ℝ, |β₁| ≤ B → |β₂| ≤ B →
      (∀ᵐ ω ∂P, 0 < X β₁ s₁ y₁ t₁ x₁ ω ∧ 0 < X β₂ s₂ y₂ t₂ x₂ ω) ∧
      ((∫⁻ ω, ENNReal.ofReal
          |(X β₁ s₁ y₁ t₁ x₁ ω)⁻¹ - (X β₂ s₂ y₂ t₂ x₂ ω)⁻¹| ^ p ∂P) ≤
        ENNReal.ofReal (C * Real.exp
          (C * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * K ^ p *
            (A₁₄ + |β₁ - β₂| ^ p)) *
              D (-2 * p / θ₂) B ^ (2 * θ₂) * D (p / θ₁) B ^ θ₁) ∧
      (∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → δ < t₁ - s₁ → δ < t₂ - s₂ →
        (∫⁻ ω, ENNReal.ofReal
            |(X β₁ s₁ y₁ t₁ x₁ ω)⁻¹ - (X β₂ s₂ y₂ t₂ x₂ ω)⁻¹| ^ p ∂P) ≤
          ENNReal.ofReal (C * Real.exp
            (C * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) *
              δ ^ (-3 * p / 2) * K ^ p * (A₄ + |β₁ - β₂| ^ p)) *
                D (-2 * p / θ₂) B ^ (2 * θ₂) * D (p / θ₁) B ^ θ₁) := by
  intro p hp θ₁ θ₂ hθ₁ hθ₂ hθ
  have hθ₁0 : 0 < θ₁ := hθ₁.1
  have hθ₂0 : 0 < θ₂ := hθ₂.1
  have hpq : p < p / θ₁ := by
    rw [lt_div_iff₀ hθ₁0]
    nlinarith [hθ₁.2]
  obtain ⟨C₀, hC₀, hBN⟩ := normalized_chaos_positive_increment_moment_le.{u} (p / θ₁)
    (by linarith)
  obtain ⟨Cm, -, hMB⟩ := normalized_chaos_positive_envelope.{u} (p / θ₁) (by linarith)
  refine ⟨C₀ ^ θ₁ + C₀, by positivity, ?_⟩
  intro Ω _ P W hW I hI V hV s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂ T K X w D A₁₄ A₄ B hB β₁ β₂ hβ₁ hβ₂
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hT1 : (1 : ℝ) ≤ T := le_max_left _ _
  have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
  have hd₁ : t₁ - s₁ ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hd₂ : t₂ - s₂ ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  -- the root family
  have hV' : ∀ β r : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r 0 q / heat r 0) ((fun b r => V b 0 0 r 0) β r) := by
    intro β r hr
    simpa only [sub_zero] using hV β 0 0 r 0 hr
  have hdiag : ∀ b s y x, V b s y s x = 0 := fun b s y x =>
    hasChaosSeriesSum_unique P I b _ _ _ (hV b s y s x le_rfl)
      (hasChaosSeriesSum_normalized_diagonal P I s y x b)
  -- one-point transport to the root (law_L6)
  have hroot : ∀ (b s y t x : ℝ), s ≤ t → ∀ u : ℝ → ℝ≥0∞, Measurable u →
      ∫⁻ ω, u (X b s y t x ω) ∂P = ∫⁻ ω, u (X b 0 0 (t - s) 0 ω) ∂P := by
    intro b s y t x hst u hu
    rcases hst.lt_or_eq with hlt | heq
    · have hV0 : HasChaosSeriesSum P I b
          (fun k q => rhoK k 0 0 (t - s) 0 q / heat (t - s) 0) (V b 0 0 (t - s) 0) := by
        simpa only [sub_zero] using hV b 0 0 (t - s) 0 (by linarith)
      exact ((normalized_chaos_root_identDistrib P W I s y t x b (V b s y t x)
        (V b 0 0 (t - s) 0) hW (fun k _ => hI k) hlt (hV b s y t x hst) hV0).comp hu).lintegral_eq
    · subst heq
      have e1 : V b s y s x = V b 0 0 (s - s) 0 := by rw [sub_self, hdiag, hdiag]
      show ∫⁻ ω, u (1 + V b s y s x ω) ∂P = ∫⁻ ω, u (1 + V b 0 0 (s - s) 0 ω) ∂P
      rw [e1]
  -- the extended weight at negative order
  have hwneg : ∀ e z : ℝ, e < 0 → w e z = ENNReal.ofReal z ^ e := by
    intro e z he
    show (if e = 0 then 1 else if e < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ e) = _
    split_ifs with h0 h1
    · exact absurd h0 he.ne
    · rw [ENNReal.ofReal_of_nonpos h1.2, ENNReal.zero_rpow_of_neg he]
    · have hz : 0 < z := lt_of_not_ge fun hz => h1 ⟨he, hz⟩
      rw [abs_of_pos hz]
  have hneg2 : -2 * p / θ₂ < 0 := div_neg_of_neg_of_pos (by linarith) hθ₂0
  -- D at the negative order is at least one (diagonal r = 0)
  have hD1 : 1 ≤ D (-2 * p / θ₂) B := by
    have hc : ∀ᵐ ω ∂P, X B 0 0 0 0 ω = 1 := by
      have h0 : (V B 0 0 0 0 : Ω → ℝ) =ᵐ[P] (0 : Lp ℝ 2 P) := by rw [hdiag B 0 0 0]
      filter_upwards [h0, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
      show 1 + V B 0 0 0 0 ω = 1
      rw [h1, h2, Pi.zero_apply, add_zero]
    have hc' : (fun ω => w (-2 * p / θ₂) (X B 0 0 0 0 ω)) =ᵐ[P]
        fun _ => w (-2 * p / θ₂) 1 := by
      filter_upwards [hc] with ω hω
      rw [hω]
    have hX0 : ∫⁻ ω, w (-2 * p / θ₂) (X B 0 0 0 0 ω) ∂P = 1 := by
      rw [lintegral_congr_ae hc', lintegral_const, measure_univ, mul_one, hwneg _ _ hneg2,
        ENNReal.ofReal_one, ENNReal.one_rpow]
    rw [← hX0]
    exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 T) =>
      ∫⁻ ω, w (-2 * p / θ₂) (X B 0 0 r 0 ω) ∂P) (0 : ℝ) ⟨le_rfl, by linarith⟩ le_rfl
  -- endpoint negative moments by the root envelope, with Lyapunov
  have hsqrt : ∀ v : ℝ≥0∞, (v ^ (-2 * p / θ₂)) ^ (1 / 2 : ℝ) = v ^ (-p / θ₂) := by
    intro v
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hU : ∀ (b s y t x : ℝ), s ≤ t → t - s ≤ T → |b| ≤ B →
      ∫⁻ ω, ENNReal.ofReal (X b s y t x ω) ^ (-p / θ₂) ∂P ≤
        D (-2 * p / θ₂) B ^ (1 / 2 : ℝ) := by
    intro b s y t x hst hdur hb
    have hmX : Measurable (X b s y t x) := by
      show Measurable fun ω => 1 + V b s y t x ω
      exact measurable_const.add (Lp.stronglyMeasurable _).measurable
    have hCS := ENNReal.lintegral_mul_norm_pow_le (μ := P)
      (f := fun ω => ENNReal.ofReal (X b s y t x ω) ^ (-2 * p / θ₂)) (g := fun _ => 1)
      ((ENNReal.measurable_ofReal.comp hmX).pow_const _).aemeasurable aemeasurable_const
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simp only [hsqrt, ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at hCS
    have hmono := normalized_chaos_envelope_mono_temperature.{u} (-2 * p / θ₂) Ω P W hW I hI
      (fun b r => V b 0 0 r 0) hV' T b B (by linarith) hb
    calc ∫⁻ ω, ENNReal.ofReal (X b s y t x ω) ^ (-p / θ₂) ∂P
        ≤ (∫⁻ ω, ENNReal.ofReal (X b s y t x ω) ^ (-2 * p / θ₂) ∂P) ^ (1 / 2 : ℝ) := hCS
      _ = (∫⁻ ω, w (-2 * p / θ₂) (X b 0 0 (t - s) 0 ω) ∂P) ^ (1 / 2 : ℝ) := by
          rw [hroot b s y t x hst (fun z => ENNReal.ofReal z ^ (-2 * p / θ₂))
            (ENNReal.measurable_ofReal.pow_const _)]
          congr 1
          refine lintegral_congr fun ω => ?_
          rw [hwneg _ _ hneg2]
      _ ≤ D (-2 * p / θ₂) b ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 T) =>
            ∫⁻ ω, w (-2 * p / θ₂) (X b 0 0 r 0 ω) ∂P) (t - s) ⟨by linarith, hdur⟩ le_rfl
      _ ≤ D (-2 * p / θ₂) B ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hmono (by norm_num)
  -- finiteness and positivity at the two endpoints (pos_M2)
  obtain ⟨Cn, -, hM2⟩ := normalized_chaos_uniform_negative_moment.{u} (p / θ₂) B T
    (by positivity) (by linarith) (by linarith)
  obtain ⟨hp₁, hU₁, -, -⟩ := hM2 Ω P W hW I hI s₁ y₁ t₁ x₁ β₁ _ h₁ hd₁ hβ₁ (hV β₁ s₁ y₁ t₁ x₁ h₁)
  obtain ⟨hp₂, hU₂, -, -⟩ := hM2 Ω P W hW I hI s₂ y₂ t₂ x₂ β₂ _ h₂ hd₂ hβ₂ (hV β₂ s₂ y₂ t₂ x₂ h₂)
  rw [← neg_div] at hU₁ hU₂
  have hpos : ∀ᵐ ω ∂P, 0 < X β₁ s₁ y₁ t₁ x₁ ω ∧ 0 < X β₂ s₂ y₂ t₂ x₂ ω := by
    filter_upwards [hp₁, hp₂] with ω a b
    exact ⟨a, b⟩
  refine ⟨hpos, ?_⟩
  -- positive increments at order p / θ₁ (mom_BNplus) and finiteness of their envelope
  have hBN2 := (hBN Ω P W hW I hI V hV s₁ y₁ t₁ x₁ s₂ y₂ t₂ x₂ h₁ h₂).2 B hB β₁
    (abs_le.mp hβ₁) β₂ (abs_le.mp hβ₂)
  have hDq : D (p / θ₁) B < ∞ := (hMB Ω P W hW I hI _ hV' T B (by linarith)).2.1
  have hmX₁ : Measurable (X β₁ s₁ y₁ t₁ x₁) := by
    show Measurable fun ω => 1 + V β₁ s₁ y₁ t₁ x₁ ω
    exact measurable_const.add (Lp.stronglyMeasurable _).measurable
  have hmX₂ : Measurable (X β₂ s₂ y₂ t₂ x₂) := by
    show Measurable fun ω => 1 + V β₂ s₂ y₂ t₂ x₂ ω
    exact measurable_const.add (Lp.stronglyMeasurable _).measurable
  have hNeg : (∫⁻ ω, ENNReal.ofReal (X β₁ s₁ y₁ t₁ x₁ ω) ^ (-p / θ₂) ∂P) ^ θ₂ *
      (∫⁻ ω, ENNReal.ofReal (X β₂ s₂ y₂ t₂ x₂ ω) ^ (-p / θ₂) ∂P) ^ θ₂ ≤
        D (-2 * p / θ₂) B ^ (2 * θ₂) := by
    calc _ ≤ (D (-2 * p / θ₂) B ^ (1 / 2 : ℝ)) ^ θ₂ * (D (-2 * p / θ₂) B ^ (1 / 2 : ℝ)) ^ θ₂ :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hU _ _ _ _ _ h₁ hd₁ hβ₁) hθ₂0.le)
            (ENNReal.rpow_le_rpow (hU _ _ _ _ _ h₂ hd₂ hβ₂) hθ₂0.le)
      _ = D (-2 * p / θ₂) B ^ (1 / 2 * θ₂ + 1 / 2 * θ₂) := by
          rw [← ENNReal.rpow_mul, ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      _ ≤ D (-2 * p / θ₂) B ^ (2 * θ₂) :=
          ENNReal.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  -- the common real bookkeeping
  have hpow : ∀ z r : ℝ, 0 ≤ z → (z ^ r) ^ θ₁ = z ^ (r * θ₁) := fun z r hz =>
    (Real.rpow_mul hz r θ₁).symm
  have hsub : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ θ₁ ≤ x ^ θ₁ + y ^ θ₁ :=
    fun x y hx hy => Real.rpow_add_le_add_rpow hx hy hθ₁0.le hθ₁.2.le
  have hcore : (C₀ * Real.exp (C₀ * B ^ (p / θ₁) * T ^ (p / θ₁ / 4))) ^ θ₁ ≤
      (C₀ ^ θ₁ + C₀) * Real.exp ((C₀ ^ θ₁ + C₀) * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) := by
    rw [Real.mul_rpow hC₀.le (Real.exp_pos _).le, ← Real.exp_mul]
    have e4 : p / θ₁ / 4 = p / (4 * θ₁) := by field_simp
    rw [e4]
    have hBT : 0 ≤ B ^ (p / θ₁) * T ^ (p / (4 * θ₁)) := by positivity
    refine mul_le_mul (by linarith [Real.rpow_pos_of_pos hC₀ θ₁]) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    have : C₀ * θ₁ ≤ C₀ ^ θ₁ + C₀ := by nlinarith [Real.rpow_pos_of_pos hC₀ θ₁, hθ₁.2]
    nlinarith
  have hKp : (K ^ (p / θ₁)) ^ θ₁ = K ^ p := by
    rw [hpow _ _ (by linarith), div_mul_cancel₀ _ hθ₁0.ne']
  have hS : ∀ (e : ℝ), 0 < e →
      (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2) + |t₁ - t₂| ^ (p / θ₁ / e) +
        |s₁ - s₂| ^ (p / θ₁ / e) + |β₁ - β₂| ^ (p / θ₁)) ^ θ₁ ≤
      |y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |t₁ - t₂| ^ (p / e) +
        |s₁ - s₂| ^ (p / e) + |β₁ - β₂| ^ p := by
    intro e he
    have k1 := hsub (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2) +
      |t₁ - t₂| ^ (p / θ₁ / e) + |s₁ - s₂| ^ (p / θ₁ / e)) (|β₁ - β₂| ^ (p / θ₁))
      (by positivity) (by positivity)
    have k2 := hsub (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2) +
      |t₁ - t₂| ^ (p / θ₁ / e)) (|s₁ - s₂| ^ (p / θ₁ / e)) (by positivity) (by positivity)
    have k3 := hsub (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2))
      (|t₁ - t₂| ^ (p / θ₁ / e)) (by positivity) (by positivity)
    have k4 := hsub (|y₁ - y₂| ^ (p / θ₁ / 2)) (|x₁ - x₂| ^ (p / θ₁ / 2))
      (by positivity) (by positivity)
    have r2 : p / θ₁ / 2 * θ₁ = p / 2 := by field_simp
    have re : p / θ₁ / e * θ₁ = p / e := by field_simp
    have r1 : p / θ₁ * θ₁ = p := by field_simp
    rw [hpow _ _ (abs_nonneg _), r1] at k1
    rw [hpow _ _ (abs_nonneg _), re] at k2
    rw [hpow _ _ (abs_nonneg _), re] at k3
    rw [hpow _ _ (abs_nonneg _), hpow _ _ (abs_nonneg _), r2] at k4
    linarith
  -- the main display
  have hmain : ∀ (G G' : ℝ), 0 ≤ G → G ^ θ₁ ≤ G' → 0 ≤ G' → ∀ e : ℝ, 0 < e →
      (∫⁻ ω, ENNReal.ofReal |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ (p / θ₁) ∂P) ≤
        ENNReal.ofReal (C₀ * Real.exp (C₀ * B ^ (p / θ₁) * T ^ (p / θ₁ / 4)) * G *
          K ^ (p / θ₁) * (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2) +
            |t₁ - t₂| ^ (p / θ₁ / e) + |s₁ - s₂| ^ (p / θ₁ / e) + |β₁ - β₂| ^ (p / θ₁))) *
          D (p / θ₁) B →
      (∫⁻ ω, ENNReal.ofReal
          |(X β₁ s₁ y₁ t₁ x₁ ω)⁻¹ - (X β₂ s₂ y₂ t₂ x₂ ω)⁻¹| ^ p ∂P) ≤
        ENNReal.ofReal ((C₀ ^ θ₁ + C₀) * Real.exp
          ((C₀ ^ θ₁ + C₀) * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * G' * K ^ p *
            (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |t₁ - t₂| ^ (p / e) +
              |s₁ - s₂| ^ (p / e) + |β₁ - β₂| ^ p)) *
          D (-2 * p / θ₂) B ^ (2 * θ₂) * D (p / θ₁) B ^ θ₁ := by
    intro G G' hG hGG' hG' e he hA
    have hI1 := inverse_increment_moment_le.{u} Ω P (X β₁ s₁ y₁ t₁ x₁) (X β₂ s₂ y₂ t₂ x₂) p θ₁ θ₂
      hmX₁ hmX₂ (by linarith) hθ₁ hθ₂ hθ hpos
    dsimp only at hI1
    obtain ⟨hbd, -, -, -⟩ := hI1
      (hA.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDq))
      (hU₁.trans_lt ENNReal.ofReal_lt_top) (hU₂.trans_lt ENNReal.ofReal_lt_top)
    have hc₁ : 0 ≤ C₀ * Real.exp (C₀ * B ^ (p / θ₁) * T ^ (p / θ₁ / 4)) * G *
        K ^ (p / θ₁) * (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2) +
          |t₁ - t₂| ^ (p / θ₁ / e) + |s₁ - s₂| ^ (p / θ₁ / e) + |β₁ - β₂| ^ (p / θ₁)) := by
      positivity
    have hreal : (C₀ * Real.exp (C₀ * B ^ (p / θ₁) * T ^ (p / θ₁ / 4)) * G *
        K ^ (p / θ₁) * (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2) +
          |t₁ - t₂| ^ (p / θ₁ / e) + |s₁ - s₂| ^ (p / θ₁ / e) + |β₁ - β₂| ^ (p / θ₁))) ^ θ₁ ≤
        (C₀ ^ θ₁ + C₀) * Real.exp ((C₀ ^ θ₁ + C₀) * B ^ (p / θ₁) * T ^ (p / (4 * θ₁))) * G' *
          K ^ p * (|y₁ - y₂| ^ (p / 2) + |x₁ - x₂| ^ (p / 2) + |t₁ - t₂| ^ (p / e) +
            |s₁ - s₂| ^ (p / e) + |β₁ - β₂| ^ p) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), Real.mul_rpow (by positivity) hG, hKp]
      refine mul_le_mul (mul_le_mul (mul_le_mul hcore hGG' (by positivity) (by positivity))
        le_rfl (by positivity) (by positivity)) (hS e he) (by positivity) (by positivity)
    calc (∫⁻ ω, ENNReal.ofReal
          |(X β₁ s₁ y₁ t₁ x₁ ω)⁻¹ - (X β₂ s₂ y₂ t₂ x₂ ω)⁻¹| ^ p ∂P)
        ≤ _ := hbd
      _ = (∫⁻ ω, ENNReal.ofReal |X β₁ s₁ y₁ t₁ x₁ ω - X β₂ s₂ y₂ t₂ x₂ ω| ^ (p / θ₁) ∂P) ^ θ₁ *
          ((∫⁻ ω, ENNReal.ofReal (X β₁ s₁ y₁ t₁ x₁ ω) ^ (-p / θ₂) ∂P) ^ θ₂ *
            (∫⁻ ω, ENNReal.ofReal (X β₂ s₂ y₂ t₂ x₂ ω) ^ (-p / θ₂) ∂P) ^ θ₂) := mul_assoc _ _ _
      _ ≤ (ENNReal.ofReal (C₀ * Real.exp (C₀ * B ^ (p / θ₁) * T ^ (p / θ₁ / 4)) * G *
          K ^ (p / θ₁) * (|y₁ - y₂| ^ (p / θ₁ / 2) + |x₁ - x₂| ^ (p / θ₁ / 2) +
            |t₁ - t₂| ^ (p / θ₁ / e) + |s₁ - s₂| ^ (p / θ₁ / e) + |β₁ - β₂| ^ (p / θ₁))) *
          D (p / θ₁) B) ^ θ₁ * D (-2 * p / θ₂) B ^ (2 * θ₂) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hA hθ₁0.le) hNeg
      _ ≤ _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ₁0.le, ENNReal.ofReal_rpow_of_nonneg hc₁ hθ₁0.le,
            mul_right_comm _ (D (p / θ₁) B ^ θ₁)]
          exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl) le_rfl
  refine ⟨?_, fun δ hδ hδ₁ hδ₂ => ?_⟩
  · have h := hmain 1 1 zero_le_one (by rw [Real.one_rpow]) zero_le_one 14 (by norm_num)
      (by simpa only [mul_one] using hBN2.1)
    simpa only [mul_one] using h
  · have hG : (δ ^ (-3 * (p / θ₁) / 2)) ^ θ₁ ≤ δ ^ (-3 * p / 2) := by
      rw [hpow _ _ hδ.1.le]
      apply le_of_eq
      congr 1
      field_simp
    have h := hmain (δ ^ (-3 * (p / θ₁) / 2)) (δ ^ (-3 * p / 2))
      (Real.rpow_pos_of_pos hδ.1 _).le hG (Real.rpow_pos_of_pos hδ.1 _).le 4 (by norm_num)
      (hBN2.2 δ hδ hδ₁ hδ₂)
    exact h

end GreensCDRP

end
