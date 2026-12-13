module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp

import GreensCDRP.Chaos.Moment.TemperatureFourthVolterra
import GreensCDRP.Analysis.MomentBridgeVolterra
import GreensCDRP.MeasureTheory.MomentNorm
import GreensCDRP.Noise.FiltrationCompatible
import GreensCDRP.Walsh.IntegralExistsUnique
import GreensCDRP.WalshChaos.ChaosSumConventions
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# CDRP temperature increments with the fourth-power exponential rate

The stronger estimate in the approved E1 correction to `lem:betamoment`.
We bound positive moments, control the squared difference seminorm, derive its
Volterra inequality, resolve it quantitatively, and convert back to moments.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP

open Chaos.TemperatureMoment

universe u

private lemma temperature_increment_moment_coefficient_le (p q d δ β t C : ℝ) (hp : 0 < p)
    (hq : 0 ≤ q) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hA : (q * Real.pi) ^ (p / 2 : ℝ) * Real.exp (p * q / 2) ≤ C)
    (hB : (p / 2) * (Real.pi * q ^ 2 + q) ≤ C) :
    (q * Real.pi * δ ^ 2 * d ^ (2 / p : ℝ) * Real.sqrt t *
      (1 + 2 * (q * β ^ 2) * Real.sqrt t) *
        Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t)) ^ (p / 2 : ℝ) ≤
      C * t ^ (p / 4 : ℝ) * |δ| ^ p * Real.exp (C * β ^ 4 * t) * d := by
  have hp2 : 0 ≤ (p / 2 : ℝ) := by positivity
  have hC : 0 ≤ C := (by positivity : 0 ≤ (q * Real.pi) ^ (p / 2 : ℝ) *
    Real.exp (p * q / 2)).trans hA
  have hu : β ^ 2 * Real.sqrt t ≤ (1 + β ^ 4 * t) / 2 := by
    nlinarith only [sq_nonneg (β ^ 2 * Real.sqrt t - 1), Real.sq_sqrt ht,
      show (β ^ 2 * Real.sqrt t) ^ 2 = β ^ 4 * t by
        rw [mul_pow, Real.sq_sqrt ht]; ring]
  have he : (1 + 2 * (q * β ^ 2) * Real.sqrt t) *
      Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t) ≤
      Real.exp q * Real.exp ((Real.pi * q ^ 2 + q) * β ^ 4 * t) := by
    have hlin : 1 + 2 * (q * β ^ 2) * Real.sqrt t ≤
        Real.exp (q * (1 + β ^ 4 * t)) := by
      calc 1 + 2 * (q * β ^ 2) * Real.sqrt t
          ≤ 1 + q * (1 + β ^ 4 * t) := by nlinarith only [mul_le_mul_of_nonneg_left hu hq]
        _ ≤ Real.exp (q * (1 + β ^ 4 * t)) := by
          linarith only [Real.add_one_le_exp (q * (1 + β ^ 4 * t))]
    calc (1 + 2 * (q * β ^ 2) * Real.sqrt t) * Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t)
        ≤ Real.exp (q * (1 + β ^ 4 * t)) * Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hepow := Real.rpow_le_rpow (by positivity : 0 ≤
    (1 + 2 * (q * β ^ 2) * Real.sqrt t) * Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t)) he hp2
  have hδ : (δ ^ 2) ^ (p / 2 : ℝ) = |δ| ^ p := by
    rw [← sq_abs δ, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg δ)]
    congr 1
    ring
  have hdexp : (d ^ (2 / p : ℝ)) ^ (p / 2 : ℝ) = d := by
    rw [← Real.rpow_mul hd, show (2 / p : ℝ) * (p / 2) = 1 by field_simp [hp.ne'],
      Real.rpow_one]
  have htexp : Real.sqrt t ^ (p / 2 : ℝ) = t ^ (p / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
    congr 1
    ring
  calc (q * Real.pi * δ ^ 2 * d ^ (2 / p : ℝ) * Real.sqrt t *
        (1 + 2 * (q * β ^ 2) * Real.sqrt t) *
          Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t)) ^ (p / 2 : ℝ)
      = (q * Real.pi * δ ^ 2 * d ^ (2 / p : ℝ) * Real.sqrt t) ^ (p / 2 : ℝ) *
        ((1 + 2 * (q * β ^ 2) * Real.sqrt t) *
          Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t)) ^ (p / 2 : ℝ) := by
        rw [mul_assoc (q * Real.pi * δ ^ 2 * d ^ (2 / p : ℝ) * Real.sqrt t)
          (1 + 2 * (q * β ^ 2) * Real.sqrt t)
          (Real.exp (Real.pi * (q * β ^ 2) ^ 2 * t))]
        exact Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (q * Real.pi * δ ^ 2 * d ^ (2 / p : ℝ) * Real.sqrt t) ^ (p / 2 : ℝ) *
        (Real.exp q * Real.exp ((Real.pi * q ^ 2 + q) * β ^ 4 * t)) ^ (p / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hepow (by positivity)
    _ = ((q * Real.pi) ^ (p / 2 : ℝ) * Real.exp (p * q / 2)) *
        (t ^ (p / 4 : ℝ) * |δ| ^ p * d) *
          Real.exp (((p / 2) * (Real.pi * q ^ 2 + q)) * β ^ 4 * t) := by
        rw [Real.mul_rpow (show 0 ≤ q * Real.pi * δ ^ 2 * d ^ (2 / p : ℝ) by positivity)
            (Real.sqrt_nonneg t),
          Real.mul_rpow (show 0 ≤ q * Real.pi * δ ^ 2 by positivity) (Real.rpow_nonneg hd _),
          Real.mul_rpow (mul_nonneg hq Real.pi_pos.le) (sq_nonneg δ),
          Real.mul_rpow (Real.exp_nonneg _) (Real.exp_nonneg _),
          hδ, hdexp, htexp, ← Real.exp_mul, ← Real.exp_mul]
        rw [show q * (p / 2) = p * q / 2 by ring,
          show ((Real.pi * q ^ 2 + q) * β ^ 4 * t) * (p / 2) =
            ((p / 2) * (Real.pi * q ^ 2 + q)) * β ^ 4 * t by ring]
        ring
    _ ≤ C * (t ^ (p / 4 : ℝ) * |δ| ^ p * d) * Real.exp (C * β ^ 4 * t) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hA (by positivity)
        · apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) ht
        · exact Real.exp_nonneg _
        · positivity
    _ = _ := by ring

/-- The CDRP temperature-increment estimate of `lem:betamoment` with the stronger
rate `exp (C * β₁⁴ * t)`, valid for `p ≥ 2` (approved correction E1).

E1 closes the inequality for squared `Lᵖ` seminorms by the bridge Volterra bound.
The printed moment bound for `p ≥ 4` follows in
`normalized_chaos_temperature_increment_moment_le`. -/
theorem normalized_chaos_temperature_increment_fourth_le :
    ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ (β₁ β₂ : ℝ) (V₁ V₂ : ℝ → ℝ → Lp ℝ 2 P),
        (∀ r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I β₁
          (fun k q => rhoK k 0 0 r z q / heat r z) (V₁ r z)) →
        (∀ r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I β₂
          (fun k q => rhoK k 0 0 r z q / heat r z) (V₂ r z)) →
        ∀ t x : ℝ, 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal |V₁ t x ω - V₂ t x ω| ^ p ∂P) ≤
          ENNReal.ofReal (C * t ^ (p / 4) * |β₁ - β₂| ^ p *
            Real.exp (C * β₁ ^ 4 * t)) *
            (⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 t),
              ∫⁻ ω,
                (if p = 0 then 1 else if p < 0 ∧ 1 + V₂ r 0 ω ≤ 0 then ∞
                  else ENNReal.ofReal |1 + V₂ r 0 ω| ^ p) ∂P) :=
  by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hp1 : 1 ≤ p := by linarith
    let ce : ENNReal := ENNReal.ofReal (p - 1) *
      eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p) (ProbabilityTheory.gaussianReal 0 1) ^ 2
    have hcefin : ce ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (ProbabilityTheory.memLp_id_gaussianReal'
        (ENNReal.ofReal p) ENNReal.ofReal_ne_top).ne)
    let κ : ℝ := ce.toReal
    have hκ : 0 ≤ κ := ENNReal.toReal_nonneg
    have hce : ce = ENNReal.ofReal κ := (ENNReal.ofReal_toReal hcefin).symm
    let L : ℝ := 1 + (2 * Real.sqrt Real.pi)⁻¹
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    let q : ℝ := 2 * L * κ
    have hq : 0 ≤ q := by dsimp only [q]; positivity
    let A : ℝ := (q * Real.pi) ^ (p / 2 : ℝ) * Real.exp (p * q / 2)
    let B : ℝ := (p / 2) * (Real.pi * q ^ 2 + q)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    let C : ℝ := 1 + A + B
    have hC : 0 < C := by dsimp only [C]; linarith
    have hAC : A ≤ C := by dsimp only [C]; linarith
    have hBC : B ≤ C := by dsimp only [C]; linarith
    refine ⟨C, hC, ?_⟩
    intro Ω _ P W hW I hI β₁ β₂ V₁ V₂ hV₁ hV₂ t x ht
    have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · subst t
      have hv₁ : V₁ 0 x = 0 := hasChaosSeriesSum_unique P I β₁ _ _ _
        (hV₁ 0 x le_rfl) (by simpa only [sub_self, sub_zero] using
          hasChaosSeriesSum_normalized_diagonal P I 0 0 x β₁)
      have hv₂ : V₂ 0 x = 0 := hasChaosSeriesSum_unique P I β₂ _ _ _
        (hV₂ 0 x le_rfl) (by simpa only [sub_self, sub_zero] using
          hasChaosSeriesSum_normalized_diagonal P I 0 0 x β₂)
      have hzero : (∫⁻ ω, ENNReal.ofReal |V₁ 0 x ω - V₂ 0 x ω| ^ p ∂P) = 0 := by
        rw [hv₁, hv₂]
        simp only [sub_self, abs_zero, ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos hp0, lintegral_zero]
      rw [hzero]
      exact zero_le
    · simp only [hp0.ne', not_lt_of_ge hp0.le, false_and, ↓reduceIte]
      let D : ENNReal := ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 t),
        ∫⁻ ω, ENNReal.ofReal |1 + V₂ r 0 ω| ^ p ∂P
      change (∫⁻ ω, ENNReal.ofReal |V₁ t x ω - V₂ t x ω| ^ p ∂P) ≤
        ENNReal.ofReal (C * t ^ (p / 4) * |β₁ - β₂| ^ p *
          Real.exp (C * β₁ ^ 4 * t)) * D
      -- Stage 1: a priori positive moments bound both roots and the envelope D.
      obtain ⟨B₁, hB₁, hbound₁⟩ := positive_root_moment_bound P W hW I hI β₁ p t hp0 V₁ hV₁
      obtain ⟨B₂, hB₂, hbound₂⟩ := positive_root_moment_bound P W hW I hI β₂ p t hp0 V₂ hV₂
      have hD : D ≤ ENNReal.ofReal B₂ := iSup₂_le fun r hr => hbound₂ r hr
      have hDfin : D ≠ ⊤ := (hD.trans_lt ENNReal.ofReal_lt_top).ne
      let d : ℝ := D.toReal
      have hd : 0 ≤ d := ENNReal.toReal_nonneg
      have hd2 : 0 ≤ d ^ (2 / p : ℝ) := Real.rpow_nonneg hd _
      have hroot₁ : ∀ r ∈ Set.Icc 0 t,
          eLpNorm (fun ω => 1 + V₁ r 0 ω) (ENNReal.ofReal p) P ≠ ⊤ ∧
          (eLpNorm (fun ω => 1 + V₁ r 0 ω) (ENNReal.ofReal p) P).toReal ^ 2 ≤
            B₁ ^ (2 / p : ℝ) := by
        intro r hr
        have hb := square_norm_le_of_moment_le P p hp0 (fun ω => 1 + V₁ r 0 ω)
          (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _))
          (ENNReal.ofReal B₁) ENNReal.ofReal_ne_top (hbound₁ r hr)
        rw [ENNReal.toReal_ofReal hB₁.le] at hb
        exact hb
      have hroot₂ : ∀ r ∈ Set.Icc 0 t,
          eLpNorm (fun ω => 1 + V₂ r 0 ω) (ENNReal.ofReal p) P ≠ ⊤ ∧
          (eLpNorm (fun ω => 1 + V₂ r 0 ω) (ENNReal.ofReal p) P).toReal ^ 2 ≤
            B₂ ^ (2 / p : ℝ) := by
        intro r hr
        have hb := square_norm_le_of_moment_le P p hp0 (fun ω => 1 + V₂ r 0 ω)
          (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _))
          (ENNReal.ofReal B₂) ENNReal.ofReal_ne_top (hbound₂ r hr)
        rw [ENNReal.toReal_ofReal hB₂.le] at hb
        exact hb
      have hrootD : ∀ r ∈ Set.Icc 0 t,
          (eLpNorm (fun ω => 1 + V₂ r 0 ω) (ENNReal.ofReal p) P).toReal ^ 2 ≤
            d ^ (2 / p : ℝ) := by
        intro r hr
        exact (square_norm_le_of_moment_le P p hp0 (fun ω => 1 + V₂ r 0 ω)
          (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable _)) D hDfin
          (le_iSup₂_of_le r hr le_rfl)).2
      -- Stage 2: the squared difference seminorm is measurable and bounded in time.
      let g : ℝ → ℝ := fun r => (eLpNorm
        (fun ω => V₁ (max r 0) 0 ω - V₂ (max r 0) 0 ω) (ENNReal.ofReal p) P).toReal ^ 2
      have hgm : Measurable g := measurable_global_root_difference P I β₁ β₂ p hp0 V₁ V₂ hV₁ hV₂
      have hgeq : ∀ r ∈ Set.Ioc (0 : ℝ) t,
          g r = (eLpNorm (fun ω => V₁ r 0 ω - V₂ r 0 ω) (ENNReal.ofReal p) P).toReal ^ 2 := by
        intro r hr
        dsimp only [g]
        rw [max_eq_left hr.1.le]
      let M : ℝ := 2 * (B₁ ^ (2 / p : ℝ) + B₂ ^ (2 / p : ℝ))
      have hdiff : ∀ r ∈ Set.Ioc (0 : ℝ) t,
          eLpNorm (fun ω => V₁ r 0 ω - V₂ r 0 ω) (ENNReal.ofReal p) P ≠ ⊤ ∧
          g r ≤ M := by
        intro r hr
        have hrcc : r ∈ Set.Icc 0 t := ⟨hr.1.le, hr.2⟩
        have hb := difference_square_bound P p hp1
          (fun ω => 1 + V₁ r 0 ω) (fun ω => 1 + V₂ r 0 ω)
          (hroot₁ r hrcc).1 (hroot₂ r hrcc).1
        have heq : (fun ω => (1 + V₁ r 0 ω) - (1 + V₂ r 0 ω)) =
            fun ω => V₁ r 0 ω - V₂ r 0 ω := by funext ω; ring
        rw [heq] at hb
        refine ⟨hb.1, ?_⟩
        rw [hgeq r hr]
        exact hb.2.trans (by dsimp only [M]; linarith [(hroot₁ r hrcc).2, (hroot₂ r hrcc).2])
      have hbd : ∀ r ∈ Set.Ioc (0 : ℝ) t, 0 ≤ g r ∧ g r ≤ M := by
        intro r hr
        refine ⟨?_, (hdiff r hr).2⟩
        rw [hgeq r hr]
        exact sq_nonneg _
      -- Stage 3: the mild-integrand decomposition gives the Volterra inequality for g.
      have hG := isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW 0
      obtain ⟨J, hJ, -⟩ := existsUnique_isWalshIntegral_of_isNoiseCompatible
        Ω P W hW 0 (noiseFiltration P W 0) hG
      have hvol : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          g s ≤ (q * Real.pi * (β₁ - β₂) ^ 2 * d ^ (2 / p : ℝ)) * Real.sqrt s +
            (q * β₁ ^ 2) * ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) * g r := by
        intro s hs
        have hgint := bridge_kernel_integrable t s M g hs hgm hbd
        have hJ0 : 0 ≤ ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) * g r :=
          setIntegral_nonneg measurableSet_Ioo fun r hr =>
            mul_nonneg (Real.sqrt_nonneg _) (hbd r ⟨hr.1, hr.2.le.trans hs.2⟩).1
        have hb := difference_volterra P W hW (noiseFiltration P W 0) hG J hJ I hI
          p β₁ β₂ t (d ^ (2 / p : ℝ)) hp hd2 V₁ V₂ hV₁ hV₂ g hgeq
          (fun r hr => (hdiff r hr).1)
          (fun r hr => (hroot₂ r ⟨hr.1.le, hr.2⟩).1)
          (fun r hr => hrootD r ⟨hr.1.le, hr.2⟩) s hs hgint
        change eLpNorm (fun ω => V₁ s 0 ω - V₂ s 0 ω) (ENNReal.ofReal p) P ^ 2 ≤
          ce * ENNReal.ofReal (2 * L *
            ((β₁ - β₂) ^ 2 * d ^ (2 / p : ℝ) * Real.pi * Real.sqrt s + β₁ ^ 2 *
              ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) * g r)) at hb
        rw [hce, ← ENNReal.ofReal_mul hκ] at hb
        have htoreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
        rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ← hgeq s hs] at htoreal
        calc g s ≤ κ * (2 * L *
            ((β₁ - β₂) ^ 2 * d ^ (2 / p : ℝ) * Real.pi * Real.sqrt s + β₁ ^ 2 *
              ∫ r in Set.Ioo 0 s, Real.sqrt (s / (r * (s - r))) * g r)) := htoreal
          _ = _ := by dsimp only [q]; ring
      -- Stage 4 (E1): resolve the squared-norm inequality by the two-convolution bound.
      -- Its exponential rate is β₁⁴t; the printed p-th-moment Gronwall step is replaced.
      have hgron := (bridge_volterra_quantitative_bound t
        (q * Real.pi * (β₁ - β₂) ^ 2 * d ^ (2 / p : ℝ)) (q * β₁ ^ 2) M g
        (by positivity) (by positivity)
        (hgm.comp (f := fun r : Set.Ioc (0 : ℝ) t => (r : ℝ)) measurable_subtype_coe)
        hbd hvol t ⟨htpos, le_rfl⟩).2.2
      -- Stage 5: raise to p/2, absorb coefficients, and return to moments at x.
      have hfinal : g t ^ (p / 2 : ℝ) ≤
          C * t ^ (p / 4 : ℝ) * |β₁ - β₂| ^ p * Real.exp (C * β₁ ^ 4 * t) * d := by
        refine (Real.rpow_le_rpow (hbd t ⟨htpos, le_rfl⟩).1 hgron
          (by positivity : 0 ≤ (p / 2 : ℝ))).trans ?_
        exact temperature_increment_moment_coefficient_le p q d (β₁ - β₂) β₁ t C hp0 hq hd ht hAC hBC
      have hpow : eLpNorm (fun ω => V₁ t 0 ω - V₂ t 0 ω) (ENNReal.ofReal p) P ^ p ≤
          ENNReal.ofReal (C * t ^ (p / 4 : ℝ) * |β₁ - β₂| ^ p *
            Real.exp (C * β₁ ^ 4 * t) * d) := by
        rw [← ENNReal.ofReal_toReal (hdiff t ⟨htpos, le_rfl⟩).1,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le]
        apply ENNReal.ofReal_le_ofReal
        have heq : (eLpNorm (fun ω => V₁ t 0 ω - V₂ t 0 ω)
            (ENNReal.ofReal p) P).toReal ^ p = g t ^ (p / 2 : ℝ) := by
          rw [hgeq t ⟨htpos, le_rfl⟩, ← Real.rpow_natCast,
            ← Real.rpow_mul ENNReal.toReal_nonneg]
          congr 1
          ring
        rw [heq]
        exact hfinal
      rw [lintegral_ofReal_abs_rpow_eq_eLpNorm P (f := fun ω => V₁ t x ω - V₂ t x ω)
        ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) hp0,
        root_difference_norm P W I hW hI β₁ β₂ p V₁ V₂ hV₁ hV₂ t x htpos]
      calc eLpNorm (fun ω => V₁ t 0 ω - V₂ t 0 ω) (ENNReal.ofReal p) P ^ p
          ≤ ENNReal.ofReal (C * t ^ (p / 4 : ℝ) * |β₁ - β₂| ^ p *
            Real.exp (C * β₁ ^ 4 * t) * d) := hpow
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hDfin]

end GreensCDRP

end
