module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnSupFirstMoment
import GreensCDRP.Continuity.RnFieldIsotropicMoments
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Continuity.RnFieldMomentFamily
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# `cor:growth`(i), (ii): moments of the suprema of the field and of its reciprocal

Calibration (Run 105, audit HG) of `hg_sup_moments`, following the printed proof of
`cor:growth`, with amended E3:
* first display: `hg_sup_first` (the printed argument with `prop:rncont`(i));
* the three other displays: the same anchor argument at the point where the field is `1`
  (`(0,0|0,0)` with `β = 0` for the joint displays, `(0,0|0,0)` at the given `β` for the
  fixed-`β` displays), applied to the field or to its reciprocal, with the order-`p` isotropic
  seminorm estimates of `hc_isotropic` (H33) at one isotropic exponent `σ < 1/14 − 5/p`;
  positivity (`thm:rnreg`(iv), landed `isRnField_ae_positive`) turns the extended weight of
  order `−p` into the `p`-th power of the real reciprocal;
* the anchor term `2^{p−1}` is absorbed using that every moment factor is at least `1`
  (`𝒵̃ = 1` at `r = 0`), and the factor `(TKB)^{σp}` from the anchor distance into the printed
  exponentials and `K^{3p}` (here `K^{5p/2 + σp} ≤ K^{3p}`).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

@[expose] public section
namespace GreensCDRP
universe u

/-- The anchor step of `cor:growth` on the five-variable box, keeping the exponent `σ`. -/
private theorem gm_anchor5 (T K B σ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B) (hσ : 0 < σ)
    (f : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) → ℝ)
    (h0 : ∀ hm : (((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈
      timeSpaceBox T K ×ˢ Set.Icc (-B) B, f ⟨_, hm⟩ = 1)
    (q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B)) :
    ENNReal.ofReal |f q| ≤
      1 + ENNReal.ofReal (5 * (T * K * B) ^ σ) *
        endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Set.Icc (-B) B) f := by
  have hmem : (((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈
      timeSpaceBox T K ×ˢ Set.Icc (-B) B :=
    ⟨⟨le_refl (0 : ℝ), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
  set H := endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Set.Icc (-B) B) f with hH
  set q₀ : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) := ⟨_, hmem⟩ with hq₀
  have hv0 : f q₀ = 1 := h0 hmem
  have hTK1 : 1 ≤ T * K := one_le_mul_of_one_le_of_one_le hT hK
  have hTK0 : 0 ≤ T * K := by linarith
  have hTM : T ≤ T * K * B :=
    (le_mul_of_one_le_right (by linarith) hK).trans (le_mul_of_one_le_right hTK0 hB)
  have hKM : K ≤ T * K * B :=
    (le_mul_of_one_le_left (by linarith) hT).trans (le_mul_of_one_le_right hTK0 hB)
  have hBM : B ≤ T * K * B := le_mul_of_one_le_left (by linarith) hTK1
  have htri : |f q| ≤ 1 + |f q - f q₀| := by
    rw [hv0]
    have := abs_sub_abs_le_abs_sub (f q) 1
    rw [abs_one] at this
    linarith
  have hstep : ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f q₀| := by
    calc ENNReal.ofReal |f q| ≤ ENNReal.ofReal (1 + |f q - f q₀|) :=
          ENNReal.ofReal_le_ofReal htri
      _ = 1 + ENNReal.ofReal |f q - f q₀| := by
          rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  by_cases hq : q = q₀
  · have : ENNReal.ofReal |f q| ≤ 1 := by rw [hq, hv0, abs_one, ENNReal.ofReal_one]
    exact this.trans le_self_add
  · set D := |q.1.1.2.2.1 - q₀.1.1.2.2.1| ^ σ + |q.1.1.1 - q₀.1.1.1| ^ σ +
      |q.1.1.2.2.2 - q₀.1.1.2.2.2| ^ σ + |q.1.1.2.1 - q₀.1.1.2.1| ^ σ +
      |q.1.2 - q₀.1.2| ^ σ with hD
    have hratio : ENNReal.ofReal (|f q - f q₀| / D) ≤ H :=
      le_iSup_of_le q (le_iSup_of_le q₀ (le_iSup_of_le hq le_rfl))
    have hs := abs_le.2 q.2.1.2.1
    have ht := abs_le.2 q.2.1.2.2.1
    have hy := abs_le.2 q.2.1.2.2.2.1
    have hx := abs_le.2 q.2.1.2.2.2.2
    have hb := abs_le.2 q.2.2
    have hD5 : D ≤ 5 * (T * K * B) ^ σ := by
      have c1 : |q.1.1.2.2.1 - q₀.1.1.2.2.1| ≤ T * K * B := by
        change |q.1.1.2.2.1 - 0| ≤ T * K * B; rw [sub_zero]; linarith
      have c2 : |q.1.1.1 - q₀.1.1.1| ≤ T * K * B := by
        change |q.1.1.1 - 0| ≤ T * K * B; rw [sub_zero]; linarith
      have c3 : |q.1.1.2.2.2 - q₀.1.1.2.2.2| ≤ T * K * B := by
        change |q.1.1.2.2.2 - 0| ≤ T * K * B; rw [sub_zero]; linarith
      have c4 : |q.1.1.2.1 - q₀.1.1.2.1| ≤ T * K * B := by
        change |q.1.1.2.1 - 0| ≤ T * K * B; rw [sub_zero]; linarith
      have c5 : |q.1.2 - q₀.1.2| ≤ T * K * B := by
        change |q.1.2 - 0| ≤ T * K * B; rw [sub_zero]; linarith
      have := Real.rpow_le_rpow (abs_nonneg _) c1 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c2 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c3 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c4 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c5 hσ.le
      linarith
    have hDpos : 0 < D := by
      have a1 := Real.rpow_nonneg (abs_nonneg (q.1.1.2.2.1 - q₀.1.1.2.2.1)) σ
      have a2 := Real.rpow_nonneg (abs_nonneg (q.1.1.1 - q₀.1.1.1)) σ
      have a3 := Real.rpow_nonneg (abs_nonneg (q.1.1.2.2.2 - q₀.1.1.2.2.2)) σ
      have a4 := Real.rpow_nonneg (abs_nonneg (q.1.1.2.1 - q₀.1.1.2.1)) σ
      have a5 := Real.rpow_nonneg (abs_nonneg (q.1.2 - q₀.1.2)) σ
      by_contra hle
      replace hle := not_lt.mp hle
      have e1 : |q.1.1.2.2.1 - q₀.1.1.2.2.1| ^ σ = 0 := by linarith
      have e2 : |q.1.1.1 - q₀.1.1.1| ^ σ = 0 := by linarith
      have e3 : |q.1.1.2.2.2 - q₀.1.1.2.2.2| ^ σ = 0 := by linarith
      have e4 : |q.1.1.2.1 - q₀.1.1.2.1| ^ σ = 0 := by linarith
      have e5 : |q.1.2 - q₀.1.2| ^ σ = 0 := by linarith
      rw [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq_zero, sub_eq_zero]
        at e1 e2 e3 e4 e5
      apply hq
      apply Subtype.ext
      obtain ⟨⟨⟨s, y, t, x⟩, b⟩, hqm⟩ := q
      simp only at e1 e2 e3 e4 e5
      simp only [hq₀, e1.1, e2.1, e3.1, e4.1, e5.1]
    have hdiff : ENNReal.ofReal |f q - f q₀| ≤ H * ENNReal.ofReal (5 * (T * K * B) ^ σ) := by
      have e : |f q - f q₀| = |f q - f q₀| / D * D := by field_simp
      rw [e, ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hDpos.le)]
      exact mul_le_mul' hratio (ENNReal.ofReal_le_ofReal hD5)
    calc ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f q₀| := hstep
      _ ≤ 1 + H * ENNReal.ofReal (5 * (T * K * B) ^ σ) := add_le_add le_rfl hdiff
      _ = 1 + ENNReal.ofReal (5 * (T * K * B) ^ σ) * H := by rw [mul_comm]

/-- The anchor step on the four-variable box at fixed `β`. -/
private theorem gm_anchor4 (T K σ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (hσ : 0 < σ)
    (f : ↥(timeSpaceBox T K) → ℝ)
    (h0 : ∀ hm : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ timeSpaceBox T K, f ⟨_, hm⟩ = 1)
    (q : ↥(timeSpaceBox T K)) :
    ENNReal.ofReal |f q| ≤
      1 + ENNReal.ofReal (4 * (T * K) ^ σ) * endpointHolderSeminorm σ σ (timeSpaceBox T K) f := by
  have hmem : ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ timeSpaceBox T K :=
    ⟨le_refl (0 : ℝ), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set H := endpointHolderSeminorm σ σ (timeSpaceBox T K) f with hH
  set q₀ : ↥(timeSpaceBox T K) := ⟨_, hmem⟩ with hq₀
  have hv0 : f q₀ = 1 := h0 hmem
  have hTM : T ≤ T * K := le_mul_of_one_le_right (by linarith) hK
  have hKM : K ≤ T * K := le_mul_of_one_le_left (by linarith) hT
  have htri : |f q| ≤ 1 + |f q - f q₀| := by
    rw [hv0]
    have := abs_sub_abs_le_abs_sub (f q) 1
    rw [abs_one] at this
    linarith
  have hstep : ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f q₀| := by
    calc ENNReal.ofReal |f q| ≤ ENNReal.ofReal (1 + |f q - f q₀|) :=
          ENNReal.ofReal_le_ofReal htri
      _ = 1 + ENNReal.ofReal |f q - f q₀| := by
          rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
  by_cases hq : q = q₀
  · have : ENNReal.ofReal |f q| ≤ 1 := by rw [hq, hv0, abs_one, ENNReal.ofReal_one]
    exact this.trans le_self_add
  · set D := |q.1.2.2.1 - q₀.1.2.2.1| ^ σ + |q.1.1 - q₀.1.1| ^ σ +
      |q.1.2.2.2 - q₀.1.2.2.2| ^ σ + |q.1.2.1 - q₀.1.2.1| ^ σ with hD
    have hratio : ENNReal.ofReal (|f q - f q₀| / D) ≤ H :=
      le_iSup_of_le q (le_iSup_of_le q₀ (le_iSup_of_le hq le_rfl))
    have hs := abs_le.2 q.2.2.1
    have ht := abs_le.2 q.2.2.2.1
    have hy := abs_le.2 q.2.2.2.2.1
    have hx := abs_le.2 q.2.2.2.2.2
    have hD4 : D ≤ 4 * (T * K) ^ σ := by
      have c1 : |q.1.2.2.1 - q₀.1.2.2.1| ≤ T * K := by
        change |q.1.2.2.1 - 0| ≤ T * K; rw [sub_zero]; linarith
      have c2 : |q.1.1 - q₀.1.1| ≤ T * K := by
        change |q.1.1 - 0| ≤ T * K; rw [sub_zero]; linarith
      have c3 : |q.1.2.2.2 - q₀.1.2.2.2| ≤ T * K := by
        change |q.1.2.2.2 - 0| ≤ T * K; rw [sub_zero]; linarith
      have c4 : |q.1.2.1 - q₀.1.2.1| ≤ T * K := by
        change |q.1.2.1 - 0| ≤ T * K; rw [sub_zero]; linarith
      have := Real.rpow_le_rpow (abs_nonneg _) c1 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c2 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c3 hσ.le
      have := Real.rpow_le_rpow (abs_nonneg _) c4 hσ.le
      linarith
    have hDpos : 0 < D := by
      have a1 := Real.rpow_nonneg (abs_nonneg (q.1.2.2.1 - q₀.1.2.2.1)) σ
      have a2 := Real.rpow_nonneg (abs_nonneg (q.1.1 - q₀.1.1)) σ
      have a3 := Real.rpow_nonneg (abs_nonneg (q.1.2.2.2 - q₀.1.2.2.2)) σ
      have a4 := Real.rpow_nonneg (abs_nonneg (q.1.2.1 - q₀.1.2.1)) σ
      by_contra hle
      replace hle := not_lt.mp hle
      have e1 : |q.1.2.2.1 - q₀.1.2.2.1| ^ σ = 0 := by linarith
      have e2 : |q.1.1 - q₀.1.1| ^ σ = 0 := by linarith
      have e3 : |q.1.2.2.2 - q₀.1.2.2.2| ^ σ = 0 := by linarith
      have e4 : |q.1.2.1 - q₀.1.2.1| ^ σ = 0 := by linarith
      rw [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq_zero, sub_eq_zero]
        at e1 e2 e3 e4
      apply hq
      apply Subtype.ext
      obtain ⟨⟨s, y, t, x⟩, hqm⟩ := q
      simp only at e1 e2 e3 e4
      simp only [hq₀, e1.1, e2.1, e3.1, e4.1]
    have hdiff : ENNReal.ofReal |f q - f q₀| ≤ H * ENNReal.ofReal (4 * (T * K) ^ σ) := by
      have e : |f q - f q₀| = |f q - f q₀| / D * D := by field_simp
      rw [e, ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hDpos.le)]
      exact mul_le_mul' hratio (ENNReal.ofReal_le_ofReal hD4)
    calc ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f q₀| := hstep
      _ ≤ 1 + H * ENNReal.ofReal (4 * (T * K) ^ σ) := add_le_add le_rfl hdiff
      _ = 1 + ENNReal.ofReal (4 * (T * K) ^ σ) * H := by rw [mul_comm]

/-- Integration of the anchor bound (`cor:growth`), with a moment factor `D ≥ 1`
absorbing the constant term. -/
private theorem gm_integrate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G H : Ω → ℝ≥0∞) {c p b : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p)
    (hb : 0 ≤ b) {D : ℝ≥0∞} (hD : 1 ≤ D)
    (hGH : ∀ᵐ ω ∂P, G ω ≤ (1 + ENNReal.ofReal c * H ω) ^ p)
    (hH : ∫⁻ ω, H ω ^ p ∂P ≤ ENNReal.ofReal b * D) :
    ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal (2 ^ (p - 1) * (1 + c ^ p * b)) * D := by
  have h2ne : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hcne : ENNReal.ofReal c ^ p ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hpt : ∀ᵐ ω ∂P, G ω ≤ (2 : ℝ≥0∞) ^ (p - 1) * (1 + ENNReal.ofReal c ^ p * H ω ^ p) := by
    filter_upwards [hGH] with ω hω
    calc G ω ≤ (1 + ENNReal.ofReal c * H ω) ^ p := hω
      _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * ((1 : ℝ≥0∞) ^ p + (ENNReal.ofReal c * H ω) ^ p) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = (2 : ℝ≥0∞) ^ (p - 1) * (1 + ENNReal.ofReal c ^ p * H ω ^ p) := by
          rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  have hcp : ENNReal.ofReal c ^ p = ENNReal.ofReal (c ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg hc (by linarith)
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) = ENNReal.ofReal (2 ^ (p - 1)) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith)]
  have hcp0 : 0 ≤ c ^ p := Real.rpow_nonneg hc p
  calc ∫⁻ ω, G ω ∂P
      ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ (p - 1) * (1 + ENNReal.ofReal c ^ p * H ω ^ p) ∂P :=
        lintegral_mono_ae hpt
    _ = (2 : ℝ≥0∞) ^ (p - 1) * (1 + ENNReal.ofReal c ^ p * ∫⁻ ω, H ω ^ p ∂P) := by
        rw [lintegral_const_mul' _ _ h2ne, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, one_mul, lintegral_const_mul' _ _ hcne]
    _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * (D + ENNReal.ofReal c ^ p * (ENNReal.ofReal b * D)) := by
        gcongr
    _ = ENNReal.ofReal (2 ^ (p - 1)) *
          ((1 + ENNReal.ofReal (c ^ p) * ENNReal.ofReal b) * D) := by
        rw [hcp, h2]
        ring
    _ = ENNReal.ofReal (2 ^ (p - 1) * (1 + c ^ p * b)) * D := by
        rw [← ENNReal.ofReal_mul hcp0, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (mul_nonneg hcp0 hb), ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]

/-- The real inequality closing the joint inverse display. -/
private theorem gm_real_joint (p T K B σ C₂ : ℝ) (hp : 1 ≤ p) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 2) (hC₂ : 0 < C₂) :
    2 ^ (p - 1) * (1 + (5 * (T * K * B) ^ σ) ^ p *
      (C₂ * Real.exp (C₂ * B ^ (2 * p) * T ^ (p / 2)) * K ^ (5 * p / 2))) ≤
      max (2 ^ (p - 1) * (1 + 2 * 5 ^ p * C₂)) (C₂ + 1) *
        Real.exp (max (2 ^ (p - 1) * (1 + 2 * 5 ^ p * C₂)) (C₂ + 1) * B ^ (2 * p) *
          T ^ (p / 2)) * K ^ (3 * p) := by
  set C := max (2 ^ (p - 1) * (1 + 2 * 5 ^ p * C₂)) (C₂ + 1) with hC
  have hTB : 1 ≤ T * B := one_le_mul_of_one_le_of_one_le hT hB
  have hTKB : 0 ≤ T * K * B := by nlinarith
  set X := B ^ (2 * p) * T ^ (p / 2) with hX
  have hB2p : 1 ≤ B ^ (2 * p) := Real.one_le_rpow hB (by linarith)
  have hTp2 : 1 ≤ T ^ (p / 2) := Real.one_le_rpow hT (by linarith)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hB2p hTp2
  have hK3 : 1 ≤ K ^ (3 * p) := Real.one_le_rpow hK (by linarith)
  have h2 : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h5p : 0 < (5 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
  -- `(5 (TKB)^σ)^p ≤ 5^p (TB)^p K^{p/2}`
  have h5 : (5 * (T * K * B) ^ σ) ^ p = 5 ^ p * ((T * B) ^ (σ * p) * K ^ (σ * p)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hTKB _), ← Real.rpow_mul hTKB,
      show T * K * B = (T * B) * K by ring,
      Real.mul_rpow (by linarith) (by linarith)]
  have hTBs : (T * B) ^ (σ * p) ≤ (T * B) ^ p :=
    Real.rpow_le_rpow_of_exponent_le hTB (by nlinarith)
  have hTBX : (T * B) ^ p ≤ X ^ 2 := by
    have e1 : X ^ 2 = B ^ (4 * p) * T ^ p := by
      rw [hX, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (T ^ (p / 2)),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
      push_cast
      ring_nf
    rw [e1, Real.mul_rpow (by linarith) (by linarith), mul_comm (T ^ p)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity)
  have hX2 : X ^ 2 ≤ 2 * Real.exp X := by
    have := Real.pow_div_factorial_le_exp X (by linarith) 2
    norm_num [Nat.factorial] at this
    linarith
  have hKs : K ^ (σ * p) * K ^ (5 * p / 2) ≤ K ^ (3 * p) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hK (by nlinarith)
  have key : (5 * (T * K * B) ^ σ) ^ p *
      (C₂ * Real.exp (C₂ * B ^ (2 * p) * T ^ (p / 2)) * K ^ (5 * p / 2)) ≤
      2 * 5 ^ p * C₂ * (Real.exp ((C₂ + 1) * X) * K ^ (3 * p)) := by
    have hE : Real.exp ((C₂ + 1) * X) = Real.exp (C₂ * X) * Real.exp X := by
      rw [← Real.exp_add]; ring_nf
    have hEC : Real.exp (C₂ * B ^ (2 * p) * T ^ (p / 2)) = Real.exp (C₂ * X) := by
      rw [hX, mul_assoc]
    rw [h5, hEC, hE]
    have hA : (T * B) ^ (σ * p) ≤ 2 * Real.exp X := (hTBs.trans hTBX).trans hX2
    have hKp : 0 ≤ K ^ (σ * p) := Real.rpow_nonneg (by linarith) _
    have hK52 : 0 ≤ K ^ (5 * p / 2) := Real.rpow_nonneg (by linarith) _
    have hEc : 0 ≤ Real.exp (C₂ * X) := (Real.exp_pos _).le
    calc 5 ^ p * ((T * B) ^ (σ * p) * K ^ (σ * p)) *
          (C₂ * Real.exp (C₂ * X) * K ^ (5 * p / 2))
        = 5 ^ p * C₂ * Real.exp (C₂ * X) * ((T * B) ^ (σ * p) *
            (K ^ (σ * p) * K ^ (5 * p / 2))) := by ring
      _ ≤ 5 ^ p * C₂ * Real.exp (C₂ * X) * ((2 * Real.exp X) * K ^ (3 * p)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hA hKs (by positivity) (by positivity)
      _ = 2 * 5 ^ p * C₂ * (Real.exp (C₂ * X) * Real.exp X * K ^ (3 * p)) := by ring
  have hEK : 1 ≤ Real.exp ((C₂ + 1) * X) * K ^ (3 * p) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hK3
  have hCa : 2 ^ (p - 1) * (1 + 2 * 5 ^ p * C₂) ≤ C := le_max_left _ _
  have hC1 : C₂ + 1 ≤ C := le_max_right _ _
  have hexp : Real.exp ((C₂ + 1) * X) ≤ Real.exp (C * X) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC1 (by linarith))
  have hEC' : Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) = Real.exp (C * X) := by
    rw [hX, mul_assoc]
  rw [hEC']
  calc 2 ^ (p - 1) * (1 + (5 * (T * K * B) ^ σ) ^ p *
        (C₂ * Real.exp (C₂ * B ^ (2 * p) * T ^ (p / 2)) * K ^ (5 * p / 2)))
      ≤ 2 ^ (p - 1) * ((1 + 2 * 5 ^ p * C₂) * (Real.exp ((C₂ + 1) * X) * K ^ (3 * p))) := by
        apply mul_le_mul_of_nonneg_left _ h2.le
        nlinarith
    _ = (2 ^ (p - 1) * (1 + 2 * 5 ^ p * C₂)) * Real.exp ((C₂ + 1) * X) * K ^ (3 * p) := by
        ring
    _ ≤ C * Real.exp (C * X) * K ^ (3 * p) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul hCa hexp (Real.exp_pos _).le (by linarith)

/-- The real inequality closing the two fixed-`β` displays. -/
private theorem gm_real_fixed (p T K σ C₂ a b : ℝ) (hp : 1 ≤ p) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 2) (hC₂ : 0 < C₂) (hba : b ≤ a) (ha : 1 ≤ a) :
    2 ^ (p - 1) * (1 + (4 * (T * K) ^ σ) ^ p * (C₂ * b * (T * K) ^ (5 * p / 2))) ≤
      2 ^ (p - 1) * (1 + 4 ^ p * C₂) * a * (T * K) ^ (3 * p) := by
  have hTK : 1 ≤ T * K := one_le_mul_of_one_le_of_one_le hT hK
  have h2 : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h4p : 0 < (4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : (4 * (T * K) ^ σ) ^ p = 4 ^ p * (T * K) ^ (σ * p) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by linarith) _),
      ← Real.rpow_mul (by linarith)]
  have hKs : (T * K) ^ (σ * p) * (T * K) ^ (5 * p / 2) ≤ (T * K) ^ (3 * p) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hTK (by nlinarith)
  have hTK3 : 1 ≤ (T * K) ^ (3 * p) := Real.one_le_rpow hTK (by linarith)
  have hs0 : 0 ≤ (T * K) ^ (σ * p) := Real.rpow_nonneg (by linarith) _
  have h520 : 0 ≤ (T * K) ^ (5 * p / 2) := Real.rpow_nonneg (by linarith) _
  rw [h4]
  have key : 4 ^ p * (T * K) ^ (σ * p) * (C₂ * b * (T * K) ^ (5 * p / 2)) ≤
      4 ^ p * C₂ * (a * (T * K) ^ (3 * p)) := by
    calc 4 ^ p * (T * K) ^ (σ * p) * (C₂ * b * (T * K) ^ (5 * p / 2))
        = 4 ^ p * C₂ * (b * ((T * K) ^ (σ * p) * (T * K) ^ (5 * p / 2))) := by ring
      _ ≤ 4 ^ p * C₂ * (a * (T * K) ^ (3 * p)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hba hKs (by positivity) (by linarith)
  have h1 : 1 ≤ a * (T * K) ^ (3 * p) := one_le_mul_of_one_le_of_one_le ha hTK3
  calc 2 ^ (p - 1) * (1 + 4 ^ p * (T * K) ^ (σ * p) * (C₂ * b * (T * K) ^ (5 * p / 2)))
      ≤ 2 ^ (p - 1) * ((1 + 4 ^ p * C₂) * (a * (T * K) ^ (3 * p))) := by
        apply mul_le_mul_of_nonneg_left _ h2.le
        nlinarith
    _ = 2 ^ (p - 1) * (1 + 4 ^ p * C₂) * a * (T * K) ^ (3 * p) := by ring

/-- The extended weight of order `−p` at a positive value is the `p`-th power of the real
reciprocal. -/
private theorem gm_weight_neg {z p : ℝ} (hz : 0 < z) (hp : 0 < p) :
    (if -p = 0 then (1 : ℝ≥0∞) else if -p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ (-p)) =
      ENNReal.ofReal |z⁻¹| ^ p := by
  split_ifs with h1 h2
  · exact absurd h1 (neg_ne_zero.2 hp.ne')
  · exact absurd h2.2 (not_le.2 hz)
  · rw [ENNReal.rpow_neg, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.2 hz.ne'),
      ENNReal.inv_rpow]

/-- The extended weight of positive order `p` is `|z|^p`. -/
private theorem gm_weight_pos {z p : ℝ} (hp : 0 < p) :
    (if p = 0 then (1 : ℝ≥0∞) else if p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ p) =
      ENNReal.ofReal |z| ^ p := by
  split_ifs with h1 h2
  · exact absurd h1 hp.ne'
  · exact absurd h2.1 (not_lt.2 hp.le)
  · rfl

/-- The four CDRP supremum moment bounds follow from the unit diagonal anchor
and the same-order Hölder estimates (`cor:growth`, amended E3). -/
theorem isRnField_sup_moment_le :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, p₀ ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T K B : ℝ, 1 < T → 1 < K → 1 < B →
        let w : ℝ → ℝ → ℝ≥0∞ := fun a z =>
          if a = 0 then 1 else if a < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ a
        let D : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a H b =>
          ⨆ (r : ℝ) (hr : r ∈ Set.Icc 0 H),
            ∫⁻ ω, w a (Z ω (⟨(0, 0, r, 0), hr.1⟩, b)) ∂P
        let S : ℝ → Ω → ℝ≥0∞ := fun a ω =>
          ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
            w a (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))
        let F : ℝ → ℝ → Ω → ℝ≥0∞ := fun a b ω =>
          ⨆ q : ↥(timeSpaceBox T K), w a (Z ω (⟨q.1, q.2.1⟩, b))
        (∫⁻ ω, S p ω ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ (3 * p)) ∧
        (∫⁻ ω, S (-p) ω ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ (2 * p) * T ^ (p / 2)) *
            K ^ (3 * p)) * (D (-8 * p) (2 * T) (2 * B)) ^ (1 / 4 : ℝ) ∧
        ∀ β : ℝ,
          (∫⁻ ω, F p β ω ∂P) ≤
            ENNReal.ofReal (C * (1 + |β|) ^ p * (T * K) ^ (3 * p)) * D p (2 * T) β ∧
          (∫⁻ ω, F (-p) β ω ∂P) ≤
            ENNReal.ofReal (C * (1 + |β|) ^ p * (T * K) ^ (3 * p)) *
              (D (-8 * p) (2 * T) β) ^ (1 / 4 : ℝ) *
              (D (2 * p) (2 * T) β) ^ (3 / 2 : ℝ) := by
  refine ⟨71, by norm_num, fun p hp => ?_⟩
  have hp70 : 70 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have h5p : 5 / p < 1 / 14 := by
    rw [div_lt_iff₀ hp0]; linarith
  have h5p0 : 0 < 5 / p := div_pos (by norm_num) hp0
  set σ := (1 / 14 - 5 / p) / 2 with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hσI : σ ∈ Set.Ioo 0 (1 / 14 - 5 / p) := ⟨hσ0, by rw [hσ]; linarith⟩
  have hσ1 : σ ≤ 1 / 2 := by rw [hσ]; linarith
  obtain ⟨C₁, hC₁, h₁⟩ := isRnField_sup_positive_moment_le.{u} p hp70
  obtain ⟨C₂, hC₂, h₂⟩ := isRnField_isotropic_moment_le.{u} p σ hp70 hσI
  set Ca := max (2 ^ (p - 1) * (1 + 2 * 5 ^ p * C₂)) (C₂ + 1) with hCa
  set Cb := 2 ^ (p - 1) * (1 + 4 ^ p * C₂) with hCb
  set C := max (max C₁ Ca) Cb with hC
  have hC₁C : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCaC : Ca ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCbC : Cb ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le hC₁ hC₁C
  refine ⟨C, hCpos, ?_⟩
  intro Ω _ P _ W hW Z hZ T K B hT hK hB w D S F
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  have hdiag : ∀ β : ℝ, ∀ᵐ ω ∂P, Z ω (⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, β) = 1 := by
    intro β
    obtain ⟨-, I, -, hI⟩ := hZ
    exact (hI 0 0 0 0 β le_rfl).2.1 rfl
  obtain ⟨hI1, hI2⟩ := h₂ Ω P W hW Z hZ T K B hT hK hB
  have hT2 : (0 : ℝ) ≤ 2 * T := by linarith
  have hTK0 : 0 ≤ T * K := mul_nonneg (by linarith) (by linarith)
  have hTKB : 0 ≤ T * K * B := mul_nonneg hTK0 (by linarith)
  -- monotonicity of the bounds in the constant
  have hmonoE : ∀ (U V Y c c' : ℝ), 0 ≤ U → 0 ≤ V → 0 ≤ Y → 0 ≤ c → c ≤ c' →
      c * Real.exp (c * U * V) * Y ≤ c' * Real.exp (c' * U * V) * Y := by
    intro U V Y c c' hU hV hY hc hcc
    apply mul_le_mul_of_nonneg_right _ hY
    refine mul_le_mul hcc (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hU) hV
  refine ⟨?_, ?_, fun β => ⟨?_, ?_⟩⟩
  · -- display 1: `hg_sup_first`
    have e : ∀ ω, S p ω = ⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
        ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ p := fun ω =>
      iSup_congr fun q => gm_weight_pos hp0
    rw [lintegral_congr e]
    refine (h₁ Ω P W hW Z hZ T K B hT hK hB).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hmonoE _ _ _ _ _ (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _) hC₁.le hC₁C
  · -- display 2: the reciprocal, jointly in `β`
    have hD1 : 1 ≤ D (-8 * p) (2 * T) (2 * B) :=
      rnField_moment_envelope_one_le_of_diagonal P Z (-8 * p) (2 * T) (2 * B) hT2 (hdiag (2 * B))
    have hD14 : 1 ≤ D (-8 * p) (2 * T) (2 * B) ^ (1 / 4 : ℝ) :=
      ENNReal.one_le_rpow hD1 (by norm_num)
    have hG : ∀ᵐ ω ∂P, S (-p) ω ≤ (1 + ENNReal.ofReal (5 * (T * K * B) ^ σ) *
        endpointInverseTemperatureHolderSeminorm σ σ σ (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
          (fun q => (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))⁻¹)) ^ p := by
      filter_upwards [hpos, hdiag 0] with ω hω h0
      refine iSup_le fun q => ?_
      have hzq := hω q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2.1.1
      change (if -p = 0 then (1 : ℝ≥0∞) else if -p < 0 ∧ Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2) ≤ 0
        then ∞ else ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ (-p)) ≤ _
      rw [gm_weight_neg hzq hp0]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      refine gm_anchor5 T K B σ hT.le hK.le hB.le hσ0
        (fun q => (Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))⁻¹) (fun hm => ?_) q
      change (Z ω (⟨(0, 0, 0, 0), _⟩, 0))⁻¹ = 1
      rw [h0, inv_one]
    have hb0 : 0 ≤ C₂ * Real.exp (C₂ * B ^ (2 * p) * T ^ (p / 2)) * K ^ (5 * p / 2) :=
      mul_nonneg (mul_nonneg hC₂.le (Real.exp_pos _).le) (Real.rpow_nonneg (by linarith) _)
    have hc0 : 0 ≤ 5 * (T * K * B) ^ σ := mul_nonneg (by norm_num) (Real.rpow_nonneg hTKB _)
    refine (gm_integrate P _ _ hc0 hp1 hb0 hD14 hG hI1).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine (gm_real_joint p T K B σ C₂ hp1 hT.le hK.le hB.le hσ0 hσ1 hC₂).trans ?_
    exact hmonoE _ _ _ _ _ (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _) (le_trans (by positivity) (le_max_right _ _)) hCaC
  · -- display 3: fixed `β`
    have hD1 : 1 ≤ D p (2 * T) β :=
      rnField_moment_envelope_one_le_of_diagonal P Z p (2 * T) β hT2 (hdiag β)
    have hG : ∀ᵐ ω ∂P, F p β ω ≤ (1 + ENNReal.ofReal (4 * (T * K) ^ σ) *
        endpointHolderSeminorm σ σ (timeSpaceBox T K) (fun a => Z ω (⟨a.1, a.2.1⟩, β))) ^ p := by
      filter_upwards [hdiag β] with ω h0
      refine iSup_le fun q => ?_
      change (if p = 0 then (1 : ℝ≥0∞) else if p < 0 ∧ Z ω (⟨q.1, q.2.1⟩, β) ≤ 0
        then ∞ else ENNReal.ofReal |Z ω (⟨q.1, q.2.1⟩, β)| ^ p) ≤ _
      rw [gm_weight_pos hp0]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      exact gm_anchor4 T K σ hT.le hK.le hσ0 (fun a => Z ω (⟨a.1, a.2.1⟩, β))
        (fun hm => h0) q
    have hb0 : 0 ≤ C₂ * |β| ^ p * (T * K) ^ (5 * p / 2) :=
      mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg (abs_nonneg _) _))
        (Real.rpow_nonneg hTK0 _)
    have hc0 : 0 ≤ 4 * (T * K) ^ σ := mul_nonneg (by norm_num) (Real.rpow_nonneg hTK0 _)
    refine (gm_integrate P _ _ hc0 hp1 hb0 hD1 hG (hI2 β).1).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hβa : |β| ^ p ≤ (1 + |β|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp0.le
    have hβ1 : 1 ≤ (1 + |β|) ^ p := Real.one_le_rpow (by linarith [abs_nonneg β]) hp0.le
    have := gm_real_fixed p T K σ C₂ ((1 + |β|) ^ p) (|β| ^ p) hp1 hT.le hK.le hσ0 hσ1 hC₂
      hβa hβ1
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hTK0 _)
    exact mul_le_mul_of_nonneg_right hCbC (by linarith)
  · -- display 4: fixed `β`, reciprocal
    have hDa : 1 ≤ D (-8 * p) (2 * T) β :=
      rnField_moment_envelope_one_le_of_diagonal P Z (-8 * p) (2 * T) β hT2 (hdiag β)
    have hDb : 1 ≤ D (2 * p) (2 * T) β :=
      rnField_moment_envelope_one_le_of_diagonal P Z (2 * p) (2 * T) β hT2 (hdiag β)
    have hD1 : 1 ≤ D (-8 * p) (2 * T) β ^ (1 / 4 : ℝ) * D (2 * p) (2 * T) β ^ (3 / 2 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (ENNReal.one_le_rpow hDa (by norm_num))
        (ENNReal.one_le_rpow hDb (by norm_num))
    have hG : ∀ᵐ ω ∂P, F (-p) β ω ≤ (1 + ENNReal.ofReal (4 * (T * K) ^ σ) *
        endpointHolderSeminorm σ σ (timeSpaceBox T K) (fun a => (Z ω (⟨a.1, a.2.1⟩, β))⁻¹)) ^ p := by
      filter_upwards [hpos, hdiag β] with ω hω h0
      refine iSup_le fun q => ?_
      have hzq := hω q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 β q.2.1
      change (if -p = 0 then (1 : ℝ≥0∞) else if -p < 0 ∧ Z ω (⟨q.1, q.2.1⟩, β) ≤ 0
        then ∞ else ENNReal.ofReal |Z ω (⟨q.1, q.2.1⟩, β)| ^ (-p)) ≤ _
      rw [gm_weight_neg hzq hp0]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      refine gm_anchor4 T K σ hT.le hK.le hσ0 (fun a => (Z ω (⟨a.1, a.2.1⟩, β))⁻¹)
        (fun hm => ?_) q
      change (Z ω (⟨(0, 0, 0, 0), _⟩, β))⁻¹ = 1
      rw [h0, inv_one]
    have hb0 : 0 ≤ C₂ * (1 + |β|) ^ p * (T * K) ^ (5 * p / 2) :=
      mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg (by linarith [abs_nonneg β]) _))
        (Real.rpow_nonneg hTK0 _)
    have hc0 : 0 ≤ 4 * (T * K) ^ σ := mul_nonneg (by norm_num) (Real.rpow_nonneg hTK0 _)
    have hI := (hI2 β).2
    rw [mul_assoc (ENNReal.ofReal _)] at hI
    rw [mul_assoc (ENNReal.ofReal _)]
    refine (gm_integrate P _ _ hc0 hp1 hb0 hD1 hG hI).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hβ1 : 1 ≤ (1 + |β|) ^ p := Real.one_le_rpow (by linarith [abs_nonneg β]) hp0.le
    have := gm_real_fixed p T K σ C₂ ((1 + |β|) ^ p) ((1 + |β|) ^ p) hp1 hT.le hK.le hσ0 hσ1
      hC₂ le_rfl hβ1
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hTK0 _)
    exact mul_le_mul_of_nonneg_right hCbC (by linarith)

end GreensCDRP
end
