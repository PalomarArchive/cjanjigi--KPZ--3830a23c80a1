module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.RnFieldHolder
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Filter
open scoped ENNReal Topology

public section
namespace GreensCDRP
universe u

private theorem abs_rpow_le_of (c R M γ : ℝ) (hc : |c| ≤ R) (hRM : R ≤ M) (hM : 1 ≤ M) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) : |c| ^ γ ≤ M := by
  have h1 : |c| ^ γ ≤ (max 1 |c|) ^ γ := Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hγ0
  have h2 : (max 1 |c|) ^ γ ≤ (max 1 |c|) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hγ1
  rw [Real.rpow_one] at h2
  have h3 : max 1 |c| ≤ M := max_le hM (hc.trans hRM)
  linarith

/-- The deterministic step of lines 1078–1080 at one realization. -/
private theorem sup_step (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (T K B γ : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h0 : z (⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, 0) = 1)
    (q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B)) :
    ENNReal.ofReal |z (⟨q.1.1, q.2.1.1⟩, q.1.2)| ≤
      1 + ENNReal.ofReal (5 * (T * K * B)) *
        endpointInverseTemperatureHolderSeminorm γ γ γ (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
          (fun q => z (⟨q.1.1, q.2.1.1⟩, q.1.2)) := by
  have hmem : (((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈
      timeSpaceBox T K ×ˢ Set.Icc (-B) B :=
    ⟨⟨le_refl (0 : ℝ), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩⟩
  set f : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) → ℝ :=
    fun q => z (⟨q.1.1, q.2.1.1⟩, q.1.2) with hf
  set H := endpointInverseTemperatureHolderSeminorm γ γ γ (timeSpaceBox T K ×ˢ Set.Icc (-B) B) f with hH
  set q₀ : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B) := ⟨_, hmem⟩ with hq₀
  have hv0 : f q₀ = 1 := h0
  have hM1 : 1 ≤ T * K * B := by
    have : 1 ≤ T * K := one_le_mul_of_one_le_of_one_le hT hK
    exact one_le_mul_of_one_le_of_one_le this hB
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
  · set D := |q.1.1.2.2.1 - q₀.1.1.2.2.1| ^ γ + |q.1.1.1 - q₀.1.1.1| ^ γ +
      |q.1.1.2.2.2 - q₀.1.1.2.2.2| ^ γ + |q.1.1.2.1 - q₀.1.1.2.1| ^ γ +
      |q.1.2 - q₀.1.2| ^ γ with hD
    have hratio : ENNReal.ofReal (|f q - f q₀| / D) ≤ H :=
      le_iSup_of_le q (le_iSup_of_le q₀ (le_iSup_of_le hq le_rfl))
    have e0 : q₀.1.1.2.2.1 = 0 ∧ q₀.1.1.1 = 0 ∧ q₀.1.1.2.2.2 = 0 ∧ q₀.1.1.2.1 = 0 ∧
        q₀.1.2 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hs := abs_le.2 q.2.1.2.1
    have ht := abs_le.2 q.2.1.2.2.1
    have hy := abs_le.2 q.2.1.2.2.2.1
    have hx := abs_le.2 q.2.1.2.2.2.2
    have hb := abs_le.2 q.2.2
    have hD5 : D ≤ 5 * (T * K * B) := by
      have c1 : |q.1.1.2.2.1 - q₀.1.1.2.2.1| ≤ T := by
        change |q.1.1.2.2.1 - 0| ≤ T; rw [sub_zero]; exact ht
      have c2 : |q.1.1.1 - q₀.1.1.1| ≤ T := by
        change |q.1.1.1 - 0| ≤ T; rw [sub_zero]; exact hs
      have c3 : |q.1.1.2.2.2 - q₀.1.1.2.2.2| ≤ K := by
        change |q.1.1.2.2.2 - 0| ≤ K; rw [sub_zero]; exact hx
      have c4 : |q.1.1.2.1 - q₀.1.1.2.1| ≤ K := by
        change |q.1.1.2.1 - 0| ≤ K; rw [sub_zero]; exact hy
      have c5 : |q.1.2 - q₀.1.2| ≤ B := by
        change |q.1.2 - 0| ≤ B; rw [sub_zero]; exact hb
      have := abs_rpow_le_of _ _ _ γ c1 hTM hM1 hγ0.le hγ1
      have := abs_rpow_le_of _ _ _ γ c2 hTM hM1 hγ0.le hγ1
      have := abs_rpow_le_of _ _ _ γ c3 hKM hM1 hγ0.le hγ1
      have := abs_rpow_le_of _ _ _ γ c4 hKM hM1 hγ0.le hγ1
      have := abs_rpow_le_of _ _ _ γ c5 hBM hM1 hγ0.le hγ1
      linarith
    have hDpos : 0 < D := by
      have a1 := Real.rpow_nonneg (abs_nonneg (q.1.1.2.2.1 - q₀.1.1.2.2.1)) γ
      have a2 := Real.rpow_nonneg (abs_nonneg (q.1.1.1 - q₀.1.1.1)) γ
      have a3 := Real.rpow_nonneg (abs_nonneg (q.1.1.2.2.2 - q₀.1.1.2.2.2)) γ
      have a4 := Real.rpow_nonneg (abs_nonneg (q.1.1.2.1 - q₀.1.1.2.1)) γ
      have a5 := Real.rpow_nonneg (abs_nonneg (q.1.2 - q₀.1.2)) γ
      by_contra hle
      replace hle := not_lt.mp hle
      have e1 : |q.1.1.2.2.1 - q₀.1.1.2.2.1| ^ γ = 0 := by linarith
      have e2 : |q.1.1.1 - q₀.1.1.1| ^ γ = 0 := by linarith
      have e3 : |q.1.1.2.2.2 - q₀.1.1.2.2.2| ^ γ = 0 := by linarith
      have e4 : |q.1.1.2.1 - q₀.1.1.2.1| ^ γ = 0 := by linarith
      have e5 : |q.1.2 - q₀.1.2| ^ γ = 0 := by linarith
      rw [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq_zero, sub_eq_zero]
        at e1 e2 e3 e4 e5
      apply hq
      apply Subtype.ext
      obtain ⟨⟨⟨s, y, t, x⟩, b⟩, hqm⟩ := q
      simp only at e1 e2 e3 e4 e5
      simp only [hq₀, e1.1, e2.1, e3.1, e4.1, e5.1]
    have hdiff : ENNReal.ofReal |f q - f q₀| ≤ H * ENNReal.ofReal (5 * (T * K * B)) := by
      have e : |f q - f q₀| = |f q - f q₀| / D * D := by field_simp
      rw [e, ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hDpos.le)]
      exact mul_le_mul' hratio (ENNReal.ofReal_le_ofReal hD5)
    calc ENNReal.ofReal |f q| ≤ 1 + ENNReal.ofReal |f q - f q₀| := hstep
      _ ≤ 1 + H * ENNReal.ofReal (5 * (T * K * B)) := add_le_add le_rfl hdiff
      _ = 1 + ENNReal.ofReal (5 * (T * K * B)) * H := by rw [mul_comm]

/-- The real inequality closing lines 1080–1082. -/
private theorem final_real (p T K B C₁ : ℝ) (hp : 1 ≤ p) (hT : 1 ≤ T) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hC₁ : 0 < C₁) :
    2 ^ (p - 1) * (1 + (5 * (T * K * B)) ^ p *
      (C₁ * Real.exp (C₁ * B ^ p * T ^ (p / 4)) * K ^ p)) ≤
      max (2 ^ (p - 1) * (1 + 24 * 5 ^ p * C₁)) (C₁ + 1) *
        Real.exp (max (2 ^ (p - 1) * (1 + 24 * 5 ^ p * C₁)) (C₁ + 1) * B ^ p * T ^ (p / 4)) *
          K ^ (3 * p) := by
  set C := max (2 ^ (p - 1) * (1 + 24 * 5 ^ p * C₁)) (C₁ + 1) with hC
  have hTp : 1 ≤ T ^ (p / 4) := Real.one_le_rpow hT (by linarith)
  have hBp : 1 ≤ B ^ p := Real.one_le_rpow hB (by linarith)
  have hKp : 1 ≤ K ^ p := Real.one_le_rpow hK (by linarith)
  have hK3 : 1 ≤ K ^ (3 * p) := Real.one_le_rpow hK (by linarith)
  have hTP : 1 ≤ T ^ p := Real.one_le_rpow hT (by linarith)
  have h2 : 0 < (2 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h5p : 0 < (5 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) _
  set X := B ^ p * T ^ (p / 4) with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hBp hTp
  have h5 : (5 * (T * K * B)) ^ p = 5 ^ p * (T ^ p * B ^ p) * K ^ p := by
    have hTK0 : 0 ≤ T * K := mul_nonneg (by linarith) (by linarith)
    have hTKB0 : 0 ≤ T * K * B := mul_nonneg hTK0 (by linarith)
    rw [Real.mul_rpow (by norm_num) hTKB0, Real.mul_rpow hTK0 (by linarith),
      Real.mul_rpow (by linarith) (by linarith)]
    ring
  have hTB : T ^ p * B ^ p ≤ X ^ 4 := by
    have e1 : (T ^ (p / 4)) ^ 4 = T ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1
      push_cast
      ring
    have e2 : B ^ p ≤ (B ^ p) ^ 4 := le_self_pow₀ hBp (by norm_num)
    calc T ^ p * B ^ p ≤ T ^ p * (B ^ p) ^ 4 := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = X ^ 4 := by rw [hX, mul_pow, e1]; ring
  have hX4 : X ^ 4 ≤ 24 * Real.exp X := by
    have := Real.pow_div_factorial_le_exp X (by linarith) 4
    have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24] at this
    linarith
  have hKK : K ^ p * K ^ p ≤ K ^ (3 * p) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have hE : Real.exp (C₁ * B ^ p * T ^ (p / 4)) = Real.exp (C₁ * X) := by rw [hX, mul_assoc]
  have hEC : Real.exp (C * B ^ p * T ^ (p / 4)) = Real.exp (C * X) := by rw [hX, mul_assoc]
  rw [hE, hEC, h5]
  have key : (T ^ p * B ^ p) * (K ^ p * K ^ p) ≤ (24 * Real.exp X) * K ^ (3 * p) :=
    mul_le_mul (hTB.trans hX4) hKK (by nlinarith) (by positivity)
  have hcoef : 0 ≤ 5 ^ p * C₁ * Real.exp (C₁ * X) := by positivity
  have step1 : 5 ^ p * (T ^ p * B ^ p) * K ^ p * (C₁ * Real.exp (C₁ * X) * K ^ p) ≤
      24 * 5 ^ p * C₁ * (Real.exp ((C₁ + 1) * X) * K ^ (3 * p)) := by
    have := mul_le_mul_of_nonneg_left key hcoef
    have e : Real.exp ((C₁ + 1) * X) = Real.exp (C₁ * X) * Real.exp X := by
      rw [← Real.exp_add]; ring_nf
    calc 5 ^ p * (T ^ p * B ^ p) * K ^ p * (C₁ * Real.exp (C₁ * X) * K ^ p)
        = 5 ^ p * C₁ * Real.exp (C₁ * X) * ((T ^ p * B ^ p) * (K ^ p * K ^ p)) := by ring
      _ ≤ 5 ^ p * C₁ * Real.exp (C₁ * X) * ((24 * Real.exp X) * K ^ (3 * p)) := this
      _ = 24 * 5 ^ p * C₁ * (Real.exp ((C₁ + 1) * X) * K ^ (3 * p)) := by rw [e]; ring
  have hEK : 1 ≤ Real.exp ((C₁ + 1) * X) * K ^ (3 * p) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hK3
  have hA : 2 ^ (p - 1) * (1 + 24 * 5 ^ p * C₁) ≤ C := le_max_left _ _
  have hC1 : C₁ + 1 ≤ C := le_max_right _ _
  have hexp : Real.exp ((C₁ + 1) * X) ≤ Real.exp (C * X) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hC1 (by linarith))
  have hu : 1 + 24 * 5 ^ p * C₁ * (Real.exp ((C₁ + 1) * X) * K ^ (3 * p)) ≤
      (1 + 24 * 5 ^ p * C₁) * (Real.exp ((C₁ + 1) * X) * K ^ (3 * p)) := by
    have e : (1 + 24 * 5 ^ p * C₁) * (Real.exp ((C₁ + 1) * X) * K ^ (3 * p)) =
        Real.exp ((C₁ + 1) * X) * K ^ (3 * p) +
          24 * 5 ^ p * C₁ * (Real.exp ((C₁ + 1) * X) * K ^ (3 * p)) := by ring
    rw [e]; linarith
  calc 2 ^ (p - 1) * (1 + 5 ^ p * (T ^ p * B ^ p) * K ^ p * (C₁ * Real.exp (C₁ * X) * K ^ p))
      ≤ 2 ^ (p - 1) * ((1 + 24 * 5 ^ p * C₁) * (Real.exp ((C₁ + 1) * X) * K ^ (3 * p))) := by
        apply mul_le_mul_of_nonneg_left _ h2.le
        linarith
    _ = (2 ^ (p - 1) * (1 + 24 * 5 ^ p * C₁)) * Real.exp ((C₁ + 1) * X) * K ^ (3 * p) := by
        ring
    _ ≤ C * Real.exp (C * X) * K ^ (3 * p) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul hA hexp (Real.exp_pos _).le (by linarith)

/-- GM's first display from the frozen RN1, for every `p > 70`. -/
theorem isRnField_sup_positive_moment_le :
    ∀ p : ℝ, 70 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ T K B : ℝ, 1 < T → 1 < K → 1 < B →
        (∫⁻ ω, (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
            ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ p) ∂P) ≤
          ENNReal.ofReal (C * Real.exp (C * B ^ p * T ^ (p / 4)) * K ^ (3 * p)) := by
  intro p hp
  have h5p : 5 / p < 1 / 14 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  set γ₀ := (1 / 14 - 5 / p) / 2 with hγ₀
  have hγ₀pos : 0 < γ₀ := by rw [hγ₀]; linarith
  have hγ₀a : γ₀ ∈ Set.Ioo 0 (1 / 14 - 5 / p) := ⟨hγ₀pos, by rw [hγ₀]; linarith⟩
  have hγ₀b : γ₀ ∈ Set.Ioo 0 (1 / 2 - 5 / p) := ⟨hγ₀pos, by rw [hγ₀]; linarith⟩
  have hγ₀c : γ₀ ∈ Set.Ioo 0 (1 - 5 / p) := ⟨hγ₀pos, by rw [hγ₀]; linarith⟩
  have h5p0 : 0 < 5 / p := div_pos (by norm_num) (by linarith)
  have hγ₀1 : γ₀ ≤ 1 := by rw [hγ₀]; linarith
  obtain ⟨C₁, hC₁, h₁⟩ := isRnField_holder_moment_le p γ₀ γ₀ γ₀ hp hγ₀a hγ₀b hγ₀c
  refine ⟨max (2 ^ (p - 1) * (1 + 24 * 5 ^ p * C₁)) (C₁ + 1),
    lt_max_of_lt_right (by linarith), fun Ω _ P _ W hW Z hZ T K B hT hK hB => ?_⟩
  have h0 : ∀ᵐ ω ∂P, Z ω (⟨(0, 0, 0, 0), le_refl (0 : ℝ)⟩, 0) = 1 := by
    obtain ⟨-, I, -, hI⟩ := hZ
    exact (hI 0 0 0 0 0 le_rfl).2.1 rfl
  set c := ENNReal.ofReal (5 * (T * K * B)) with hc
  set H : Ω → ℝ≥0∞ := fun ω => endpointInverseTemperatureHolderSeminorm γ₀ γ₀ γ₀ (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
    (fun q => Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)) with hH
  have hpt : ∀ᵐ ω ∂P, (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
      ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ p) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (1 + c ^ p * H ω ^ p) := by
    filter_upwards [h0] with ω hω
    refine iSup_le fun q => ?_
    have hq := sup_step (Z ω) T K B γ₀ hT.le hK.le hB.le hγ₀pos hγ₀1 hω q
    calc ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ p ≤ (1 + c * H ω) ^ p :=
          ENNReal.rpow_le_rpow hq (by linarith)
      _ ≤ (2 : ℝ≥0∞) ^ (p - 1) * ((1 : ℝ≥0∞) ^ p + (c * H ω) ^ p) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith)
      _ = (2 : ℝ≥0∞) ^ (p - 1) * (1 + c ^ p * H ω ^ p) := by
          rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  have h2ne : (2 : ℝ≥0∞) ^ (p - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hcne : c ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hT0 : 0 ≤ 5 * (T * K * B) := by
    have : 0 ≤ T * K := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ T * K * B := mul_nonneg this (by linarith)
    linarith
  have hA0 : 0 ≤ C₁ * Real.exp (C₁ * B ^ p * T ^ (p / 4)) * K ^ p :=
    mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) (Real.rpow_nonneg (by linarith) _)
  calc (∫⁻ ω, (⨆ q : ↥(timeSpaceBox T K ×ˢ Set.Icc (-B) B),
          ENNReal.ofReal |Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)| ^ p) ∂P)
      ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ (p - 1) * (1 + c ^ p * H ω ^ p) ∂P := lintegral_mono_ae hpt
    _ = (2 : ℝ≥0∞) ^ (p - 1) * (1 + c ^ p * ∫⁻ ω, H ω ^ p ∂P) := by
        rw [lintegral_const_mul' _ _ h2ne, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, one_mul, lintegral_const_mul' _ _ hcne]
    _ ≤ (2 : ℝ≥0∞) ^ (p - 1) *
          (1 + c ^ p * ENNReal.ofReal (C₁ * Real.exp (C₁ * B ^ p * T ^ (p / 4)) * K ^ p)) := by
        gcongr
        exact h₁ Ω P W hW Z hZ T K B hT.le hK.le hB.le
    _ ≤ _ := by
        rw [hc, ← ENNReal.ofReal_ofNat 2,
          ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith : (0 : ℝ) ≤ p - 1),
          ENNReal.ofReal_rpow_of_nonneg hT0 (by linarith : (0 : ℝ) ≤ p),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hT0 _), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (mul_nonneg (Real.rpow_nonneg hT0 _) hA0),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        exact ENNReal.ofReal_le_ofReal
          (final_real p T K B C₁ (by linarith) hT.le hK.le hB.le hC₁)


end GreensCDRP
end
