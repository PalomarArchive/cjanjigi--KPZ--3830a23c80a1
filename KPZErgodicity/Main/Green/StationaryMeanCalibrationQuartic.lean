module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationWickFour
public import KPZErgodicity.Main.Green.StationaryMeanCalibrationTaylor

@[expose] public section

/-! # Quartic Brownian calibration coefficient

Source: `SHE`, `lm:stat`, lane B repair item 2, and the route B referee
report, §4. All spatial moments use the original centered rate-one
Brownian law and have no factorial normalization.
-/

open MeasureTheory

namespace KPZErgodicity.StationaryMean

local notation "w" => calibrationDensity 1
local notation "k" => PathLaws.twoSidedBrownianCovariance
local notation "b" => (fun (j : ℕ) (B : C(ℝ, ℝ)) => ∫ x, w x * B x ^ j)

private theorem density_nonneg (x : ℝ) : 0 ≤ w x := by
  unfold calibrationDensity
  positivity

private theorem covariance_bounds (x y : ℝ) : 0 ≤ k x y ∧ k x y ≤ |x| := by
  have h₁ := abs_sub x y
  have h₂ := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at h₂
  unfold PathLaws.twoSidedBrownianCovariance
  constructor <;> linarith only [h₁, h₂]

private theorem covariance_pair_integral :
    Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 * k p.1 p.2)
      (volume.prod volume) ∧
    (∫ p : ℝ × ℝ, w p.1 * w p.2 * k p.1 p.2 ∂volume.prod volume) = 1 / 4 := by
  -- Absolute first moments dominate the covariance before spatial Fubini.
  have hi : Integrable (fun p : ℝ × ℝ => w p.1 * w p.2 * k p.1 p.2)
      (volume.prod volume) := by
    apply ((calibrationDensity_abs_moment 1 (by norm_num)).1.mul_prod
      (calibrationDensity_mass 1 (by norm_num)).1).mono'
      (by unfold calibrationDensity PathLaws.twoSidedBrownianCovariance; fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (mul_nonneg
      (mul_nonneg (density_nonneg _) (density_nonneg _)) (covariance_bounds _ _).1)]
    calc
      _ ≤ w p.1 * w p.2 * |p.1| :=
        mul_le_mul_of_nonneg_left (covariance_bounds _ _).2
          (mul_nonneg (density_nonneg _) (density_nonneg _))
      _ = _ := by ring
  refine ⟨hi, ?_⟩
  rw [integral_prod_symm _ hi]
  have hinner (y : ℝ) : (∫ x, w x * w y * k x y) =
      w y * (∫ x, w x * k x y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  simp_rw [hinner]
  exact calibration_wick_covariance.2.2

/-- The fourth power of the first unscaled spatial Brownian moment has
expectation three sixteenths, with integrability; `SHE`, `lm:stat`, lane B
repair item 2, route B referee report, §4. -/
theorem brownian_calibration_b1_fourth
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    Integrable (fun B => b 1 B ^ 4) BM ∧ (∫ B, b 1 B ^ 4 ∂BM) = 3 / 16 := by
  let μ : Measure (ℝ × ℝ) := volume.prod volume
  let ρ := μ.prod μ
  let v (p : (ℝ × ℝ) × (ℝ × ℝ)) := w p.1.1 * w p.1.2 * w p.2.1 * w p.2.2
  have hv (p) : 0 ≤ v p := mul_nonneg (mul_nonneg
    (mul_nonneg (density_nonneg _) (density_nonneg _)) (density_nonneg _)) (density_nonneg _)
  -- Each squared-time bound uses one second moment and three masses.
  have hm := (calibrationDensity_mass 1 (by norm_num)).1
  have hs := (calibrationDensity_sq_moment 1 (by norm_num)).1
  have h₁ : Integrable (fun p => v p * |p.1.1| ^ 2) ρ := by
    convert (hs.mul_prod hm).mul_prod (hm.mul_prod hm) using 1
    ext p
    dsimp only [v]
    ring
  have h₂ : Integrable (fun p => v p * |p.1.2| ^ 2) ρ := by
    convert (hm.mul_prod hs).mul_prod (hm.mul_prod hm) using 1
    ext p
    dsimp only [v]
    ring
  have h₃ : Integrable (fun p => v p * |p.2.1| ^ 2) ρ := by
    convert (hm.mul_prod hm).mul_prod (hs.mul_prod hm) using 1
    ext p
    dsimp only [v]
    ring
  have h₄ : Integrable (fun p => v p * |p.2.2| ^ 2) ρ := by
    convert (hm.mul_prod hm).mul_prod (hm.mul_prod hs) using 1
    ext p
    dsimp only [v]
    ring
  have hdom : Integrable (fun p => v p *
      (|p.1.1| ^ 2 + |p.1.2| ^ 2 + |p.2.1| ^ 2 + |p.2.2| ^ 2)) ρ := by
    convert ((h₁.fun_add h₂).fun_add h₃).fun_add h₄ using 1
    ext p
    ring
  obtain ⟨_, hi, _, he⟩ := brownian_weighted_four_fubini ρ BM hBM
    ![(fun p => p.1.1), (fun p => p.1.2), (fun p => p.2.1), (fun p => p.2.2)]
    (by intro i; fin_cases i <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> fun_prop)
    v (by dsimp only [v]; unfold calibrationDensity; fun_prop) hv hdom
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hi he
  -- Retain the common spatial domain when identifying the fourfold integral.
  have hread : (fun B : C(ℝ, ℝ) => ∫ p, v p *
      (B p.1.1 * B p.1.2 * B p.2.1 * B p.2.2) ∂ρ) =ᵐ[BM]
      (fun B => b 1 B ^ 4) := by
    filter_upwards [brownian_calibration_spatial_moments BM hBM] with B hB
    have hlin : Integrable (fun x => w x * B x) := by
      simpa only [pow_one] using hB 1 (by norm_num)
    have hpair := hlin.mul_prod hlin
    have hpair_eq : (∫ p : ℝ × ℝ, (w p.1 * B p.1) * (w p.2 * B p.2) ∂μ) =
        (∫ x, w x * B x) ^ 2 := by
      rw [integral_prod _ hpair]
      simp only [integral_const_mul, integral_mul_const, pow_two]
    calc
      _ = (∫ p : ℝ × ℝ, (w p.1 * B p.1) * (w p.2 * B p.2) ∂μ) *
          (∫ p : ℝ × ℝ, (w p.1 * B p.1) * (w p.2 * B p.2) ∂μ) := by
        rw [← integral_prod_mul]
        apply integral_congr_ae
        filter_upwards [] with p
        dsimp only [v]
        ring
      _ = b 1 B ^ 4 := by rw [hpair_eq]; simp only [pow_one]; ring
  have hiB := hi.congr hread
  refine ⟨hiB, (integral_congr_ae hread).symm.trans (he.trans ?_)⟩
  -- The first pairing is a product of two integrable covariance pairs.
  let F (p : ℝ × ℝ) := w p.1 * w p.2 * k p.1 p.2
  let G (p : (ℝ × ℝ) × (ℝ × ℝ)) := F p.1 * F p.2
  have hiG : Integrable G ρ := covariance_pair_integral.1.mul_prod covariance_pair_integral.1
  have heG : (∫ p, G p ∂ρ) = 1 / 16 := by
    rw [integral_prod_mul, covariance_pair_integral.2]
    norm_num
  -- Reassociate, swap the middle coordinates, and undo the reassociations.
  let a : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × (ℝ × ℝ))) :=
    MeasurableEquiv.prodAssoc
  let c : (ℝ × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × ℝ) := MeasurableEquiv.prodAssoc.symm
  let s : (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × (ℝ × ℝ)) :=
    (c.trans (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      (MeasurableEquiv.refl ℝ))).trans c.symm
  let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (a.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) s)).trans a.symm
  have ha : MeasurePreserving a ρ (volume.prod (volume.prod μ)) :=
    measurePreserving_prodAssoc volume volume μ
  have hc : MeasurePreserving c (volume.prod (volume.prod volume)) (μ.prod volume) :=
    (measurePreserving_prodAssoc volume volume volume).symm
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))
        (MeasurableEquiv.refl ℝ)) (μ.prod volume) (μ.prod volume) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
  have hS : MeasurePreserving s (volume.prod (volume.prod volume))
      (volume.prod (volume.prod volume)) := hc.symm.comp (hswap.comp hc)
  have hE : MeasurePreserving e ρ ρ :=
    ha.symm.comp (((MeasurePreserving.id volume).prod hS).comp ha)
  have e_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) : e p = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl
  -- Swap the final pair before the middle swap for the third pairing.
  let d := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × ℝ))
    (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ))
  let e' := d.trans e
  have hD : MeasurePreserving d ρ ρ :=
    (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
  have hE' : MeasurePreserving e' ρ ρ := hE.comp hD
  have e'_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) : e' p = ((p.1.1, p.2.2), (p.1.2, p.2.1)) := rfl
  have hiE : Integrable (G ∘ e) ρ := (hE.integrable_comp_emb e.measurableEmbedding).mpr hiG
  have hiE' : Integrable (G ∘ e') ρ := (hE'.integrable_comp_emb e'.measurableEmbedding).mpr hiG
  -- All three integrals are one sixteenth; split only after integrability.
  calc
    _ = ∫ p, G p + (G ∘ e) p + (G ∘ e') p ∂ρ := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp only [Function.comp_apply, e_apply, e'_apply, G, F, v]
      ring
    _ = (∫ p, G p ∂ρ) + (∫ p, G (e p) ∂ρ) + (∫ p, G (e' p) ∂ρ) := by
      rw [integral_add (hiG.fun_add hiE) hiE', integral_add hiG hiE]
      rfl
    _ = 3 / 16 := by
      rw [hE.integral_comp' G, hE'.integral_comp' G, heG]
      norm_num

/-- The factorial-normalized fourth reciprocal jet is the literal quartic
spatial polynomial, whose expectation is one sixteenth; `SHE`, `lm:stat`,
lane B repair item 2, route B referee report, §4. -/
theorem brownian_calibration_reciprocal_fourth_coefficient
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    (∀ B : C(ℝ, ℝ), calibrationReciprocalJet (fun j => b j B) 1 4 / 24 =
      b 1 B ^ 4 - 3 * (b 1 B ^ 2 * b 2 B) / 2 + (b 1 B * b 3 B) / 3 +
        (b 2 B) ^ 2 / 4 - b 4 B / 24) ∧
    Integrable (fun B => b 1 B ^ 4 - 3 * (b 1 B ^ 2 * b 2 B) / 2 +
      (b 1 B * b 3 B) / 3 + (b 2 B) ^ 2 / 4 - b 4 B / 24) BM ∧
    (∫ B, b 1 B ^ 4 - 3 * (b 1 B ^ 2 * b 2 B) / 2 +
      (b 1 B * b 3 B) / 3 + (b 2 B) ^ 2 / 4 - b 4 B / 24 ∂BM) = 1 / 16 := by
  -- Evaluate the actual fourth derivative polynomial and divide by 4!.
  have hjet (B : C(ℝ, ℝ)) : calibrationReciprocalJet (fun j => b j B) 1 4 / 24 =
      b 1 B ^ 4 - 3 * (b 1 B ^ 2 * b 2 B) / 2 + (b 1 B * b 3 B) / 3 +
        (b 2 B) ^ 2 / 4 - b 4 B / 24 := by
    norm_num [calibrationReciprocalJet]
    ring
  obtain ⟨hi₁, he₁⟩ := brownian_calibration_b1_fourth BM hBM
  obtain ⟨hi₂, he₂⟩ := brownian_calibration_b1_sq_b2 BM hBM
  obtain ⟨hi₃, he₃⟩ := brownian_calibration_b1_b3 BM hBM
  obtain ⟨hi₄, he₄⟩ := brownian_calibration_b2_sq BM hBM
  obtain ⟨_, hi₅, he₅⟩ := brownian_calibration_b4 BM hBM
  simp only [pow_one] at *
  have hsub : Integrable (fun B : C(ℝ, ℝ) => (∫ x, w x * B x) ^ 4 -
      3 * ((∫ x, w x * B x) ^ 2 * (∫ x, w x * B x ^ 2)) / 2) BM :=
    hi₁.sub ((hi₂.const_mul 3).div_const 2)
  have hadd := hsub.fun_add (hi₃.div_const 3)
  have hall := hadd.fun_add (hi₄.div_const 4)
  refine ⟨hjet, hall.sub (hi₅.div_const 24), ?_⟩
  -- Linearity uses the five separately integrable Wick contractions.
  rw [integral_sub hall (hi₅.div_const 24), integral_add hadd (hi₄.div_const 4),
    integral_add hsub (hi₃.div_const 3), integral_sub hi₁ ((hi₂.const_mul 3).div_const 2),
    integral_div, integral_div, integral_div, integral_div, integral_const_mul,
    he₁, he₂, he₃, he₄, he₅]
  norm_num

end KPZErgodicity.StationaryMean
