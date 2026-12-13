module

public import KPZErgodicity.Main.Green.StationaryMeanCalibrationEnvelope
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

/-! # Deterministic Taylor estimates for stationary mean calibration

Source: route B referee report, §4, Wick calculation and remainder.
The arguments are pathwise and use only a finite derivative chain.
-/

open Set Filter
open scoped Topology

namespace KPZErgodicity.StationaryMean

/-- The six reciprocal derivative polynomials, evaluated at an inverse mass
`u` and the derivatives `a`; route B referee report, §4. -/
def calibrationReciprocalJet (a : ℕ → ℝ) (u : ℝ) : Fin 6 → ℝ :=
  ![(1 : ℝ) * u,
    (-1 : ℝ) * a 1 * (u) ^ 2,
    (2 : ℝ) * (a 1) ^ 2 * (u) ^ 3 +
      (-1 : ℝ) * a 2 * (u) ^ 2,
    (-6 : ℝ) * (a 1) ^ 3 * (u) ^ 4 +
      (6 : ℝ) * a 1 * a 2 * (u) ^ 3 +
      (-1 : ℝ) * a 3 * (u) ^ 2,
    (24 : ℝ) * (a 1) ^ 4 * (u) ^ 5 +
      (-36 : ℝ) * (a 1) ^ 2 * a 2 * (u) ^ 4 +
      (6 : ℝ) * (a 2) ^ 2 * (u) ^ 3 +
      (8 : ℝ) * a 1 * a 3 * (u) ^ 3 +
      (-1 : ℝ) * a 4 * (u) ^ 2,
    (-120 : ℝ) * (a 1) ^ 5 * (u) ^ 6 +
      (240 : ℝ) * (a 1) ^ 3 * a 2 * (u) ^ 5 +
      (-90 : ℝ) * a 1 * (a 2) ^ 2 * (u) ^ 4 +
      (-60 : ℝ) * (a 1) ^ 2 * a 3 * (u) ^ 4 +
      (20 : ℝ) * a 2 * a 3 * (u) ^ 3 +
      (10 : ℝ) * a 1 * a 4 * (u) ^ 3 +
      (-1 : ℝ) * a 5 * (u) ^ 2]

/-- The four derivative polynomials for the numerator times the squared
reciprocal; route B referee report, §4. -/
def calibrationRatioJet (a c : ℕ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  ![(1 : ℝ) * c 0 * (u) ^ 2,
    (1 : ℝ) * c 1 * (u) ^ 2 +
      (-2 : ℝ) * c 0 * a 1 * (u) ^ 3,
    (1 : ℝ) * c 2 * (u) ^ 2 +
      (-4 : ℝ) * c 1 * a 1 * (u) ^ 3 +
      (6 : ℝ) * c 0 * (a 1) ^ 2 * (u) ^ 4 +
      (-2 : ℝ) * c 0 * a 2 * (u) ^ 3,
    (1 : ℝ) * c 3 * (u) ^ 2 +
      (-6 : ℝ) * c 2 * a 1 * (u) ^ 3 +
      (18 : ℝ) * c 1 * (a 1) ^ 2 * (u) ^ 4 +
      (-6 : ℝ) * c 1 * a 2 * (u) ^ 3 +
      (-24 : ℝ) * c 0 * (a 1) ^ 3 * (u) ^ 5 +
      (18 : ℝ) * c 0 * a 1 * a 2 * (u) ^ 4 +
      (-2 : ℝ) * c 0 * a 3 * (u) ^ 3]

private theorem reciprocal_jet_hasDerivAt
    (A : ℕ → ℝ → ℝ) (x : ℝ)
    (hA : ∀ j, j ≤ 4 → HasDerivAt (A j) (A (j + 1) x) x)
    (hpos : 0 < A 0 x) (i : Fin 5) :
    HasDerivAt
      (fun s => calibrationReciprocalJet (fun j => A j s) (A 0 s)⁻¹ i.castSucc)
      (calibrationReciprocalJet (fun j => A j x) (A 0 x)⁻¹ i.succ) x := by
  have hu : HasDerivAt (fun s => (A 0 s)⁻¹)
      (-(A 1 x) * ((A 0 x)⁻¹) ^ 2) x := by
    convert (hA 0 (by omega)).inv hpos.ne' using 1
    simp only [div_eq_mul_inv, inv_pow]
  -- Differentiate the displayed polynomials by the product rule.
  fin_cases i
  · change HasDerivAt (fun s => (1 : ℝ) * ((A 0 s)⁻¹))
      ((-1 : ℝ) * (A 1 x) * ((A 0 x)⁻¹) ^ 2) x
    simpa only [one_mul, neg_mul] using hu
  · change HasDerivAt (fun s => (-1 : ℝ) * (A 1 s) * ((A 0 s)⁻¹) ^ 2)
      ((2 : ℝ) * (A 1 x) ^ 2 * ((A 0 x)⁻¹) ^ 3 + (-1 : ℝ) * (A 2 x) * ((A 0 x)⁻¹) ^ 2) x
    refine ((((hA 1 (by omega)).mul ((hu).pow 2)).const_mul (-1 : ℝ)).congr_deriv (by dsimp -failIfUnchanged; ring)).congr_of_eventuallyEq ?_
    filter_upwards [] with s
    dsimp -failIfUnchanged
    ring
  · change HasDerivAt (fun s => (2 : ℝ) * (A 1 s) ^ 2 * ((A 0 s)⁻¹) ^ 3 + (-1 : ℝ) * (A 2 s) * ((A 0 s)⁻¹) ^ 2)
      ((-6 : ℝ) * (A 1 x) ^ 3 * ((A 0 x)⁻¹) ^ 4 + (6 : ℝ) * (A 1 x) * (A 2 x) * ((A 0 x)⁻¹) ^ 3 + (-1 : ℝ) * (A 3 x) * ((A 0 x)⁻¹)
        ^ 2) x
    refine ((((((hA 1 (by omega)).pow 2).mul ((hu).pow 3)).const_mul (2 : ℝ)).add (((hA 2 (by omega)).mul ((hu).pow 2)).const_mul
      (-1 : ℝ))).congr_deriv (by dsimp -failIfUnchanged; ring)).congr_of_eventuallyEq ?_
    filter_upwards [] with s
    dsimp -failIfUnchanged
    ring
  · change HasDerivAt (fun s => (-6 : ℝ) * (A 1 s) ^ 3 * ((A 0 s)⁻¹) ^ 4 + (6 : ℝ) * (A 1 s) * (A 2 s) * ((A 0 s)⁻¹) ^ 3 + (-1 :
    ℝ) * (A 3 s) * ((A 0 s)⁻¹) ^ 2)
      ((24 : ℝ) * (A 1 x) ^ 4 * ((A 0 x)⁻¹) ^ 5 + (-36 : ℝ) * (A 1 x) ^ 2 * (A 2 x) * ((A 0 x)⁻¹) ^ 4 + (6 : ℝ) * (A 2 x) ^ 2 *
        ((A 0 x)⁻¹) ^ 3 + (8 : ℝ) * (A 1 x) * (A 3 x) * ((A 0 x)⁻¹) ^ 3 + (-1 : ℝ) * (A 4 x) * ((A 0 x)⁻¹) ^ 2) x
    refine (((((((hA 1 (by omega)).pow 3).mul ((hu).pow 4)).const_mul (-6 : ℝ)).add ((((hA 1 (by omega)).mul (hA 2 (by
      omega))).mul ((hu).pow 3)).const_mul (6 : ℝ))).add (((hA 3 (by omega)).mul ((hu).pow 2)).const_mul (-1 : ℝ))).congr_deriv
      (by dsimp -failIfUnchanged; ring)).congr_of_eventuallyEq ?_
    filter_upwards [] with s
    dsimp -failIfUnchanged
    ring
  · change HasDerivAt (fun s => (24 : ℝ) * (A 1 s) ^ 4 * ((A 0 s)⁻¹) ^ 5 + (-36 : ℝ) * (A 1 s) ^ 2 * (A 2 s) * ((A 0 s)⁻¹) ^ 4 +
    (6 : ℝ) * (A 2 s) ^ 2 * ((A 0 s)⁻¹) ^ 3 + (8 : ℝ) * (A 1 s) * (A 3 s) * ((A 0 s)⁻¹) ^ 3 + (-1 : ℝ) * (A 4 s) * ((A 0 s)⁻¹) ^
    2)
      ((-120 : ℝ) * (A 1 x) ^ 5 * ((A 0 x)⁻¹) ^ 6 + (240 : ℝ) * (A 1 x) ^ 3 * (A 2 x) * ((A 0 x)⁻¹) ^ 5 + (-90 : ℝ) * (A 1 x) * (A
        2 x) ^ 2 * ((A 0 x)⁻¹) ^ 4 + (-60 : ℝ) * (A 1 x) ^ 2 * (A 3 x) * ((A 0 x)⁻¹) ^ 4 + (20 : ℝ) * (A 2 x) * (A 3 x) * ((A 0
        x)⁻¹) ^ 3 + (10 : ℝ) * (A 1 x) * (A 4 x) * ((A 0 x)⁻¹) ^ 3 + (-1 : ℝ) * (A 5 x) * ((A 0 x)⁻¹) ^ 2) x
    refine (((((((((hA 1 (by omega)).pow 4).mul ((hu).pow 5)).const_mul (24 : ℝ)).add (((((hA 1 (by omega)).pow 2).mul (hA 2 (by
      omega))).mul ((hu).pow 4)).const_mul (-36 : ℝ))).add ((((hA 2 (by omega)).pow 2).mul ((hu).pow 3)).const_mul (6 : ℝ))).add
      ((((hA 1 (by omega)).mul (hA 3 (by omega))).mul ((hu).pow 3)).const_mul (8 : ℝ))).add (((hA 4 (by omega)).mul ((hu).pow
      2)).const_mul (-1 : ℝ))).congr_deriv (by dsimp -failIfUnchanged; ring)).congr_of_eventuallyEq ?_
    filter_upwards [] with s
    dsimp -failIfUnchanged
    ring

private theorem ratio_jet_hasDerivAt
    (A C : ℕ → ℝ → ℝ) (x : ℝ)
    (hA : ∀ j, j ≤ 2 → HasDerivAt (A j) (A (j + 1) x) x)
    (hC : ∀ j, j ≤ 2 → HasDerivAt (C j) (C (j + 1) x) x)
    (hpos : 0 < A 0 x) (i : Fin 3) :
    HasDerivAt
      (fun s => calibrationRatioJet (fun j => A j s) (fun j => C j s) (A 0 s)⁻¹ i.castSucc)
      (calibrationRatioJet (fun j => A j x) (fun j => C j x) (A 0 x)⁻¹ i.succ) x := by
  have hu : HasDerivAt (fun s => (A 0 s)⁻¹)
      (-(A 1 x) * ((A 0 x)⁻¹) ^ 2) x := by
    convert (hA 0 (by omega)).inv hpos.ne' using 1
    simp only [div_eq_mul_inv, inv_pow]
  -- Differentiate the displayed polynomials by the product rule.
  fin_cases i
  · change HasDerivAt (fun s => (1 : ℝ) * (C 0 s) * ((A 0 s)⁻¹) ^ 2)
      ((1 : ℝ) * (C 1 x) * ((A 0 x)⁻¹) ^ 2 + (-2 : ℝ) * (C 0 x) * (A 1 x) * ((A 0 x)⁻¹) ^ 3) x
    refine ((((hC 0 (by omega)).mul ((hu).pow 2)).const_mul (1 : ℝ)).congr_deriv (by dsimp -failIfUnchanged; ring)).congr_of_eventuallyEq ?_
    filter_upwards [] with s
    dsimp -failIfUnchanged
    ring
  · change HasDerivAt (fun s => (1 : ℝ) * (C 1 s) * ((A 0 s)⁻¹) ^ 2 + (-2 : ℝ) * (C 0 s) * (A 1 s) * ((A 0 s)⁻¹) ^ 3)
      ((1 : ℝ) * (C 2 x) * ((A 0 x)⁻¹) ^ 2 + (-4 : ℝ) * (C 1 x) * (A 1 x) * ((A 0 x)⁻¹) ^ 3 + (6 : ℝ) * (C 0 x) * (A 1 x) ^ 2 *
        ((A 0 x)⁻¹) ^ 4 + (-2 : ℝ) * (C 0 x) * (A 2 x) * ((A 0 x)⁻¹) ^ 3) x
    refine (((((hC 1 (by omega)).mul ((hu).pow 2)).const_mul (1 : ℝ)).add ((((hC 0 (by omega)).mul (hA 1 (by omega))).mul
      ((hu).pow 3)).const_mul (-2 : ℝ))).congr_deriv (by dsimp -failIfUnchanged; ring)).congr_of_eventuallyEq ?_
    filter_upwards [] with s
    dsimp -failIfUnchanged
    ring
  · change HasDerivAt (fun s => (1 : ℝ) * (C 2 s) * ((A 0 s)⁻¹) ^ 2 + (-4 : ℝ) * (C 1 s) * (A 1 s) * ((A 0 s)⁻¹) ^ 3 + (6 : ℝ) *
    (C 0 s) * (A 1 s) ^ 2 * ((A 0 s)⁻¹) ^ 4 + (-2 : ℝ) * (C 0 s) * (A 2 s) * ((A 0 s)⁻¹) ^ 3)
      ((1 : ℝ) * (C 3 x) * ((A 0 x)⁻¹) ^ 2 + (-6 : ℝ) * (C 2 x) * (A 1 x) * ((A 0 x)⁻¹) ^ 3 + (18 : ℝ) * (C 1 x) * (A 1 x) ^ 2 *
        ((A 0 x)⁻¹) ^ 4 + (-6 : ℝ) * (C 1 x) * (A 2 x) * ((A 0 x)⁻¹) ^ 3 + (-24 : ℝ) * (C 0 x) * (A 1 x) ^ 3 * ((A 0 x)⁻¹) ^ 5 +
        (18 : ℝ) * (C 0 x) * (A 1 x) * (A 2 x) * ((A 0 x)⁻¹) ^ 4 + (-2 : ℝ) * (C 0 x) * (A 3 x) * ((A 0 x)⁻¹) ^ 3) x
    refine (((((((hC 2 (by omega)).mul ((hu).pow 2)).const_mul (1 : ℝ)).add ((((hC 1 (by omega)).mul (hA 1 (by omega))).mul
      ((hu).pow 3)).const_mul (-4 : ℝ))).add ((((hC 0 (by omega)).mul ((hA 1 (by omega)).pow 2)).mul ((hu).pow 4)).const_mul (6 :
      ℝ))).add ((((hC 0 (by omega)).mul (hA 2 (by omega))).mul ((hu).pow 3)).const_mul (-2 : ℝ))).congr_deriv (by dsimp -failIfUnchanged; ring)).congr_of_eventuallyEq ?_
    filter_upwards [] with s
    dsimp -failIfUnchanged
    ring

private theorem reciprocal_jet_bound
    (a : ℕ → ℝ) (u K Z : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (ha : ∀ j, j ≤ 5 → |a j| ≤ K * Z)
    (hu : |u| ≤ Z) :
    |calibrationReciprocalJet a u 5| ≤
      541 * K ^ 5 * Z ^ 11 := by
  have hK₀ : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans hK
  have hZ₀ : 0 ≤ Z := (by norm_num : (0 : ℝ) ≤ 1).trans hZ
  -- A term with k derivative factors has envelope power 2k+1.
  have h0 : |(a 1) ^ 5 * (u) ^ 6| ≤ K ^ 5 * Z ^ 11 := by
    calc
      _ = |a 1| ^ 5 * |u| ^ 6 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) ^ 5 * Z ^ 6 := (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha 1 (by omega)) 5) (pow_le_pow_left₀ (abs_nonneg
        _) (hu) 6) (by positivity) (by positivity))
      _ = K ^ 5 * Z ^ 11 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h1 : |(a 1) ^ 3 * (a 2) * (u) ^ 5| ≤ K ^ 5 * Z ^ 11 := by
    calc
      _ = |a 1| ^ 3 * |a 2| * |u| ^ 5 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) ^ 3 * (K * Z) * Z ^ 5 := (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha 1 (by omega)) 3) (ha 2 (by
        omega)) (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 5) (by positivity) (by positivity))
      _ = K ^ 4 * Z ^ 9 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h2 : |(a 1) * (a 2) ^ 2 * (u) ^ 4| ≤ K ^ 5 * Z ^ 11 := by
    calc
      _ = |a 1| * |a 2| ^ 2 * |u| ^ 4 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) ^ 2 * Z ^ 4 := (mul_le_mul (mul_le_mul (ha 1 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) (ha 2 (by
        omega)) 2) (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 4) (by positivity) (by positivity))
      _ = K ^ 3 * Z ^ 7 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h3 : |(a 1) ^ 2 * (a 3) * (u) ^ 4| ≤ K ^ 5 * Z ^ 11 := by
    calc
      _ = |a 1| ^ 2 * |a 3| * |u| ^ 4 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) ^ 2 * (K * Z) * Z ^ 4 := (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha 1 (by omega)) 2) (ha 3 (by
        omega)) (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 4) (by positivity) (by positivity))
      _ = K ^ 3 * Z ^ 7 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h4 : |(a 2) * (a 3) * (u) ^ 3| ≤ K ^ 5 * Z ^ 11 := by
    calc
      _ = |a 2| * |a 3| * |u| ^ 3 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) * Z ^ 3 := (mul_le_mul (mul_le_mul (ha 2 (by omega)) (ha 3 (by omega)) (by positivity) (by
        positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 3) (by positivity) (by positivity))
      _ = K ^ 2 * Z ^ 5 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h5 : |(a 1) * (a 4) * (u) ^ 3| ≤ K ^ 5 * Z ^ 11 := by
    calc
      _ = |a 1| * |a 4| * |u| ^ 3 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) * Z ^ 3 := (mul_le_mul (mul_le_mul (ha 1 (by omega)) (ha 4 (by omega)) (by positivity) (by
        positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 3) (by positivity) (by positivity))
      _ = K ^ 2 * Z ^ 5 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h6 : |(a 5) * (u) ^ 2| ≤ K ^ 5 * Z ^ 11 := by
    calc
      _ = |a 5| * |u| ^ 2 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * Z ^ 2 := (mul_le_mul (ha 5 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 2) (by positivity) (by
        positivity))
      _ = K ^ 1 * Z ^ 3 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  rw [show calibrationReciprocalJet a u 5 = ((-120 : ℝ) * ((a 1) ^ 5 * (u) ^ 6) + (240 : ℝ) * ((a 1) ^ 3 * (a 2) * (u) ^ 5) + (-90
    : ℝ) * ((a 1) * (a 2) ^ 2 * (u) ^ 4) + (-60 : ℝ) * ((a 1) ^ 2 * (a 3) * (u) ^ 4) + (20 : ℝ) * ((a 2) * (a 3) * (u) ^ 3) + (10
    : ℝ) * ((a 1) * (a 4) * (u) ^ 3) + (-1 : ℝ) * ((a 5) * (u) ^ 2)) by
    unfold calibrationReciprocalJet
    dsimp
    ring]
  calc
    _ ≤ |(-120 : ℝ) * ((a 1) ^ 5 * (u) ^ 6)| + |(240 : ℝ) * ((a 1) ^ 3 * (a 2) * (u) ^ 5)| + |(-90 : ℝ) * ((a 1) * (a 2) ^ 2 * (u)
      ^ 4)| + |(-60 : ℝ) * ((a 1) ^ 2 * (a 3) * (u) ^ 4)| + |(20 : ℝ) * ((a 2) * (a 3) * (u) ^ 3)| + |(10 : ℝ) * ((a 1) * (a 4) *
      (u) ^ 3)| + |(-1 : ℝ) * ((a 5) * (u) ^ 2)| :=
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _
        _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl le_rfl)) le_rfl))
        le_rfl)) le_rfl)) le_rfl)) le_rfl))
    _ = 120 * |(a 1) ^ 5 * (u) ^ 6| + 240 * |(a 1) ^ 3 * (a 2) * (u) ^ 5| + 90 * |(a 1) * (a 2) ^ 2 * (u) ^ 4| + 60 * |(a 1) ^ 2 *
      (a 3) * (u) ^ 4| + 20 * |(a 2) * (a 3) * (u) ^ 3| + 10 * |(a 1) * (a 4) * (u) ^ 3| + 1 * |(a 5) * (u) ^ 2| := by norm_num only [abs_mul, abs_neg, abs_one]
    _ ≤ 120 * (K ^ 5 * Z ^ 11) + 240 * (K ^ 5 * Z ^ 11) + 90 * (K ^ 5 * Z ^ 11) + 60 * (K ^ 5 * Z ^ 11) + 20 * (K ^ 5 * Z ^ 11) +
      10 * (K ^ 5 * Z ^ 11) + 1 * (K ^ 5 * Z ^ 11) := by
      gcongr
    _ = _ := by ring

private theorem ratio_jet_bound
    (a c : ℕ → ℝ) (u K Z : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (ha : ∀ j, j ≤ 3 → |a j| ≤ K * Z)
    (hc : ∀ j, j ≤ 3 → |c j| ≤ K * Z)
    (hu : |u| ≤ Z) :
    |calibrationRatioJet a c u 3| ≤
      75 * K ^ 4 * Z ^ 9 := by
  have hK₀ : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans hK
  have hZ₀ : 0 ≤ Z := (by norm_num : (0 : ℝ) ≤ 1).trans hZ
  -- The numerator and the additional inverse raise the maximal power to nine.
  have h0 : |(c 3) * (u) ^ 2| ≤ K ^ 4 * Z ^ 9 := by
    calc
      _ = |c 3| * |u| ^ 2 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * Z ^ 2 := (mul_le_mul (hc 3 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 2) (by positivity) (by
        positivity))
      _ = K ^ 1 * Z ^ 3 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h1 : |(c 2) * (a 1) * (u) ^ 3| ≤ K ^ 4 * Z ^ 9 := by
    calc
      _ = |c 2| * |a 1| * |u| ^ 3 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) * Z ^ 3 := (mul_le_mul (mul_le_mul (hc 2 (by omega)) (ha 1 (by omega)) (by positivity) (by
        positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 3) (by positivity) (by positivity))
      _ = K ^ 2 * Z ^ 5 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h2 : |(c 1) * (a 1) ^ 2 * (u) ^ 4| ≤ K ^ 4 * Z ^ 9 := by
    calc
      _ = |c 1| * |a 1| ^ 2 * |u| ^ 4 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) ^ 2 * Z ^ 4 := (mul_le_mul (mul_le_mul (hc 1 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) (ha 1 (by
        omega)) 2) (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 4) (by positivity) (by positivity))
      _ = K ^ 3 * Z ^ 7 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h3 : |(c 1) * (a 2) * (u) ^ 3| ≤ K ^ 4 * Z ^ 9 := by
    calc
      _ = |c 1| * |a 2| * |u| ^ 3 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) * Z ^ 3 := (mul_le_mul (mul_le_mul (hc 1 (by omega)) (ha 2 (by omega)) (by positivity) (by
        positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 3) (by positivity) (by positivity))
      _ = K ^ 2 * Z ^ 5 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h4 : |(c 0) * (a 1) ^ 3 * (u) ^ 5| ≤ K ^ 4 * Z ^ 9 := by
    calc
      _ = |c 0| * |a 1| ^ 3 * |u| ^ 5 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) ^ 3 * Z ^ 5 := (mul_le_mul (mul_le_mul (hc 0 (by omega)) (pow_le_pow_left₀ (abs_nonneg _) (ha 1 (by
        omega)) 3) (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 5) (by positivity) (by positivity))
      _ = K ^ 4 * Z ^ 9 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h5 : |(c 0) * (a 1) * (a 2) * (u) ^ 4| ≤ K ^ 4 * Z ^ 9 := by
    calc
      _ = |c 0| * |a 1| * |a 2| * |u| ^ 4 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) * (K * Z) * Z ^ 4 := (mul_le_mul (mul_le_mul (mul_le_mul (hc 0 (by omega)) (ha 1 (by omega)) (by
        positivity) (by positivity)) (ha 2 (by omega)) (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 4)
        (by positivity) (by positivity))
      _ = K ^ 3 * Z ^ 7 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  have h6 : |(c 0) * (a 3) * (u) ^ 3| ≤ K ^ 4 * Z ^ 9 := by
    calc
      _ = |c 0| * |a 3| * |u| ^ 3 := by simp only [abs_mul, abs_pow]
      _ ≤ (K * Z) * (K * Z) * Z ^ 3 := (mul_le_mul (mul_le_mul (hc 0 (by omega)) (ha 3 (by omega)) (by positivity) (by
        positivity)) (pow_le_pow_left₀ (abs_nonneg _) (hu) 3) (by positivity) (by positivity))
      _ = K ^ 2 * Z ^ 5 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hK (by omega))
        (pow_le_pow_right₀ hZ (by omega)) (by positivity) (by positivity)
  rw [show calibrationRatioJet a c u 3 = ((1 : ℝ) * ((c 3) * (u) ^ 2) + (-6 : ℝ) * ((c 2) * (a 1) * (u) ^ 3) + (18 : ℝ) * ((c 1) *
    (a 1) ^ 2 * (u) ^ 4) + (-6 : ℝ) * ((c 1) * (a 2) * (u) ^ 3) + (-24 : ℝ) * ((c 0) * (a 1) ^ 3 * (u) ^ 5) + (18 : ℝ) * ((c 0) *
    (a 1) * (a 2) * (u) ^ 4) + (-2 : ℝ) * ((c 0) * (a 3) * (u) ^ 3)) by
    unfold calibrationRatioJet
    dsimp
    ring]
  calc
    _ ≤ |(1 : ℝ) * ((c 3) * (u) ^ 2)| + |(-6 : ℝ) * ((c 2) * (a 1) * (u) ^ 3)| + |(18 : ℝ) * ((c 1) * (a 1) ^ 2 * (u) ^ 4)| + |(-6
      : ℝ) * ((c 1) * (a 2) * (u) ^ 3)| + |(-24 : ℝ) * ((c 0) * (a 1) ^ 3 * (u) ^ 5)| + |(18 : ℝ) * ((c 0) * (a 1) * (a 2) * (u) ^
      4)| + |(-2 : ℝ) * ((c 0) * (a 3) * (u) ^ 3)| :=
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _
        _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl le_rfl)) le_rfl))
        le_rfl)) le_rfl)) le_rfl)) le_rfl))
    _ = 1 * |(c 3) * (u) ^ 2| + 6 * |(c 2) * (a 1) * (u) ^ 3| + 18 * |(c 1) * (a 1) ^ 2 * (u) ^ 4| + 6 * |(c 1) * (a 2) * (u) ^ 3|
      + 24 * |(c 0) * (a 1) ^ 3 * (u) ^ 5| + 18 * |(c 0) * (a 1) * (a 2) * (u) ^ 4| + 2 * |(c 0) * (a 3) * (u) ^ 3| := by norm_num only [abs_mul, abs_neg, abs_one]
    _ ≤ 1 * (K ^ 4 * Z ^ 9) + 6 * (K ^ 4 * Z ^ 9) + 18 * (K ^ 4 * Z ^ 9) + 6 * (K ^ 4 * Z ^ 9) + 24 * (K ^ 4 * Z ^ 9) + 18 * (K ^
      4 * Z ^ 9) + 2 * (K ^ 4 * Z ^ 9) := by
      gcongr
    _ = _ := by ring

private theorem finite_chain_within {N : ℕ} (F : Fin (N + 1) → ℝ → ℝ)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hF : ∀ i : Fin N, ∀ x ∈ s, HasDerivAt (F i.castSucc) (F i.succ x) x) :
    ∀ j (hj : j ≤ N), ∀ x ∈ s,
      iteratedDerivWithin j (F 0) s x = F ⟨j, by omega⟩ x := by
  -- Identify successive derivatives without assuming continuity at the top order.
  intro j
  induction j with
  | zero => intro hj x hx; rfl
  | succ j ih =>
    intro hj x hx
    rw [iteratedDerivWithin_succ]
    exact ((hF ⟨j, by omega⟩ x hx).hasDerivWithinAt.congr
      (fun y hy => ih (by omega) y hy) (ih (by omega) x hx)).derivWithin (hs x hx)

private theorem finite_chain_contDiffOn {N n : ℕ} (F : Fin (N + 1) → ℝ → ℝ)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hn : n < N)
    (hF : ∀ i : Fin N, ∀ x ∈ s, HasDerivAt (F i.castSucc) (F i.succ x) x) :
    ContDiffOn ℝ n (F 0) s := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs).mpr
  constructor
  · intro m hm
    have hc : ContinuousOn (F ⟨m, by omega⟩) s :=
      fun x hx => (hF ⟨m, by omega⟩ x hx).continuousAt.continuousWithinAt
    exact hc.congr (fun x hx => finite_chain_within F hs hF m (by omega) x hx)
  · intro m hm x hx
    exact ((hF ⟨m, by omega⟩ x hx).hasDerivWithinAt.congr
      (fun y hy => finite_chain_within F hs hF m (by omega) y hy)
      (finite_chain_within F hs hF m (by omega) x hx)).differentiableWithinAt

private theorem finite_chain_taylor {n : ℕ} (F : Fin (n + 2) → ℝ → ℝ)
    (M r : ℝ) (hM : 0 ≤ M)
    (hF : ∀ i : Fin (n + 1), ∀ x ∈ uIcc 0 r,
      HasDerivAt (F i.castSucc) (F i.succ x) x)
    (hbound : ∀ x ∈ uIcc 0 r, |F (Fin.last (n + 1)) x| ≤ M) :
    |F 0 r - ∑ i : Fin (n + 1), F i.castSucc 0 / (i.val.factorial : ℝ) * r ^ i.val| ≤
      M * |r| ^ (n + 1) := by
  by_cases hr : r = 0
  · subst r
    simp [Fin.sum_univ_succ]
  have hs : UniqueDiffOn ℝ (uIcc 0 r) := uniqueDiffOn_uIcc (Ne.symm hr)
  -- The last derivative need not be continuous: use the mean-value remainder.
  have hc : ContDiffOn ℝ n (F 0) (uIcc 0 r) :=
    finite_chain_contDiffOn F hs (by omega) hF
  have hd : DifferentiableOn ℝ (iteratedDerivWithin n (F 0) (uIcc 0 r)) (uIoo 0 r) := by
    intro x hx
    have hx' : x ∈ uIcc 0 r := Ioo_subset_Icc_self hx
    exact ((hF ⟨n, by omega⟩ x hx').hasDerivWithinAt.congr
      (fun y hy => finite_chain_within F hs hF n (by omega) y (Ioo_subset_Icc_self hy))
      (finite_chain_within F hs hF n (by omega) x hx')).differentiableWithinAt
  obtain ⟨y, hy, heq⟩ := taylor_mean_remainder_lagrange (Ne.symm hr) hc hd
  have hp : taylorWithinEval (F 0) n (uIcc 0 r) 0 r =
      ∑ i : Fin (n + 1), F i.castSucc 0 / (i.val.factorial : ℝ) * r ^ i.val := by
    rw [taylor_within_apply, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [finite_chain_within F hs hF i.val (by omega) 0 left_mem_uIcc]
    have hi : (⟨i.val, by omega⟩ : Fin (n + 2)) = i.castSucc := Fin.ext (by simp)
    rw [hi]
    simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [← hp, heq, finite_chain_within F hs hF (n + 1) (by omega) y (Ioo_subset_Icc_self hy)]
  have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlast : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
  calc
    _ = |F (Fin.last (n + 1)) y| * |r| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [abs_div, abs_mul, abs_pow, sub_zero,
        abs_of_pos hfac, hlast]
    _ ≤ M * |r| ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbound y (Ioo_subset_Icc_self hy)) (by positivity))
        (by positivity)
    _ ≤ M * |r| ^ (n + 1) := div_le_self (by positivity)
      (by exact_mod_cast Nat.factorial_pos (n + 1))

/-- The reciprocal jet consists of the actual real iterated derivatives
on the positive-mass domain; route B referee report, §4. -/
theorem calibration_reciprocal_iteratedDeriv
    (A : ℕ → ℝ → ℝ)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 4 →
      HasDerivAt (A j) (A (j + 1) x) x)
    (hpos : ∀ x, |x| < 1 / 64 → 0 < A 0 x)
    (x : ℝ) (hx : |x| < 1 / 64) (i : Fin 6) :
    iteratedDeriv i.val (fun s => (A 0 s)⁻¹) x =
      calibrationReciprocalJet (fun j => A j x) (A 0 x)⁻¹ i := by
  let F : Fin 6 → ℝ → ℝ :=
    fun k s => calibrationReciprocalJet (fun j => A j s) (A 0 s)⁻¹ k
  have hF : ∀ k : Fin 5, ∀ y ∈ Ioo (-(1 / 64 : ℝ)) (1 / 64),
      HasDerivAt (F k.castSucc) (F k.succ y) y := by
    intro k y hy
    exact reciprocal_jet_hasDerivAt A y (hA y (abs_lt.mpr hy))
      (hpos y (abs_lt.mpr hy)) k
  have hi := finite_chain_within F isOpen_Ioo.uniqueDiffOn hF i.val (by omega)
    x (abs_lt.mp hx)
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo (abs_lt.mp hx)] at hi
  simpa only [F, calibrationReciprocalJet, Matrix.cons_val_zero, one_mul] using hi

/-- The ratio jet consists of the actual real iterated derivatives;
route B referee report, §4. -/
theorem calibration_ratio_iteratedDeriv
    (A C : ℕ → ℝ → ℝ)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
      HasDerivAt (A j) (A (j + 1) x) x)
    (hC : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
      HasDerivAt (C j) (C (j + 1) x) x)
    (hpos : ∀ x, |x| < 1 / 64 → 0 < A 0 x)
    (x : ℝ) (hx : |x| < 1 / 64) (i : Fin 4) :
    iteratedDeriv i.val (fun s => C 0 s / (A 0 s) ^ 2) x =
      calibrationRatioJet (fun j => A j x) (fun j => C j x) (A 0 x)⁻¹ i := by
  let F : Fin 4 → ℝ → ℝ :=
    fun k s => calibrationRatioJet (fun j => A j s) (fun j => C j s) (A 0 s)⁻¹ k
  have hF : ∀ k : Fin 3, ∀ y ∈ Ioo (-(1 / 64 : ℝ)) (1 / 64),
      HasDerivAt (F k.castSucc) (F k.succ y) y := by
    intro k y hy
    exact ratio_jet_hasDerivAt A C y (hA y (abs_lt.mpr hy))
      (hC y (abs_lt.mpr hy)) (hpos y (abs_lt.mpr hy)) k
  have hi := finite_chain_within F isOpen_Ioo.uniqueDiffOn hF i.val (by omega)
    x (abs_lt.mp hx)
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo (abs_lt.mp hx)] at hi
  simpa only [F, calibrationRatioJet, Matrix.cons_val_zero, one_mul,
    div_eq_mul_inv, inv_pow] using hi

private theorem calibration_segment_bound {r x : ℝ} (hr : |r| ≤ 1 / 128)
    (hx : x ∈ uIcc 0 r) : |x| < 1 / 64 := by
  have h := abs_sub_left_of_mem_uIcc hx
  simp only [sub_zero] at h
  exact lt_of_le_of_lt (h.trans hr) (by norm_num)

/-- The fifth reciprocal derivative is bounded by a constant depending only
on `K`, times the eleventh power of the common envelope;
route B referee report, §4. -/
theorem calibration_reciprocal_fifth_deriv_bound
    (A : ℕ → ℝ → ℝ) (K Z : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 4 →
      HasDerivAt (A j) (A (j + 1) x) x)
    (hb : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 5 → |A j x| ≤ K * Z)
    (hp : ∀ x, |x| < 1 / 64 → 0 < A 0 x ∧ (A 0 x)⁻¹ ≤ Z)
    (x : ℝ) (hx : |x| < 1 / 64) :
    |iteratedDeriv 5 (fun s => (A 0 s)⁻¹) x| ≤ 541 * K ^ 5 * Z ^ 11 := by
  rw [calibration_reciprocal_iteratedDeriv A hA (fun y hy => (hp y hy).1) x hx (⟨5, by omega⟩ : Fin 6)]
  exact reciprocal_jet_bound _ _ K Z hK hZ (hb x hx)
    (by rw [abs_of_pos (inv_pos.mpr (hp x hx).1)]; exact (hp x hx).2)

/-- The third ratio derivative is bounded by a constant depending only on
`K`, times the ninth power of the common envelope;
route B referee report, §4. -/
theorem calibration_ratio_third_deriv_bound
    (A C : ℕ → ℝ → ℝ) (K Z : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
      HasDerivAt (A j) (A (j + 1) x) x)
    (hC : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
      HasDerivAt (C j) (C (j + 1) x) x)
    (hbA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 3 → |A j x| ≤ K * Z)
    (hbC : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 3 → |C j x| ≤ K * Z)
    (hp : ∀ x, |x| < 1 / 64 → 0 < A 0 x ∧ (A 0 x)⁻¹ ≤ Z)
    (x : ℝ) (hx : |x| < 1 / 64) :
    |iteratedDeriv 3 (fun s => C 0 s / (A 0 s) ^ 2) x| ≤ 75 * K ^ 4 * Z ^ 9 := by
  rw [calibration_ratio_iteratedDeriv A C hA hC (fun y hy => (hp y hy).1) x hx (⟨3, by omega⟩ : Fin 4)]
  exact ratio_jet_bound _ _ _ K Z hK hZ (hbA x hx) (hbC x hx)
    (by rw [abs_of_pos (inv_pos.mpr (hp x hx).1)]; exact (hp x hx).2)

/-- The actual degree-four Taylor polynomial of the reciprocal has an
order-five remainder for either sign of the parameter;
route B referee report, §4. -/
theorem calibration_reciprocal_taylor_bound
    (A : ℕ → ℝ → ℝ) (K Z : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 4 →
      HasDerivAt (A j) (A (j + 1) x) x)
    (hb : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 5 → |A j x| ≤ K * Z)
    (hp : ∀ x, |x| < 1 / 64 → 0 < A 0 x ∧ (A 0 x)⁻¹ ≤ Z)
    (r : ℝ) (hr : |r| ≤ 1 / 128) :
    |(A 0 r)⁻¹ - ∑ i : Fin 5,
      iteratedDeriv i.val (fun s => (A 0 s)⁻¹) 0 / (i.val.factorial : ℝ) * r ^ i.val| ≤
      (541 * K ^ 5) * Z ^ 11 * |r| ^ 5 := by
  let F : Fin 6 → ℝ → ℝ :=
    fun i s => calibrationReciprocalJet (fun j => A j s) (A 0 s)⁻¹ i
  have hF : ∀ i : Fin 5, ∀ x ∈ uIcc 0 r, HasDerivAt (F i.castSucc) (F i.succ x) x := by
    intro i x hx
    have hx' := calibration_segment_bound hr hx
    exact reciprocal_jet_hasDerivAt A x (hA x hx') (hp x hx').1 i
  have hB : ∀ x ∈ uIcc 0 r, |F (Fin.last 5) x| ≤ 541 * K ^ 5 * Z ^ 11 := by
    intro x hx
    have hx' := calibration_segment_bound hr hx
    exact reciprocal_jet_bound _ _ K Z hK hZ (hb x hx')
      (by rw [abs_of_pos (inv_pos.mpr (hp x hx').1)]; exact (hp x hx').2)
  have hT := finite_chain_taylor F (541 * K ^ 5 * Z ^ 11) r (by positivity) hF hB
  have hcoeff (i : Fin 5) :
      iteratedDeriv i.val (fun s => (A 0 s)⁻¹) 0 = F i.castSucc 0 :=
    calibration_reciprocal_iteratedDeriv A hA (fun x hx => (hp x hx).1)
      0 (by norm_num) i.castSucc
  simp_rw [hcoeff]
  simpa only [F, calibrationReciprocalJet, Matrix.cons_val_zero, one_mul] using hT

/-- The actual degree-two Taylor polynomial of the ratio has an order-three
remainder for either sign of the parameter; route B referee report, §4. -/
theorem calibration_ratio_taylor_bound
    (A C : ℕ → ℝ → ℝ) (K Z : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z)
    (hA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
      HasDerivAt (A j) (A (j + 1) x) x)
    (hC : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 2 →
      HasDerivAt (C j) (C (j + 1) x) x)
    (hbA : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 3 → |A j x| ≤ K * Z)
    (hbC : ∀ x, |x| < 1 / 64 → ∀ j, j ≤ 3 → |C j x| ≤ K * Z)
    (hp : ∀ x, |x| < 1 / 64 → 0 < A 0 x ∧ (A 0 x)⁻¹ ≤ Z)
    (r : ℝ) (hr : |r| ≤ 1 / 128) :
    |C 0 r / (A 0 r) ^ 2 - ∑ i : Fin 3,
      iteratedDeriv i.val (fun s => C 0 s / (A 0 s) ^ 2) 0 /
        (i.val.factorial : ℝ) * r ^ i.val| ≤
      (75 * K ^ 4) * Z ^ 9 * |r| ^ 3 := by
  let F : Fin 4 → ℝ → ℝ :=
    fun i s => calibrationRatioJet (fun j => A j s) (fun j => C j s) (A 0 s)⁻¹ i
  have hF : ∀ i : Fin 3, ∀ x ∈ uIcc 0 r, HasDerivAt (F i.castSucc) (F i.succ x) x := by
    intro i x hx
    have hx' := calibration_segment_bound hr hx
    exact ratio_jet_hasDerivAt A C x (hA x hx') (hC x hx') (hp x hx').1 i
  have hB : ∀ x ∈ uIcc 0 r, |F (Fin.last 3) x| ≤ 75 * K ^ 4 * Z ^ 9 := by
    intro x hx
    have hx' := calibration_segment_bound hr hx
    exact ratio_jet_bound _ _ _ K Z hK hZ (hbA x hx') (hbC x hx')
      (by rw [abs_of_pos (inv_pos.mpr (hp x hx').1)]; exact (hp x hx').2)
  have hT := finite_chain_taylor F (75 * K ^ 4 * Z ^ 9) r (by positivity) hF hB
  have hcoeff (i : Fin 3) :
      iteratedDeriv i.val (fun s => C 0 s / (A 0 s) ^ 2) 0 = F i.castSucc 0 :=
    calibration_ratio_iteratedDeriv A C hA hC (fun x hx => (hp x hx).1)
      0 (by norm_num) i.castSucc
  simp_rw [hcoeff]
  simpa only [F, calibrationRatioJet, Matrix.cons_val_zero, one_mul,
    div_eq_mul_inv, inv_pow] using hT

/-- For unit mass at zero, the constant reciprocal coefficient is one;
route B referee report, §4. -/
theorem calibration_reciprocal_jet_zero (a : ℕ → ℝ) :
    calibrationReciprocalJet a 1 0 = 1 := by
  norm_num [calibrationReciprocalJet]

/-- The factorial-normalized reciprocal coefficients obey the formal
reciprocal recurrence through degree four; route B referee report, §4.
Together with the actual-derivative identity, this applies when `A(0)=1`. -/
theorem calibration_reciprocal_coefficient_recurrence (a : ℕ → ℝ) (i : Fin 4) :
    calibrationReciprocalJet a 1 i.succ.castSucc / ((i.val + 1).factorial : ℝ) =
      -(∑ k : Fin (i.val + 1), a (k.val + 1) / ((k.val + 1).factorial : ℝ) *
        (calibrationReciprocalJet a 1 ⟨i.val - k.val, by omega⟩ /
          ((i.val - k.val).factorial : ℝ))) := by
  fin_cases i <;> norm_num [calibrationReciprocalJet, Fin.sum_univ_succ] <;> ring

/-- The ratio coefficients through degree two convolve the numerator
coefficients with the squared reciprocal coefficients;
route B referee report, §4. This applies to the actual derivatives when `A(0)=1`. -/
theorem calibration_ratio_coefficient_convolution (a c : ℕ → ℝ) (i : Fin 3) :
    calibrationRatioJet a c 1 i.castSucc / (i.val.factorial : ℝ) =
      ∑ j : Fin (i.val + 1), c j.val / (j.val.factorial : ℝ) *
        ∑ k : Fin (i.val - j.val + 1),
          (calibrationReciprocalJet a 1 ⟨k.val, by omega⟩ / (k.val.factorial : ℝ)) *
          (calibrationReciprocalJet a 1 ⟨i.val - j.val - k.val, by omega⟩ /
            ((i.val - j.val - k.val).factorial : ℝ)) := by
  fin_cases i <;>
    norm_num [calibrationRatioJet, calibrationReciprocalJet, Fin.sum_univ_succ] <;>
    dsimp -failIfUnchanged <;> norm_num [Fin.sum_univ_two] <;> ring

end KPZErgodicity.StationaryMean

end
