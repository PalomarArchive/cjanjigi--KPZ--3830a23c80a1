module

public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib
import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.WalshChaos.RnFieldCommonEvent
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.GaussianAdapters.HeatKernel
import GaussianAnalysis.HeatKernel.UniformApproximation
import GaussianAnalysis.HeatKernel.PolynomialGaussianWeight

/-!
# The density limit in `prop:IC:fcont`

The six errors `eq:fcont-1`–`eq:fcont-6` give a uniform initial-time limit for
continuous nonnegative densities with a finite Gaussian moment, including densities
that vanish. The compact errors use diagonal continuity and the heat approximate
identity; the combined tails use the Gaussian moments of both densities.

The CICM consequence uses local uniform closeness and locally bounded Gaussian
moments, with neighbourhood radii depending on the compact set as in L9.
-/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

open Filter ProbabilityTheory Topology in
open scoped NNReal in
private theorem heat_sub_eq_gaussianPDFReal {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    heat τ (x - y) = gaussianPDFReal x (NNReal.mk τ hτ.le) y := by
  rw [HeatKernel.heat_eq_of_pos hτ]
  unfold gaussianPDFReal
  simp only [NNReal.coe_mk]
  rw [show (x - y) ^ 2 = (y - x) ^ 2 by ring, neg_div]

open Filter ProbabilityTheory Topology in
open scoped NNReal in
/-- The tail estimate in the proof of `prop:IC:fcont`: for `t − s ≤ 1/8`, `|x| ≤ K` and `|y| > 4K`,
`ρ(t − s, x − y) ≤ (2π(t − s))^{-1/2} e^{−K²/(4(t−s))} e^{−y²}`. -/
private theorem heat_le_tail {τ K x y : ℝ} (hτ : 0 < τ) (hτ8 : τ ≤ 1 / 8) (hK : 0 < K)
    (hx : |x| ≤ K) (hy : 4 * K < |y|) :
    heat τ (x - y) ≤
      (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(K ^ 2 / (4 * τ))) * Real.exp (-(y ^ 2)) := by
  rw [HeatKernel.heat_eq_of_pos hτ, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hd : |y| - |x| ≤ |x - y| := by
    rw [abs_sub_comm]
    exact abs_sub_abs_le_abs_sub y x
  have h3 : 3 * K ≤ |x - y| := by linarith
  have h34 : 3 / 4 * |y| ≤ |x - y| := by linarith
  have hsq1 : K ^ 2 ≤ (x - y) ^ 2 := by
    rw [← sq_abs (x - y)]
    nlinarith
  have hsq2 : y ^ 2 / 2 ≤ (x - y) ^ 2 := by
    rw [← sq_abs (x - y), ← sq_abs y]
    nlinarith [abs_nonneg y]
  have h4 : 2 ≤ 1 / (4 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have e1 : -((x - y) ^ 2) / (2 * τ) = -((x - y) ^ 2 * (1 / (4 * τ))) - (x - y) ^ 2 / (4 * τ) := by
    field_simp
    ring_nf
  have e2 : K ^ 2 / (4 * τ) ≤ (x - y) ^ 2 / (4 * τ) :=
    div_le_div_of_nonneg_right hsq1 (by positivity)
  have e3 : y ^ 2 ≤ (x - y) ^ 2 * (1 / (4 * τ)) := by nlinarith
  rw [e1]
  linarith

open Filter ProbabilityTheory Topology in
open scoped NNReal in
/-- The six errors of `eq:fcont-1`–`eq:fcont-6`, with the compact errors controlled
separately and the three tails bounded by the Gaussian moments of both densities. -/
private theorem density_six_term {τ K x η₁ η Fm Cw M Mf a₅ : ℝ}
    (hτ : 0 < τ) (hτ8 : τ ≤ 1 / 8) (hK : 0 < K) (hx : |x| ≤ K)
    (hM : 0 ≤ M) (hMf : 0 ≤ Mf)
    {W f g : ℝ → ℝ} (hWc : Continuous W) (hW0 : ∀ y, 0 ≤ W y)
    (hWb : ∀ y, W y ≤ Cw * (1 + |y| ^ (4 : ℝ)))
    (hW1 : ∀ y, |y| ≤ 4 * K + 1 → |W y - 1| < η₁)
    (hfc : Continuous f) (hf0 : ∀ y, 0 ≤ f y) (hFm : ∀ y, |y| ≤ 4 * K + 1 → f y ≤ Fm)
    (hfM : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)) ≤ ENNReal.ofReal Mf)
    (hgc : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hgf : ∀ y, |y| ≤ 4 * K + 1 → |g y - f y| < η)
    (hgM : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * g y)) ≤ ENNReal.ofReal M)
    (happ : |(∫ y, heat τ (x - y) * (f y * max 0 (min 1 (4 * K + 1 - |y|)))) - f x| ≤ a₅) :
    (∫⁻ y, ENNReal.ofReal (heat τ (x - y) * W y)
      ∂(volume.withDensity fun y => ENNReal.ofReal (g y))) < ∞ ∧
    |(∫⁻ y, ENNReal.ofReal (heat τ (x - y) * W y)
      ∂(volume.withDensity fun y => ENNReal.ofReal (g y))).toReal - f x| ≤
      η₁ * (Fm + η) + η + a₅ +
        (9 * (Cw + 1) * M + M + 2 * Mf) *
          ((Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(K ^ 2 / (4 * τ)))) := by
  let φ : ℝ → ℝ := fun y => max 0 (min 1 (4 * K + 1 - |y|))
  have hφc : Continuous φ := continuous_cutoff (4 * K)
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => cutoff_nonneg _ _
  have hφ1 : ∀ y, φ y ≤ 1 := fun y => cutoff_le_one _ _
  have hφeq : ∀ y, |y| ≤ 4 * K → φ y = 1 := fun y hy => cutoff_eq_one hy
  have hφzero : ∀ y, 4 * K + 1 < |y| → φ y = 0 := by
    intro y hy
    dsimp [φ]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hheat_int : Integrable (fun y => heat τ (x - y)) := by
    simpa only [heat_sub_eq_gaussianPDFReal hτ] using
      integrable_gaussianPDFReal x (NNReal.mk τ hτ.le)
  have hheat_one : ∫ y, heat τ (x - y) = 1 := by
    have hne : NNReal.mk τ hτ.le ≠ 0 := ne_of_gt (show (0 : ℝ≥0) < ⟨τ, hτ.le⟩ from hτ)
    simpa only [heat_sub_eq_gaussianPDFReal hτ] using integral_gaussianPDFReal_eq_one x hne
  have hh0 : ∀ y, 0 ≤ heat τ (x - y) := fun y => HeatKernel.heat_nonneg _ _
  have hhc : Continuous fun y => heat τ (x - y) :=
    (HeatKernel.continuous_heat_space τ).comp (continuous_const.sub continuous_id)
  have hη₁ : 0 < η₁ := lt_of_le_of_lt (abs_nonneg _) (hW1 0 (by rw [abs_zero]; linarith))
  have hη : 0 < η := lt_of_le_of_lt (abs_nonneg _) (hgf 0 (by rw [abs_zero]; linarith))
  have hFm0 : 0 ≤ Fm := (hf0 0).trans (hFm 0 (by rw [abs_zero]; linarith))
  have hCw : 0 ≤ Cw := by
    have := (hW0 0).trans (hWb 0)
    exact nonneg_of_mul_nonneg_left this (by positivity : 0 < 1 + |(0 : ℝ)| ^ (4 : ℝ))
  let D : ℝ := (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(K ^ 2 / (4 * τ)))
  have hD : 0 ≤ D := by positivity
  have hmom : ∀ (q : ℝ → ℝ) (N : ℝ), Continuous q → (∀ y, 0 ≤ q y) → 0 ≤ N →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * q y)) ≤ ENNReal.ofReal N →
      Integrable (fun y => Real.exp (-(1 / 2 * y ^ 2)) * q y) ∧
        (∫ y, Real.exp (-(1 / 2 * y ^ 2)) * q y) ≤ N := by
    intro q N hq hq0 hN hqN
    have hi := integrable_of_lintegral_ofReal_lt_top (by fun_prop)
      (fun y => mul_nonneg (Real.exp_pos _).le (hq0 y)) (hqN.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hi, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun y => mul_nonneg (Real.exp_pos _).le (hq0 y)) hi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hN hqN
  obtain ⟨hfi, hfI⟩ := hmom f Mf hfc hf0 hMf hfM
  obtain ⟨hgi, hgI⟩ := hmom g M hgc hg0 hM hgM
  -- Name the six source errors before taking any absolute-value estimates.
  let e₁ := fun y => heat τ (x - y) * g y * |W y - 1| * φ y
  let e₂ := fun y => heat τ (x - y) * g y * |W y - 1| * (1 - φ y)
  let e₃ := fun y => heat τ (x - y) * |g y - f y| * φ y
  let e₄ := fun y => heat τ (x - y) * |g y - f y| * (1 - φ y)
  let e₆ := fun y => heat τ (x - y) * f y * (1 - φ y)
  let E₁ := ∫ y, e₁ y
  let E₂ := ∫ y, e₂ y
  let E₃ := ∫ y, e₃ y
  let E₄ := ∫ y, e₄ y
  let E₅ := |(∫ y, heat τ (x - y) * (f y * φ y)) - f x|
  let E₆ := ∫ y, e₆ y
  have he0 : ∀ y, 0 ≤ e₁ y ∧ 0 ≤ e₂ y ∧ 0 ≤ e₃ y ∧ 0 ≤ e₄ y ∧ 0 ≤ e₆ y := by
    intro y
    have := hh0 y; have := hg0 y; have := hf0 y
    have := hφ0 y; have : 0 ≤ 1 - φ y := sub_nonneg.2 (hφ1 y)
    dsimp [e₁, e₂, e₃, e₄, e₆]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hpoint : ∀ y, |heat τ (x - y) * (W y * g y - f y * φ y)| ≤
      e₁ y + e₂ y + e₃ y + e₄ y + e₆ y := by
    intro y
    calc |heat τ (x - y) * (W y * g y - f y * φ y)|
        = |heat τ (x - y) * g y * (W y - 1) + heat τ (x - y) * (g y - f y) + e₆ y| := by
            congr 1; dsimp [e₆]; ring
      _ ≤ |heat τ (x - y) * g y * (W y - 1)| + |heat τ (x - y) * (g y - f y)| + |e₆ y| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = e₁ y + e₂ y + e₃ y + e₄ y + e₆ y := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hh0 y), abs_of_nonneg (hg0 y),
            abs_mul, abs_of_nonneg (hh0 y), abs_of_nonneg (he0 y).2.2.2.2]
          dsimp [e₁, e₂, e₃, e₄]
          ring
  -- `eq:fcont-1` and `eq:fcont-3`: compact bounds and unit heat mass.
  have hcore₁ : ∀ y, e₁ y ≤ (η₁ * (Fm + η)) * heat τ (x - y) := by
    intro y
    by_cases hy : |y| ≤ 4 * K + 1
    · have hgy : g y ≤ Fm + η := by linarith [(abs_lt.1 (hgf y hy)).2, hFm y hy]
      have hp := mul_le_mul (hW1 y hy).le hgy (hg0 y) hη₁.le
      calc e₁ y = heat τ (x - y) * (|W y - 1| * g y) * φ y := by dsimp [e₁]; ring
        _ ≤ heat τ (x - y) * (η₁ * (Fm + η)) * φ y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (hh0 y)) (hφ0 y)
        _ ≤ heat τ (x - y) * (η₁ * (Fm + η)) * 1 :=
            mul_le_mul_of_nonneg_left (hφ1 y) (mul_nonneg (hh0 y) (by positivity))
        _ = (η₁ * (Fm + η)) * heat τ (x - y) := by ring
    · simp only [e₁, hφzero y (not_le.1 hy), mul_zero]
      exact mul_nonneg (by positivity) (hh0 y)
  have hcore₃ : ∀ y, e₃ y ≤ η * heat τ (x - y) := by
    intro y
    by_cases hy : |y| ≤ 4 * K + 1
    · calc e₃ y ≤ heat τ (x - y) * η * φ y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgf y hy).le (hh0 y)) (hφ0 y)
        _ ≤ heat τ (x - y) * η * 1 :=
            mul_le_mul_of_nonneg_left (hφ1 y) (mul_nonneg (hh0 y) hη.le)
        _ = η * heat τ (x - y) := by ring
    · simp only [e₃, hφzero y (not_le.1 hy), mul_zero]
      exact mul_nonneg hη.le (hh0 y)
  have hi₁ : Integrable e₁ := (hheat_int.const_mul _).mono' (by fun_prop)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (he0 y).1]; exact hcore₁ y)
  have hi₃ : Integrable e₃ := (hheat_int.const_mul η).mono' (by fun_prop)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (he0 y).2.2.1]; exact hcore₃ y)
  have h1 : E₁ ≤ η₁ * (Fm + η) := by
    calc E₁ ≤ ∫ y, (η₁ * (Fm + η)) * heat τ (x - y) :=
            integral_mono hi₁ (hheat_int.const_mul _) hcore₁
      _ = η₁ * (Fm + η) := by rw [integral_const_mul, hheat_one, mul_one]
  have h3 : E₃ ≤ η := by
    calc E₃ ≤ ∫ y, η * heat τ (x - y) := integral_mono hi₃ (hheat_int.const_mul _) hcore₃
      _ = η := by rw [integral_const_mul, hheat_one, mul_one]
  -- `eq:fcont-5`: the compactly supported heat approximate identity, supplied by the caller.
  have h5 : E₅ ≤ a₅ := happ
  -- `eq:fcont-2`, `eq:fcont-4`, `eq:fcont-6`: combine tails without cancelling f.
  let b := fun y => D * (9 * (Cw + 1) * (Real.exp (-(1 / 2 * y ^ 2)) * g y) +
    Real.exp (-(1 / 2 * y ^ 2)) * g y + 2 * (Real.exp (-(1 / 2 * y ^ 2)) * f y))
  have htails : ∀ y, e₂ y + e₄ y + e₆ y ≤ b y := by
    intro y
    have hhy := hh0 y
    have hgy := hg0 y
    have hfy := hf0 y
    have hφ' : 0 ≤ 1 - φ y := sub_nonneg.2 (hφ1 y)
    have hφ_le : 1 - φ y ≤ 1 := sub_le_self 1 (hφ0 y)
    by_cases hy : |y| ≤ 4 * K
    · simp only [e₂, e₄, e₆, hφeq y hy, sub_self, mul_zero, add_zero]
      dsimp [b]
      have := hg0 y; have := hf0 y
      positivity
    · have hp0 : 0 ≤ 1 + |y| ^ (4 : ℝ) := by positivity
      have hW : |W y - 1| ≤ (Cw + 1) * (1 + |y| ^ (4 : ℝ)) := by
        have ha := abs_sub (W y) 1
        rw [abs_of_nonneg (hW0 y), abs_one] at ha
        nlinarith [hWb y, Real.rpow_nonneg (abs_nonneg y) (4 : ℝ)]
      have hgf' : |g y - f y| ≤ g y + f y := by
        simpa only [abs_of_nonneg (hg0 y), abs_of_nonneg (hf0 y)] using abs_sub (g y) (f y)
      have ht := heat_le_tail hτ hτ8 hK hx (not_le.1 hy)
      have hw : (1 + |y| ^ (4 : ℝ)) * Real.exp (-(y ^ 2)) ≤
          9 * Real.exp (-(1 / 2 * y ^ 2)) := by
        simpa only [one_mul, one_pow, div_one, show (1 : ℝ) + 8 = 9 by norm_num] using
          GaussianAnalysis.one_add_rpow_four_mul_exp_le (a := 1) one_pos y
      have hE : Real.exp (-(y ^ 2)) ≤ Real.exp (-(1 / 2 * y ^ 2)) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg y])
      calc e₂ y + e₄ y + e₆ y = heat τ (x - y) * (1 - φ y) *
            (g y * |W y - 1| + |g y - f y| + f y) := by dsimp [e₂, e₄, e₆]; ring
        _ ≤ heat τ (x - y) * (1 - φ y) *
            (g y * ((Cw + 1) * (1 + |y| ^ (4 : ℝ))) + (g y + f y) + f y) := by
              gcongr
        _ ≤ (D * Real.exp (-(y ^ 2))) * 1 *
            (g y * ((Cw + 1) * (1 + |y| ^ (4 : ℝ))) + (g y + f y) + f y) := by
              gcongr
        _ = D * ((Cw + 1) * g y * ((1 + |y| ^ (4 : ℝ)) * Real.exp (-(y ^ 2))) +
            g y * Real.exp (-(y ^ 2)) + 2 * f y * Real.exp (-(y ^ 2))) := by ring
        _ ≤ D * ((Cw + 1) * g y * (9 * Real.exp (-(1 / 2 * y ^ 2))) +
            g y * Real.exp (-(1 / 2 * y ^ 2)) + 2 * f y * Real.exp (-(1 / 2 * y ^ 2))) := by
              gcongr
        _ = b y := by dsimp [b]; ring
  have hbi : Integrable b := (((hgi.const_mul _).add hgi).add (hfi.const_mul 2)).const_mul D
  have hit : Integrable (fun y => e₂ y + e₄ y + e₆ y) := hbi.mono' (by fun_prop)
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(he0 y).2.1, (he0 y).2.2.2.1, (he0 y).2.2.2.2])]
      exact htails y)
  have hpart : ∀ q : ℝ → ℝ, Continuous q → (∀ y, 0 ≤ q y) →
      (∀ y, q y ≤ e₂ y + e₄ y + e₆ y) → Integrable q := by
    intro q hq hq0 hqle
    exact hit.mono' hq.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hq0 y)]; exact hqle y)
  have hi₂ : Integrable e₂ := hpart e₂ (by fun_prop) (fun y => (he0 y).2.1)
    (fun y => by linarith [(he0 y).2.2.2.1, (he0 y).2.2.2.2])
  have hi₄ : Integrable e₄ := hpart e₄ (by fun_prop) (fun y => (he0 y).2.2.2.1)
    (fun y => by linarith [(he0 y).2.1, (he0 y).2.2.2.2])
  have hi₆ : Integrable e₆ := hpart e₆ (by fun_prop) (fun y => (he0 y).2.2.2.2)
    (fun y => by linarith [(he0 y).2.1, (he0 y).2.2.2.1])
  have h246 : E₂ + E₄ + E₆ ≤ (9 * (Cw + 1) * M + M + 2 * Mf) * D := by
    have hb := integral_mono hit hbi htails
    rw [integral_add (f := fun y => e₂ y + e₄ y) (hi₂.add hi₄) hi₆,
      integral_add hi₂ hi₄] at hb
    dsimp [b] at hb
    rw [integral_const_mul, integral_add (f := fun y =>
        9 * (Cw + 1) * (Real.exp (-(1 / 2 * y ^ 2)) * g y) +
          Real.exp (-(1 / 2 * y ^ 2)) * g y) ((hgi.const_mul _).add hgi) (hfi.const_mul 2),
      integral_add (hgi.const_mul _) hgi, integral_const_mul, integral_const_mul] at hb
    have hN := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hgI (by positivity : 0 ≤ 9 * (Cw + 1))) hgI)
      (mul_le_mul_of_nonneg_left hfI (by norm_num : (0 : ℝ) ≤ 2))
    exact hb.trans ((mul_le_mul_of_nonneg_left hN hD).trans_eq (mul_comm _ _))
  -- Integrability justifies the six-term triangle inequality and the real readout.
  have hfφi : Integrable (fun y => heat τ (x - y) * (f y * φ y)) :=
    (hheat_int.const_mul Fm).mono' (by fun_prop) (ae_of_all _ fun y => by
      have hbound : f y * φ y ≤ Fm := by
        by_cases hy : |y| ≤ 4 * K + 1
        · exact (mul_le_of_le_one_right (hf0 y) (hφ1 y)).trans (hFm y hy)
        · rw [hφzero y (not_le.1 hy), mul_zero]; exact hFm0
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh0 y) (mul_nonneg (hf0 y) (hφ0 y)))]
      exact (mul_le_mul_of_nonneg_left hbound (hh0 y)).trans_eq (mul_comm _ _))
  have hsi := (((hi₁.add hi₂).add hi₃).add hi₄).add hi₆
  have hdi : Integrable (fun y => heat τ (x - y) * (W y * g y - f y * φ y)) :=
    hsi.mono' (by fun_prop) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hpoint y)
  have hki : Integrable (fun y => heat τ (x - y) * W y * g y) :=
    (hdi.add hfφi).congr (ae_of_all _ fun y => by dsimp; ring)
  have hk0 : ∀ y, 0 ≤ heat τ (x - y) * W y * g y := fun y =>
    mul_nonneg (mul_nonneg (hh0 y) (hW0 y)) (hg0 y)
  have hmW : Measurable fun y => ENNReal.ofReal (heat τ (x - y) * W y) :=
    (hhc.mul hWc).measurable.ennreal_ofReal
  have hQ : (∫⁻ y, ENNReal.ofReal (heat τ (x - y) * W y)
      ∂(volume.withDensity fun y => ENNReal.ofReal (g y))) =
      ENNReal.ofReal (∫ y, heat τ (x - y) * W y * g y) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hgc.measurable.ennreal_ofReal hmW,
      ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ hk0)]
    exact lintegral_congr fun y => by
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hg0 y), mul_comm (g y)]
  have hsum : |(∫ y, heat τ (x - y) * W y * g y) - f x| ≤ E₁ + E₂ + E₃ + E₄ + E₅ + E₆ := by
    have hb := norm_integral_le_of_norm_le hsi (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact hpoint y)
    simp only [Pi.add_apply] at hb
    rw [Real.norm_eq_abs,
      integral_add (f := fun y => e₁ y + e₂ y + e₃ y + e₄ y) (((hi₁.add hi₂).add hi₃).add hi₄) hi₆,
      integral_add (f := fun y => e₁ y + e₂ y + e₃ y) ((hi₁.add hi₂).add hi₃) hi₄,
      integral_add (f := fun y => e₁ y + e₂ y) (hi₁.add hi₂) hi₃, integral_add hi₁ hi₂] at hb
    have heq : (∫ y, heat τ (x - y) * W y * g y) =
        (∫ y, heat τ (x - y) * (W y * g y - f y * φ y)) +
          ∫ y, heat τ (x - y) * (f y * φ y) := by
      rw [← integral_add hdi hfφi]
      exact integral_congr_ae (ae_of_all _ fun y => by dsimp; ring)
    rw [heq, add_sub_assoc]
    have ha := abs_add_le (∫ y, heat τ (x - y) * (W y * g y - f y * φ y))
      ((∫ y, heat τ (x - y) * (f y * φ y)) - f x)
    dsimp [E₁, E₂, E₃, E₄, E₅, E₆]
    linarith
  refine ⟨by rw [hQ]; exact ENNReal.ofReal_lt_top, ?_⟩
  rw [hQ, ENNReal.toReal_ofReal (integral_nonneg hk0)]
  linarith

open Filter ProbabilityTheory Topology in
open scoped NNReal in
/-- The uniform density limit in `prop:IC:fcont`, also allowing nonnegative densities
that vanish, with both kernel orientations on one common event. -/
theorem isRnField_superposition_density_limit :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ B K T : ℝ, 0 < B → 0 < K → 0 < T →
        ∀ f : ℝ → ℝ, Continuous f → (∀ y, 0 ≤ f y) →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)) < ∞ →
        ∀ M ε : ℝ, 0 < ε → ∃ R η δ : ℝ, 0 < η ∧ 0 < δ ∧
          ∀ g : ℝ → ℝ, Continuous g → (∀ y, 0 ≤ g y) →
            (∀ y ∈ Set.Icc (-R) R, |g y - f y| < η) →
            (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * g y)) ≤ ENNReal.ofReal M →
            ∀ (s t x β : ℝ) (h : s < t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
              t - s < δ → x ∈ Set.Icc (-K) K → β ∈ Set.Icc (-B) B →
              terminalSuperposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g y))) < ∞ ∧
              superposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g y))) < ∞ ∧
              |(terminalSuperposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g y)))).toReal - f x| < ε ∧
              |(superposition (Z ω) β s t x h
                (volume.withDensity (fun y => ENNReal.ofReal (g y)))).toReal - f x| < ε := by
  intro Ω _ P _ W hW Z hZ
  obtain ⟨I, _, V, U, _, hcommon⟩ := isRnField_exists_dyadic_sums_common_event P W Z hZ
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ, hcommon] with ω hω hcω
  have hdiag : ∀ t x y β : ℝ, Z ω (⟨(t, y, t, x), le_refl t⟩, β) = 1 := hcω.2.1
  intro B K T hB hK hT f hf hf0 hfGauss M ε hε
  let Mf := (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)).toReal
  have hMf : 0 ≤ Mf := ENNReal.toReal_nonneg
  have hfM : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * f y)) ≤
      ENNReal.ofReal Mf := (ENNReal.ofReal_toReal hfGauss.ne).symm.le
  set R : ℝ := 4 * K + 1 with hR_def
  have hR : 0 < R := by positivity
  -- the polynomial bound of `rem:nogo` at `(T, B)`
  obtain ⟨C₀, hC₀, hC₀b⟩ := hω T B hT hB
  set Cw : ℝ := C₀ * (1 + K ^ (4 : ℝ)) with hCw_def
  have hCw : 0 ≤ Cw := by positivity
  -- the bound of `f` on the compact core
  obtain ⟨Fm, hFm⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  have hFm' : ∀ y, |y| ≤ R → f y ≤ Fm := fun y hy => by
    have := hFm y (abs_le.1 hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)] at this
    exact this
  have hFm0 : 0 ≤ Fm := (hf0 0).trans (hFm' 0 (by rw [abs_zero]; linarith))
  set η : ℝ := ε / 6 with hη_def
  have hη : 0 < η := by positivity
  set η₁ : ℝ := ε / (6 * (Fm + η + 1)) with hη₁_def
  have hη₁ : 0 < η₁ := by positivity
  have hη₁b : η₁ * (Fm + η) ≤ ε / 6 := by
    rw [hη₁_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- `eq:fcont-1`: diagonal values and uniform continuity on the compact box
  set H : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
    Z ω (⟨(p.1 - |p.2.1|, p.2.2.1, p.1, p.2.2.2.1), sub_le_self _ (abs_nonneg _)⟩, p.2.2.2.2)
    with hH_def
  have hHc : Continuous H := by
    apply (Z ω).continuous.comp
    fun_prop
  set lo : ℝ × ℝ × ℝ × ℝ × ℝ := (-T, -(2 * T), -R, -R, -B) with hlo
  set hi : ℝ × ℝ × ℝ × ℝ × ℝ := (T, 2 * T, R, R, B) with hhi
  have hHu := (isCompact_Icc (a := lo) (b := hi)).uniformContinuousOn_of_continuous
    hHc.continuousOn
  obtain ⟨δ₁, hδ₁, hHδ⟩ := Metric.uniformContinuousOn_iff.1 hHu η₁ hη₁
  have hnear : ∀ (s t y x β : ℝ) (h : s ≤ t), s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
      |y| ≤ R → |x| ≤ R → β ∈ Set.Icc (-B) B → t - s < δ₁ →
      |Z ω (⟨(s, y, t, x), h⟩, β) - 1| < η₁ := by
    intro s t y x β h hs ht hy hx hβ hst
    have hmem1 : (t, t - s, y, x, β) ∈ Set.Icc lo hi := by
      simp only [hlo, hhi, Set.mem_Icc, Prod.mk_le_mk]
      refine ⟨⟨ht.1, ?_, (abs_le.1 hy).1, (abs_le.1 hx).1, hβ.1⟩,
        ⟨ht.2, ?_, (abs_le.1 hy).2, (abs_le.1 hx).2, hβ.2⟩⟩
      · linarith [hs.2, ht.1]
      · linarith [hs.1, ht.2]
    have hmem0 : (t, (0 : ℝ), y, x, β) ∈ Set.Icc lo hi := by
      simp only [hlo, hhi, Set.mem_Icc, Prod.mk_le_mk]
      refine ⟨⟨ht.1, ?_, (abs_le.1 hy).1, (abs_le.1 hx).1, hβ.1⟩,
        ⟨ht.2, ?_, (abs_le.1 hy).2, (abs_le.1 hx).2, hβ.2⟩⟩
      · linarith [hs.2, hs.1, ht.1]
      · linarith [hs.2, hs.1, ht.1]
    have hdist : dist (t, t - s, y, x, β) (t, (0 : ℝ), y, x, β) < δ₁ := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      simp only [max_eq_left, sub_nonneg, h, max_eq_right]
      exact hst
    have hval := hHδ _ hmem1 _ hmem0 hdist
    have e1 : H (t, t - s, y, x, β) = Z ω (⟨(s, y, t, x), h⟩, β) := by
      simp only [hH_def]
      congr 3
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      ring_nf
    have e0 : H (t, (0 : ℝ), y, x, β) = 1 := by
      simp only [hH_def]
      rw [← hdiag t x y β]
      congr 3
      rw [abs_zero, sub_zero]
    rw [e1, e0, Real.dist_eq] at hval
    exact hval
  -- `eq:fcont-5`: the approximate identity for the compact part `f φ`
  set φ : ℝ → ℝ := fun y => max 0 (min 1 (4 * K + 1 - |y|)) with hφ_def
  obtain ⟨-, happ⟩ := GaussianAnalysis.gaussianPDFReal_approximate_identity
    (fun y => f y * φ y) (hf.mul (continuous_cutoff (4 * K)))
    (hasCompactSupport_cutoff (4 * K)).mul_left
  obtain ⟨δ₅, hδ₅, happ⟩ := happ (ε / 6) (by positivity)
  -- Gaussian moments determine the common constant for the three tails.
  set M' : ℝ := max M 0 with hM'_def
  have hM' : 0 ≤ M' := le_max_right _ _
  set A : ℝ := 9 * (Cw + 1) * M' + M' + 2 * Mf with hA_def
  have hA : 0 ≤ A := by positivity
  set δ₆ : ℝ := (ε * K ^ 2 / (24 * A + 1)) ^ 2 with hδ₆_def
  have hδ₆ : 0 < δ₆ := by positivity
  refine ⟨R, η, min (min δ₁ δ₅) (min δ₆ (1 / 8)), hη, by positivity,
    fun g hg hg0 hgf hgM s t x β h hs ht hst hx hβ => ?_⟩
  have hτ : 0 < t - s := sub_pos.2 h
  have hst₁ : t - s < δ₁ := lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_left _ _))
  have hst₅ : t - s < δ₅ := lt_of_lt_of_le hst ((min_le_left _ _).trans (min_le_right _ _))
  have hst₆ : t - s < δ₆ := lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _))
  have hst₈ : t - s ≤ 1 / 8 :=
    (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_right _ _))).le
  have hxK : |x| ≤ K := abs_le.2 hx
  have hxR : |x| ≤ R := by rw [hR_def]; linarith
  have hgM' : (∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 2 * y ^ 2)) * g y)) ≤ ENNReal.ofReal M' :=
    hgM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hgf' : ∀ y, |y| ≤ 4 * K + 1 → |g y - f y| < η := fun y hy => hgf y (abs_le.1 hy)
  have hb := fun y x' => hC₀b s y t x' β h.le hs ht hβ
  have hK4 : ∀ x' : ℝ, |x'| ≤ K → ∀ y : ℝ,
      C₀ * (1 + |x'| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) ≤ Cw * (1 + |y| ^ (4 : ℝ)) := by
    intro x' hx' y
    have h1 : |x'| ^ (4 : ℝ) ≤ K ^ (4 : ℝ) := Real.rpow_le_rpow (abs_nonneg _) hx' (by norm_num)
    have h2 : 0 ≤ |y| ^ (4 : ℝ) := by positivity
    have h3 : 0 ≤ K ^ (4 : ℝ) := by positivity
    rw [hCw_def, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    nlinarith [mul_nonneg h3 h2]
  -- the approximate-identity term
  have happx : |(∫ y, heat (t - s) (x - y) * (f y * φ y)) - f x| < ε / 6 := by
    have h5 := (happ (NNReal.mk (t - s) hτ.le) hτ hst₅ x).1
    have hφx : φ x = 1 := cutoff_eq_one (by linarith)
    simp only [hφx, mul_one] at h5
    simpa only [← heat_eq_centered_gaussianPDFReal hτ] using h5
  -- the combined tails of `eq:fcont-2`, `eq:fcont-4`, `eq:fcont-6` are small
  have htail : A * ((Real.sqrt (2 * Real.pi * (t - s)))⁻¹ *
      Real.exp (-(K ^ 2 / (4 * (t - s))))) < ε / 6 + ε / 6 := by
    have hv : 0 < K ^ 2 / (4 * (t - s)) := by positivity
    have hexp : Real.exp (-(K ^ 2 / (4 * (t - s)))) ≤ 4 * (t - s) / K ^ 2 := by
      have := Real.add_one_le_exp (K ^ 2 / (4 * (t - s)))
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith
    have hsq : (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * (t - s) ≤ Real.sqrt (t - s) := by
      have h1 : Real.sqrt (t - s) ≤ Real.sqrt (2 * Real.pi * (t - s)) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
      have h2 : 0 < Real.sqrt (t - s) := Real.sqrt_pos.2 hτ
      rw [inv_mul_le_iff₀ (by positivity)]
      calc t - s = Real.sqrt (t - s) * Real.sqrt (t - s) :=
            (Real.mul_self_sqrt hτ.le).symm
        _ ≤ Real.sqrt (2 * Real.pi * (t - s)) * Real.sqrt (t - s) :=
            mul_le_mul_of_nonneg_right h1 h2.le
    have hsqrt : Real.sqrt (t - s) < ε * K ^ 2 / (24 * A + 1) := by
      rw [show ε * K ^ 2 / (24 * A + 1) = Real.sqrt δ₆ by
        rw [hδ₆_def, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_lt_sqrt hτ.le hst₆
    have hD : (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * Real.exp (-(K ^ 2 / (4 * (t - s)))) ≤
        4 / K ^ 2 * Real.sqrt (t - s) := by
      calc (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * Real.exp (-(K ^ 2 / (4 * (t - s))))
          ≤ (Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * (4 * (t - s) / K ^ 2) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 4 / K ^ 2 * ((Real.sqrt (2 * Real.pi * (t - s)))⁻¹ * (t - s)) := by ring
        _ ≤ 4 / K ^ 2 * Real.sqrt (t - s) := mul_le_mul_of_nonneg_left hsq (by positivity)
    calc A * ((Real.sqrt (2 * Real.pi * (t - s)))⁻¹ *
          Real.exp (-(K ^ 2 / (4 * (t - s)))))
        ≤ A * (4 / K ^ 2 * Real.sqrt (t - s)) := mul_le_mul_of_nonneg_left hD hA
      _ ≤ A * (4 / K ^ 2 * (ε * K ^ 2 / (24 * A + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt.le (by positivity)) hA
      _ = ε / 6 * (24 * A / (24 * A + 1)) := by
          field_simp
          ring_nf
      _ ≤ ε / 6 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ < ε / 6 + ε / 6 := by linarith
  -- the two orientations
  have hsup := density_six_term hτ hst₈ hK hxK hM' hMf
    (W := fun y => Z ω (⟨(s, y, t, x), h.le⟩, β)) (by fun_prop)
    (fun y => le_trans (by positivity) (hb y x).1)
    (fun y => ((hb y x).2).trans (hK4 x hxK y))
    (fun y hy => hnear s t y x β h.le hs ht hy hxR hβ hst₁) hf hf0 hFm' hfM hg hg0 hgf' hgM' happx.le
  have hter := density_six_term hτ hst₈ hK hxK hM' hMf
    (W := fun y => Z ω (⟨(s, x, t, y), h.le⟩, β)) (by fun_prop)
    (fun y => le_trans (by positivity) (hb x y).1)
    (fun y => ((hb x y).2.trans (le_of_eq (by ring))).trans (hK4 x hxK y))
    (fun y hy => hnear s t x y β h.le hs ht hxR hy hβ hst₁) hf hf0 hFm' hfM hg hg0 hgf' hgM' happx.le
  have hterm_eq : terminalSuperposition (Z ω) β s t x h
      (volume.withDensity (fun y => ENNReal.ofReal (g y))) =
      ∫⁻ y, ENNReal.ofReal (heat (t - s) (x - y) * Z ω (⟨(s, x, t, y), h.le⟩, β))
        ∂(volume.withDensity fun y => ENNReal.ofReal (g y)) := by
    unfold terminalSuperposition
    refine lintegral_congr fun y => ?_
    rw [HeatKernel.heat_eq_of_pos hτ, HeatKernel.heat_eq_of_pos hτ, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
  have hfinal : ∀ v : ℝ, v ≤ η₁ * (Fm + η) + η + ε / 6 +
      A * ((Real.sqrt (2 * Real.pi * (t - s)))⁻¹ *
        Real.exp (-(K ^ 2 / (4 * (t - s))))) → v < ε := by
    intro v hv
    linarith
  refine ⟨?_, hsup.1, ?_, hfinal _ hsup.2⟩
  · rw [hterm_eq]
    exact hter.1
  · rw [hterm_eq]
    exact hfinal _ hter.2

end GreensCDRP
end
