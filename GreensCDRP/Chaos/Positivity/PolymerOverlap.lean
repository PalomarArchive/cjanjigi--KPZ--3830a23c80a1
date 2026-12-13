module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Positivity.PolymerCollision
import GreensCDRP.Chaos.Positivity.PolymerKernelBound
import GreensCDRP.Analysis.RhoKCoefficient
import GreensCDRP.Analysis.RhoKCoefficientSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Run 093 intake: pos_O2

Polymer overlaps satisfy uniform exponential and overlap-weighted exponential moment bounds.

Origin: Run 090 (drafting), audited in Run 093 (group IPDb)
-/

open MeasureTheory RandomWalk
open scoped BigOperators ENNReal

public section

namespace GreensCDRP

/-- The coefficient `a_k = √π / (2^k Γ((k+1)/2))`, local to this proof. -/
private noncomputable def ovCf (k : ℕ) : ℝ :=
  Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))

private lemma ovCf_nonneg (k : ℕ) : 0 ≤ ovCf k := (rhoK_norm_coefficient_pos k).le

private lemma ovCf_le_one : ∀ k : ℕ, ovCf k ≤ 1 ∧ ovCf (k + 1) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨le_of_eq rhoK_norm_coefficient_zero, ?_⟩
    have h1 : (((0 + 1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
    have hs : Real.sqrt Real.pi ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt Real.pi_le_four
    unfold ovCf
    rw [h1, Real.Gamma_one, pow_one, mul_one, div_le_one (by norm_num)]
    exact hs
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : ovCf (k + 2) = ovCf k / (2 * ((k : ℝ) + 1)) := rhoK_norm_coefficient_add_two k
    rw [show k + 1 + 1 = k + 2 by ring, hrec]
    have hpos : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    calc ovCf k / (2 * ((k : ℝ) + 1)) ≤ ovCf k :=
          div_le_self (ovCf_nonneg k) hpos
      _ ≤ 1 := ih.1

/-- The Gamma series of the statement is summable at every nonnegative argument. -/
private lemma summable_overlap_series (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
      Real.Gamma (((k : ℝ) + 1) / 2)) := by
  set y : ℝ := 2 * Real.sqrt Real.pi * x with hy
  have hy0 : 0 ≤ y := by positivity
  have hsum := summable_sqrt_rhoK_norm_coefficient 0 y
  simp only [pow_zero, one_mul] at hsum
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hsum
  · have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
    have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    positivity
  · have heq : x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) =
        ovCf k * y ^ k := by
      have hG : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      unfold ovCf
      rw [Real.Gamma_one_half_eq, hy]
      field_simp
      ring
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy0 k)
    have h1 := (ovCf_le_one k).1
    have h0 := ovCf_nonneg k
    change ovCf k ≤ Real.sqrt (ovCf k)
    rw [Real.le_sqrt h0 h0]
    nlinarith

/-- A single function of the exponent controls both moments, uniformly before n.
The auxiliary Gamma series is explicitly summable; no named constant definition is added. -/
theorem polymerOverlap_exponential_bounds :
    ∃ (C : ℝ) (M : ℝ → ℝ), 1 ≤ C ∧
      (∀ A : ℝ, 0 < A →
        Summable (fun k : ℕ => (2 * A * Real.exp A * C) ^ k *
          Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) ∧
        M A = max 1 (Real.exp A * C *
          ∑' k : ℕ, (2 * A * Real.exp A * C) ^ k *
            Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) ∧
        1 ≤ M A) ∧
      ∀ (A : ℝ), 0 < A → ∀ n : ℕ,
        (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          Real.exp (A * (polymerOverlap n e f : ℝ) /
            Real.sqrt (polymerLength n : ℝ))) ≤ M A ∧
        (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          (polymerOverlap n e f : ℝ) *
            Real.exp (A * (polymerOverlap n e f : ℝ) /
              Real.sqrt (polymerLength n : ℝ))) ≤
          M (2 * A) * Real.sqrt (polymerLength n : ℝ) / A := by
  obtain ⟨C, hC, hL2⟩ := polymerKernel_norm_bound
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  set M : ℝ → ℝ := fun A => max 1 (Real.exp A * C *
    ∑' k : ℕ, (2 * A * Real.exp A * C) ^ k *
      Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) with hM
  -- the first moment bound, for every positive exponent
  have key : ∀ A : ℝ, 0 < A → ∀ n : ℕ,
      (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        Real.exp (A * (polymerOverlap n e f : ℝ) /
          Real.sqrt (polymerLength n : ℝ))) ≤ M A := by
    intro A hA n
    set s : ℝ := Real.sqrt (polymerLength n : ℝ) with hs
    have hN : (2 : ℝ) ≤ (polymerLength n : ℝ) := by
      unfold polymerLength; push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs1 : 1 ≤ s := by
      rw [hs, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
    set x : ℝ := 2 * A * Real.exp A * C with hx
    have hx0 : 0 ≤ x := by positivity
    have hsum := summable_overlap_series x hx0
    set w : ℝ := Real.exp (A / s) with hw
    set v : ℝ := w - 1 with hv
    have hAs : 0 ≤ A / s := div_nonneg hA.le hs0.le
    have hv0 : 0 ≤ v := by
      rw [hv, hw, sub_nonneg]; exact Real.one_le_exp hAs
    -- the duration-one mesh
    have hmesh : Real.sqrt (polymerMesh n 1) = 1 / s := by
      rw [polymerMesh, hs, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ (polymerLength n : ℝ)),
        Real.sqrt_one]
    -- exp v ≤ x e^x shape: v ≤ (A / s) e^A
    have hvle : v ≤ A / s * Real.exp A := by
      have h1 : 1 - A / s ≤ Real.exp (-(A / s)) := by
        have := Real.add_one_le_exp (-(A / s)); linarith
      have h2 : Real.exp (A / s) * Real.exp (-(A / s)) = 1 := by
        rw [← Real.exp_add]; simp
      have h3 : v ≤ A / s * Real.exp (A / s) := by
        rw [hv, hw]
        have hw0 : 0 < Real.exp (A / s) := Real.exp_pos _
        nlinarith [mul_le_mul_of_nonneg_left h1 hw0.le]
      have h4 : Real.exp (A / s) ≤ Real.exp A := by
        apply Real.exp_le_exp.mpr
        exact div_le_self hA.le hs1
      calc v ≤ A / s * Real.exp (A / s) := h3
        _ ≤ A / s * Real.exp A := mul_le_mul_of_nonneg_left h4 hAs
    have hratio : 2 * v / Real.sqrt (polymerMesh n 1) = 2 * v * s := by
      rw [hmesh]; field_simp
    have hr0 : 0 ≤ 2 * v * s := by positivity
    have hrle : 2 * v * s ≤ 2 * A * Real.exp A := by
      have := mul_le_mul_of_nonneg_left hvle (show (0 : ℝ) ≤ 2 * s by positivity)
      calc 2 * v * s = 2 * s * v := by ring
        _ ≤ 2 * s * (A / s * Real.exp A) := this
        _ = 2 * A * Real.exp A := by field_simp
    -- pointwise: exp (A L / s) = w (1 + v)^{L*}
    have hpt : ∀ e f : Fin (polymerLength n) → Bool,
        Real.exp (A * (polymerOverlap n e f : ℝ) / s) =
          w * (1 + v) ^ polymerInteriorOverlap n e f := by
      intro e f
      rw [hv, add_sub_cancel, polymerOverlap, hw, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have hO1 := polymerOverlap_generating_polynomial n 1 v one_pos hv0
    calc (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          Real.exp (A * (polymerOverlap n e f : ℝ) / s))
        = w * 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            (1 + v) ^ polymerInteriorOverlap n e f := by
          simp_rw [hpt, Finset.mul_expect]
      _ = w * ∑ k ∈ Finset.range (polymerLength n),
            (2 * v / Real.sqrt (polymerMesh n 1)) ^ k *
              (eLpNorm (polymerKernel n k 1) 2 volume).toReal ^ 2 := by rw [hO1]
      _ ≤ w * ∑ k ∈ Finset.range (polymerLength n),
            C * (x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Real.exp_pos _).le
          rw [hratio]
          have hb := hL2 n k 1 one_pos
          rw [Real.one_rpow, mul_one] at hb
          have hG : 0 ≤ Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) := by
            have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
            have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
            positivity
          have hpow : (2 * v * s) ^ k ≤ (2 * A * Real.exp A) ^ k :=
            pow_le_pow_left₀ hr0 hrle k
          calc (2 * v * s) ^ k * (eLpNorm (polymerKernel n k 1) 2 volume).toReal ^ 2
              ≤ (2 * v * s) ^ k * (C ^ (k + 1) * Real.Gamma (1 / 2) ^ (k + 1) /
                  Real.Gamma (((k : ℝ) + 1) / 2)) :=
                mul_le_mul_of_nonneg_left hb (pow_nonneg hr0 k)
            _ = (2 * v * s) ^ k * C ^ (k + 1) *
                  (Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by ring
            _ ≤ (2 * A * Real.exp A) ^ k * C ^ (k + 1) *
                  (Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by
                gcongr
            _ = C * (x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
                  Real.Gamma (((k : ℝ) + 1) / 2)) := by
                rw [hx, mul_pow, pow_succ]; ring
      _ = w * (C * ∑ k ∈ Finset.range (polymerLength n),
            x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp A * (C * ∑' k : ℕ,
            x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2)) := by
          have hnn : ∀ k : ℕ, 0 ≤ x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
              Real.Gamma (((k : ℝ) + 1) / 2) := fun k => by
            have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
            have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
            positivity
          have hfin : ∑ k ∈ Finset.range (polymerLength n),
              x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) ≤
              ∑' k : ℕ, x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
                Real.Gamma (((k : ℝ) + 1) / 2) :=
            hsum.sum_le_tsum _ (fun k _ => hnn k)
          have htn : 0 ≤ ∑' k : ℕ, x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
              Real.Gamma (((k : ℝ) + 1) / 2) := tsum_nonneg hnn
          have hwle : w ≤ Real.exp A := Real.exp_le_exp.mpr (div_le_self hA.le hs1)
          have hfn : 0 ≤ ∑ k ∈ Finset.range (polymerLength n),
              x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2) :=
            Finset.sum_nonneg fun k _ => hnn k
          calc w * (C * ∑ k ∈ Finset.range (polymerLength n),
                x ^ k * Real.Gamma (1 / 2) ^ (k + 1) / Real.Gamma (((k : ℝ) + 1) / 2))
              ≤ w * (C * ∑' k : ℕ, x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
                  Real.Gamma (((k : ℝ) + 1) / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin hC0)
                  (Real.exp_pos _).le
            _ ≤ Real.exp A * (C * ∑' k : ℕ, x ^ k * Real.Gamma (1 / 2) ^ (k + 1) /
                  Real.Gamma (((k : ℝ) + 1) / 2)) :=
                mul_le_mul_of_nonneg_right hwle (mul_nonneg hC0 htn)
      _ ≤ M A := by
          rw [hM, hx, ← mul_assoc]
          exact le_max_right _ _
  refine ⟨C, M, hC, fun A hA => ⟨summable_overlap_series _ (by positivity), rfl,
    le_max_left _ _⟩, fun A hA n => ⟨key A hA n, ?_⟩⟩
  -- the overlap-weighted moment, through `t ≤ e^t` and the bound at `2A`
  set s : ℝ := Real.sqrt (polymerLength n : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by unfold polymerLength; positivity)
  have hpt : ∀ e f : Fin (polymerLength n) → Bool,
      (polymerOverlap n e f : ℝ) * Real.exp (A * (polymerOverlap n e f : ℝ) / s) ≤
        s / A * Real.exp (2 * A * (polymerOverlap n e f : ℝ) / s) := by
    intro e f
    set L : ℝ := (polymerOverlap n e f : ℝ)
    set t : ℝ := A * L / s with ht
    have htle : t ≤ Real.exp t := by have := Real.add_one_le_exp t; linarith
    have hL : L = s / A * t := by rw [ht]; field_simp
    have h2 : 2 * A * L / s = t + t := by rw [ht]; ring
    rw [h2, Real.exp_add, hL]
    have he : 0 ≤ Real.exp t := (Real.exp_pos t).le
    have hsA : 0 ≤ s / A := div_nonneg hs0.le hA.le
    calc s / A * t * Real.exp t ≤ s / A * Real.exp t * Real.exp t := by
          gcongr
      _ = s / A * (Real.exp t * Real.exp t) := by ring
  calc (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        (polymerOverlap n e f : ℝ) * Real.exp (A * (polymerOverlap n e f : ℝ) / s))
      ≤ 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          s / A * Real.exp (2 * A * (polymerOverlap n e f : ℝ) / s) :=
        Finset.expect_le_expect fun e _ => Finset.expect_le_expect fun f _ => hpt e f
    _ = s / A * 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
          Real.exp (2 * A * (polymerOverlap n e f : ℝ) / s) := by
        simp_rw [Finset.mul_expect]
    _ ≤ s / A * M (2 * A) :=
        mul_le_mul_of_nonneg_left (key (2 * A) (by positivity) n)
          (div_nonneg hs0.le hA.le)
    _ = M (2 * A) * s / A := by ring

end GreensCDRP

end
