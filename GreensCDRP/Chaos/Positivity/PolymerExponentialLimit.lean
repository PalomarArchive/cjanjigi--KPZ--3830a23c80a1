module

public import GreensCDRP.Chaos.Positivity.PolymerObjects
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.Analysis.SpecialFunctions.Exp

import GreensCDRP.Chaos.Positivity.PolymerMoments
import GreensCDRP.Chaos.Positivity.PolymerChaosLimit
import GreensCDRP.Chaos.Positivity.PolymerOverlap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-!
# Run 093 intake: pos_Q3

Exponential polymer partitions satisfy comparison bounds and converge in L² to the normalized chaos sum.

Origin: Run 090 (drafting), audited in Run 093 (group IPDb)
-/

open MeasureTheory RandomWalk Filter Topology
open scoped BigOperators ENNReal

public section

namespace GreensCDRP

private lemma toReal_eLpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h0 : 0 ≤ ∫ ω, ‖f ω‖ ^ (2 : ℝ≥0∞).toReal ∂P :=
    integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (by positivity)]
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by rw [h2] at h0; exact h0)]
  norm_num

/-- `e^x - 1 - x ≤ (x²/2) e^x` for `x ≥ 0`. -/
private lemma exp_sub_one_sub_le (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 / 2 * Real.exp x := by
  let ψ : ℝ → ℝ := fun t => t ^ 2 / 2 - 1 + (1 + t) * Real.exp (-t)
  have hd : ∀ t, HasDerivAt ψ (t - t * Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1
      push_cast; ring
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) * Real.exp (-t))
        (1 * Real.exp (-t) + (1 + t) * (Real.exp (-t) * (-1))) t :=
      ((hasDerivAt_id t).const_add 1).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    convert (h1.sub_const 1).add h2 using 1
    ring
  have hmono : Monotone ψ := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => by
      rw [(hd t).deriv]
      rcases le_total 0 t with ht | ht
      · have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      · have : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
        nlinarith)
  have h0 : ψ 0 ≤ ψ x := hmono hx
  simp only [ψ] at h0
  norm_num at h0
  have hexp : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos x
  have hm := mul_le_mul_of_nonneg_left h0 hpos.le
  nlinarith [hm, hexp]

/-- `a (a^m - b^m) ≤ m (a - b) a^m` for `0 ≤ b ≤ a`. -/
private lemma mul_pow_sub_pow_le (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (m : ℕ) :
    a * (a ^ m - b ^ m) ≤ m * (a - b) * a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : 0 ≤ a := hb.trans hab
    have hbm : b ^ m ≤ a ^ m := pow_le_pow_left₀ hb hab m
    have t1 : a * (a * (a ^ m - b ^ m)) ≤ a * (m * (a - b) * a ^ m) :=
      mul_le_mul_of_nonneg_left ih ha
    have t2 : a * (a - b) * b ^ m ≤ a * (a - b) * a ^ m :=
      mul_le_mul_of_nonneg_left hbm (mul_nonneg ha (sub_nonneg.mpr hab))
    calc a * (a ^ (m + 1) - b ^ (m + 1))
        = a * (a * (a ^ m - b ^ m)) + a * (a - b) * b ^ m := by ring
      _ ≤ a * (m * (a - b) * a ^ m) + a * (a - b) * a ^ m := add_le_add t1 t2
      _ = ((m + 1 : ℕ) : ℝ) * (a - b) * a ^ (m + 1) := by push_cast; ring

/-- `e^{xm} - (1+x)^m ≤ (x²/2) m e^{xm}` for `x ≥ 0`. -/
private lemma exp_mul_sub_one_add_pow_le (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    Real.exp (x * m) - (1 + x) ^ m ≤ x ^ 2 / 2 * (m * Real.exp (x * m)) := by
  have hb : 0 ≤ 1 + x := by linarith
  have hab : 1 + x ≤ Real.exp x := by have := Real.add_one_le_exp x; linarith
  have h1 := mul_pow_sub_pow_le (Real.exp x) (1 + x) hb hab m
  have h2 := exp_sub_one_sub_le x hx
  have ha : 0 < Real.exp x := Real.exp_pos x
  have hem : Real.exp (x * m) = Real.exp x ^ m := by rw [mul_comm, Real.exp_nat_mul]
  rw [hem]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpm : 0 ≤ Real.exp x ^ m := pow_nonneg ha.le m
  have h3 : (m : ℝ) * (Real.exp x - (1 + x)) * Real.exp x ^ m ≤
      (m : ℝ) * (x ^ 2 / 2 * Real.exp x) * Real.exp x ^ m := by
    have : Real.exp x - (1 + x) ≤ x ^ 2 / 2 * Real.exp x := by linarith
    gcongr
  have h4 : Real.exp x * (Real.exp x ^ m - (1 + x) ^ m) ≤
      Real.exp x * (x ^ 2 / 2 * (m * Real.exp x ^ m)) := by
    calc Real.exp x * (Real.exp x ^ m - (1 + x) ^ m) ≤ _ := h1
      _ ≤ _ := h3
      _ = Real.exp x * (x ^ 2 / 2 * (m * Real.exp x ^ m)) := by ring
  exact le_of_mul_le_mul_left h4 ha

/-- Exact endpoint comparison and interior exponential versus linear comparison. -/
theorem polymerPartition_comparison :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W → ∀ (n : ℕ) (τ l : ℝ), 0 < τ →
      let G := fun ω j => W (polymerCellLp n τ j) ω
      let R := fun ω => polymerPartition n l (G ω)
      let S := fun ω => polymerInteriorPartition n l (G ω)
      let Q := fun ω => polymerLinearPartition n l (G ω)
      MemLp R 2 P ∧ MemLp S 2 P ∧ MemLp Q 2 P ∧
      Integrable (fun ω => (S ω - Q ω) ^ 2) P ∧
      Integrable (fun ω => (R ω - S ω) ^ 2) P ∧
      (eLpNorm (fun ω => S ω - Q ω) 2 P).toReal ^ 2 ≤
        l ^ 4 / 2 *
          (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            (polymerInteriorOverlap n e f : ℝ) *
              Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ))) ∧
      (eLpNorm (fun ω => R ω - S ω) 2 P).toReal ^ 2 =
        (Real.exp (l ^ 2) - 1) *
          (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ))) := by
  intro Ω _ P W hW n τ l hτ G R S Q
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  obtain ⟨hRm, hSm, hQm, -⟩ := measurable_polymerPartitions Ω P W hW n τ l
  have hRm' : Measurable R := hRm
  have hSm' : Measurable S := hSm
  have hQm' : Measurable Q := hQm
  have hmom := polymerPartition_moments Ω P W hW n τ l hτ
  obtain ⟨-, -, ⟨hR2i, hR2⟩, -, ⟨hS2i, hS2⟩, ⟨hQ2i, hQ2⟩, ⟨hSQi, hSQ⟩, ⟨hRSi, hRS⟩⟩ := hmom
  have hR2i' : Integrable (fun ω => R ω ^ 2) P := hR2i
  have hS2i' : Integrable (fun ω => S ω ^ 2) P := hS2i
  have hQ2i' : Integrable (fun ω => Q ω ^ 2) P := hQ2i
  have hSQi' : Integrable (fun ω => S ω * Q ω) P := hSQi
  have hRSi' : Integrable (fun ω => R ω * S ω) P := hRSi
  set E1 : ℝ := 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
    Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ)) with hE1
  set E2 : ℝ := 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
    (1 + l ^ 2) ^ polymerInteriorOverlap n e f with hE2
  have hR2' : ∫ ω, R ω ^ 2 ∂P = Real.exp (l ^ 2) * E1 := by
    rw [show ∫ ω, R ω ^ 2 ∂P = _ from hR2, hE1, Finset.mul_expect]
    refine Finset.expect_congr rfl fun e _ => ?_
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun f _ => ?_
    rw [← Real.exp_add, polymerOverlap]
    congr 1
    push_cast; ring
  have hS2' : ∫ ω, S ω ^ 2 ∂P = E1 := hS2
  have hQ2' : ∫ ω, Q ω ^ 2 ∂P = E2 := hQ2
  have hSQ' : ∫ ω, S ω * Q ω ∂P = E2 := hSQ
  have hRS' : ∫ ω, R ω * S ω ∂P = E1 := hRS
  have hRL : MemLp R 2 P := (memLp_two_iff_integrable_sq hRm'.aestronglyMeasurable).2 hR2i'
  have hSL : MemLp S 2 P := (memLp_two_iff_integrable_sq hSm'.aestronglyMeasurable).2 hS2i'
  have hQL : MemLp Q 2 P := (memLp_two_iff_integrable_sq hQm'.aestronglyMeasurable).2 hQ2i'
  have hsqSQ : (fun ω => (S ω - Q ω) ^ 2) =
      fun ω => S ω ^ 2 - 2 * (S ω * Q ω) + Q ω ^ 2 := by funext ω; ring
  have hsqRS : (fun ω => (R ω - S ω) ^ 2) =
      fun ω => R ω ^ 2 - 2 * (R ω * S ω) + S ω ^ 2 := by funext ω; ring
  have hiSQ : Integrable (fun ω => (S ω - Q ω) ^ 2) P := by
    rw [hsqSQ]; exact (hS2i'.sub (hSQi'.const_mul 2)).add hQ2i'
  have hiRS : Integrable (fun ω => (R ω - S ω) ^ 2) P := by
    rw [hsqRS]; exact (hR2i'.sub (hRSi'.const_mul 2)).add hS2i'
  refine ⟨hRL, hSL, hQL, hiSQ, hiRS, ?_, ?_⟩
  · -- interior exponential versus linear
    have hmem : MemLp (fun ω => S ω - Q ω) 2 P := hSL.sub hQL
    have h1 : Integrable (fun ω => S ω ^ 2 - 2 * (S ω * Q ω)) P :=
      hS2i'.sub (hSQi'.const_mul 2)
    rw [toReal_eLpNorm_two_sq hmem, hsqSQ, integral_add h1 hQ2i',
      integral_sub hS2i' (hSQi'.const_mul 2), integral_const_mul, hS2', hSQ', hQ2']
    have hx : 0 ≤ l ^ 2 := sq_nonneg l
    calc E1 - 2 * E2 + E2
        = 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            (Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ)) -
              (1 + l ^ 2) ^ polymerInteriorOverlap n e f) := by
          rw [hE1, hE2]
          simp only [Finset.expect_sub_distrib]
          ring
      _ ≤ 𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
            l ^ 4 / 2 * ((polymerInteriorOverlap n e f : ℝ) *
              Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ))) := by
          refine Finset.expect_le_expect fun e _ => Finset.expect_le_expect fun f _ => ?_
          have := exp_mul_sub_one_add_pow_le (l ^ 2) hx (polymerInteriorOverlap n e f)
          have h4 : (l ^ 2) ^ 2 = l ^ 4 := by ring
          rw [h4] at this
          exact this
      _ = l ^ 4 / 2 *
            (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
              (polymerInteriorOverlap n e f : ℝ) *
                Real.exp (l ^ 2 * (polymerInteriorOverlap n e f : ℝ))) := by
          simp only [Finset.mul_expect]
  · -- the endpoint
    have hmem : MemLp (fun ω => R ω - S ω) 2 P := hRL.sub hSL
    have h1 : Integrable (fun ω => R ω ^ 2 - 2 * (R ω * S ω)) P :=
      hR2i'.sub (hRSi'.const_mul 2)
    rw [toReal_eLpNorm_two_sq hmem, hsqRS, integral_add h1 hS2i',
      integral_sub hR2i' (hRSi'.const_mul 2), integral_const_mul, hR2', hRS', hS2']
    ring

/-- At every fixed positive duration, the positive partitions converge to the supplied sum. -/
theorem tendsto_polymerPartition_L2 :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
    IsWhiteNoise P W →
    ∀ I : (k : ℕ) →
      (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
    (∀ k, IsMultipleWienerIntegral P W k (I k)) →
    ∀ (τ β : ℝ) (V : Lp ℝ 2 P), 0 < τ →
      HasChaosSeriesSum P I β (fun k q => rhoK k 0 0 τ 0 q / heat τ 0) V →
      Tendsto (fun n : ℕ => eLpNorm
        ((fun ω => polymerPartition n (polymerCoupling n τ β)
          (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) 2 P)
        atTop (𝓝 0) := by
  intro Ω _ P W hW I hI τ β V hτ hV
  obtain ⟨-, hQlim⟩ := tendsto_polymerLinearPartition_L2 Ω P W hW I hI τ β V hτ hV
  obtain ⟨-, M, -, -, hMbd⟩ := polymerOverlap_exponential_bounds
  set a : ℝ := β ^ 2 * Real.sqrt τ / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set A : ℝ := a + 1 with hA
  have hA0 : 0 < A := by positivity
  set s : ℕ → ℝ := fun n => Real.sqrt (polymerLength n : ℝ) with hs
  have hs0 : ∀ n, 0 < s n := fun n => Real.sqrt_pos.2 (by unfold polymerLength; positivity)
  -- the squared coupling is a / √N
  have hl2 : ∀ n, polymerCoupling n τ β ^ 2 = a / s n := by
    intro n
    have hN : (0 : ℝ) < (polymerLength n : ℝ) := by unfold polymerLength; positivity
    have hε : 0 ≤ polymerMesh n τ := div_nonneg hτ.le hN.le
    have h4 : (polymerMesh n τ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (polymerMesh n τ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε, Real.sqrt_eq_rpow]
      norm_num
    rw [polymerCoupling, div_pow, mul_pow, h4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      polymerMesh, Real.sqrt_div' _ hN.le, ha, hs]
    field_simp
  -- pointwise exponent comparison
  have hexpo : ∀ n (e f : Fin (polymerLength n) → Bool),
      polymerCoupling n τ β ^ 2 * (polymerInteriorOverlap n e f : ℝ) ≤
        A * (polymerOverlap n e f : ℝ) / s n := by
    intro n e f
    rw [hl2 n, polymerOverlap]
    have hL : (0 : ℝ) ≤ (polymerInteriorOverlap n e f : ℝ) := Nat.cast_nonneg _
    push_cast
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (hs0 n).le
    nlinarith
  -- the two comparison errors
  have hcomp := fun n => polymerPartition_comparison Ω P W hW n τ (polymerCoupling n τ β) hτ
  have hbRS : ∀ n, (eLpNorm (fun ω =>
      polymerPartition n (polymerCoupling n τ β) (fun j => W (polymerCellLp n τ j) ω) -
        polymerInteriorPartition n (polymerCoupling n τ β)
          (fun j => W (polymerCellLp n τ j) ω)) 2 P).toReal ^ 2 ≤
      (Real.exp (a / s n) - 1) * M A := by
    intro n
    obtain ⟨-, -, -, -, -, -, heq⟩ := hcomp n
    rw [heq, hl2 n]
    have hbd : (𝔼 e ∈ walkBridges (polymerLength n), 𝔼 f ∈ walkBridges (polymerLength n),
        Real.exp (a / s n * (polymerInteriorOverlap n e f : ℝ))) ≤ M A := by
      refine le_trans (Finset.expect_le_expect fun e _ => Finset.expect_le_expect fun f _ =>
        Real.exp_le_exp.mpr ?_) ((hMbd A hA0 n).1)
      have := hexpo n e f
      rw [hl2 n] at this
      exact this
    have hnn : 0 ≤ Real.exp (a / s n) - 1 := by
      rw [sub_nonneg]; exact Real.one_le_exp (div_nonneg ha0 (hs0 n).le)
    exact mul_le_mul_of_nonneg_left hbd hnn
  have hbSQ : ∀ n, (eLpNorm (fun ω =>
      polymerInteriorPartition n (polymerCoupling n τ β) (fun j => W (polymerCellLp n τ j) ω) -
        polymerLinearPartition n (polymerCoupling n τ β)
          (fun j => W (polymerCellLp n τ j) ω)) 2 P).toReal ^ 2 ≤
      (a / s n) ^ 2 / 2 * (M (2 * A) * s n / A) := by
    intro n
    obtain ⟨-, -, -, -, -, hle, -⟩ := hcomp n
    refine le_trans hle ?_
    have h4 : polymerCoupling n τ β ^ 4 = (a / s n) ^ 2 := by
      rw [← hl2 n]; ring
    rw [h4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.expect_le_expect fun e _ => Finset.expect_le_expect fun f _ => ?_)
      ((hMbd A hA0 n).2)
    have hL : (polymerInteriorOverlap n e f : ℝ) ≤ (polymerOverlap n e f : ℝ) := by
      rw [polymerOverlap]; push_cast; linarith
    have hL0 : (0 : ℝ) ≤ (polymerInteriorOverlap n e f : ℝ) := Nat.cast_nonneg _
    have hE : Real.exp (polymerCoupling n τ β ^ 2 * (polymerInteriorOverlap n e f : ℝ)) ≤
        Real.exp (A * (polymerOverlap n e f : ℝ) / s n) :=
      Real.exp_le_exp.mpr (hexpo n e f)
    exact mul_le_mul hL hE (Real.exp_pos _).le (le_trans hL0 hL)
  -- from real bounds tending to zero to the ENNReal norms
  have hNtop : Tendsto s atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => ((polymerLength n : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_id
      unfold polymerLength; simp only [id]; omega
    exact Real.tendsto_sqrt_atTop.comp h1
  have hlim : ∀ (f : ℕ → Ω → ℝ) (b : ℕ → ℝ), (∀ n, MemLp (f n) 2 P) →
      (∀ n, (eLpNorm (f n) 2 P).toReal ^ 2 ≤ b n) → Tendsto b atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (f n) 2 P) atTop (𝓝 0) := by
    intro f b hf hb hb0
    have hsq : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (b n))) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hb0))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
      (fun n => zero_le) (fun n => ?_)
    rw [← ENNReal.ofReal_toReal (hf n).eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.le_sqrt_of_sq_le (hb n)
  have hRS0 := hlim _ _ (fun n => ((hcomp n).1).sub ((hcomp n).2.1)) hbRS (by
    have h1 : Tendsto (fun n => a / s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hNtop
    have h2 := ((Real.continuous_exp.tendsto 0).comp h1)
    simp only [Function.comp_def, Real.exp_zero] at h2
    have := (h2.sub_const 1).mul_const (M A)
    simpa using this)
  have hSQ0 := hlim _ _ (fun n => ((hcomp n).2.1).sub ((hcomp n).2.2.1)) hbSQ (by
    have heq : (fun n => (a / s n) ^ 2 / 2 * (M (2 * A) * s n / A)) =
        fun n => (a ^ 2 * M (2 * A) / (2 * A)) / s n := by
      funext n
      have := (hs0 n).ne'
      field_simp
    rw [heq]
    exact tendsto_const_nhds.div_atTop hNtop)
  -- the triangle inequality
  have htri : ∀ n, eLpNorm
      ((fun ω => polymerPartition n (polymerCoupling n τ β)
        (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) 2 P ≤
      eLpNorm (fun ω =>
        polymerPartition n (polymerCoupling n τ β) (fun j => W (polymerCellLp n τ j) ω) -
          polymerInteriorPartition n (polymerCoupling n τ β)
            (fun j => W (polymerCellLp n τ j) ω)) 2 P +
      eLpNorm (fun ω =>
        polymerInteriorPartition n (polymerCoupling n τ β) (fun j => W (polymerCellLp n τ j) ω) -
          polymerLinearPartition n (polymerCoupling n τ β)
            (fun j => W (polymerCellLp n τ j) ω)) 2 P +
      eLpNorm ((fun ω => polymerLinearPartition n (polymerCoupling n τ β)
          (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) 2 P := by
    intro n
    have hsplit : ((fun ω => polymerPartition n (polymerCoupling n τ β)
        (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) =
        ((fun ω =>
          polymerPartition n (polymerCoupling n τ β) (fun j => W (polymerCellLp n τ j) ω) -
            polymerInteriorPartition n (polymerCoupling n τ β)
              (fun j => W (polymerCellLp n τ j) ω)) +
        (fun ω =>
          polymerInteriorPartition n (polymerCoupling n τ β)
            (fun j => W (polymerCellLp n τ j) ω) -
            polymerLinearPartition n (polymerCoupling n τ β)
              (fun j => W (polymerCellLp n τ j) ω))) +
        ((fun ω => polymerLinearPartition n (polymerCoupling n τ β)
          (fun j => W (polymerCellLp n τ j) ω)) - fun ω => 1 + V ω) := by
      funext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add_left (eLpNorm_add_le (by norm_num)) _)
  have hsum := (hRS0.add hSQ0).add hQlim
  simp only [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => zero_le) htri

end GreensCDRP

end
